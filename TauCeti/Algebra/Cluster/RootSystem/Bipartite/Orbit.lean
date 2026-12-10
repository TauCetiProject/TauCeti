/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.AlmostPositive
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Orbit
import TauCeti.LinearAlgebra.RootSystem.Coxeter.LongestElement

/-!
# Bipartite almost-positive reflections and their alternating orbits

Given a two-colouring `c` of the Dynkin diagram of a base `b` of a finite crystallographic reduced
root system, the simultaneous truncated reflections along the two colour classes give involutive
permutations `b.bipartiteAlmostPosReflection c true` and `b.bipartiteAlmostPosReflection c false`
of the almost-positive roots `b.almostPosRoots`.

Following Fomin and Zelevinsky (*Cluster algebras II*, Theorem 2.6), when `P` is irreducible and
`h` is the order of the bipartite Coxeter element, this file determines the alternating
`⟨τ_T, τ_F⟩`-orbit of every negative simple root `-αᵢ`, proves `(τ_F * τ_T) ^ (h + 2) = 1`, and
shows that every orbit meets `-Δ`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §2 (Theorem 2.6).
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

/-! ### Bipartite reflections on almost-positive roots -/

section BipartiteAction

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [P.IsReduced] in
private lemma pairwise_cartanMatrix_eq_zero_of_color_eq
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    ((Finset.univ.filter fun i : b.support ↦ c i = x : Finset b.support) : Set b.support).Pairwise
      fun i j ↦ b.cartanMatrix j i = 0 := by
  classical
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_filter] at hi hj
  rw [cartanMatrix, cartanMatrixIn_def]
  exact pairingIn_eq_zero_of_color_eq P b c hij.symm (hj.right.trans hi.right.symm)

variable [DecidableEq ι]

/-- The involutive permutation `τ_x` on `b.almostPosRoots` acting simultaneously at all simple
roots of colour `x` under a two-colouring `c` of the Dynkin diagram. -/
def bipartiteAlmostPosReflection (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : Equiv.Perm b.almostPosRoots :=
  b.almostPosRootReflection (Finset.univ.filter fun i : b.support ↦ c i = x)
    (b.pairwise_cartanMatrix_eq_zero_of_color_eq c x)

theorem bipartiteAlmostPosReflection_involutive
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    Function.Involutive (b.bipartiteAlmostPosReflection c x) :=
  b.almostPosRootReflection_involutive _ _

@[simp] lemma bipartiteAlmostPosReflection_apply_apply
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (r : b.almostPosRoots) :
    b.bipartiteAlmostPosReflection c x (b.bipartiteAlmostPosReflection c x r) = r :=
  b.bipartiteAlmostPosReflection_involutive c x r

@[simp] lemma bipartiteAlmostPosReflection_symm
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    (b.bipartiteAlmostPosReflection c x).symm = b.bipartiteAlmostPosReflection c x :=
  b.almostPosRootReflection_symm _ _

@[simp] lemma bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {x : Bool} {i : b.support} (hi : c i = x) :
    b.bipartiteAlmostPosReflection c x (b.almostPosNegativeSimple i) = b.almostPosSimple i :=
  b.almostPosRootReflection_almostPosNegativeSimple_of_mem _ (by simp [hi])

@[simp] lemma bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {x : Bool} {i : b.support} (hi : c i ≠ x) :
    b.bipartiteAlmostPosReflection c x (b.almostPosNegativeSimple i) =
      b.almostPosNegativeSimple i :=
  b.almostPosRootReflection_almostPosNegativeSimple_of_notMem _ (by simp [hi])

@[simp] lemma bipartiteAlmostPosReflection_almostPosSimple_of_eq
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {x : Bool} {i : b.support} (hi : c i = x) :
    b.bipartiteAlmostPosReflection c x (b.almostPosSimple i) = b.almostPosNegativeSimple i :=
  b.almostPosRootReflection_almostPosSimple_of_mem _ (by simp [hi])

/-- Reversing both colours swaps `τ_true` and `τ_false`. -/
lemma bipartiteAlmostPosReflection_recolor_boolNot
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    b.bipartiteAlmostPosReflection ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c)
      x = b.bipartiteAlmostPosReflection c !x := by
  ext r; refine b.rootCoefficients_injective ?_
  simp only [bipartiteAlmostPosReflection, rootCoefficients_almostPosRootReflection_apply]
  congr 1; ext i; simp [Bool.not_eq_eq_eq_not]

/-- A coordinate outside the active colour class is unchanged by `bipartiteAlmostPosReflection`. -/
theorem rootCoefficients_bipartiteAlmostPosReflection_of_ne
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {x : Bool} {i : b.support} (hi : c i ≠ x)
    (r : b.almostPosRoots) :
    b.rootCoefficients (b.bipartiteAlmostPosReflection c x r : ι) i =
      b.rootCoefficients (r : ι) i := by
  simp only [bipartiteAlmostPosReflection, rootCoefficients_almostPosRootReflection_apply]
  exact b.cartanMatrix.truncatedColumnReflections_apply_of_notMem (by simp [hi]) _

/-- Coordinate formula for `bipartiteAlmostPosReflection` at a simple root of the active colour. -/
theorem rootCoefficients_bipartiteAlmostPosReflection_of_eq
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {x : Bool} {i : b.support} (hi : c i = x)
    (r : b.almostPosRoots) :
    b.rootCoefficients (b.bipartiteAlmostPosReflection c x r : ι) i =
      -b.rootCoefficients (r : ι) i -
        ∑ j ∈ Finset.univ.erase i, b.cartanMatrix j i * max (b.rootCoefficients (r : ι) j) 0 := by
  simp only [bipartiteAlmostPosReflection, rootCoefficients_almostPosRootReflection_apply]
  rw [b.cartanMatrix.truncatedColumnReflections_apply_of_mem (by simp [hi]),
    b.cartanMatrix.truncatedColumnReflection_apply_same]

omit [IsDomain R] [Finite ι] [P.IsReduced] in
private lemma truncatedColumnReflections_rootCoefficients_eq
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (r : b.almostPosRoots)
    (hr : b.IsPos (r : ι)) (i : b.support) :
    b.cartanMatrix.truncatedColumnReflections (Finset.univ.filter fun j : b.support ↦ c j = x)
      (b.rootCoefficients (r : ι)) i = b.rootCoefficients (r : ι) i -
        if c i = x then ∑ j : b.support, b.rootCoefficients (r : ι) j * P.pairingIn ℤ j i
        else 0 := by
  have hle := b.zero_le_rootCoefficients_iff.mpr hr
  by_cases hci : c i = x
  · simp only [hci, ↓reduceIte]
    have hii : P.pairingIn ℤ (i : ι) (i : ι) = 2 := by
      simpa only [cartanMatrix, cartanMatrixIn_def] using b.cartanMatrix_apply_same i
    rw [Matrix.truncatedColumnReflections_apply_of_mem _ (by simp [hci]),
      Matrix.truncatedColumnReflection_apply_same, ← Finset.sum_erase_add Finset.univ
        (fun j : b.support ↦ b.rootCoefficients (r : ι) j * P.pairingIn ℤ j i)
        (Finset.mem_univ i), hii]
    have hterm : ∑ j ∈ Finset.univ.erase i,
        b.cartanMatrix j i * max (b.rootCoefficients (r : ι) j) 0 =
        ∑ j ∈ Finset.univ.erase i, b.rootCoefficients (r : ι) j * P.pairingIn ℤ j i :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hle' : 0 ≤ b.rootCoefficients (r : ι) j := hle j
        rw [max_eq_left hle', cartanMatrix, cartanMatrixIn_def, mul_comm]
    rw [hterm]; ring
  · simp only [hci, ↓reduceIte, sub_zero]
    exact Matrix.truncatedColumnReflections_apply_of_notMem _ (by simp [hci]) _

/-- On positive roots, `bipartiteAlmostPosReflection c x` agrees with the Weyl colour-class
product `colorClassProd c x`. -/
theorem coe_bipartiteAlmostPosReflection_of_isPos
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (r : b.almostPosRoots)
    (hr : b.IsPos (r : ι)) :
    (b.bipartiteAlmostPosReflection c x r : ι) =
      P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (r : ι) := by
  apply b.rootCoefficients_injective
  rw [bipartiteAlmostPosReflection, rootCoefficients_almostPosRootReflection_apply, eq_comm,
    b.rootCoefficients_eq_iff, ← P.weylGroup_apply_root, RootPairing.colorClassProd_smul]
  have hcor (i : b.support) : P.coroot' i (P.root (r : ι)) =
      algebraMap ℤ R (∑ j : b.support, b.rootCoefficients (r : ι) j * P.pairingIn ℤ j i) := by
    rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, pairingIn_eq_sum_rootCoefficients]
  simp_rw [b.truncatedColumnReflections_rootCoefficients_eq c x r hr, sub_smul,
    Finset.sum_sub_distrib, b.sum_rootCoefficients_smul_root]
  congr 1; simp_rw [hcor, ← algebraMap_smul (R := ℤ) (A := R)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : c i = x <;> simp [h]

/-- Simple-root coefficients of a colour-class reflection applied to a simple root. -/
theorem rootCoefficients_colorClassProd_apply
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (q p : b.support) :
    b.rootCoefficients (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (q : ι))
      p = if p = q then (if c p = x then -1 else 1) else
        if c p = x then -P.pairingIn ℤ (q : ι) (p : ι) else 0 := by
  have hfun : b.rootCoefficients
      (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (q : ι)) =
      fun k : b.support ↦ if k = q then (if c k = x then -1 else 1) else
        if c k = x then -P.pairingIn ℤ (q : ι) (k : ι) else 0 := by
    rw [b.rootCoefficients_eq_iff]
    have hsmul := RootPairing.colorClassProd_smul P b c x (P.root (q : ι))
    rw [P.weylGroup_apply_root] at hsmul; rw [hsmul]
    have h1 : (∑ k : b.support, (if k = q then (1 : ℤ) else 0) • P.root (k : ι)) =
        P.root (q : ι) := by simp
    have h2 : (∑ k : b.support, (if c k = x then P.pairingIn ℤ (q : ι) (k : ι) else 0) •
        P.root (k : ι)) = ∑ k : b.support, (if c k = x then P.coroot' k (P.root (q : ι)) else 0) •
          P.root (k : ι) := Finset.sum_congr rfl fun k _ ↦ by
      by_cases hck : c k = x
      · simp only [hck, ↓reduceIte]
        rw [← algebraMap_smul (R := ℤ) (A := R) (P.pairingIn ℤ (q : ι) (k : ι)) (P.root (k : ι)),
          P.algebraMap_pairingIn ℤ, P.root_coroot'_eq_pairing]
      · simp [hck]
    rw [← h2, ← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_smul]; congr 1
    by_cases hkq : k = q
    · subst hkq; by_cases hck : c k = x <;> simp [hck]
    · by_cases hck : c k = x <;> simp [hkq, hck]
  exact congrFun hfun p

end BipartiteAction

/-! ### Pure sequence and cyclic index helpers -/

section Helpers

/-- Alternating Boolean sequence starting at `x`. -/
@[expose]
def altBool (x : Bool) : ℕ → Bool
  | 0 => x
  | n + 1 => !(altBool x n)

@[simp] lemma altBool_zero (x : Bool) : altBool x 0 = x := rfl
@[simp] lemma altBool_succ (x : Bool) (n : ℕ) : altBool x (n + 1) = !(altBool x n) := rfl

lemma altBool_not (x : Bool) (n : ℕ) : altBool (!x) n = !(altBool x n) := by
  induction n with | zero => rfl | succ n ih => simp [ih]

lemma altBool_succ_eq_altBool_not (x : Bool) (n : ℕ) : altBool x (n + 1) = altBool (!x) n := by
  induction n generalizing x with | zero => rfl | succ n ih => rw [altBool_succ, ih, altBool_succ]

lemma altBool_eq_iff_even (x : Bool) (n : ℕ) : altBool x n = x ↔ Even n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altBool_succ, Bool.not_eq_eq_eq_not, Nat.even_add_one]
    cases hx : x <;> cases ha : altBool x n <;> simp_all

private instance neZero_two_mul (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩

lemma even_val_add_nat (n : ℕ) [NeZero n] (t : Fin (2 * n)) (m : ℕ) :
    Even (t + Fin.ofNat (2 * n) m).val ↔ (Even t.val ↔ Even m) := by
  have hd : 2 ∣ 2 * n := dvd_mul_right 2 n
  rw [Nat.even_iff, Fin.val_add, Fin.val_ofNat, Nat.mod_mod_of_dvd _ hd, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod, Nat.even_iff, Nat.even_iff, Nat.add_mod]; omega

lemma even_val_sub_nat (n : ℕ) [NeZero n] (t : Fin (2 * n)) (m : ℕ) :
    Even (t - Fin.ofNat (2 * n) m).val ↔ (Even t.val ↔ Even m) := by
  have h := even_val_add_nat n (t - Fin.ofNat (2 * n) m) m
  rw [sub_add_cancel] at h; tauto

private def altStepFun (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) : Fin (2 * n) :=
  if s = decide (Even t.val) then t + 1 else t - 1

private lemma altStepFun_involutive (n : ℕ) [NeZero n] (s : Bool) :
    Function.Involutive (altStepFun n s) := by
  intro t
  have h1 : decide (Even (t + 1).val) = !decide (Even t.val) := by
    have h := even_val_add_nat n t 1
    have hev : Even (t + 1).val ↔ ¬ Even t.val := by
      simpa [show (1 : Fin (2 * n)) = Fin.ofNat (2 * n) 1 from rfl] using h
    by_cases ht : Even t.val <;> simp [ht, hev]
  have h2 : decide (Even (t - 1).val) = !decide (Even t.val) := by
    have h := even_val_sub_nat n t 1
    have hev : Even (t - 1).val ↔ ¬ Even t.val := by
      simpa [show (1 : Fin (2 * n)) = Fin.ofNat (2 * n) 1 from rfl] using h
    by_cases ht : Even t.val <;> simp [ht, hev]
  unfold altStepFun; cases hs : s <;> cases ht : decide (Even t.val) <;> simp [ht, h1, h2]

private def altStep (n : ℕ) [NeZero n] (s : Bool) : Equiv.Perm (Fin (2 * n)) :=
  (altStepFun_involutive n s).toPerm

private lemma altStep_apply (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altStep n s t = if s = decide (Even t.val) then t + 1 else t - 1 := rfl

private lemma fin_rev_even_iff (n : ℕ) [NeZero n] (t : Fin (2 * n)) :
    Even (Fin.rev t).val ↔ ¬ Even t.val := by
  have ht := t.isLt
  rw [Fin.val_rev, show 2 * n - (t.val + 1) = (2 * n - 1) - t.val by omega, Nat.even_sub (by omega)]
  have hodd : ¬ Even (2 * n - 1) := by
    rw [Nat.even_sub (Nat.mul_pos (by decide) (NeZero.pos n))]; simp
  simp [hodd]

private lemma altStep_rev (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altStep n s (Fin.rev t) = Fin.rev (altStep n s t) := by
  have hn : 0 < n := NeZero.pos n
  have h1 : (1 : Fin (2 * n)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hrev1 (x : Fin (2 * n)) : Fin.rev x + 1 = Fin.rev (x - 1) := Fin.ext <| by
    have hx := x.isLt
    rw [Fin.val_add, Fin.val_rev, Fin.val_rev, Fin.val_sub, h1]
    by_cases hx0 : x.val = 0
    · simp only [hx0, add_zero]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega),
        show 2 * n - 1 + x.val = (x.val - 1) + 2 * n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hrev2 (x : Fin (2 * n)) : Fin.rev x - 1 = Fin.rev (x + 1) := by
    simpa using (eq_sub_of_add_eq (hrev1 (x + 1))).symm
  have hdec : decide (Even (Fin.rev t).val) = !decide (Even t.val) := by
    by_cases htv : Even t.val
    · rw [decide_eq_false (by simpa [htv] using fin_rev_even_iff n t), decide_eq_true htv]; rfl
    · rw [decide_eq_true (by simpa [htv] using fin_rev_even_iff n t), decide_eq_false htv]; rfl
  rw [altStep_apply, altStep_apply, hdec]
  cases hs : s <;> cases ht : decide (Even t.val) <;> simp [hrev1, hrev2]

private lemma altStep_val_of_pos {n : ℕ} [NeZero n] {s : Bool} {t : Fin (2 * n)}
    (hs : s = decide (Even t.val)) (hlt : t.val + 1 < 2 * n) :
    (altStep n s t).val = t.val + 1 := by
  have hn := NeZero.pos n
  have h1 : (1 : Fin (2 * n)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  simp only [altStep_apply, hs, ↓reduceIte, Fin.val_add, h1]; exact Nat.mod_eq_of_lt hlt

private lemma altStep_val_of_neg {n : ℕ} [NeZero n] {s : Bool} {t : Fin (2 * n)}
    (hs : s ≠ decide (Even t.val)) (ht0 : t.val ≠ 0) :
    (altStep n s t).val = t.val - 1 := by
  have hn := NeZero.pos n; have ht := t.isLt
  have h1 : (1 : Fin (2 * n)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  simp only [altStep_apply, hs, ↓reduceIte, Fin.val_sub, h1]
  rw [show 2 * n - 1 + t.val = (t.val - 1) + 2 * n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private lemma altStep_val_zero_false (n : ℕ) [NeZero n] : (altStep n false 0).val = 2 * n - 1 := by
  have hn := NeZero.pos n
  have h1 : (1 : Fin (2 * n)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (0 : Fin (2 * n)) - 1 = ⟨2 * n - 1, by omega⟩ := by
    rw [Fin.ext_iff, Fin.val_sub, Fin.val_zero, h1, add_zero]; exact Nat.mod_eq_of_lt (by omega)
  rw [altStep_apply]; simp [hsub]

/-- Alternating walk on `Fin (2 * n)` starting at `t`. -/
@[expose]
def altWalkFin (n : ℕ) [NeZero n] (s : Bool) (m : ℕ) (t : Fin (2 * n)) : Fin (2 * n) :=
  if s = decide (Even t.val) then t + Fin.ofNat (2 * n) m else t - Fin.ofNat (2 * n) m

@[simp] lemma altWalkFin_zero (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altWalkFin n s 0 t = t := by
  rw [altWalkFin, show Fin.ofNat (2 * n) 0 = 0 from Fin.ext (Nat.zero_mod _)]; simp

lemma altWalkFin_two_mul (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altWalkFin n s (2 * n) t = t := by
  rw [altWalkFin, show Fin.ofNat (2 * n) (2 * n) = 0 from Fin.ext (Nat.mod_self _)]; simp

private lemma altWalkFin_succ (n : ℕ) [NeZero n] (s : Bool) (m : ℕ) (t : Fin (2 * n)) :
    altWalkFin n s (m + 1) t = altStep n (if Even m then s else !s) (altWalkFin n s m t) := by
  have hadd : Fin.ofNat (2 * n) (m + 1) = Fin.ofNat (2 * n) m + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.add_mod])
  rw [altStep_apply]
  by_cases hs : s = decide (Even t.val)
  · simp only [altWalkFin, hs, ↓reduceIte, hadd]; have hev := even_val_add_nat n t m
    by_cases hm : Even m
    · have hc : decide (Even (t + Fin.ofNat (2 * n) m).val) = decide (Even t.val) := by
        cases h : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, ← hs, add_assoc]
    · have hc : decide (Even (t + Fin.ofNat (2 * n) m).val) = !decide (Even t.val) := by
        cases h : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, ← hs, add_assoc]
  · simp only [altWalkFin, hs, ↓reduceIte, hadd]; have hev := even_val_sub_nat n t m
    by_cases hm : Even m
    · have hc : s ≠ decide (Even (t - Fin.ofNat (2 * n) m).val) := by
        cases h1 : s <;> cases h2 : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, sub_add_eq_sub_sub]
    · have hc : (!s) ≠ decide (Even (t - Fin.ofNat (2 * n) m).val) := by
        cases h1 : s <;> cases h2 : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, sub_add_eq_sub_sub]

end Helpers

/-! ### Alternating walks and orbit coverage on an irreducible root system -/

section AlmostPosWalk

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] [DecidableEq ι]

/-- Alternating composition of `τ_true` and `τ_false` of length `n` starting with `τ_x`. -/
@[expose]
def almostPosWalk (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : ℕ → Equiv.Perm b.almostPosRoots
  | 0 => 1
  | n + 1 => b.bipartiteAlmostPosReflection c (altBool x n) * almostPosWalk b c x n

@[simp] lemma almostPosWalk_zero (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : almostPosWalk b c x 0 = 1 := rfl
@[simp] lemma almostPosWalk_succ (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    almostPosWalk b c x (n + 1) =
      b.bipartiteAlmostPosReflection c (altBool x n) * almostPosWalk b c x n := rfl

lemma almostPosWalk_recolor_boolNot (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (n : ℕ) :
    almostPosWalk b ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) x n =
      almostPosWalk b c (!x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [almostPosWalk_succ, almostPosWalk_succ, ih, altBool_not,
      b.bipartiteAlmostPosReflection_recolor_boolNot]

/-- The `m`-th term of the alternating chain starting at `-α_i`. -/
@[expose] def almostPosChain (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) (m : ℕ) : b.almostPosRoots :=
  almostPosWalk b c (c i) m (b.almostPosNegativeSimple i)

@[simp] lemma almostPosChain_zero (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) : almostPosChain b c i 0 = b.almostPosNegativeSimple i := rfl
@[simp] lemma almostPosChain_one (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) : almostPosChain b c i 1 = b.almostPosSimple i := by simp [almostPosChain]

lemma almostPosChain_recolor_boolNot (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (m : ℕ) :
    almostPosChain b ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) i m =
      almostPosChain b c i m := by
  have hc : ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) i = !(c i) := rfl
  rw [almostPosChain, almostPosChain, hc, almostPosWalk_recolor_boolNot, Bool.not_not]

end AlmostPosWalk

section WeylWalk

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced]

/-- Corresponding alternating Weyl product after flipping `-α_i` to `+α_i` at step `1`. -/
@[expose] def weylWalk (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : ℕ → P.weylGroup
  | 0 => 1
  | 1 => 1
  | n + 2 => (weylCoxeterSystem P b).colorClassProd c (altBool x (n + 1)) * weylWalk b c x (n + 1)

@[simp] lemma weylWalk_one (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : weylWalk b c x 1 = 1 := rfl
@[simp] lemma weylWalk_succ_succ (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    weylWalk b c x (n + 2) =
      (weylCoxeterSystem P b).colorClassProd c (altBool x (n + 1)) * weylWalk b c x (n + 1) := rfl

lemma weylWalk_recolor_boolNot (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (n : ℕ) :
    weylWalk b ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) x n =
      weylWalk b c (!x) n := by
  induction n with
  | zero => simp [weylWalk]
  | succ n ih => cases n with
    | zero => simp
    | succ n =>
      simp only [weylWalk_succ_succ, ih, altBool_not]
      rw [(weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot]

lemma weylWalk_true_two_mul_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c true (2 * k + 1) = (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : altBool true (2 * k + 1) = false := by simp [altBool_eq_iff_even]
    have hodd : altBool true (2 * k + 2) = true := by simp [altBool_eq_iff_even]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, weylWalk_succ_succ, hodd,
      weylWalk_succ_succ, hev, ih, ← mul_assoc, pow_succ',
      CoxeterSystem.bipartiteCoxeterElement_def]

lemma weylWalk_true_two_mul_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c true (2 * k + 2) = (weylCoxeterSystem P b).colorClassProd c false *
        (weylCoxeterSystem P b).bipartiteCoxeterElement c ^ k := by
  have hev : altBool true (2 * k + 1) = false := by simp [altBool_eq_iff_even]
  exact (weylWalk_succ_succ b c true (2 * k)).trans (by rw [hev, weylWalk_true_two_mul_add_one])

lemma weylWalk_false_two_mul_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c false (2 * k + 1) = ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ k := by
  rw [show weylWalk b c false (2 * k + 1) = weylWalk b
      ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) true (2 * k + 1) from
      (weylWalk_recolor_boolNot b c true _).symm,
    weylWalk_true_two_mul_add_one,
    (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot]

lemma weylWalk_false_two_mul_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (k : ℕ) :
    weylWalk b c false (2 * k + 2) = (weylCoxeterSystem P b).colorClassProd c true *
        ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ ^ k := by
  rw [show weylWalk b c false (2 * k + 2) = weylWalk b
      ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) true (2 * k + 2) from
      (weylWalk_recolor_boolNot b c true _).symm,
    weylWalk_true_two_mul_add_two, (weylCoxeterSystem P b).colorClassProd_recolorOfEquiv_boolNot,
    (weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot]; rfl

end WeylWalk

section IrreducibleOrbits

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] [P.IsIrreducible]

private lemma isPos_weylWalk_true_even (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {i : b.support} (hi : c i = true) {k : ℕ}
    (hk : 2 * (k + 1) ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    b.IsPos (P.weylGroupToPerm (weylWalk b c true (2 * k + 2)) (i : ι)) := by
  classical
  let := P.indexNeg
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  set wT := (weylCoxeterSystem P b).colorClassProd c true
  set wF := (weylCoxeterSystem P b).colorClassProd c false
  rw [weylWalk_true_two_mul_add_two]
  have hposk : b.IsPos (P.weylGroupToPerm (u ^ k) (i : ι)) :=
    isPos_weylGroupToPerm_bipartiteCoxeterElement_pow P b c hi (by change 2 * k < orderOf u; omega)
  by_contra hneg
  have hinv : P.weylGroupToPerm (u ^ k) (i : ι) ∈ inversions P b wF :=
    (mem_inversions P b _ _).mpr ⟨hposk, by simpa only [map_mul, Equiv.Perm.mul_apply] using hneg⟩
  rw [inversions_colorClassProd] at hinv
  obtain ⟨j, hjF, hj⟩ := hinv
  have hjF' : c j = false := hjF
  have hneg_j : P.weylGroupToPerm (u ^ (k + 1)) (i : ι) = -P.weylGroupToPerm wT (j : ι) := by
    have hu : u ^ (k + 1) = wT * (wF * u ^ k) := by
      rw [pow_succ', show u = wT * wF from CoxeterSystem.bipartiteCoxeterElement_def _ c, mul_assoc]
    rw [hu, map_mul, Equiv.Perm.mul_apply, map_mul, Equiv.Perm.mul_apply, ← hj,
      weylGroupToPerm_colorClassProd_self P b c false hjF', weylGroupToPerm_neg]
  have hneg_uk : ¬ b.IsPos (P.weylGroupToPerm (u ^ (k + 1)) (i : ι)) := by
    rw [hneg_j, Base.IsPos.neg_iff_not, not_not]
    exact isPos_weylGroupToPerm_colorClassProd_of_ne P b c true (by simp [hjF'])
  by_cases hlt : 2 * (k + 1) < orderOf u
  · exact hneg_uk (isPos_weylGroupToPerm_bipartiteCoxeterElement_pow P b c hi hlt)
  · have heven : Even (orderOf u) := ⟨k + 1, by change 2 * (k + 1) ≤ orderOf u at hk; omega⟩
    have hord_eq : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) = 2 * (k + 1) := by
      change 2 * (k + 1) ≤ orderOf u at hk; change orderOf u = 2 * (k + 1); omega
    have hw0 : u ^ (k + 1) = longestElement P b := by
      rw [longestElement_eq_bipartiteCoxeterElement_pow P b c heven, hord_eq,
        Nat.mul_div_right _ (by decide)]
    have hidx : (oppositionPerm P b i : ι) = P.weylGroupToPerm wT (j : ι) := by
      apply P.root.injective; apply neg_inj.mp
      have h1 : -P.root (oppositionPerm P b i : ι) =
          P.root (P.weylGroupToPerm (longestElement P b) (i : ι)) := by
        rw [coe_oppositionPerm, root_opposition, P.weylGroup_apply_root, neg_neg]
      rw [h1, ← hw0, hneg_j, P.root_neg_index]
    have hc1 := congrArg (fun r ↦ b.rootCoefficients r j) hidx
    have hne : oppositionPerm P b i ≠ j := by
      intro heq; have hcol : c (oppositionPerm P b i) = true := by
        rw [coloring_oppositionPerm_of_even P b c heven, hi]
      rw [heq, hjF'] at hcol; exact Bool.false_ne_true hcol
    rw [b.rootCoefficients_coe, b.rootCoefficients_colorClassProd_apply] at hc1
    simp [hne.symm, hjF'] at hc1

private lemma isPos_weylWalk_true (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    {i : b.support} (hi : c i = true) {m : ℕ} (hm1 : 1 ≤ m)
    (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    b.IsPos (P.weylGroupToPerm (weylWalk b c true m) (i : ι)) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [show k + 1 + (k + 1) = 2 * k + 2 by omega]; exact isPos_weylWalk_true_even b c hi (by omega)
  · rw [weylWalk_true_two_mul_add_one]
    exact isPos_weylGroupToPerm_bipartiteCoxeterElement_pow P b c hi (by omega)

/-- The colour of `oppositionPerm P b i` equals the `h`-th alternating colour starting from
`c i`. -/
theorem color_oppositionPerm_eq_altBool (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) :
    c (oppositionPerm P b i) =
      altBool (c i) (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) := by
  rcases Nat.even_or_odd (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) with h | h
  · rw [coloring_oppositionPerm_of_even P b c h, (altBool_eq_iff_even _ _).mpr h]
  · have hne : altBool (c i) (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) ≠ c i :=
      by rw [ne_eq, altBool_eq_iff_even]; exact Nat.not_even_iff_odd.mpr h
    rw [coloring_oppositionPerm_of_odd P b c h]; exact (Bool.eq_not_iff.mpr hne).symm

section ChainOrbits

variable [DecidableEq ι]

private lemma coe_almostPosChain_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {i : b.support} (hi : c i = true)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    b.IsPos (almostPosChain b c i m : ι) ∧
      (almostPosChain b c i m : ι) = P.weylGroupToPerm (weylWalk b c true m) (i : ι) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [almostPosChain, hi] using b.isPos_of_mem_support i.property
    | succ m =>
      obtain ⟨ihpos, ihcoe⟩ := ih (by omega) (by omega)
      have hstep : (almostPosChain b c i (m + 2) : ι) =
          P.weylGroupToPerm (weylWalk b c true (m + 2)) (i : ι) := by
        change (b.bipartiteAlmostPosReflection c (altBool (c i) (m + 1))
          (almostPosChain b c i (m + 1)) : ι) = _
        rw [b.coe_bipartiteAlmostPosReflection_of_isPos _ _ _ ihpos, ihcoe, hi,
          ← Equiv.Perm.mul_apply, ← map_mul, weylWalk_succ_succ]
      exact ⟨hstep ▸ isPos_weylWalk_true b c hi hm1 hmh, hstep⟩

theorem coe_almostPosChain (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) {m : ℕ} (hm1 : 1 ≤ m)
    (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) :
    b.IsPos (almostPosChain b c i m : ι) ∧
      (almostPosChain b c i m : ι) = P.weylGroupToPerm (weylWalk b c (c i) m) (i : ι) := by
  cases hci : c i
  · let c' := (coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c
    have hc' : c' i = true := by simp [c', hci]
    have hord : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c') =
        orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
      rw [(weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot, orderOf_inv]
    obtain ⟨hpos, hcoe⟩ := coe_almostPosChain_true b c' hc' hm1 (hord.symm ▸ hmh)
    rw [almostPosChain_recolor_boolNot] at hpos hcoe; rw [weylWalk_recolor_boolNot] at hcoe
    simpa using ⟨hpos, hcoe⟩
  · simpa [hci] using coe_almostPosChain_true b c hci hm1 hmh

private lemma almostPosChain_orderOf_true (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {i : b.support} (hi : c i = true) :
    almostPosChain b c i (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) =
      b.almostPosSimple (oppositionPerm P b i) := by
  have := P.finite_weylGroup
  set u := (weylCoxeterSystem P b).bipartiteCoxeterElement c
  have hpos : 1 ≤ orderOf u := orderOf_pos u
  refine Subtype.ext (P.root.injective ?_)
  rw [(coe_almostPosChain_true b c hi hpos le_rfl).right, ← P.weylGroup_apply_root]
  have hopp : longestElement P b • P.root (i : ι) = -P.root (oppositionPerm P b i : ι) := by
    rw [coe_oppositionPerm]; exact neg_eq_iff_eq_neg.mp (root_opposition P b i).symm
  rcases Nat.even_or_odd (orderOf u) with heven | hodd
  · obtain ⟨k, hk⟩ := heven
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hu_eq : orderOf u = 2 * k + 2 := by omega
    have hw : weylWalk b c true (2 * k + 2) =
        (weylCoxeterSystem P b).colorClassProd c true * longestElement P b := by
      rw [weylWalk_true_two_mul_add_two,
        longestElement_eq_bipartiteCoxeterElement_pow P b c ⟨k + 1, hk⟩,
        show orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2 = k + 1 by
          change orderOf u / 2 = k + 1; rw [hu_eq]; omega]
      change (weylCoxeterSystem P b).colorClassProd c false * u ^ k =
        (weylCoxeterSystem P b).colorClassProd c true * u ^ (k + 1)
      rw [pow_succ', show u = (weylCoxeterSystem P b).colorClassProd c true *
          (weylCoxeterSystem P b).colorClassProd c false from
          CoxeterSystem.bipartiteCoxeterElement_def _ c,
        ← mul_assoc, ← mul_assoc, CoxeterSystem.colorClassProd_mul_self, one_mul]
    have hcδ : c (oppositionPerm P b i) = true := by
      rw [coloring_oppositionPerm_of_even P b c ⟨k + 1, hk⟩, hi]
    rw [hu_eq, hw, mul_smul, hopp, smul_neg, P.weylGroup_apply_root,
      weylGroupToPerm_colorClassProd_self P b c true hcδ, root_neg_index, neg_neg,
      coe_almostPosSimple]
  · obtain ⟨k, hk⟩ := hodd
    have hu_eq : orderOf u = 2 * k + 1 := by omega
    have hw : weylWalk b c true (2 * k + 1) * (weylCoxeterSystem P b).colorClassProd c true =
        longestElement P b := by
      rw [weylWalk_true_two_mul_add_one,
        longestElement_eq_bipartiteCoxeterElement_pow_mul_colorClassProd P b c ⟨k, hk⟩,
        show orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) / 2 = k by
          change orderOf u / 2 = k; rw [hu_eq]; omega]
    have hsmul := congrArg (fun w : P.weylGroup ↦ w • P.root (i : ι)) hw
    rw [mul_smul, show (weylCoxeterSystem P b).colorClassProd c true • P.root (i : ι) =
        -P.root (i : ι) by rw [P.weylGroup_apply_root,
          weylGroupToPerm_colorClassProd_self P b c true hi, P.root_neg_index],
      smul_neg, hopp] at hsmul
    rw [hu_eq, coe_almostPosSimple]; exact neg_inj.mp hsmul

theorem almostPosChain_orderOf (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) :
    almostPosChain b c i (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) =
      b.almostPosSimple (oppositionPerm P b i) := by
  cases hci : c i
  · let c' := (coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c
    have hc' : c' i = true := by simp [c', hci]
    have hord : orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c') =
        orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) := by
      rw [(weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot, orderOf_inv]
    have h := almostPosChain_orderOf_true b c' hc'
    rwa [almostPosChain_recolor_boolNot, hord] at h
  · exact almostPosChain_orderOf_true b c hci

theorem almostPosChain_orderOf_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) :
    almostPosChain b c i (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1) =
      b.almostPosNegativeSimple (oppositionPerm P b i) := by
  change b.bipartiteAlmostPosReflection c
      (altBool (c i) (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)))
      (almostPosChain b c i (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))) = _
  rw [almostPosChain_orderOf, ← color_oppositionPerm_eq_altBool b c i,
    b.bipartiteAlmostPosReflection_almostPosSimple_of_eq _ rfl]

omit [P.IsRootSystem] [P.IsIrreducible] in
@[simp] lemma bipartiteAlmostPosReflection_almostPosChain (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (m : ℕ) :
    b.bipartiteAlmostPosReflection c (altBool (c i) m) (almostPosChain b c i m) =
      almostPosChain b c i (m + 1) := rfl

omit [P.IsRootSystem] [P.IsIrreducible] in
@[simp] lemma bipartiteAlmostPosReflection_almostPosChain_succ (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (m : ℕ) :
    b.bipartiteAlmostPosReflection c (altBool (c i) m) (almostPosChain b c i (m + 1)) =
      almostPosChain b c i m := by
  rw [← bipartiteAlmostPosReflection_almostPosChain, bipartiteAlmostPosReflection_apply_apply]

/-- Periodic palindrome extension of `almostPosChain b c i` of period `2 * (h + 2)`. -/
@[expose] def extChain (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2))) :
    b.almostPosRoots :=
  almostPosChain b c i
    (min t.val (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) - 1 - t.val))

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma extChain_rev (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2))) :
    extChain b c i (Fin.rev t) = extChain b c i t := by
  simp only [extChain, Fin.val_rev]; congr 1
  have h1 : 2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) - (t.val + 1) =
      2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) - 1 - t.val := by omega
  rw [h1, Nat.sub_sub_self (by omega), min_comm]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma almostPosChain_step_even (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) {m : ℕ} (hm : Even m) :
    b.bipartiteAlmostPosReflection c (c i) (almostPosChain b c i m) =
      almostPosChain b c i (m + 1) := by
  rw [← (altBool_eq_iff_even (c i) m).mpr hm, bipartiteAlmostPosReflection_almostPosChain]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma almostPosChain_step_odd (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) {m : ℕ} (hm : ¬ Even m) :
    b.bipartiteAlmostPosReflection c (!(c i)) (almostPosChain b c i m) =
      almostPosChain b c i (m + 1) := by
  have hal : altBool (c i) m = !(c i) :=
    Bool.eq_not_iff.mpr (by simpa [altBool_eq_iff_even] using hm)
  rw [← hal, bipartiteAlmostPosReflection_almostPosChain]

private lemma extChain_σ₁_le (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2)))
    (hle : t.val ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1) :
    b.bipartiteAlmostPosReflection c (c i) (extChain b c i t) =
      extChain b c i
        (altStep (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) true t) := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  dsimp only [extChain]
  rw [min_eq_left (by omega : t.val ≤ 2 * (h + 2) - 1 - t.val)]
  by_cases hev : Even t.val
  · have hσ := altStep_val_of_pos (by simp [hev] : true = decide (Even t.val)) (by omega)
    by_cases ht1 : t.val = h + 1
    · have hmσ : min (altStep (h + 2) true t).val
          (2 * (h + 2) - 1 - (altStep (h + 2) true t).val) = h + 1 := by rw [hσ, ht1]; omega
      have hcol : c (oppositionPerm P b i) ≠ c i := by
        rw [color_oppositionPerm_eq_altBool b c i, ne_eq, altBool_eq_iff_even]
        simpa [ht1, Nat.even_add_one] using hev
      rw [hmσ, ht1, almostPosChain_orderOf_add_one,
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ hcol]
    · have hmσ : min (altStep (h + 2) true t).val
          (2 * (h + 2) - 1 - (altStep (h + 2) true t).val) = t.val + 1 := by rw [hσ]; omega
      rw [hmσ, almostPosChain_step_even b c i hev]
  · obtain ⟨m, hm1⟩ := Nat.exists_eq_succ_of_ne_zero fun (h0 : t.val = 0) ↦ hev (h0 ▸ Even.zero)
    have hevm : Even m := by simpa [hm1, Nat.even_add_one] using hev
    have hσ : (altStep (h + 2) true t).val = m := by
      rw [altStep_val_of_neg (by simp [hev]) (by omega), hm1]; omega
    have hmσ : min (altStep (h + 2) true t).val
        (2 * (h + 2) - 1 - (altStep (h + 2) true t).val) = m := by rw [hσ]; omega
    rw [hmσ, hm1, ← almostPosChain_step_even b c i hevm,
      b.bipartiteAlmostPosReflection_apply_apply]

private lemma extChain_σ₂_le (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2)))
    (hle : t.val ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1) :
    b.bipartiteAlmostPosReflection c (!(c i)) (extChain b c i t) =
      extChain b c i
        (altStep (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) false t) := by
  let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  dsimp only [extChain]
  rw [min_eq_left (by omega : t.val ≤ 2 * (h + 2) - 1 - t.val)]
  by_cases hev : Even t.val
  · by_cases ht0 : t.val = 0
    · have hσ : (altStep (h + 2) false t).val = 2 * (h + 2) - 1 := by
        rw [show t = 0 from Fin.ext ht0, altStep_val_zero_false]
      rw [ht0, almostPosChain_zero,
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ (by simp), hσ,
        min_eq_right (by omega), show 2 * (h + 2) - 1 - (2 * (h + 2) - 1) = 0 by omega,
        almostPosChain_zero]
    · obtain ⟨m, hm1⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      have hoddm : ¬ Even m := by simpa [hm1, Nat.even_add_one] using hev
      have hσ : (altStep (h + 2) false t).val = m := by
        rw [altStep_val_of_neg (by simp [hev]) ht0, hm1]; omega
      have hmσ : min (altStep (h + 2) false t).val
          (2 * (h + 2) - 1 - (altStep (h + 2) false t).val) = m := by rw [hσ]; omega
      rw [hmσ, hm1, ← almostPosChain_step_odd b c i hoddm,
        b.bipartiteAlmostPosReflection_apply_apply]
  · have hσ := altStep_val_of_pos (by simp [hev] : false = decide (Even t.val)) (by omega)
    by_cases ht1 : t.val = h + 1
    · have hmσ : min (altStep (h + 2) false t).val
          (2 * (h + 2) - 1 - (altStep (h + 2) false t).val) = h + 1 := by rw [hσ, ht1]; omega
      have hcol : c (oppositionPerm P b i) ≠ !(c i) := by
        rw [color_oppositionPerm_eq_altBool b c i, ne_eq, Bool.eq_not_iff, not_not,
          altBool_eq_iff_even]
        simpa [ht1, Nat.even_add_one] using hev
      rw [hmσ, ht1, almostPosChain_orderOf_add_one,
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ hcol]
    · have hmσ : min (altStep (h + 2) false t).val
          (2 * (h + 2) - 1 - (altStep (h + 2) false t).val) = t.val + 1 := by rw [hσ]; omega
      rw [hmσ, almostPosChain_step_odd b c i hev]

private lemma extChain_altStep (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) (s : Bool)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2))) :
    b.bipartiteAlmostPosReflection c (if s then c i else !(c i)) (extChain b c i t) =
      extChain b c i
        (altStep (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) s t) := by
  by_cases hle : t.val ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1
  · cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact extChain_σ₂_le b c i t hle
    · exact extChain_σ₁_le b c i t hle
  · have hrev : (Fin.rev t).val ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1 :=
      by rw [Fin.val_rev]; omega
    rw [← extChain_rev b c i t]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [extChain_σ₂_le b c i (Fin.rev t) hrev, altStep_rev, extChain_rev]
    · rw [extChain_σ₁_le b c i (Fin.rev t) hrev, altStep_rev, extChain_rev]

lemma almostPosWalk_extChain (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (s : Bool) (m : ℕ)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2))) :
    almostPosWalk b c (if s then c i else !(c i)) m (extChain b c i t) =
      extChain b c i (altWalkFin _ s m t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [almostPosWalk_succ, Equiv.Perm.mul_apply, ih, altWalkFin_succ]
    have hal : altBool (if s then c i else !(c i)) m =
        if (if Even m then s else !s) then c i else !(c i) := by
      cases s <;> by_cases hm : Even m
      · simp only [Bool.false_eq_true, ↓reduceIte, hm]
        rw [altBool_not, (altBool_eq_iff_even _ _).mpr hm]
      · have hne : altBool (c i) m = !(c i) :=
          Bool.eq_not_iff.mpr (by simpa [altBool_eq_iff_even] using hm)
        simp only [Bool.false_eq_true, ↓reduceIte, hm, Bool.not_false, altBool_not, hne,
          Bool.not_not]
      · simp only [↓reduceIte, hm]; rw [(altBool_eq_iff_even _ _).mpr hm]
      · have hne : altBool (c i) m = !(c i) :=
          Bool.eq_not_iff.mpr (by simpa [altBool_eq_iff_even] using hm)
        simp only [↓reduceIte, hm, Bool.not_true, Bool.false_eq_true, hne]
    rw [hal, extChain_altStep]

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma almostPosWalk_two_mul_weyl_of_isPos (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (r : b.almostPosRoots)
    (hr : ∀ k : ℕ, b.IsPos (almostPosWalk b c true k r : ι)) (k : ℕ) :
    (almostPosWalk b c true (2 * k) r : ι) =
      P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement
        ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) ^ k) (r : ι) := by
  have hin : (weylCoxeterSystem P b).bipartiteCoxeterElement
      ((coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c) =
      (weylCoxeterSystem P b).colorClassProd c false *
        (weylCoxeterSystem P b).colorClassProd c true := by
    rw [(weylCoxeterSystem P b).bipartiteCoxeterElement_recolorOfEquiv_boolNot,
      CoxeterSystem.bipartiteCoxeterElement_def, mul_inv_rev,
      CoxeterSystem.colorClassProd_inv, CoxeterSystem.colorClassProd_inv]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : altBool true (2 * k) = true := (altBool_eq_iff_even _ _).mpr ⟨k, by omega⟩
    have h2' : altBool true (2 * k + 1) = false := by simp [altBool_eq_iff_even]
    rw [mul_add, mul_one, almostPosWalk_succ, Equiv.Perm.mul_apply, h2',
      b.coe_bipartiteAlmostPosReflection_of_isPos _ _ _ (hr (2 * k + 1)),
      almostPosWalk_succ, Equiv.Perm.mul_apply, h1,
      b.coe_bipartiteAlmostPosReflection_of_isPos _ _ _ (hr (2 * k)), ih,
      ← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.mul_apply, ← map_mul, ← hin, ← pow_succ']

omit [P.IsIrreducible] in
private lemma almostPosWalk_true_fixed_eq_false (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (β : b.almostPosRoots)
    (hβ : b.IsPos (β : ι)) :
    ∃ k : ℕ, 1 ≤ k ∧ ¬ b.IsPos (almostPosWalk b c true k β : ι) := by
  by_contra! hall
  have hpos : ∀ k : ℕ, b.IsPos (almostPosWalk b c true k β : ι) := fun k ↦ by
    cases k with | zero => simpa using hβ | succ k => exact hall (k + 1) (Nat.succ_pos k)
  let c' := (coxeterMatrixOfBase P b).graph.recolorOfEquiv Equiv.boolNot c
  let uinv : P.weylGroup := (weylCoxeterSystem P b).bipartiteCoxeterElement c'
  have hfix : ∀ y : M, uinv • y = y → y = 0 := fun y hy ↦ by
    obtain ⟨l₁, l₂, -, -, hnd, hall_l, hprod⟩ :=
      (weylCoxeterSystem P b).exists_wordProd_eq_bipartiteCoxeterElement c'
    rw [weylCoxeterSystem_wordProd] at hprod
    change ((weylCoxeterSystem P b).bipartiteCoxeterElement c') • y = y at hy
    rw [← hprod] at hy
    exact (wordProd_smul_eq_self_iff_eq_zero b hnd hall_l).mp hy
  obtain ⟨k, _, hk⟩ := exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions b hfix (β : ι)
  rw [mem_inversions, ← Equiv.Perm.mul_apply, ← map_mul, ← pow_succ',
    ← almostPosWalk_two_mul_weyl_of_isPos b c β hpos k,
    ← almostPosWalk_two_mul_weyl_of_isPos b c β hpos (k + 1)] at hk
  exact hk.right (hpos (2 * (k + 1)))

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma almostPosWalk_inv_eq_rev (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (k : ℕ) (hk : 1 ≤ k) :
    (almostPosWalk b c x k)⁻¹ = almostPosWalk b c (altBool x (k - 1)) k := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk; simp only [Nat.add_sub_cancel]
    induction k generalizing x with
    | zero => exact b.bipartiteAlmostPosReflection_symm c x
    | succ k ih =>
      have hwalk : almostPosWalk b c x (k + 2) =
          almostPosWalk b c (!x) (k + 1) * b.bipartiteAlmostPosReflection c x := by
        suffices ∀ n x, almostPosWalk b c x (n + 1) =
            almostPosWalk b c (!x) n * b.bipartiteAlmostPosReflection c x from this (k + 1) x
        intro n; induction n with
        | zero => intro y; simp
        | succ n ihn =>
          intro y; rw [almostPosWalk_succ, ihn, ← mul_assoc, altBool_succ_eq_altBool_not,
            ← almostPosWalk_succ]
      rw [hwalk, mul_inv_rev, ih (!x), Equiv.Perm.inv_def, b.bipartiteAlmostPosReflection_symm,
        ← altBool_succ_eq_altBool_not, almostPosWalk_succ]
      congr 1
      have hself : ∀ n y, altBool (altBool y n) n = y := fun n ↦ by
        induction n with | zero => simp | succ n ihn => intro y; simp [altBool_not, ihn]
      rw [hself (k + 1) x]

/-- Every almost-positive root lies on an alternating chain starting at `-αᵢ` of length at most
`h + 1`, where `h` is the order of the bipartite Coxeter element. -/
theorem exists_almostPosChain_eq (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (β : b.almostPosRoots) :
    ∃ (i : b.support) (m : ℕ),
      m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1 ∧
        almostPosChain b c i m = β := by
  classical
  by_cases hpos : b.IsPos (β : ι)
  · obtain ⟨k, hk1, hkneg⟩ := almostPosWalk_true_fixed_eq_false b c β hpos
    let hspec : ∃ k, 1 ≤ k ∧ ¬ b.IsPos (almostPosWalk b c true k β : ι) := ⟨k, hk1, hkneg⟩
    let k0 := Nat.find hspec
    have hk0spec := Nat.find_spec hspec
    obtain ⟨j, hj⟩ : ∃ j : b.support, almostPosWalk b c true k0 β = b.almostPosNegativeSimple j :=
      by rcases b.mem_almostPosRoots.mp (almostPosWalk b c true k0 β).property with h | ⟨j, hj⟩
         · exact absurd h hk0spec.right
         · exact ⟨j, Subtype.ext (hj.symm.trans (b.coe_almostPosNegativeSimple j).symm)⟩
    have hprev_pos : b.IsPos (almostPosWalk b c true (k0 - 1) β : ι) := by
      cases hk0 : k0 with
      | zero => omega
      | succ m => cases m with
        | zero => simpa using hpos
        | succ m => exact not_not.mp fun hm ↦ Nat.find_min hspec (by omega) ⟨by omega, hm⟩
    have hcj : c j = altBool true (k0 - 1) := by
      by_contra hne
      have hstep : almostPosWalk b c true k0 β =
          b.bipartiteAlmostPosReflection c (altBool true (k0 - 1))
            (almostPosWalk b c true (k0 - 1) β) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k0 ≠ 0)
        rw [hm, Nat.succ_sub_one]; rfl
      have hfix := congrArg (b.bipartiteAlmostPosReflection c (altBool true (k0 - 1))) hstep
      rw [b.bipartiteAlmostPosReflection_apply_apply, hj,
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ hne] at hfix
      rw [← hfix] at hprev_pos; exact hk0spec.right (hj ▸ hprev_pos)
    have hβ : β = extChain b c j (altWalkFin _ true k0 0) := by
      have h1 : β = almostPosChain b c j k0 := by
        rw [almostPosChain, hcj, ← almostPosWalk_inv_eq_rev b c true k0 hk0spec.left, ← hj]; simp
      simpa [almostPosChain, extChain] using h1.trans (almostPosWalk_extChain b c j true k0 0)
    exact ⟨j, _, by omega, hβ.symm⟩
  · rcases b.mem_almostPosRoots.mp β.property with h | ⟨i, hi⟩
    · exact absurd h hpos
    · exact ⟨i, 0, by omega, Subtype.ext ((b.coe_almostPosNegativeSimple i).trans hi)⟩

private lemma exists_extChain_eq (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (β : b.almostPosRoots) :
    ∃ (i : b.support)
      (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2))),
      extChain b c i t = β := by
  obtain ⟨i, m, hm, rfl⟩ := exists_almostPosChain_eq b c β
  refine ⟨i, ⟨m, by omega⟩, ?_⟩
  dsimp only [extChain]; rw [min_eq_left (by change m ≤ _; omega)]

omit [P.IsRootSystem] [P.IsIrreducible] in
lemma almostPosWalk_two_mul (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (n : ℕ) :
    (b.bipartiteAlmostPosReflection c (!x) * b.bipartiteAlmostPosReflection c x) ^ n =
      almostPosWalk b c x (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hal1 : altBool x (2 * n) = x := (altBool_eq_iff_even _ _).mpr ⟨n, by omega⟩
    have hal2 : altBool x (2 * n + 1) = !x := by rw [altBool_succ, hal1]
    rw [pow_succ', ih, mul_add, mul_one, almostPosWalk_succ, almostPosWalk_succ, hal2, hal1,
      ← mul_assoc]

/-- `(τ_(!x) * τ_x) ^ (h + 2) = 1` on almost-positive roots of an irreducible root system. -/
theorem bipartiteAlmostPosReflection_orderOf_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    (b.bipartiteAlmostPosReflection c (!x) * b.bipartiteAlmostPosReflection c x) ^
      (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) = 1 := by
  apply Equiv.Perm.ext; intro β; obtain ⟨i, t, rfl⟩ := exists_extChain_eq b c β
  rw [almostPosWalk_two_mul, Equiv.Perm.one_apply]
  cases hci : c i == x
  · rw [show x = !(c i) by revert hci; cases c i <;> cases x <;> simp]
    simpa [altWalkFin_two_mul] using almostPosWalk_extChain b c i false
      (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2)) t
  · rw [show x = c i by revert hci; cases c i <;> cases x <;> simp]
    simpa [altWalkFin_two_mul] using almostPosWalk_extChain b c i true
      (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2)) t

end ChainOrbits
end IrreducibleOrbits
end RootPairing.Base

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.AlmostPositive
public import TauCeti.Data.Fin.AlternatingWalk
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import Mathlib.Algebra.Pointwise.Stabilizer
import TauCeti.Algebra.Group.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Orbit
import TauCeti.LinearAlgebra.RootSystem.Coxeter.LongestElement

/-!
# Bipartite almost-positive reflections and their alternating orbits

Given a two-colouring `c` of the Dynkin diagram of a base `b` of a finite crystallographic reduced
root system, the simultaneous truncated reflections along the two colour classes give involutive
permutations `b.bipartiteAlmostPosReflection c true` and `b.bipartiteAlmostPosReflection c false`
of the almost-positive roots `b.almostPosRoots`.

Following Fomin and Zelevinsky (*Cluster algebras II*, Theorem 3.1), when `P` is irreducible and
`h` is the order of the bipartite Coxeter element, this file classifies the negative simple roots in
each `⟨τ_T, τ_F⟩`-orbit, computes the order of `τ_F * τ_T`, and shows that every orbit meets `-Δ`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §3 (Theorem 3.1).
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

/-- Each bipartite almost-positive reflection squares to the identity permutation. -/
@[simp] lemma bipartiteAlmostPosReflection_mul_self
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    b.bipartiteAlmostPosReflection c x * b.bipartiteAlmostPosReflection c x = 1 :=
  Equiv.Perm.ext (b.bipartiteAlmostPosReflection_apply_apply c x)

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

/-! ### Alternating walks and orbit coverage on an irreducible root system -/

section AlmostPosWalk

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] [DecidableEq ι]

/-- Alternating composition of `τ_true` and `τ_false` of length `n` starting with `τ_x`. -/
def almostPosWalk (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : ℕ → Equiv.Perm b.almostPosRoots
  | 0 => 1
  | n + 1 => b.bipartiteAlmostPosReflection c (altBool x n) * almostPosWalk b c x n

@[simp] lemma almostPosWalk_zero (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : almostPosWalk b c x 0 = 1 := (rfl)
@[simp] lemma almostPosWalk_succ (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    almostPosWalk b c x (n + 1) =
      b.bipartiteAlmostPosReflection c (altBool x n) * almostPosWalk b c x n := (rfl)

/-- The first reflection of an alternating walk leaves a walk starting in the other colour. -/
lemma almostPosWalk_succ_left (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    almostPosWalk b c x (n + 1) =
      almostPosWalk b c (!x) n * b.bipartiteAlmostPosReflection c x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [almostPosWalk_succ, ih, ← mul_assoc, altBool_succ_eq_altBool_not, ← almostPosWalk_succ]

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
def almostPosChain (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) (m : ℕ) : b.almostPosRoots :=
  almostPosWalk b c (c i) m (b.almostPosNegativeSimple i)

/-- The alternating walk from the negative simple root, starting with its own colour. -/
lemma almostPosChain_def (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) (m : ℕ) :
    almostPosChain b c i m = almostPosWalk b c (c i) m (b.almostPosNegativeSimple i) :=
  (rfl)

@[simp] lemma almostPosChain_zero (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support) : almostPosChain b c i 0 = b.almostPosNegativeSimple i := (rfl)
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
def weylWalk (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : ℕ → P.weylGroup
  | 0 => 1
  | 1 => 1
  | n + 2 => (weylCoxeterSystem P b).colorClassProd c (altBool x (n + 1)) * weylWalk b c x (n + 1)

@[simp] lemma weylWalk_zero (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : weylWalk b c x 0 = 1 := (rfl)

@[simp] lemma weylWalk_one (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) : weylWalk b c x 1 = 1 := (rfl)
@[simp] lemma weylWalk_succ_succ (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) :
    weylWalk b c x (n + 2) =
      (weylCoxeterSystem P b).colorClassProd c (altBool x (n + 1)) * weylWalk b c x (n + 1) := (rfl)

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

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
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
  have hlt : 2 * k < orderOf u := by omega
  have hposk := isPos_weylGroupToPerm_bipartiteCoxeterElement_pow P b c hi hlt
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
  · have hord_eq : orderOf u = 2 * (k + 1) := by omega
    have heven : Even (orderOf u) := ⟨k + 1, by omega⟩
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
        rw [almostPosChain_def, almostPosWalk_succ, Equiv.Perm.mul_apply, ← almostPosChain_def,
          b.coe_bipartiteAlmostPosReflection_of_isPos _ _ _ ihpos, ihcoe, hi,
          ← Equiv.Perm.mul_apply, ← map_mul, weylWalk_succ_succ]
      exact ⟨hstep ▸ isPos_weylWalk_true b c hi hm1 hmh, hstep⟩

/-- From step `1` through the Coxeter order, the chain stays positive
and agrees with the alternating Weyl walk on the starting simple root. -/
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
    have hhalf : orderOf u / 2 = k + 1 := by omega
    have hw : weylWalk b c true (2 * k + 2) =
        (weylCoxeterSystem P b).colorClassProd c true * longestElement P b := by
      rw [weylWalk_true_two_mul_add_two,
        longestElement_eq_bipartiteCoxeterElement_pow P b c ⟨k + 1, hk⟩, hhalf]
      -- Use the local Coxeter element so that the next rewrite expands only its leading factor.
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
    have hhalf : orderOf u / 2 = k := by omega
    have hw : weylWalk b c true (2 * k + 1) * (weylCoxeterSystem P b).colorClassProd c true =
        longestElement P b := by
      rw [weylWalk_true_two_mul_add_one,
        longestElement_eq_bipartiteCoxeterElement_pow_mul_colorClassProd P b c ⟨k, hk⟩, hhalf]
    have hsmul := congrArg (fun w : P.weylGroup ↦ w • P.root (i : ι)) hw
    rw [mul_smul, show (weylCoxeterSystem P b).colorClassProd c true • P.root (i : ι) =
        -P.root (i : ι) by rw [P.weylGroup_apply_root,
          weylGroupToPerm_colorClassProd_self P b c true hi, P.root_neg_index],
      smul_neg, hopp] at hsmul
    rw [hu_eq, coe_almostPosSimple]; exact neg_inj.mp hsmul

/-- At the Coxeter order, the chain reaches the positive simple root indexed by opposition. -/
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

omit [P.IsRootSystem] [P.IsIrreducible] in
@[simp] lemma bipartiteAlmostPosReflection_almostPosChain (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (m : ℕ) :
    b.bipartiteAlmostPosReflection c (altBool (c i) m) (almostPosChain b c i m) =
      almostPosChain b c i (m + 1) := (rfl)

omit [P.IsRootSystem] [P.IsIrreducible] in
@[simp] lemma bipartiteAlmostPosReflection_almostPosChain_succ (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (m : ℕ) :
    b.bipartiteAlmostPosReflection c (altBool (c i) m) (almostPosChain b c i (m + 1)) =
      almostPosChain b c i m := by
  rw [← bipartiteAlmostPosReflection_almostPosChain, bipartiteAlmostPosReflection_apply_apply]

/-- One step after the Coxeter order, the chain reaches the opposite negative simple root. -/
theorem almostPosChain_orderOf_add_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) :
    almostPosChain b c i (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1) =
      b.almostPosNegativeSimple (oppositionPerm P b i) := by
  rw [← bipartiteAlmostPosReflection_almostPosChain, almostPosChain_orderOf,
    ← color_oppositionPerm_eq_altBool b c i,
    b.bipartiteAlmostPosReflection_almostPosSimple_of_eq _ rfl]

/-- Periodic palindrome extension of `almostPosChain b c i` of period `2 * (h + 2)`. -/
def extChain (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2))) :
    b.almostPosRoots :=
  almostPosChain b c i
    (min t.val (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) - 1 - t.val))

omit [P.IsRootSystem] [P.IsIrreducible] in
/-- The periodic chain folds the cyclic index at the ends of the alternating chain. -/
lemma extChain_def (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.support)
    (t : Fin (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2))) :
    extChain b c i t =
      almostPosChain b c i (min t.val
        (2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) - 1 - t.val)) :=
  (rfl)

omit [P.IsRootSystem] [P.IsIrreducible] in
/-- The periodic extension reads the same in either direction. -/
@[simp] lemma extChain_rev (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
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

/-- An alternating reflection walk on the periodic chain is the corresponding walk on its
cyclic indices. Here `s` selects the starting colour relative to `c i`. -/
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
    dsimp only [uinv] at hy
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
    | zero =>
      simpa only [almostPosWalk_succ, almostPosWalk_zero, altBool_zero, mul_one, Equiv.Perm.inv_def]
        using b.bipartiteAlmostPosReflection_symm c x
    | succ k ih =>
      rw [almostPosWalk_succ_left, mul_inv_rev, ih (!x), Equiv.Perm.inv_def,
        b.bipartiteAlmostPosReflection_symm, ← altBool_succ_eq_altBool_not]
      have hflip := altBool_altBool x (k + 1)
      -- Write the last step of the reversed walk without rewriting the preceding walk.
      have hlast := almostPosWalk_succ b c (altBool x (k + 1)) (k + 1)
      rw [hflip] at hlast
      rw [hlast]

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
  rw [extChain_def, Fin.val_mk, min_eq_left (by omega)]

omit [P.IsRootSystem] [P.IsIrreducible] in
/-- Two reflections at a time give the alternating walk of even length. -/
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
theorem bipartiteAlmostPosReflection_pow_orderOf_add_two_eq_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    (b.bipartiteAlmostPosReflection c (!x) * b.bipartiteAlmostPosReflection c x) ^
      (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) = 1 := by
  apply Equiv.Perm.ext; intro β; obtain ⟨i, t, rfl⟩ := exists_extChain_eq b c β
  rw [almostPosWalk_two_mul, Equiv.Perm.one_apply]
  let n := 2 * (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2)
  rcases Bool.eq_or_eq_not x (c i) with rfl | rfl
  · simpa [n, altWalkFin_two_mul] using almostPosWalk_extChain b c i true n t
  · simpa [n, altWalkFin_two_mul] using almostPosWalk_extChain b c i false n t

private lemma almostPosChain_eq_negativeSimple_iff (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support) {m : ℕ}
    (hm : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1) :
    almostPosChain b c i m = b.almostPosNegativeSimple j ↔
      (m = 0 ∧ j = i) ∨
      (m = orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1 ∧
        j = oppositionPerm P b i) := by
  by_cases hm0 : m = 0
  · subst m
    simp [b.almostPosNegativeSimple_injective.eq_iff, eq_comm]
  by_cases hmend : m = orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1
  · subst m
    simp [almostPosChain_orderOf_add_one, b.almostPosNegativeSimple_injective.eq_iff, eq_comm]
  simp only [hm0, hmend, false_and, or_self, iff_false]
  intro heq
  have hp := (coe_almostPosChain b c i (by omega : 1 ≤ m) (by omega)).1
  exact b.not_isPos_almostPosNegativeSimple j (heq ▸ hp)

open scoped Pointwise in
/-- Two negative simple roots lie in the same bipartite reflection orbit exactly when their
indices coincide or are exchanged by opposition. -/
theorem exists_bipartiteAlmostPosReflection_closure_apply_eq_negativeSimple_iff (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support) :
    (∃ g ∈ Subgroup.closure
        ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
          Set (Equiv.Perm b.almostPosRoots)),
      g (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple j) ↔
      j = i ∨ j = oppositionPerm P b i := by
  let S := Set.range (extChain b c i)
  have hzero : extChain b c i 0 = b.almostPosNegativeSimple i := by simp [extChain_def]
  constructor
  · rintro ⟨g, hg, heq⟩
    have hstable : Subgroup.closure
        ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
          Set (Equiv.Perm b.almostPosRoots)) ≤ MulAction.stabilizer _ S := by
      apply (Subgroup.closure_le _).mpr
      intro σ hσ
      have hstep (x : Bool) : b.bipartiteAlmostPosReflection c x ∈ MulAction.stabilizer _ S := by
        have hm : Set.MapsTo (b.bipartiteAlmostPosReflection c x) S S := by
          rintro _ ⟨t, rfl⟩
          rcases Bool.eq_or_eq_not x (c i) with rfl | rfl
          · exact ⟨_, (extChain_altStep b c i true t).symm⟩
          · exact ⟨_, (extChain_altStep b c i false t).symm⟩
        refine MulAction.mem_stabilizer_set.mpr fun r ↦ ⟨fun hr ↦ ?_, fun hr ↦ hm hr⟩
        simpa using hm hr
      rcases Set.mem_insert_iff.mp hσ with rfl | hf
      · exact hstep true
      · rw [Set.mem_singleton_iff.mp hf]; exact hstep false
    have hmem : b.almostPosNegativeSimple i ∈ S := ⟨0, hzero⟩
    have hj : b.almostPosNegativeSimple j ∈ S := by
      rw [← heq]
      exact (MulAction.mem_stabilizer_set.mp (hstable hg) _).mpr hmem
    obtain ⟨t, ht⟩ := hj
    rw [extChain_def] at ht
    rcases (almostPosChain_eq_negativeSimple_iff b c i j (by omega)).mp ht with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · refine ⟨almostPosWalk b c (c i)
        (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1), ?_, ?_⟩
      · generalize orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 1 = m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [almostPosWalk_succ]
          apply Subgroup.mul_mem _ (Subgroup.subset_closure ?_) ih
          cases altBool (c i) m <;> simp
      · rw [← almostPosChain_def, almostPosChain_orderOf_add_one]

private lemma almostPosChain_orderOf_add_two (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) :
    almostPosChain b c i (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) =
      b.almostPosNegativeSimple (oppositionPerm P b i) := by
  rw [← bipartiteAlmostPosReflection_almostPosChain, almostPosChain_orderOf_add_one,
    altBool_succ, ← color_oppositionPerm_eq_altBool b c i]
  exact b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c (by simp)

omit [P.IsRootSystem] [P.IsIrreducible] in
private lemma bipartiteAlmostPosReflection_mul_inv (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    (b.bipartiteAlmostPosReflection c (!x) * b.bipartiteAlmostPosReflection c x)⁻¹ =
      b.bipartiteAlmostPosReflection c x * b.bipartiteAlmostPosReflection c (!x) := by
  simp [mul_inv_rev, Equiv.Perm.inv_def]

omit [DecidableEq ι] in
private lemma even_orderOf_of_oppositionPerm_fixed (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hfix : ∀ i : b.support, oppositionPerm P b i = i) :
    Even (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)) := by
  have := RootPairing.IsIrreducible.nontrivial P
  have := P.nonempty_of_isRootSystem
  obtain ⟨i⟩ := b.support_nonempty.to_subtype
  exact (altBool_eq_iff_even _ _).mp
    (by simpa only [hfix] using (color_oppositionPerm_eq_altBool b c i).symm)

private lemma bipartiteAlmostPosReflection_pow_half_eq_one (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    (hfix : ∀ i : b.support, oppositionPerm P b i = i) :
    (b.bipartiteAlmostPosReflection c (!x) * b.bipartiteAlmostPosReflection c x) ^
      ((orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) / 2) = 1 := by
  set h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  have heven := even_orderOf_of_oppositionPerm_fixed b c hfix
  set k := (h + 2) / 2
  have hk : 2 * k = h + 2 := by obtain ⟨m, hm⟩ := heven; omega
  let τ := b.bipartiteAlmostPosReflection c
  set g := τ (!x) * τ x
  have hτ (y : Bool) : τ y * τ y = 1 := b.bipartiteAlmostPosReflection_mul_self c y
  have hinv : g⁻¹ = τ x * τ (!x) := bipartiteAlmostPosReflection_mul_inv b c x
  have hpow : g ^ k = (g ^ k)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← two_mul, hk]
    exact bipartiteAlmostPosReflection_pow_orderOf_add_two_eq_one b c x
  have hc (y : Bool) : Commute (τ y) (g ^ k) := by
    have hs : SemiconjBy (τ y) g g⁻¹ := by
      rcases Bool.eq_or_eq_not y x with hy | hy
      · rw [hy]
        have hs' := semiconjBy_mul_inv_of_mul_self_eq_one (hτ x) (hτ (!x))
        rw [← hinv] at hs'
        simpa only [inv_inv] using hs'.inv_right
      · rw [hy]
        exact semiconjBy_mul_inv_of_mul_self_eq_one (hτ (!x)) (hτ x)
    simpa only [Commute, inv_pow, ← hpow] using hs.pow_right k
  have hneg (i : b.support) :
      (g ^ k) (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple i := by
    have hi : ((τ (!(c i)) * τ (c i)) ^ k) (b.almostPosNegativeSimple i) =
        b.almostPosNegativeSimple i := by
      rw [almostPosWalk_two_mul, ← almostPosChain_def, hk, almostPosChain_orderOf_add_two, hfix]
    rcases Bool.eq_or_eq_not (c i) x with hcol | hcol
    · simpa only [hcol] using hi
    · simpa only [hcol, Bool.not_not, ← hinv, inv_pow, ← hpow] using hi
  apply Equiv.Perm.ext
  intro β
  obtain ⟨i, m, -, rfl⟩ := exists_almostPosChain_eq b c β
  have hw : Commute (almostPosWalk b c (c i) m) (g ^ k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [almostPosWalk_succ]; exact (hc _).mul_left ih
  rw [Equiv.Perm.one_apply, almostPosChain_def, ← Equiv.Perm.mul_apply, ← hw.eq,
    Equiv.Perm.mul_apply, hneg]

open scoped Classical in
/-- The product of the two bipartite reflections has order `(h + 2) / 2` when opposition
fixes every simple root, and order `h + 2` otherwise. -/
theorem orderOf_bipartiteAlmostPosReflection_mul (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    orderOf (b.bipartiteAlmostPosReflection c (!x) * b.bipartiteAlmostPosReflection c x) =
      if oppositionPerm P b = 1 then
        (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2) / 2
      else orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c) + 2 := by
  set h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
  set g := b.bipartiteAlmostPosReflection c (!x) * b.bipartiteAlmostPosReflection c x
  set k := orderOf g
  have hk : 0 < k := orderOf_pos g
  have hdvd : k ∣ h + 2 := orderOf_dvd_iff_pow_eq_one.mpr
    (bipartiteAlmostPosReflection_pow_orderOf_add_two_eq_one b c x)
  have hle : k ≤ h + 2 := Nat.le_of_dvd (by omega) hdvd
  by_cases hlt : k < h + 2
  · have hsmall : 2 * k ≤ h + 2 := by
      obtain ⟨d, hd⟩ := hdvd
      have hd' : 2 ≤ d := by by_contra! hlt'; interval_cases d <;> simp_all
      rw [hd, mul_comm 2 k]
      exact Nat.mul_le_mul_left _ hd'
    have hreturn (i : b.support) : almostPosChain b c i (2 * k) = b.almostPosNegativeSimple i := by
      rw [almostPosChain_def, ← almostPosWalk_two_mul]
      have horder : orderOf (b.bipartiteAlmostPosReflection c (!(c i)) *
          b.bipartiteAlmostPosReflection c (c i)) = k := by
        rcases Bool.eq_or_eq_not (c i) x with hcol | hcol
        · rw [hcol]
        · rw [hcol, Bool.not_not, ← bipartiteAlmostPosReflection_mul_inv b c x, orderOf_inv]
      rw [← horder, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    have hfix (i : b.support) : oppositionPerm P b i = i := by
      by_cases hm : 2 * k = h + 2
      · have hi := hreturn i
        rw [hm] at hi
        exact b.almostPosNegativeSimple_injective
          ((almostPosChain_orderOf_add_two b c i).symm.trans hi)
      · rcases (almostPosChain_eq_negativeSimple_iff b c i i (by omega)).mp (hreturn i) with h₀ | h₁
        · omega
        · exact h₁.2.symm
    have hmid : 2 * k = h + 2 := by
      have := RootPairing.IsIrreducible.nontrivial P
      have := P.nonempty_of_isRootSystem
      obtain ⟨i⟩ := b.support_nonempty.to_subtype
      have ⟨m, hm'⟩ := even_orderOf_of_oppositionPerm_fixed b c hfix
      by_contra hm
      have hends := (almostPosChain_eq_negativeSimple_iff b c i i (by omega)).mp (hreturn i)
      rcases hends with h₀ | h₁ <;> omega
    have heq : oppositionPerm P b = 1 := Equiv.Perm.ext hfix
    simp only [heq, ite_true]
    omega
  · have heq : k = h + 2 := by omega
    by_cases hfix : oppositionPerm P b = 1
    · have hpow := bipartiteAlmostPosReflection_pow_half_eq_one b c x
        (fun i ↦ by rw [hfix, Equiv.Perm.one_apply])
      have hbound : k ≤ (h + 2) / 2 :=
        orderOf_le_of_pow_eq_one (by omega) hpow
      omega
    · simpa [hfix] using heq

end ChainOrbits
end IrreducibleOrbits
end RootPairing.Base

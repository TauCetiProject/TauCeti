/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Compatibility.Basic
public import TauCeti.LinearAlgebra.RootSystem.Component.InvariantForm
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Root-length duality, symmetry, and coroot-flip duality for compatibility

Given a base `b` of a finite crystallographic reduced root system over a field of characteristic
zero, the compatibility degree `(α || β)` satisfies:
* exact root-length duality `‖α‖² · (α || β) = ‖β‖² · (β || α)` for the invariant root form
  `P.RootForm` (and its integral counterpart `P.RootFormIn ℤ`);
* symmetry of vanishing `(α || β) = 0 ↔ (β || α) = 0`;
* coroot-flip duality `(α^∨ || β^∨) = (β || α)` under passing from `b` to `b.flip`.

## Main definitions

* `RootPairing.Base.almostPosFlipEquiv`: canonical bijection
  `b.almostPosRoots ≃ b.flip.almostPosRoots`.

## Main results

* `RootPairing.Base.rootForm_mul_compatibilityDegree_eq` and
  `RootPairing.Base.rootFormIn_mul_compatibilityDegree_eq`: exact root-length duality.
* `RootPairing.Base.compatibilityDegree_eq_zero_iff`: symmetry of vanishing of compatibility.
* `RootPairing.Base.compatibilityDegree_symm_of_rootForm_eq`: symmetry of compatibility degrees
  for roots of equal norm.
* `RootPairing.Base.almostPosRoots_flip` and `RootPairing.Base.compatibilityDegree_flip`:
  coroot-flip invariance of almost-positive roots and reversal of compatibility degree.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §3 (Theorem 3.1).
* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*,
  Annals of Mathematics 158 (2003), §3 (Propositions 3.1 and 3.3).
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti
open Bool (altBool altBool_not altBool_succ altBool_zero)

/-! ### Root-length duality and symmetry of compatibility -/

section Duality

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma two_mul_rootForm_fundamentalWeight [Fintype ι] (r : ι) (i : b.support) :
    2 * P.RootForm (P.root r) (b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩) =
      P.RootForm (P.root i) (P.root i) * (b.rootCoefficients r i : K) := by
  classical
  let i' : b.flip.support := ⟨i.val, i.property⟩
  let ω := b.flip.fundamentalCoweightBasis i'
  have hsum : P.root r = ∑ k : b.support, (b.rootCoefficients r k : K) • P.root (k : ι) := by
    have h := (b.sum_rootCoefficients_smul_root r).symm
    simpa only [Int.cast_smul_eq_zsmul] using h
  have hterm (k : b.support) : 2 * P.RootForm (P.root (k : ι)) ω =
      if k = i then P.RootForm (P.root i) (P.root i) else 0 := by
    have h2 : (2 : K) * P.RootForm (P.root (k : ι)) ω =
        P.toLinearMap ω ((2 : ℕ) • P.Polarization (P.root (k : ι))) := by
      rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, P.toLinearMap_apply_apply_Polarization]
    rw [h2, ← P.rootForm_self_smul_coroot (k : ι), map_smul, smul_eq_mul,
      show P.toLinearMap ω (P.coroot (k : ι)) = P.flip.root' (k : ι) ω from rfl,
      b.flip.root'_fundamentalCoweightBasis ⟨k.val, k.property⟩ i']
    have hki_iff : (⟨k.val, k.property⟩ : b.flip.support) = i' ↔ k = i :=
      ⟨fun h ↦ Subtype.ext (Subtype.mk.inj h), fun h ↦ by subst h; rfl⟩
    simp only [hki_iff]
    split_ifs with hki
    · subst hki; rw [mul_one]
    · simp
  rw [hsum, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  calc ∑ k : b.support, (2 : K) * (P.RootForm ((b.rootCoefficients r k : K) • P.root (k : ι)) ω)
      = ∑ k : b.support, (b.rootCoefficients r k : K) * (2 * P.RootForm (P.root (k : ι)) ω) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
    _ = ∑ k : b.support, (b.rootCoefficients r k : K) *
          (if k = i then P.RootForm (P.root i) (P.root i) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hterm k]
    _ = P.RootForm (P.root i) (P.root i) * (b.rootCoefficients r i : K) := by
        simp [mul_comm]

private lemma colorClassProd_smul_fundamentalWeight
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (i : b.support) :
    (weylCoxeterSystem P b).colorClassProd c x •
        b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩ =
      if c i = x then b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩ - P.root (i : ι)
      else b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩ := by
  classical
  let i' : b.flip.support := ⟨i.val, i.property⟩
  rw [RootPairing.colorClassProd_smul P b c x]
  have hsum : (∑ j : b.support,
      (if c j = x then P.coroot' (j : ι) (b.flip.fundamentalCoweightBasis i') else 0) •
        P.root (j : ι)) =
      if c i = x then P.root (i : ι) else 0 := by
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi' ↦ absurd (Finset.mem_univ i) hi')).trans ?_
    · split_ifs with hcj
      · have hji' : (⟨j.val, j.property⟩ : b.flip.support) ≠ i' :=
          fun h ↦ hji (Subtype.ext (Subtype.mk.inj h))
        change (P.flip.root' (j : ι) (b.flip.fundamentalCoweightBasis i')) • P.root (j : ι) = 0
        rw [b.flip.root'_fundamentalCoweightBasis ⟨j.val, j.property⟩ i', ite_eq_right hji',
          zero_smul]
      · exact zero_smul K _
    · split_ifs with hci
      · change (P.flip.root' (i : ι) (b.flip.fundamentalCoweightBasis i')) • P.root (i : ι) = _
        rw [b.flip.root'_fundamentalCoweightBasis i' i', ite_eq_left rfl, one_smul]
      · exact zero_smul K _
  rw [hsum]
  split_ifs <;> simp

/-- Alternating product of `colorClassProd` starting on the right with `x`. -/
private def altColorProd (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (m : ℕ) : P.weylGroup :=
  alternatingWordProd ((weylCoxeterSystem P b).colorClassProd c) x m

private lemma altColorProd_smul_fundamentalWeight_diff
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) {j : b.support} (hj : c j = x) :
    ∀ m : ℕ, b.altColorProd c x m • b.flip.fundamentalCoweightBasis ⟨j.val, j.property⟩ -
        b.altColorProd c x (m + 2) • b.flip.fundamentalCoweightBasis ⟨j.val, j.property⟩ =
      b.weylWalk c x (m + 2) • P.root (j : ι) := by
  intro m
  induction m with
  | zero =>
    have h1 : b.altColorProd c x 0 = 1 := alternatingWordProd_zero _ _
    have h2 : b.altColorProd c x 2 =
        (weylCoxeterSystem P b).colorClassProd c (!x) *
          (weylCoxeterSystem P b).colorClassProd c x := by
      simp [altColorProd, alternatingWordProd_succ]
    have hw : b.weylWalk c x 2 = (weylCoxeterSystem P b).colorClassProd c (!x) := by
      have h' := b.weylWalk_succ_succ c x 0
      simpa only [Nat.zero_add, altBool_succ, altBool_zero, weylWalk_one, mul_one] using h'
    rw [h1, one_smul, h2, mul_smul, b.colorClassProd_smul_fundamentalWeight c x j,
      ite_eq_left hj, smul_sub, b.colorClassProd_smul_fundamentalWeight c (!x) j,
      ite_eq_right (by simp [hj]), hw, sub_sub_cancel]
  | succ m ih =>
    have halt : altBool x (m + 2) = altBool x m := by
      rw [altBool_succ, altBool_succ, Bool.not_not]
    have hleft1 : b.altColorProd c x (m + 1) =
        (weylCoxeterSystem P b).colorClassProd c (altBool x m) * b.altColorProd c x m :=
      alternatingWordProd_succ _ _ _
    have hleft2 : b.altColorProd c x (m + 3) =
        (weylCoxeterSystem P b).colorClassProd c (altBool x m) * b.altColorProd c x (m + 2) := by
      rw [← halt]
      exact alternatingWordProd_succ _ _ _
    have hw : b.weylWalk c x (m + 3) =
        (weylCoxeterSystem P b).colorClassProd c (altBool x m) * b.weylWalk c x (m + 2) := by
      rw [← halt]
      exact b.weylWalk_succ_succ c x (m + 1)
    rw [hleft1, hleft2, mul_smul, mul_smul, ← smul_sub, ih, hw, mul_smul]

private lemma altColorProd_smul_fundamentalWeight_of_ne
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {y : Bool} {i : b.support} (hi : c i ≠ y) :
    ∀ k : ℕ, 1 ≤ k →
      b.altColorProd c y k • b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩ =
        b.altColorProd c (!y) (k - 1) • b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩
  | 0, hk => absurd hk (by decide)
  | k + 1, _ => by
    have hleft : b.altColorProd c y (k + 1) =
        b.altColorProd c (!y) k * (weylCoxeterSystem P b).colorClassProd c y :=
      alternatingWordProd_succ_left _ _ _
    rw [hleft, Nat.add_sub_cancel, mul_smul, b.colorClassProd_smul_fundamentalWeight c y i,
      ite_eq_right hi]

omit [P.IsRootSystem] in
private lemma inv_altColorProd_eq
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (k : ℕ) :
    (b.altColorProd c x k)⁻¹ = b.altColorProd c (altBool x (k - 1)) k :=
  alternatingWordProd_inv _ (fun y ↦
    ((weylCoxeterSystem P b).colorClassProd_mul_self c y |> eq_inv_of_mul_eq_one_left).symm) x k

omit [Finite ι] [P.IsReduced] [P.IsRootSystem] in
private lemma rootForm_weylGroup_smul_left [Fintype ι] (g : P.weylGroup) (u v : M) :
    P.RootForm (g • u) v = P.RootForm (g⁻¹ • v) u := by
  have hinv := InvariantForm.apply_weylGroup_smul P (B := P.toInvariantForm) g⁻¹ (g • u) v
  rw [inv_smul_smul] at hinv
  exact hinv.symm.trans (P.rootForm_symmetric.eq u (g⁻¹ • v))

private lemma rootForm_weylWalk_smul_root_fundamentalWeight_add_two [Fintype ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support) (k : ℕ) :
    let m' := if c i = altBool (c j) (k + 1) then k + 2 else k + 1
    P.RootForm (b.weylWalk c (c j) (k + 2) • P.root (j : ι))
        (b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩) =
      P.RootForm (b.weylWalk c (c i) m' • P.root (i : ι))
        (b.flip.fundamentalCoweightBasis ⟨j.val, j.property⟩) := by
  classical
  let ω (s : b.support) := b.flip.fundamentalCoweightBasis ⟨s.val, s.property⟩
  let y := altBool (c j) (k + 1)
  have hdiff : b.weylWalk c (c j) (k + 2) • P.root (j : ι) =
      b.altColorProd c (c j) k • ω j - b.altColorProd c (c j) (k + 2) • ω j :=
    (b.altColorProd_smul_fundamentalWeight_diff c (c j) rfl k).symm
  have hleft : P.RootForm (b.weylWalk c (c j) (k + 2) • P.root (j : ι)) (ω i) =
      P.RootForm ((b.altColorProd c (c j) k)⁻¹ • ω i -
        (b.altColorProd c (c j) (k + 2))⁻¹ • ω i) (ω j) := by
    rw [hdiff, map_sub, LinearMap.sub_apply,
      rootForm_weylGroup_smul_left (b.altColorProd c (c j) k),
      rootForm_weylGroup_smul_left (b.altColorProd c (c j) (k + 2))]
    simp only [map_sub, LinearMap.sub_apply]
  have hinv2 : (b.altColorProd c (c j) (k + 2))⁻¹ = b.altColorProd c y (k + 2) := by
    simpa [y] using b.inv_altColorProd_eq c (c j) (k + 2)
  have hsub_eq : (b.altColorProd c (c j) k)⁻¹ • ω i -
      (b.altColorProd c (c j) (k + 2))⁻¹ • ω i =
      b.altColorProd c y k • ω i - b.altColorProd c y (k + 2) • ω i := by
    rw [hinv2]
    cases k with
    | zero => simp [altColorProd]
    | succ k =>
      rw [b.inv_altColorProd_eq c (c j) (k + 1)]
      have halt : altBool (c j) (k + 1 - 1) = y := by
        simp only [y, Nat.add_sub_cancel]
        rw [altBool_succ, altBool_succ, Bool.not_not]
      rw [halt]
  rw [hsub_eq] at hleft
  rcases Bool.eq_or_eq_not (c i) y with hci | hci
  · change P.RootForm (b.weylWalk c (c j) (k + 2) • P.root (j : ι)) (ω i) =
      P.RootForm (b.weylWalk c (c i) (if c i = y then k + 2 else k + 1) • P.root (i : ι)) (ω j)
    rw [ite_eq_left hci, hleft, b.altColorProd_smul_fundamentalWeight_diff c y hci k, hci]
  · have hci_ne_y : c i ≠ y := by rw [hci]; simp
    change P.RootForm (b.weylWalk c (c j) (k + 2) • P.root (j : ι)) (ω i) =
      P.RootForm (b.weylWalk c (c i) (if c i = y then k + 2 else k + 1) • P.root (i : ι)) (ω j)
    rw [ite_eq_right hci_ne_y, hleft,
      b.altColorProd_smul_fundamentalWeight_of_ne c hci_ne_y (k + 2) (by omega)]
    cases k with
    | zero =>
      simp only [Nat.reduceSub, Nat.zero_add, altColorProd, alternatingWordProd_zero, one_smul,
        alternatingWordProd_succ, mul_one, altBool_zero]
      rw [← hci, b.colorClassProd_smul_fundamentalWeight c (c i) i, ite_eq_left rfl,
        sub_sub_cancel, weylWalk_one, one_smul]
    | succ k =>
      simp only [show k + 1 + 2 - 1 = k + 2 from rfl]
      rw [b.altColorProd_smul_fundamentalWeight_of_ne c hci_ne_y (k + 1) (by omega),
        Nat.add_sub_cancel, ← hci, b.altColorProd_smul_fundamentalWeight_diff c (c i) rfl k]

private lemma rootForm_weylWalk_smul_root_fundamentalWeight [Fintype ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support) {m : ℕ}
    (hm1 : 1 ≤ m) (hnot : ¬ (m = 1 ∧ c i ≠ c j)) :
    let m' := if c i = altBool (c j) (m - 1) then m else m - 1
    1 ≤ m' ∧ m' ≤ m ∧
      P.RootForm (b.weylWalk c (c j) m • P.root (j : ι))
          (b.flip.fundamentalCoweightBasis ⟨i.val, i.property⟩) =
        P.RootForm (b.weylWalk c (c i) m' • P.root (i : ι))
          (b.flip.fundamentalCoweightBasis ⟨j.val, j.property⟩) := by
  classical
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hcij : c i = c j := by by_contra hne; exact hnot ⟨rfl, hne⟩
    simp only [Nat.sub_self, altBool_zero, ite_eq_left hcij, le_refl, weylWalk_one, one_smul,
      true_and]
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    rw [b.two_mul_rootForm_fundamentalWeight j i, b.two_mul_rootForm_fundamentalWeight i j,
      b.rootCoefficients_coe, b.rootCoefficients_coe, Pi.single_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    exact b.rootForm_weylWalk_smul_root_fundamentalWeight_add_two c i j k

omit [P.IsRootSystem] in
private lemma rootForm_self_bipartiteAlmostPosReflection [Fintype ι] [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (γ : b.almostPosRoots) :
    P.RootForm (P.root (b.bipartiteAlmostPosReflection c x γ : ι))
        (P.root (b.bipartiteAlmostPosReflection c x γ : ι)) =
      P.RootForm (P.root (γ : ι)) (P.root (γ : ι)) := by
  rcases b.mem_almostPosRoots.mp γ.property with hpos | ⟨i, hi⟩
  · rw [b.coe_bipartiteAlmostPosReflection_of_isPos c x γ hpos, ← P.weylGroup_apply_root]
    exact InvariantForm.apply_weylGroup_smul P (B := P.toInvariantForm)
      ((weylCoxeterSystem P b).colorClassProd c x) (P.root (γ : ι)) (P.root (γ : ι))
  · have hγ : γ = b.almostPosNegativeSimple i :=
      Subtype.ext (hi.symm.trans (b.coe_almostPosNegativeSimple i).symm)
    subst hγ
    by_cases hci : c i = x
    · rw [b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq c hci]
      simp [coe_almostPosSimple, coe_almostPosNegativeSimple, P.root_reflectionPerm_self]
    · rw [b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c hci]

omit [P.IsRootSystem] in
private lemma rootForm_self_mem_closure [Fintype ι] [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (γ : b.almostPosRoots) :
    P.RootForm (P.root (g γ : ι)) (P.root (g γ : ι)) =
      P.RootForm (P.root (γ : ι)) (P.root (γ : ι)) := by
  induction hg using Subgroup.closure_induction generalizing γ with
  | mem _ hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact b.rootForm_self_bipartiteAlmostPosReflection c true γ
    · rw [Set.mem_singleton_iff.mp hx]
      exact b.rootForm_self_bipartiteAlmostPosReflection c false γ
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => rw [Equiv.Perm.mul_apply, ih₁, ih₂]
  | inv g₁ _ ih =>
    have h' := ih (g₁⁻¹ γ)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h' ⊢
    exact h'.symm

omit [P.IsRootSystem] in
private lemma almostPosWalk_inv_almostPosNegativeSimple [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support) {m : ℕ} (hm1 : 1 ≤ m) :
    (b.almostPosWalk c (c j) m)⁻¹ (b.almostPosNegativeSimple i) =
      almostPosChain b c i (if c i = altBool (c j) (m - 1) then m else m - 1) := by
  rw [almostPosWalk_inv_eq_rev]
  by_cases hci : c i = altBool (c j) (m - 1)
  · simp [hci, almostPosChain_def]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm1)
    subst hn
    simp only [Nat.succ_sub_one] at hci ⊢
    have hnot : (!(altBool (c j) n)) = c i := by
      revert hci; cases altBool (c j) n <;> cases c i <;> decide
    rw [ite_eq_right hci, almostPosWalk_succ_left, Equiv.Perm.mul_apply,
      b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c hci, hnot,
      ← almostPosChain_def]

private lemma rootForm_mul_compatibilityDegree_of_one_ne [Fintype ι] [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {i j : b.support} (hne : c i ≠ c j) :
    P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
        (P.root (b.almostPosNegativeSimple i : ι)) *
        (b.compatibilityDegree (b.almostPosNegativeSimple i) (almostPosChain b c j 1) : K) =
      P.RootForm (P.root (almostPosChain b c j 1 : ι))
          (P.root (almostPosChain b c j 1 : ι)) *
        (b.compatibilityDegree (almostPosChain b c j 1) (b.almostPosNegativeSimple i) : K) := by
  have hij : i ≠ j := fun heq ↦ hne (congrArg c heq)
  have hL : b.compatibilityDegree (b.almostPosNegativeSimple i) (almostPosChain b c j 1) = 0 := by
    rw [almostPosChain_one, compatibilityDegree_almostPosNegativeSimple_almostPosSimple,
      ite_eq_right hij]
  have hR : b.compatibilityDegree (almostPosChain b c j 1) (b.almostPosNegativeSimple i) = 0 := by
    rw [almostPosChain_one,
      ← b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq c rfl,
      ← b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c hne,
      compatibilityDegree_bipartiteAlmostPosReflection,
      compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple]
  rw [hL, hR, Nat.cast_zero, mul_zero, mul_zero]

private lemma rootForm_mul_compatibilityDegree_of_chain [Fintype ι] [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i j : b.support) {m : ℕ}
    (hm1 : 1 ≤ m) (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))
    (h1ne : ¬ (m = 1 ∧ c i ≠ c j)) :
    P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
        (P.root (b.almostPosNegativeSimple i : ι)) *
        (b.compatibilityDegree (b.almostPosNegativeSimple i) (almostPosChain b c j m) : K) =
      P.RootForm (P.root (almostPosChain b c j m : ι))
          (P.root (almostPosChain b c j m : ι)) *
        (b.compatibilityDegree (almostPosChain b c j m) (b.almostPosNegativeSimple i) : K) := by
  obtain ⟨hm'1, hm'm, hRF⟩ := b.rootForm_weylWalk_smul_root_fundamentalWeight c i j hm1 h1ne
  let m' := if c i = altBool (c j) (m - 1) then m else m - 1
  have hpos1 := b.isPos_almostPosChain_and_coe_eq c hconn j hm1 hmh
  have hpos2 := b.isPos_almostPosChain_and_coe_eq c hconn i hm'1 (hm'm.trans hmh)
  have hcoe1 : b.rootCoefficients (almostPosChain b c j m : ι) i =
      ((b.compatibilityDegree (b.almostPosNegativeSimple i)
        (almostPosChain b c j m) : ℕ) : ℤ) := by
    rw [compatibilityDegree_almostPosNegativeSimple,
      Int.toNat_of_nonneg (b.zero_le_rootCoefficients_iff.mpr hpos1.1 i)]
  have hcoe2 : b.rootCoefficients (almostPosChain b c i m' : ι) j =
      ((b.compatibilityDegree (almostPosChain b c j m)
        (b.almostPosNegativeSimple i) : ℕ) : ℤ) := by
    have hmem := b.almostPosWalk_mem_closure c (c j) m
    rw [← compatibilityDegree_eq_of_mem_closure b c (Subgroup.inv_mem _ hmem)
      (almostPosChain b c j m) (b.almostPosNegativeSimple i)]
    nth_rw 2 [almostPosChain_def]
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
      b.almostPosWalk_inv_almostPosNegativeSimple c i j hm1,
      compatibilityDegree_almostPosNegativeSimple,
      Int.toNat_of_nonneg (b.zero_le_rootCoefficients_iff.mpr hpos2.1 j)]
  have h2 := congrArg (fun x : K ↦ 2 * x) hRF
  rw [P.weylGroup_apply_root, P.weylGroup_apply_root, ← hpos1.2, ← hpos2.2,
    b.two_mul_rootForm_fundamentalWeight, b.two_mul_rootForm_fundamentalWeight,
    hcoe1, hcoe2, Int.cast_natCast, Int.cast_natCast] at h2
  have hnorm_i : P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
      (P.root (b.almostPosNegativeSimple i : ι)) =
      P.RootForm (P.root (i : ι)) (P.root (i : ι)) := by
    simp [coe_almostPosNegativeSimple, P.root_reflectionPerm_self]
  have hnorm_j : P.RootForm (P.root (almostPosChain b c j m : ι))
      (P.root (almostPosChain b c j m : ι)) =
      P.RootForm (P.root (j : ι)) (P.root (j : ι)) := by
    rw [almostPosChain_def,
      b.rootForm_self_mem_closure c (b.almostPosWalk_mem_closure c (c j) m)]
    simp [coe_almostPosNegativeSimple, P.root_reflectionPerm_self]
  rw [hnorm_i, hnorm_j]
  exact h2

private lemma rootForm_mul_compatibilityDegree_of_connected [Fintype ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i : b.support) (β : b.almostPosRoots) :
    P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
        (P.root (b.almostPosNegativeSimple i : ι)) *
        (b.compatibilityDegree (b.almostPosNegativeSimple i) β : K) =
      P.RootForm (P.root (β : ι)) (P.root (β : ι)) *
        (b.compatibilityDegree β (b.almostPosNegativeSimple i) : K) := by
  classical
  rcases b.mem_almostPosRoots.mp β.property with hpos | ⟨k, hk⟩
  · obtain ⟨j, m, hm, rfl⟩ := b.exists_almostPosChain_eq c hconn β
    let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
      rw [hm0, almostPosChain_zero] at hpos; exact b.not_isPos_almostPosNegativeSimple j hpos
    have hmh : m ≤ h := Nat.le_of_not_lt fun hlt ↦ by
      have hm_end : m = h + 1 := by omega
      rw [hm_end, almostPosChain_orderOf_add_one b c hconn] at hpos
      exact b.not_isPos_almostPosNegativeSimple (oppositionPerm P b j) hpos
    by_cases h1ne : m = 1 ∧ c i ≠ c j
    · obtain ⟨rfl, hne⟩ := h1ne
      exact rootForm_mul_compatibilityDegree_of_one_ne b c hne
    · exact rootForm_mul_compatibilityDegree_of_chain b c hconn i j hm1 hmh h1ne
  · have hβ : β = b.almostPosNegativeSimple k :=
      Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
    subst hβ
    simp only [compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple,
      Nat.cast_zero, mul_zero]

/-- **Exact root-length duality** for the compatibility degree:
`‖α‖² · (α || β) = ‖β‖² · (β || α)` in `K`, for the canonical Weyl-invariant root form
`P.RootForm`. -/
theorem rootForm_mul_compatibilityDegree_eq [Fintype ι] (α β : b.almostPosRoots) :
    P.RootForm (P.root (α : ι)) (P.root (α : ι)) * (b.compatibilityDegree α β : K) =
      P.RootForm (P.root (β : ι)) (P.root (β : ι)) * (b.compatibilityDegree β α : K) := by
  classical
  by_cases hcomp : P.componentOf (α : ι) = P.componentOf (β : ι)
  · let C := P.componentOf (α : ι)
    let αC := b.almostPosComponentEquiv C ⟨α, rfl⟩
    let βC := b.almostPosComponentEquiv C ⟨β, hcomp.symm⟩
    let bC := b.componentBase C
    let cC := b.coloringComponent
      (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some C
    obtain ⟨i, g, hg, hαC⟩ :=
      bC.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple cC αC
    have hneg := bC.rootForm_mul_compatibilityDegree_of_connected cC
      (b.connected_diagramGraph_cartanMatrix_componentBase C) i (g⁻¹ βC)
    have hnormα : (P.componentPairing C).RootForm ((P.componentPairing C).root αC.val)
        ((P.componentPairing C).root αC.val) =
        (P.componentPairing C).RootForm
          ((P.componentPairing C).root (bC.almostPosNegativeSimple i).val)
          ((P.componentPairing C).root (bC.almostPosNegativeSimple i).val) := by
      rw [← hαC, bC.rootForm_self_mem_closure cC hg]
    have hnormβ : (P.componentPairing C).RootForm
        ((P.componentPairing C).root (g⁻¹ βC).val) ((P.componentPairing C).root (g⁻¹ βC).val) =
        (P.componentPairing C).RootForm
          ((P.componentPairing C).root βC.val) ((P.componentPairing C).root βC.val) :=
      bC.rootForm_self_mem_closure cC (Subgroup.inv_mem _ hg) βC
    have hdeg1 : bC.compatibilityDegree (bC.almostPosNegativeSimple i) (g⁻¹ βC) =
        bC.compatibilityDegree αC βC := by
      rw [← hαC, ← bC.compatibilityDegree_eq_of_mem_closure cC hg]; simp
    have hdeg2 : bC.compatibilityDegree (g⁻¹ βC) (bC.almostPosNegativeSimple i) =
        bC.compatibilityDegree βC αC := by
      rw [← hαC, ← bC.compatibilityDegree_eq_of_mem_closure cC hg]; simp
    rw [← hnormα, hnormβ, hdeg1, hdeg2] at hneg
    have hα_eq : α = (b.almostPosComponentEquiv C).symm αC := by simp [αC]
    have hβ_eq : β = (b.almostPosComponentEquiv C).symm βC := by simp [βC]
    rw [b.compatibilityDegree_componentBase C αC βC,
      b.compatibilityDegree_componentBase C βC αC, ← hα_eq, ← hβ_eq] at hneg
    have hrf (γ : C.supp) : (P.componentPairing C).RootForm ((P.componentPairing C).root γ)
        ((P.componentPairing C).root γ) = P.RootForm (P.root (γ : ι)) (P.root (γ : ι)) := by
      simp only [P.rootForm_componentPairing C, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, P.coe_componentPairing_root]
    simpa only [hrf αC.val, hrf βC.val, αC, βC, coe_almostPosComponentEquiv] using hneg
  · rw [b.compatibilityDegree_eq_zero_of_componentOf_ne hcomp,
      b.compatibilityDegree_eq_zero_of_componentOf_ne (Ne.symm hcomp),
      Nat.cast_zero, mul_zero, mul_zero]

/-- Integral form of root-length duality:
`RootFormIn ℤ α α * (α || β) = RootFormIn ℤ β β * (β || α)`. -/
theorem rootFormIn_mul_compatibilityDegree_eq [Fintype ι] (α β : b.almostPosRoots) :
    P.RootFormIn ℤ (P.rootSpanMem ℤ (α : ι)) (P.rootSpanMem ℤ (α : ι)) *
        (b.compatibilityDegree α β : ℤ) =
      P.RootFormIn ℤ (P.rootSpanMem ℤ (β : ι)) (P.rootSpanMem ℤ (β : ι)) *
        (b.compatibilityDegree β α : ℤ) := by
  have h0 : algebraMap ℤ K
      (P.RootFormIn ℤ (P.rootSpanMem ℤ (α : ι)) (P.rootSpanMem ℤ (α : ι)) *
        (b.compatibilityDegree α β : ℤ)) =
      algebraMap ℤ K
        (P.RootFormIn ℤ (P.rootSpanMem ℤ (β : ι)) (P.rootSpanMem ℤ (β : ι)) *
          (b.compatibilityDegree β α : ℤ)) := by
    simp only [map_mul, map_natCast, P.algebraMap_rootFormIn]
    exact b.rootForm_mul_compatibilityDegree_eq α β
  exact FaithfulSMul.algebraMap_injective ℤ K h0

/-- **Symmetry of compatibility** (Fomin–Zelevinsky II, Theorem 3.1(2)):
`(α || β) = 0 ↔ (β || α) = 0`. -/
theorem compatibilityDegree_eq_zero_iff (α β : b.almostPosRoots) :
    b.compatibilityDegree α β = 0 ↔ b.compatibilityDegree β α = 0 := by
  let := Fintype.ofFinite ι
  have h := b.rootForm_mul_compatibilityDegree_eq α β
  have hα : P.RootForm (P.root (α : ι)) (P.root (α : ι)) ≠ 0 :=
    RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (α : ι)
  have hβ : P.RootForm (P.root (β : ι)) (P.root (β : ι)) ≠ 0 :=
    RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (β : ι)
  constructor <;> intro h0
  · rw [h0, Nat.cast_zero, mul_zero, eq_comm, mul_eq_zero, Nat.cast_eq_zero] at h
    exact h.resolve_left hβ
  · rw [h0, Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at h
    exact h.resolve_left hα

/-- When two almost-positive roots have equal root-form norm (in particular in simply-laced types),
their compatibility degrees are equal. -/
theorem compatibilityDegree_symm_of_rootForm_eq [Fintype ι] {α β : b.almostPosRoots}
    (h : P.RootForm (P.root (α : ι)) (P.root (α : ι)) =
      P.RootForm (P.root (β : ι)) (P.root (β : ι))) :
    b.compatibilityDegree α β = b.compatibilityDegree β α := by
  have heq := b.rootForm_mul_compatibilityDegree_eq α β
  rw [h] at heq
  exact Nat.cast_injective (mul_left_cancel₀
    (RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (β : ι)) heq)

end Duality

/-! ### Coroot-flip duality -/

section Flip

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

omit [P.IsRootSystem] in
/-- A base and its coroot flip have the exact same set of almost-positive root indices. -/
theorem almostPosRoots_flip : b.flip.almostPosRoots = b.almostPosRoots := by
  have := P.flip_isReduced
  ext i
  simp only [mem_almostPosRoots, b.isPos_flip_iff, P.flip_reflectionPerm, Subtype.exists,
    flip_support]

/-- Canonical identification between the almost-positive roots of `b` and of `b.flip`. -/
def almostPosFlipEquiv : b.almostPosRoots ≃ b.flip.almostPosRoots where
  toFun α := ⟨α.val, by rw [b.almostPosRoots_flip]; exact α.property⟩
  invFun α := ⟨α.val, by rw [← b.almostPosRoots_flip]; exact α.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [P.IsRootSystem] in
@[simp]
theorem coe_almostPosFlipEquiv (α : b.almostPosRoots) :
    (b.almostPosFlipEquiv α : ι) = (α : ι) :=
  (rfl)

omit [P.IsRootSystem] in
@[simp]
theorem coe_almostPosFlipEquiv_symm (α : b.flip.almostPosRoots) :
    (b.almostPosFlipEquiv.symm α : ι) = (α : ι) :=
  (rfl)

omit [P.IsRootSystem] in
@[simp]
theorem almostPosFlipEquiv_almostPosNegativeSimple (i : b.support) :
    b.almostPosFlipEquiv (b.almostPosNegativeSimple i) =
      b.flip.almostPosNegativeSimple ⟨i.val, i.property⟩ :=
  Subtype.ext <| by
    rw [b.coe_almostPosFlipEquiv, b.flip.coe_almostPosNegativeSimple, coe_almostPosNegativeSimple,
      P.flip_reflectionPerm]

omit [Finite ι] [P.IsReduced] [P.IsRootSystem] in
private lemma flip_pairingIn (i j : ι) : P.flip.pairingIn ℤ i j = P.pairingIn ℤ j i := by
  have h : algebraMap ℤ K (P.flip.pairingIn ℤ i j) = algebraMap ℤ K (P.pairingIn ℤ j i) := by
    rw [P.flip.algebraMap_pairingIn ℤ, P.algebraMap_pairingIn ℤ]
    rfl
  exact by simpa using h

private def coloringFlip (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    (coxeterMatrixOfBase P.flip b.flip).graph.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun i ↦ c ⟨i.val, i.property⟩) fun {i j} hij ↦ by
    rw [RootPairing.graph_coxeterMatrixOfBase, diagramGraph_adj] at hij
    refine c.valid ?_
    rw [RootPairing.graph_coxeterMatrixOfBase, diagramGraph_adj]
    refine ⟨fun h ↦ hij.1 (Subtype.ext (Subtype.mk.inj h)), ?_⟩
    simpa only [Base.cartanMatrix, Base.cartanMatrixIn_def, flip_pairingIn (P := P),
      and_comm] using hij.2

omit [P.IsRootSystem] in
private lemma bipartiteAlmostPosReflection_almostPosFlipEquiv [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (γ : b.almostPosRoots) :
    b.flip.bipartiteAlmostPosReflection (b.coloringFlip c) x (b.almostPosFlipEquiv γ) =
      b.almostPosFlipEquiv (b.bipartiteAlmostPosReflection c x γ) := by
  let := P.flip_isReduced
  let cFlip := b.coloringFlip c
  apply Subtype.ext
  rcases b.mem_almostPosRoots.mp γ.property with hpos | ⟨k, hk⟩
  · have hpos' : b.flip.IsPos (b.almostPosFlipEquiv γ : ι) := by
      simpa using (RootPairing.Base.isPos_flip_iff P b (γ : ι)).mpr hpos
    rw [b.flip.coe_bipartiteAlmostPosReflection_of_isPos cFlip x _ hpos',
      b.coe_almostPosFlipEquiv, b.coe_almostPosFlipEquiv,
      b.coe_bipartiteAlmostPosReflection_of_isPos c x γ hpos]
    have hperm : P.flip.weylGroupToPerm ((weylCoxeterSystem P.flip b.flip).colorClassProd cFlip x) =
        P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) := by
      rw [CoxeterSystem.colorClassProd_def, CoxeterSystem.colorClassProd_def,
        Finset.map_noncommProd, Finset.map_noncommProd]
      simp only [weylCoxeterSystem_simple]
      have hset : (Finset.univ.filter fun i : b.flip.support ↦ cFlip i = x) =
          Finset.univ.filter fun i : b.support ↦ c i = x := by
        ext i; exact Iff.rfl
      refine Finset.noncommProd_congr (β := Equiv.Perm ι) hset (fun i _ ↦ ?_) _
      ext j
      rw [weylGroupToPerm_ofIdx_apply, weylGroupToPerm_ofIdx_apply, P.flip_reflectionPerm]
    exact congrFun (congrArg DFunLike.coe hperm) (γ : ι)
  · have hγ : γ = b.almostPosNegativeSimple k :=
      Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
    subst hγ
    rw [almostPosFlipEquiv_almostPosNegativeSimple]
    by_cases hck : c k = x
    · have hck' : cFlip ⟨k.val, k.property⟩ = x := hck
      rw [b.flip.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq cFlip hck',
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq c hck,
        b.coe_almostPosFlipEquiv, b.flip.coe_almostPosSimple, b.coe_almostPosSimple]
    · have hck' : cFlip ⟨k.val, k.property⟩ ≠ x := hck
      rw [b.flip.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne cFlip hck',
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c hck,
        almostPosFlipEquiv_almostPosNegativeSimple]

omit [P.IsCrystallographic] [P.IsRootSystem] in
private lemma rootForm_mul_rootCoefficients_flip [Fintype ι] (r : ι) (i : b.support) :
    P.RootForm (P.root r) (P.root r) * (b.flip.rootCoefficients r ⟨i.val, i.property⟩ : K) =
      P.RootForm (P.root (i : ι)) (P.root (i : ι)) * (b.rootCoefficients r i : K) := by
  classical
  let := P.flip_isReduced
  have hcor : P.coroot r =
      ∑ k : b.support, (b.flip.rootCoefficients r ⟨k.val, k.property⟩ : K) • P.coroot (k : ι) := by
    have h := congrArg id (b.flip.sum_rootCoefficients_smul_root r).symm
    simp only [← Int.cast_smul_eq_zsmul (R := K), P.flip_root] at h
    refine h.trans (Finset.sum_bij (fun k _ ↦ ⟨k.val, k.property⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
      (fun k _ ↦ ⟨⟨k.val, k.property⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ by rfl)
  have hpol : (2 : K) • P.Polarization (P.root r) =
      ∑ k : b.support, (P.RootForm (P.root r) (P.root r) *
        (b.flip.rootCoefficients r ⟨k.val, k.property⟩ : K)) • P.coroot (k : ι) := by
    rw [two_smul K, ← two_nsmul, ← P.rootForm_self_smul_coroot r, hcor, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hpol2 : (2 : K) • P.Polarization (P.root r) =
      ∑ k : b.support, (P.RootForm (P.root (k : ι)) (P.root (k : ι)) *
        (b.rootCoefficients r k : K)) • P.coroot (k : ι) := by
    have hr : P.root r = ∑ k : b.support, (b.rootCoefficients r k : K) • P.root (k : ι) := by
      have h := (b.sum_rootCoefficients_smul_root r).symm
      simpa only [← Int.cast_smul_eq_zsmul (R := K)] using h
    rw [hr, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [LinearMap.map_smul, smul_comm (2 : K), two_smul K, ← two_nsmul,
        ← P.rootForm_self_smul_coroot (k : ι), smul_smul, mul_comm (P.RootForm _ _)]
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot
  have hzero : ∑ k : b.support,
      (P.RootForm (P.root r) (P.root r) * (b.flip.rootCoefficients r ⟨k.val, k.property⟩ : K) -
        P.RootForm (P.root (k : ι)) (P.root (k : ι)) * (b.rootCoefficients r k : K)) •
        P.coroot (k : ι) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hpol, ← hpol2, sub_self]
  exact sub_eq_zero.mp (hlin _ hzero i)

private lemma compatibilityDegree_flip_negSimple (i : b.flip.support)
    (β' : b.flip.almostPosRoots) :
    b.compatibilityDegree (b.almostPosFlipEquiv.symm β')
        (b.almostPosFlipEquiv.symm (b.flip.almostPosNegativeSimple i)) =
      (b.flip.rootCoefficients (β' : ι) i).toNat := by
  classical
  let := Fintype.ofFinite ι
  let := P.flip_isReduced
  let i₀ : b.support := ⟨i.val, i.property⟩
  set β₀ := b.almostPosFlipEquiv.symm β'
  have hneg : b.almostPosFlipEquiv.symm (b.flip.almostPosNegativeSimple i) =
      b.almostPosNegativeSimple i₀ :=
    Subtype.ext <| by
      rw [b.coe_almostPosFlipEquiv_symm, b.flip.coe_almostPosNegativeSimple,
        coe_almostPosNegativeSimple, P.flip_reflectionPerm]
  rw [hneg]
  rcases b.mem_almostPosRoots.mp β₀.property with hpos | ⟨k, hk⟩
  · have h1 := b.rootForm_mul_compatibilityDegree_eq β₀ (b.almostPosNegativeSimple i₀)
    have hnorm_i : P.RootForm (P.root (b.almostPosNegativeSimple i₀ : ι))
        (P.root (b.almostPosNegativeSimple i₀ : ι)) =
        P.RootForm (P.root (i : ι)) (P.root (i : ι)) := by
      simp [coe_almostPosNegativeSimple, P.root_reflectionPerm_self, i₀]
    have hdeg_i : (b.compatibilityDegree (b.almostPosNegativeSimple i₀) β₀ : K) =
        (b.rootCoefficients (β₀ : ι) i₀ : K) := by
      rw [b.compatibilityDegree_almostPosNegativeSimple,
        ← Int.cast_natCast (R := K),
        Int.toNat_of_nonneg (b.zero_le_rootCoefficients_iff.mpr hpos i₀)]
    rw [hnorm_i, hdeg_i, ← b.rootForm_mul_rootCoefficients_flip (β₀ : ι) i₀] at h1
    have hcancel := mul_left_cancel₀
      (RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (β₀ : ι)) h1
    have hcoef : b.flip.rootCoefficients (β₀ : ι) ⟨i₀.val, i₀.property⟩ =
        b.flip.rootCoefficients (β' : ι) i := by
      rw [show (β₀ : ι) = (β' : ι) from b.coe_almostPosFlipEquiv_symm β']
    have hint : (b.compatibilityDegree β₀ (b.almostPosNegativeSimple i₀) : ℤ) =
        b.flip.rootCoefficients (β' : ι) i := by
      rw [← hcoef]
      exact Int.cast_injective (by simpa [i₀] using hcancel)
    rw [← hint, Int.toNat_natCast]
  · have hβ : β₀ = b.almostPosNegativeSimple k :=
      Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
    let k₀ : b.flip.support := ⟨k.val, k.property⟩
    have hβ' : β' = b.flip.almostPosNegativeSimple k₀ := Subtype.ext <| by
      rw [b.flip.coe_almostPosNegativeSimple, P.flip_reflectionPerm]
      exact hk.symm
    rw [hβ, b.compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple,
      hβ', b.flip.coe_almostPosNegativeSimple, b.flip.rootCoefficients_reflectionPerm_self,
      b.flip.rootCoefficients_coe, Pi.neg_apply, Pi.single_apply]
    by_cases hki : i = k₀ <;> simp [hki]

/-- **Coroot-flip duality** (Fomin–Zelevinsky, *Y-systems and generalized associahedra*,
Proposition 3.3): `(α^∨ || β^∨) = (β || α)` for all `α, β ∈ b.almostPosRoots`. -/
theorem compatibilityDegree_flip (α β : b.almostPosRoots) :
    b.flip.compatibilityDegree (b.almostPosFlipEquiv α) (b.almostPosFlipEquiv β) =
      b.compatibilityDegree β α := by
  classical
  let := Fintype.ofFinite ι
  let := P.flip_isReduced
  classical
  let c := (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some
  let cFlip := b.coloringFlip c
  let f : b.flip.almostPosRoots → b.flip.almostPosRoots → ℕ :=
    fun x y ↦ b.compatibilityDegree (b.almostPosFlipEquiv.symm y) (b.almostPosFlipEquiv.symm x)
  have hf_unique : f = b.flip.compatibilityDegree :=
    (b.flip.existsUnique_compatibilityDegree cFlip).unique
      ⟨fun i β' ↦ b.compatibilityDegree_flip_negSimple i β',
      fun x u v ↦ by
        dsimp only [f]
        have hu : u = b.almostPosFlipEquiv (b.almostPosFlipEquiv.symm u) := by simp
        have hv : v = b.almostPosFlipEquiv (b.almostPosFlipEquiv.symm v) := by simp
        conv_lhs => rw [hu, hv, b.bipartiteAlmostPosReflection_almostPosFlipEquiv,
          b.bipartiteAlmostPosReflection_almostPosFlipEquiv]
        simp [b.compatibilityDegree_bipartiteAlmostPosReflection c x]⟩
      ⟨b.flip.compatibilityDegree_almostPosNegativeSimple,
        b.flip.compatibilityDegree_bipartiteAlmostPosReflection cFlip⟩
  exact (congrFun (congrFun hf_unique (b.almostPosFlipEquiv α)) (b.almostPosFlipEquiv β)).symm

end Flip

end RootPairing.Base

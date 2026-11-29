/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Averaging point data on paths of theta lifts

Finite data on a path are tuples of rectangular matrices, one at each edge. A change of
basis at a node acts on all incident matrices. Averaging the indicator of a point datum
with the product of the edge characters gives equivariant coefficients, supported on
translates of the chosen point. Pairing with a period of the inverse character recovers
the point period with multiplicity equal to the order of the admissible basis-change group.

The construction follows the averaging step of `New.Data.firstPathDatum` in
`New/Determinant/AuxiliaryForms/GridFirstColumns.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Matrix Finset

namespace TauCeti.ThetaLift

/-- One rectangular matrix per directed edge, with row and column indices given by the
ranks at its target and source, respectively. -/
abbrev PathMatrixTuple (R : Type*) {V E : Type*} (r : V → ℕ) (src dst : E → V) :=
  (e : E) → Matrix (Fin (r (dst e))) (Fin (r (src e))) R

section BasisChange

variable {R V E : Type*} [CommRing R] {r : V → ℕ} {src dst : E → V}

/-- Change bases at both ends of every edge. The target matrix acts on the left and the
inverse source matrix on the right, so this is a left action. -/
def changePathBases (g : ∀ v, GL (Fin (r v)) R)
    (A : PathMatrixTuple R r src dst) : PathMatrixTuple R r src dst :=
  fun e ↦ (g (dst e)).val * A e * ((g (src e))⁻¹).val

/-- The edge matrix after a change of bases is the original matrix multiplied by the
corresponding target and inverse source matrices. -/
theorem changePathBases_apply (g : ∀ v, GL (Fin (r v)) R)
    (A : PathMatrixTuple R r src dst) (e : E) :
    changePathBases g A e = (g (dst e)).val * A e * ((g (src e))⁻¹).val := (rfl)

/-- Identity bases leave every edge matrix unchanged. -/
@[simp] theorem changePathBases_one (A : PathMatrixTuple R r src dst) :
    changePathBases 1 A = A := by
  ext1 e
  simp [changePathBases_apply]

/-- Successive changes of bases compose by multiplication at the nodes. -/
theorem changePathBases_mul (g h : ∀ v, GL (Fin (r v)) R)
    (A : PathMatrixTuple R r src dst) :
    changePathBases (g * h) A = changePathBases g (changePathBases h A) := by
  ext1 e
  simp [changePathBases_apply, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- Existence of a left inverse on an edge is unchanged by a change of bases. -/
theorem exists_leftInverse_changePathBases_iff (g : ∀ v, GL (Fin (r v)) R)
    (A : PathMatrixTuple R r src dst) (e : E) :
    (∃ B : Matrix (Fin (r (src e))) (Fin (r (dst e))) R,
      B * changePathBases g A e = 1) ↔
      ∃ B : Matrix (Fin (r (src e))) (Fin (r (dst e))) R, B * A e = 1 := by
  have forward (g : ∀ v, GL (Fin (r v)) R) (A : PathMatrixTuple R r src dst)
      (B : Matrix (Fin (r (src e))) (Fin (r (dst e))) R) (hB : B * A e = 1) :
      ∃ B : Matrix (Fin (r (src e))) (Fin (r (dst e))) R,
        B * changePathBases g A e = 1 := by
    refine ⟨(g (src e)).val * B * ((g (dst e))⁻¹).val, ?_⟩
    simp only [changePathBases_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((g (dst e))⁻¹).val (g (dst e)).val, Units.inv_mul,
      Matrix.one_mul, ← Matrix.mul_assoc B, hB, Matrix.one_mul, Units.mul_inv]
  refine ⟨?_, fun ⟨B, hB⟩ ↦ forward g A B hB⟩
  rintro ⟨B, hB⟩
  simpa only [← changePathBases_mul, inv_mul_cancel, changePathBases_one] using
    forward g⁻¹ (changePathBases g A) B hB

end BasisChange

section Character

variable {R C V E : Type*} [CommRing R] [CommMonoid C] [Fintype E] {r : V → ℕ}

/-- The product of edge characters evaluated on the ratios of target to source determinants.
For the right-action convention on matrices, evaluate the inverse basis change instead. -/
def pathDetCharacter (src dst : E → V) (χ : E → Rˣ →* C) :
    (∀ v, GL (Fin (r v)) R) →* C where
  toFun g := ∏ e, χ e (GeneralLinearGroup.det (g (dst e)) / GeneralLinearGroup.det (g (src e)))
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul, mul_div_mul_comm, prod_mul_distrib]

/-- Evaluate the determinant character as a product over the edges. -/
@[simp] theorem pathDetCharacter_apply (src dst : E → V) (χ : E → Rˣ →* C)
    (g : ∀ v, GL (Fin (r v)) R) : pathDetCharacter src dst χ g =
      ∏ e, χ e (GeneralLinearGroup.det (g (dst e)) / GeneralLinearGroup.det (g (src e))) := (rfl)

end Character

section Average

variable {R C V E : Type*} [CommRing R] [Semiring C] {r : V → ℕ} {src dst : E → V}
variable {H : Subgroup (∀ v, GL (Fin (r v)) R)} [Fintype H]

/-- The character-weighted orbit of a matrix tuple, with one contribution per admissible
basis change, including repetitions of the same tuple. -/
noncomputable def pathOrbitDatum (χ : H →* Cˣ) (A X : PathMatrixTuple R r src dst) : C := by
  classical
  exact ∑ g : H, if changePathBases g.val A = X then (χ g : C) else 0

open Classical in
/-- The coefficient at `X` is the sum of the character values on changes of basis taking
`A` to `X`. -/
theorem pathOrbitDatum_eq_sum (χ : H →* Cˣ) (A X : PathMatrixTuple R r src dst) :
    pathOrbitDatum χ A X = ∑ g ∈ {g : H | changePathBases g.val A = X}, (χ g : C) := by
  classical
  simp [pathOrbitDatum, sum_filter]

/-- The averaged datum transforms by the character under admissible changes of basis. -/
theorem pathOrbitDatum_changePathBases (χ : H →* Cˣ) (A X : PathMatrixTuple R r src dst) (h : H) :
    pathOrbitDatum χ A (changePathBases h.val X) = (χ h : C) * pathOrbitDatum χ A X := by
  classical
  unfold pathOrbitDatum
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h).symm _ _ ?_
  intro k
  obtain ⟨g, rfl⟩ := (Equiv.mulLeft h).surjective k
  have hi : Function.Injective (changePathBases h.val (src := src) (dst := dst)) := by
    intro Y Z hYZ
    simpa only [← changePathBases_mul, ← Subgroup.coe_mul, inv_mul_cancel,
      Subgroup.coe_one, changePathBases_one] using
      congrArg (changePathBases (↑h⁻¹) (src := src) (dst := dst)) hYZ
  rw [Equiv.symm_apply_apply]
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, changePathBases_mul, hi.eq_iff, map_mul,
    Units.val_mul, mul_ite, mul_zero]

/-- The datum is supported on the orbit of the chosen point. -/
theorem pathOrbitDatum_eq_zero_of_forall_ne (χ : H →* Cˣ) (A X : PathMatrixTuple R r src dst)
    (h : ∀ g : H, changePathBases g.val A ≠ X) : pathOrbitDatum χ A X = 0 := by
  classical
  simp [pathOrbitDatum, h]

/-- If the starting tuple is left invertible on an edge, coefficients vanish on tuples
that are not left invertible there. -/
theorem pathOrbitDatum_eq_zero_of_not_leftInvertible (χ : H →* Cˣ)
    (A X : PathMatrixTuple R r src dst) (e : E)
    (hA : ∃ B : Matrix (Fin (r (src e))) (Fin (r (dst e))) R, B * A e = 1)
    (hX : ¬ ∃ B : Matrix (Fin (r (src e))) (Fin (r (dst e))) R, B * X e = 1) :
    pathOrbitDatum χ A X = 0 := by
  refine pathOrbitDatum_eq_zero_of_forall_ne χ A X fun g heq ↦ ?_
  exact hX (heq ▸ (exists_leftInverse_changePathBases_iff g.val A e).mpr hA)

/-- Each coefficient is a sum of at most `|H|` roots of unity, counted with multiplicity. -/
theorem exists_sum_isOfFinOrder_pathOrbitDatum (χ : H →* Cˣ) (A X : PathMatrixTuple R r src dst) :
    ∃ n ≤ Fintype.card H, ∃ u : Fin n → C,
      (∀ i, IsOfFinOrder (u i)) ∧ pathOrbitDatum χ A X = ∑ i, u i := by
  classical
  let s : Finset H := univ.filter (fun g ↦ changePathBases g.val A = X)
  let e := s.equivFin
  refine ⟨s.card, (card_le_card (filter_subset _ _)).trans_eq card_univ,
    fun i ↦ (χ (e.symm i).val : C), ?_, ?_⟩
  · intro i
    exact Units.isOfFinOrder_val.mpr (χ.isOfFinOrder (isOfFinOrder_of_finite _))
  · rw [pathOrbitDatum_eq_sum]
    exact (Finset.sum_coe_sort s (fun g ↦ (χ g : C))).symm.trans
      (e.symm.sum_comp (fun g : s ↦ (χ g.val : C))).symm

open Classical in
/-- Pairing the averaged datum with a period transforming by the inverse character
recovers the original point period multiplied by the number of admissible basis changes. -/
theorem sum_pathOrbitDatum_mul_period [Fintype E] [Fintype R] (χ : H →* Cˣ)
    (A : PathMatrixTuple R r src dst) (P : PathMatrixTuple R r src dst → C)
    (hP : ∀ g : H, (χ g : C) * P (changePathBases g.val A) = P A) :
    (∑ X : PathMatrixTuple R r src dst, pathOrbitDatum χ A X * P X) =
      (Fintype.card H : C) * P A := by
  simp only [pathOrbitDatum, sum_mul]
  rw [sum_comm]
  simp [ite_mul, hP]

end Average

/-- Basis changes in a subgroup fixed at one node are determined by their matrices at the
other nodes. If these `k` nodes have ranks at most `n`, the resulting group contributes at
most `|R|^(n² k)` translates in a character-weighted orbit. -/
theorem card_pathBasisChanges_le {R U : Type*} [CommRing R] [Finite R] [Finite U]
    {r : U → ℕ} (H : Subgroup (∀ v, GL (Fin (r v)) R)) (v₀ : U)
    (hfix : ∀ g : H, g.val v₀ = 1) {n : ℕ} (hr : ∀ u ≠ v₀, r u ≤ n) :
    Nat.card H ≤ (Nat.card R ^ (n ^ 2)) ^ Nat.card {u // u ≠ v₀} := by
  classical
  let S := {u // u ≠ v₀}
  let _ := Fintype.ofFinite S
  let f (g : H) (u : S) : Matrix (Fin (r u)) (Fin (r u)) R := (g.val u).val
  have hi : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    funext v
    by_cases hv : v = v₀
    · subst v
      exact (hfix g).trans (hfix h).symm
    · exact Units.ext (congrFun hgh ⟨v, hv⟩)
  calc
    Nat.card H ≤ Nat.card (∀ u : S, Matrix (Fin (r u)) (Fin (r u)) R) :=
      Nat.card_le_card_of_injective f hi
    _ = ∏ u : S, Nat.card R ^ (r u * r u) := by simp [Nat.card_pi, Matrix.card_matrix]
    _ ≤ ∏ _u : S, Nat.card R ^ (n ^ 2) := by
      exact prod_le_prod fun u _ ↦ Nat.pow_le_pow_right (Finite.card_pos) (by
        simpa only [pow_two] using Nat.mul_le_mul (hr u u.property) (hr u u.property))
    _ = _ := by simp only [prod_const, card_univ, ← Nat.card_eq_fintype_card, S]

end TauCeti.ThetaLift

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Uniqueness
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Weight.Blocks
import Mathlib.Algebra.Order.Group.Equiv
import Mathlib.Algebra.Order.Monoid.Prod
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree

/-!
# Principal minors of a Chevalley group on sets of weight vectors

Let `D` be a Chevalley datum with group scheme `𝒢`, torus `T` and opposite unipotent subgroups `U`
and `U⁻`. For a finite set `s` of vectors of the weight basis of the representation of `D`, this
file studies the principal minor `Δ` of a matrix of `𝒢` on `s`, the function
`Matrix.principalMinor` restricted to `𝒢`. The torus acts on `Δ` from both sides through one
character `μ`, the sum of the weights of the vectors in `s`.

Suppose that `s` contains, with a vector, all vectors in the same or an earlier weight block, for
the order of the blocks by a degree that is positive on the positive roots. Then `Δ` is invariant
under `U⁻` on the left and under `U` on the right, so `Δ (v z u) = μ(z)` on the big cell `U⁻ T U`.
This applies to the leading weight-block minors, in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Minor`, and to the vectors whose weight has degree
at least `c`, for any degree that is nonnegative on the simple roots.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.principalMinor`: the minor on a set of weight vectors.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.principalMinor_torusPoints_mul`,
  `TauCeti.DynkinType.ChevalleyDatum.principalMinor_mul_torusPoints`: the action of the torus.
* `TauCeti.DynkinType.ChevalleyDatum.principalMinor_mul_of_mem_positivePoints`,
  `TauCeti.DynkinType.ChevalleyDatum.principalMinor_mul_of_mem_negativePoints`: invariance under
  the unipotent subgroups.
* `TauCeti.DynkinType.ChevalleyDatum.principalMinor_bigCellMul`: the values on the big cell.
* `TauCeti.DynkinType.ChevalleyDatum.principalMinor_filter_le_degree_mul_of_mem_positivePoints`,
  `TauCeti.DynkinType.ChevalleyDatum.principalMinor_filter_le_degree_mul_of_mem_negativePoints`,
  `TauCeti.DynkinType.ChevalleyDatum.principalMinor_filter_le_degree_bigCellMul`: the same for
  the minors on the weight vectors of degree at least `c`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part II, 1.9 and 2.6.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
  (s : Finset (Fin D.dim))

/-- The principal minor of a point on the vectors of the weight basis in `s`. -/
noncomputable def principalMinor (g : D.points A) : A :=
  ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
    Matrix (Fin D.dim) (Fin D.dim) A).principalMinor s

/-- The defining formula of the principal minor. -/
theorem principalMinor_def (g : D.points A) :
    D.principalMinor s g = ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).principalMinor s :=
  (rfl)

/-- Principal minors commute with ring homomorphisms. -/
@[simp]
theorem principalMinor_map {B : Type w} [CommRing B] (f : A →+* B) (g : D.points A) :
    D.principalMinor s ((D.pointsPresentation A).map (D.pointsPresentation B) f g) =
      f (D.principalMinor s g) := by
  rw [principalMinor_def, principalMinor_def, GeneralLinear.IntegralPointsPresentation.coe_map,
    Matrix.GeneralLinearGroup.val_map_apply, Matrix.principalMinor_map]

/-- On the torus a principal minor is the character given by the sum of its weights. -/
@[simp]
theorem principalMinor_torusPoints (z : Fin t.rank → Aˣ) :
    D.principalMinor s (D.torusPoints A z) =
      torusCharacter z (∑ j ∈ s, D.coordinateWeight j) := by
  rw [principalMinor_def, coe_torusPoints_eq_diagonal, Matrix.principalMinor_diagonal,
    torusCharacter_sum, Units.coe_prod]

/-- The principal minors of the identity are `1`. -/
@[simp]
theorem principalMinor_one : D.principalMinor s (1 : D.points A) = 1 := by
  rw [principalMinor_def, Subgroup.coe_one, Units.val_one, Matrix.principalMinor_one]

/-- The torus acts on a principal minor on the left through the sum of its weights. -/
@[simp]
theorem principalMinor_torusPoints_mul (z : Fin t.rank → Aˣ) (g : D.points A) :
    D.principalMinor s (D.torusPoints A z * g) =
      torusCharacter z (∑ j ∈ s, D.coordinateWeight j) * D.principalMinor s g := by
  rw [← principalMinor_torusPoints, principalMinor_def, principalMinor_def, principalMinor_def,
    Subgroup.coe_mul, Units.val_mul, Matrix.principalMinor_mul_of_apply_eq_zero_left]
  intro i hi j hj
  rw [coe_torusPoints_eq_diagonal, Matrix.diagonal_apply_ne _ (ne_of_mem_of_not_mem hi hj)]

/-- The torus acts on a principal minor on the right through the sum of its weights. -/
@[simp]
theorem principalMinor_mul_torusPoints (g : D.points A) (z : Fin t.rank → Aˣ) :
    D.principalMinor s (g * D.torusPoints A z) =
      D.principalMinor s g * torusCharacter z (∑ j ∈ s, D.coordinateWeight j) := by
  rw [← principalMinor_torusPoints, principalMinor_def, principalMinor_def, principalMinor_def,
    Subgroup.coe_mul, Units.val_mul, Matrix.principalMinor_mul_of_apply_eq_zero_right]
  intro i hi j hj
  rw [coe_torusPoints_eq_diagonal, Matrix.diagonal_apply_ne _ (ne_of_mem_of_not_mem hj hi).symm]

/-! ### Invariance under the unipotent subgroups -/

section Degree

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {degree : (Fin t.rank → ℤ) →+ G} {s}

/-- For a degree that is positive on the positive roots, the principal minor on a union of leading
weight blocks is invariant under the positive unipotent subgroup on the right. -/
theorem principalMinor_mul_of_mem_positivePoints
    (hdeg : ∀ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    (hs : ∀ ⦃i j⦄, orderedWeightBlock degree D.weight j ≤ orderedWeightBlock degree D.weight i →
      i ∈ s → j ∈ s) (g : D.points A) {u : D.points A} (hu : u ∈ D.positivePoints A) :
    D.principalMinor s (g * u) = D.principalMinor s g := by
  have hU := D.blockUnitriangular_of_mem_subsystemPoints_of_degree A degree hdeg
    ((D.positivePoints_def A).le hu)
  have h1 := (hU.toSquareBlockProp (· ∈ s)).det_eq_one
  rw [Matrix.toBlock, ← Matrix.principalMinor_def] at h1
  rw [principalMinor_def, principalMinor_def, Subgroup.coe_mul, Units.val_mul,
    Matrix.principalMinor_mul_of_apply_eq_zero_right, h1, mul_one]
  exact fun i hi j hj ↦ hU.blockTriangular (lt_of_not_ge fun hij ↦ hi (hs hij hj))

/-- For a degree that is positive on the positive roots, the principal minor on a union of leading
weight blocks is invariant under the negative unipotent subgroup on the left. -/
theorem principalMinor_mul_of_mem_negativePoints
    (hdeg : ∀ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    (hs : ∀ ⦃i j⦄, orderedWeightBlock degree D.weight j ≤ orderedWeightBlock degree D.weight i →
      i ∈ s → j ∈ s) {v : D.points A} (hv : v ∈ D.negativePoints A) (g : D.points A) :
    D.principalMinor s (v * g) = D.principalMinor s g := by
  have hneg (γ : Fin t.numRoots)
      (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
      degree ((t.simplyConnectedRootDatum ht).root γ) < 0 := by
    have h := hdeg _ ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots _ _ _).mpr hγ)
    rw [t.reflectionPerm_rationalRootSystem ht, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, map_neg] at h
    exact neg_pos.mp h
  have hV := D.blockUnitriangular_toDual_of_mem_subsystemPoints_of_degree A degree hneg
    ((D.negativePoints_def A).le hv)
  have h1 := (hV.toSquareBlockProp (· ∈ s)).det_eq_one
  rw [Matrix.toBlock, ← Matrix.principalMinor_def] at h1
  rw [principalMinor_def, principalMinor_def, Subgroup.coe_mul, Units.val_mul,
    Matrix.principalMinor_mul_of_apply_eq_zero_left, h1, one_mul]
  exact fun i hi j hj ↦ hV.blockTriangular
    (OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge fun hji ↦ hj (hs hji hi)))

/-- **Principal minors on the big cell**: `Δ (v z u) = μ(z)`, for the principal minor `Δ` on a union
of leading weight blocks and the sum `μ` of its weights. -/
theorem principalMinor_bigCellMul
    (hdeg : ∀ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    (hs : ∀ ⦃i j⦄, orderedWeightBlock degree D.weight j ≤ orderedWeightBlock degree D.weight i →
      i ∈ s → j ∈ s) (x : D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A)) :
    D.principalMinor s (D.bigCellMul A x) =
      torusCharacter x.2.1 (∑ j ∈ s, D.coordinateWeight j) := by
  rw [bigCellMul_apply, D.principalMinor_mul_of_mem_positivePoints hdeg hs _ x.2.2.property,
    D.principalMinor_mul_of_mem_negativePoints hdeg hs x.1.property, principalMinor_torusPoints]

end Degree

/-! ### Minors on the weight vectors of large degree -/

section LargeDegree

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A degree, refined by the height to separate the weights of a root string. -/
private noncomputable def refinedDegree (ht : t.Valid) (η : (Fin t.rank → ℤ) →+ G) :
    (Fin t.rank → ℤ) →+ G ×ₗ ℚ :=
  (toLexAddEquiv (G × ℚ)).toAddMonoidHom.comp (η.prod (t.weightDegree ht))

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem refinedDegree_apply (η : (Fin t.rank → ℤ) →+ G) (μ : Fin t.rank → ℤ) :
    refinedDegree ht η μ = toLex (η μ, t.weightDegree ht μ) := by
  rw [refinedDegree, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, coe_toLexAddEquiv,
    AddMonoidHom.prod_apply]

/-- A degree that is nonnegative on the simple roots is positive on the positive roots after the
refinement by the height. -/
private theorem refinedDegree_root_pos {η : (Fin t.rank → ℤ) →+ G}
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)))
    (γ : Fin t.numRoots) (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 < refinedDegree ht η ((t.simplyConnectedRootDatum ht).root γ) := by
  have h0 : 0 ≤ η ((t.simplyConnectedRootDatum ht).root γ) := by
    refine RootPairing.map_nonneg_of_mem_posRootCone (b := t.simplyConnectedBase ht) η
      (fun j hj ↦ ?_) (root_mem_posRootCone_of_mem_posRoots _ _
        (t.posRoots_rationalRootSystem ht ▸ hγ))
    obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support (by rwa [support_rationalBase])
    exact hη i
  rw [refinedDegree_apply, ← toLex_zero, Prod.Lex.toLex_lt_toLex]
  exact (h0.lt_or_eq.imp_right fun h ↦ ⟨h, t.weightDegree_root_pos ht hγ⟩)

omit [IsOrderedAddMonoid G] in
/-- The weight vectors of degree at least `c` form a union of leading blocks for the refined degree.
-/
private theorem mem_of_orderedWeightBlock_le (η : (Fin t.rank → ℤ) →+ G) (c : G)
    ⦃i j : Fin D.dim⦄ (hji : orderedWeightBlock (refinedDegree ht η) D.weight j ≤
      orderedWeightBlock (refinedDegree ht η) D.weight i)
    (hi : i ∈ ({j | c ≤ η (D.weight j)} : Finset (Fin D.dim))) :
    j ∈ ({j | c ≤ η (D.weight j)} : Finset (Fin D.dim)) := by
  rw [Finset.mem_filter_univ] at hi ⊢
  by_contra! hj
  refine hji.not_gt (orderedWeightBlock_lt_of_degree_lt _ _ ?_)
  rw [refinedDegree_apply, refinedDegree_apply, Prod.Lex.toLex_lt_toLex]
  exact .inl (hj.trans_le hi)

/-- For a degree `η` that is nonnegative on the simple roots, the minor on the weight vectors of
degree at least `c` is invariant under the positive unipotent subgroup on the right. -/
theorem principalMinor_filter_le_degree_mul_of_mem_positivePoints {η : (Fin t.rank → ℤ) →+ G}
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) (c : G)
    (g : D.points A) {u : D.points A} (hu : u ∈ D.positivePoints A) :
    D.principalMinor {j | c ≤ η (D.weight j)} (g * u) =
      D.principalMinor {j | c ≤ η (D.weight j)} g :=
  D.principalMinor_mul_of_mem_positivePoints (refinedDegree_root_pos hη)
    (D.mem_of_orderedWeightBlock_le η c) g hu

/-- For a degree `η` that is nonnegative on the simple roots, the minor on the weight vectors of
degree at least `c` is invariant under the negative unipotent subgroup on the left. -/
theorem principalMinor_filter_le_degree_mul_of_mem_negativePoints {η : (Fin t.rank → ℤ) →+ G}
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) (c : G)
    {v : D.points A} (hv : v ∈ D.negativePoints A) (g : D.points A) :
    D.principalMinor {j | c ≤ η (D.weight j)} (v * g) =
      D.principalMinor {j | c ≤ η (D.weight j)} g :=
  D.principalMinor_mul_of_mem_negativePoints (refinedDegree_root_pos hη)
    (D.mem_of_orderedWeightBlock_le η c) hv g

/-- For a degree `η` that is nonnegative on the simple roots, the minor on the weight vectors of
degree at least `c` takes the value `μ(z)` at a point `v z u` of the big cell, where `μ` is the sum
of the weights of these vectors. -/
theorem principalMinor_filter_le_degree_bigCellMul {η : (Fin t.rank → ℤ) →+ G}
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) (c : G)
    (x : D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A)) :
    D.principalMinor {j | c ≤ η (D.weight j)} (D.bigCellMul A x) =
      torusCharacter x.2.1 (∑ j with c ≤ η (D.weight j), D.coordinateWeight j) :=
  D.principalMinor_bigCellMul (refinedDegree_root_pos hη) (D.mem_of_orderedWeightBlock_le η c) x

/-- For a degree `η` that is nonnegative on the simple roots, the minor on the weight vectors of
degree at least `c` is a unit on the big cell. -/
theorem isUnit_principalMinor_filter_le_degree {η : (Fin t.rank → ℤ) →+ G}
    (hη : ∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) (c : G)
    {g : D.points A} (hg : g ∈ Set.range (D.bigCellMul A)) :
    IsUnit (D.principalMinor {j | c ≤ η (D.weight j)} g) := by
  obtain ⟨x, rfl⟩ := hg
  rw [D.principalMinor_filter_le_degree_bigCellMul hη]
  exact Units.isUnit _

end LargeDegree

end TauCeti.DynkinType.ChevalleyDatum

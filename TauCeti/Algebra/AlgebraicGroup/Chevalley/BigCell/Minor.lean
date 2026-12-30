/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Uniqueness
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Weight.Blocks
public import TauCeti.LinearAlgebra.Matrix.LDU.Coordinates
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Gauss
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
import TauCeti.Algebra.Algebra.Operations

/-!
# The leading weight-block minors as highest weight functions

Let `D` be a Chevalley datum with group scheme `𝒢`, and number the distinct weights of `D` by
decreasing height. For each number `a`, the minor `Δ_a` of a matrix of `𝒢` on the weight vectors
whose weight has number at most `a` is a regular function on `𝒢`. It is the matrix coefficient of an
extremal vector in an exterior power of the representation: it is invariant under `U⁻` on the left
and under `U` on the right, and the torus acts on both sides through one character `μ_a`, the sum
of the weights in question. So `Δ_a (v s u) = μ_a(s)` on the big cell `U⁻ T U`.

The big cell is the locus where all `Δ_a` are units. The characters `μ_a` are dominant, and together
they separate the cocharacters of the torus. In particular a cocharacter is determined by the
values of the functions `Δ_a` on it.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.leadingBlockMinor`: the function `Δ_a`.
* `TauCeti.DynkinType.ChevalleyDatum.leadingBlockWeight`: its weight `μ_a`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.leadingBlockMinor_bigCellMul`: the values on the big cell.
* `TauCeti.DynkinType.ChevalleyDatum.mem_range_bigCellMul_iff_forall_isUnit_leadingBlockMinor`: the
  big cell is the locus where all `Δ_a` are units.
* `TauCeti.DynkinType.ChevalleyDatum.coroot'_leadingBlockWeight_nonneg`: `μ_a` is dominant.
* `TauCeti.DynkinType.ChevalleyDatum.exists_coroot'_leadingBlockWeight_pos`: every positive coroot
  is positive on some `μ_a`.
* `TauCeti.DynkinType.ChevalleyDatum.eq_of_forall_dotProduct_leadingBlockWeight_eq`: the weights
  `μ_a` separate cocharacters.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part II, 1.9 and 2.6.
-/

public section

open Multiplicative
open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### The functions -/

section Minor

variable {A : Type v} [CommRing A] (a : Fin (Nat.card (Set.range D.weight)))

/-- The minor of a point on the basis vectors whose weight is among the first `a + 1` distinct
weights, in the order of decreasing height. -/
noncomputable def leadingBlockMinor (g : D.points A) : A :=
  (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A).toBlock
    (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
    (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det

/-- The defining formula of the leading weight-block minor. -/
theorem leadingBlockMinor_def (g : D.points A) :
    D.leadingBlockMinor a g =
      (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A).toBlock
        (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
        (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det :=
  (rfl)

/-- The product `Matrix.leadingBlockMinorProduct` of the leading block minors, for the numbering of
the weights by decreasing height, is the product of the functions `Δ_a`. Each `Δ_a` occurs once for
every basis vector whose weight has number `a`. -/
theorem leadingBlockMinorProduct_eq_prod_leadingBlockMinor (g : D.points A) :
    Matrix.leadingBlockMinorProduct (orderedWeightBlock (t.weightDegree ht) D.weight)
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) =
      ∏ j, D.leadingBlockMinor (orderedWeightBlock (t.weightDegree ht) D.weight j) g := by
  simp only [Matrix.leadingBlockMinorProduct_def, leadingBlockMinor_def]

/-- The leading weight-block minors commute with ring homomorphisms. -/
@[simp]
theorem leadingBlockMinor_map {B : Type w} [CommRing B] (f : A →+* B) (g : D.points A) :
    D.leadingBlockMinor a ((D.pointsPresentation A).map (D.pointsPresentation B) f g) =
      f (D.leadingBlockMinor a g) := by
  rw [leadingBlockMinor_def, leadingBlockMinor_def,
    GeneralLinear.IntegralPointsPresentation.coe_map, Matrix.GeneralLinearGroup.val_map_apply,
    Matrix.det_map_toSquareBlockProp]

/-- Over every commutative ring, the big cell is the locus where all leading weight-block minors are
units. -/
theorem mem_range_bigCellMul_iff_forall_isUnit_leadingBlockMinor {g : D.points A} :
    g ∈ Set.range (D.bigCellMul A) ↔ ∀ a, IsUnit (D.leadingBlockMinor a g) := by
  simp only [leadingBlockMinor_def]
  exact D.mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp

/-- The leading weight-block minors are multiplicative for a left factor that is block lower
triangular and a right factor that is block upper triangular. -/
private theorem leadingBlockMinor_mul_mul {l g r : D.points A}
    (hl : ((l : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular
        (OrderDual.toDual ∘ orderedWeightBlock (t.weightDegree ht) D.weight))
    (hr : ((r : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular
        (orderedWeightBlock (t.weightDegree ht) D.weight)) :
    D.leadingBlockMinor a (l * g * r) =
      D.leadingBlockMinor a l * D.leadingBlockMinor a g * D.leadingBlockMinor a r := by
  simp only [leadingBlockMinor_def, Subgroup.coe_mul, Units.val_mul]
  exact Matrix.det_toSquareBlockProp_mul_mul hl hr fun _ _ hji hi ↦ hji.trans hi

/-- The leading weight-block minors are `1` on the negative unipotent subgroup. -/
@[simp]
theorem leadingBlockMinor_of_mem_negativePoints {v : D.points A}
    (hv : v ∈ D.negativePoints A) : D.leadingBlockMinor a v = 1 := by
  rw [leadingBlockMinor_def]
  exact ((D.blockUnitriangular_toDual_of_mem_negativePoints A hv).toSquareBlockProp _).det_eq_one

/-- The leading weight-block minors are `1` on the positive unipotent subgroup. -/
@[simp]
theorem leadingBlockMinor_of_mem_positivePoints {u : D.points A}
    (hu : u ∈ D.positivePoints A) : D.leadingBlockMinor a u = 1 := by
  rw [leadingBlockMinor_def]
  exact ((D.blockUnitriangular_of_mem_positivePoints A hu).toSquareBlockProp _).det_eq_one

/-- The leading weight-block minors are invariant under the negative unipotent subgroup on the
left. -/
@[simp]
theorem leadingBlockMinor_mul_of_mem_negativePoints {v : D.points A}
    (hv : v ∈ D.negativePoints A) (g : D.points A) :
    D.leadingBlockMinor a (v * g) = D.leadingBlockMinor a g := by
  have h := D.leadingBlockMinor_mul_mul a (g := g) (r := 1)
    (D.blockUnitriangular_toDual_of_mem_negativePoints A hv).blockTriangular
    (by rw [Subgroup.coe_one, Units.val_one]; exact Matrix.blockTriangular_one)
  simpa [D.leadingBlockMinor_of_mem_negativePoints a hv] using h

/-- The leading weight-block minors are invariant under the positive unipotent subgroup on the
right. -/
@[simp]
theorem leadingBlockMinor_mul_of_mem_positivePoints (g : D.points A) {u : D.points A}
    (hu : u ∈ D.positivePoints A) :
    D.leadingBlockMinor a (g * u) = D.leadingBlockMinor a g := by
  have h := D.leadingBlockMinor_mul_mul a (l := 1) (g := g)
    (by rw [Subgroup.coe_one, Units.val_one]; exact Matrix.blockTriangular_one)
    (D.blockUnitriangular_of_mem_positivePoints A hu).blockTriangular
  simpa [D.leadingBlockMinor_of_mem_positivePoints a hu] using h

end Minor

/-! ### The weights -/

section Weight

variable (a : Fin (Nat.card (Set.range D.weight)))

/-- The weight of the leading weight-block minor: the sum, over the weight basis, of the weights
among the first `a + 1` distinct weights in the order of decreasing height. -/
noncomputable def leadingBlockWeight : D.weightLattice :=
  ∑ j with orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a,
    ⟨D.weight j, D.weight_mem_weightLattice j⟩

/-- The defining formula of the weight of the leading weight-block minor. -/
theorem leadingBlockWeight_def :
    D.leadingBlockWeight a = ∑ j with orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a,
      ⟨D.weight j, D.weight_mem_weightLattice j⟩ :=
  (rfl)

/-- In the chosen basis of the weight lattice, the weight of the leading weight-block minor is the
sum of the coordinate weights. -/
theorem repr_leadingBlockWeight :
    (D.weightLatticeBasis.repr (D.leadingBlockWeight a) : Fin t.rank → ℤ) =
      ∑ j with orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a, D.coordinateWeight j := by
  simp only [leadingBlockWeight_def, map_sum, FunLike.coe_sum, coordinateWeight_def]

variable {A : Type v} [CommRing A]

/-- On the torus the leading weight-block minor is the character given by its weight. -/
@[simp]
theorem leadingBlockMinor_torusPoints (s : Fin t.rank → Aˣ) :
    D.leadingBlockMinor a (D.torusPoints A s) =
      torusCharacter s (D.weightLatticeBasis.repr (D.leadingBlockWeight a)) := by
  rw [leadingBlockMinor_def, coe_torusPoints, kostantTorusMatrix_apply,
    Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.toBlock_diagonal_self, Matrix.det_diagonal,
    repr_leadingBlockWeight, torusCharacter_sum, Units.coe_prod,
    Finset.prod_subtype _ (p := fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
      (by simp)]

/-- The torus acts on the leading weight-block minor on the left through its weight. -/
@[simp]
theorem leadingBlockMinor_torusPoints_mul (s : Fin t.rank → Aˣ) (g : D.points A) :
    D.leadingBlockMinor a (D.torusPoints A s * g) =
      torusCharacter s (D.weightLatticeBasis.repr (D.leadingBlockWeight a)) *
        D.leadingBlockMinor a g := by
  have h := D.leadingBlockMinor_mul_mul a (g := g) (r := 1) (D.blockTriangular_torusPoints A _ s)
    (by rw [Subgroup.coe_one, Units.val_one]; exact Matrix.blockTriangular_one)
  simpa using h

/-- The torus acts on the leading weight-block minor on the right through its weight. -/
@[simp]
theorem leadingBlockMinor_mul_torusPoints (g : D.points A) (s : Fin t.rank → Aˣ) :
    D.leadingBlockMinor a (g * D.torusPoints A s) =
      D.leadingBlockMinor a g *
        torusCharacter s (D.weightLatticeBasis.repr (D.leadingBlockWeight a)) := by
  have h := D.leadingBlockMinor_mul_mul a (l := 1) (g := g)
    (by rw [Subgroup.coe_one, Units.val_one]; exact Matrix.blockTriangular_one)
    (D.blockTriangular_torusPoints A _ s)
  simpa using h

/-- **The leading weight-block minors on the big cell**: `Δ_a (v s u) = μ_a(s)`. -/
@[simp]
theorem leadingBlockMinor_bigCellMul
    (x : D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A)) :
    D.leadingBlockMinor a (D.bigCellMul A x) =
      torusCharacter x.2.1 (D.weightLatticeBasis.repr (D.leadingBlockWeight a)) := by
  rw [bigCellMul_apply, D.leadingBlockMinor_mul_of_mem_positivePoints a _ x.2.2.property,
    D.leadingBlockMinor_mul_of_mem_negativePoints a x.1.property, leadingBlockMinor_torusPoints]

/-- **The weights of the leading weight-block minors are dominant**: every positive coroot is
nonnegative on them. -/
theorem coroot'_leadingBlockWeight_nonneg {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 ≤ (t.simplyConnectedRootDatum ht).coroot' γ (D.leadingBlockWeight a) := by
  -- The minor of the integral point `x_γ(1) x_{-γ}(1)` is `2` to the power in question.
  let u : ℚˣ := Units.mk0 2 two_ne_zero
  have hδ : (t.simplyConnectedRootDatum ht).reflectionPerm γ γ ∈
      negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    rw [← t.reflectionPerm_rationalRootSystem ht]
    exact (reflectionPerm_self_mem_negRoots_iff_mem_posRoots _ _ _).mpr hγ
  have hint (β : Fin t.numRoots) : D.rootSubgroupPoints β ℚ (ofAdd 1) =
      (D.pointsPresentation ℤ).map (D.pointsPresentation ℚ) (Int.castRingHom ℚ)
        (D.rootSubgroupPoints β ℤ (ofAdd 1)) := by
    rw [D.map_rootSubgroupPoints, toAdd_ofAdd, eq_intCast, Int.cast_one]
  have h := congrArg (D.leadingBlockMinor a) (D.rootSubgroupPoints_mul_opposite_eq_gauss γ ℚ 1 1 u
    (by norm_num [u]))
  rw [D.leadingBlockMinor_mul_of_mem_positivePoints a _
      (D.rootSubgroupPoints_mem_positivePoints ℚ hγ _),
    D.leadingBlockMinor_mul_of_mem_negativePoints a
      (D.rootSubgroupPoints_mem_negativePoints ℚ hδ _), leadingBlockMinor_torusPoints,
    ← corootParameter_eq_fullWeightTorusRestriction, torusCharacter_corootParameter] at h
  simp only [hint, ← map_mul] at h
  rw [← Submodule.algebraMap_zpow_mem_one_iff (O := ℤ) (E := ℚ) two_ne_zero
    (by simp [Int.isUnit_iff]), Submodule.mem_one]
  refine ⟨D.leadingBlockMinor a (D.rootSubgroupPoints γ ℤ (ofAdd 1) *
    D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) ℤ (ofAdd 1)), ?_⟩
  rw [algebraMap_int_eq, ← leadingBlockMinor_map, h, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    map_ofNat]

/-- **The weights of the leading weight-block minors separate cocharacters.** -/
theorem eq_of_forall_dotProduct_leadingBlockWeight_eq {l l' : Fin t.rank → ℤ}
    (h : ∀ a, l ⬝ᵥ D.weightLatticeBasis.repr (D.leadingBlockWeight a) =
      l' ⬝ᵥ D.weightLatticeBasis.repr (D.leadingBlockWeight a)) : l = l' := by
  classical
  set d := l - l'
  -- By induction on the number of a weight, `d` vanishes on all coordinate weights.
  have hd (j : Fin D.dim) : d ⬝ᵥ D.coordinateWeight j = 0 := by
    induction hj : orderedWeightBlock (t.weightDegree ht) D.weight j using
      WellFoundedLT.induction generalizing j with
    | ind a ih =>
    have hsum : ∑ k with orderedWeightBlock (t.weightDegree ht) D.weight k ≤ a,
        d ⬝ᵥ D.coordinateWeight k = 0 := by
      rw [← dotProduct_sum, ← repr_leadingBlockWeight, sub_dotProduct, h a, sub_self]
    have hconst (k) (hk : k ∈ Finset.univ.filter
        fun k ↦ orderedWeightBlock (t.weightDegree ht) D.weight k ≤ a) :
        d ⬝ᵥ D.coordinateWeight k =
          if orderedWeightBlock (t.weightDegree ht) D.weight k = a then
            d ⬝ᵥ D.coordinateWeight j else 0 := by
      split_ifs with hka
      · rw [D.coordinateWeight_eq_iff.mpr ((orderedWeightBlock_eq_iff _ _).mp (hka.trans hj.symm))]
      · exact ih _ (lt_of_le_of_ne (Finset.mem_filter.mp hk).2 hka) k rfl
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_filter, Finset.sum_const, smul_eq_zero] at hsum
    refine hsum.resolve_left (Finset.card_ne_zero_of_mem (a := j) ?_)
    simpa using ⟨hj.le, hj⟩
  have h0 : dotProductEquiv ℤ _ d = 0 :=
    LinearMap.ext_on_range D.span_range_coordinateWeight_eq_top fun j ↦ by simpa using hd j
  exact sub_eq_zero.mp ((dotProductEquiv ℤ _).map_eq_zero_iff.mp h0)

/-- **The weights of the leading weight-block minors are jointly regular**: every positive coroot is
positive on one of them. -/
theorem exists_coroot'_leadingBlockWeight_pos {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    ∃ a, 0 < (t.simplyConnectedRootDatum ht).coroot' γ (D.leadingBlockWeight a) := by
  by_contra! h
  -- The coroot in the coordinates of the weight lattice.
  let l : Fin t.rank → ℤ := fun j ↦
    (t.simplyConnectedRootDatum ht).coroot' γ (D.weightLatticeBasis j)
  have hl (μ : D.weightLattice) : l ⬝ᵥ D.weightLatticeBasis.repr μ =
      (t.simplyConnectedRootDatum ht).coroot' γ μ := by
    conv_rhs => rw [← D.weightLatticeBasis.sum_repr μ]
    simp only [l, dotProduct, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      smul_eq_mul, mul_comm]
  have h0 : l = 0 := D.eq_of_forall_dotProduct_leadingBlockWeight_eq fun a ↦ by
    rw [hl, zero_dotProduct]
    exact le_antisymm (h a) (D.coroot'_leadingBlockWeight_nonneg a hγ)
  have h2 := hl ⟨_, D.root_mem_weightLattice γ⟩
  simp [h0] at h2

end Weight

end TauCeti.DynkinType.ChevalleyDatum

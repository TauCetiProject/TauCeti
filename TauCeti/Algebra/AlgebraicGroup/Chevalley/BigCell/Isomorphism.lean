/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Parametrization
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# The integral big cell is U⁻ × T × U

Let `D` be a Chevalley datum and `Ω_D` the open subscheme of its group scheme `G_D` where the
leading weight-block minors are units. Multiplication `U⁻ × T × U → Ω_D` in the ordered root and
torus coordinates is an isomorphism over `ℤ`. Equivalently, the parametrization
`ChevalleyDatum.bigCellParametrization` of the coordinate ring of `Ω_D` by that of `U⁻ × T × U`
is bijective. On points, over every commutative ring `A`, a point of `G_D(A)` is a product
`v * t * u` with `v ∈ U⁻(A)`, `t ∈ T(A)` and `u ∈ U(A)` exactly when its leading weight-block
minors are units.

The parametrization `φ : O(Ω_D) → O(U⁻ × T × U)` is evaluation at the generic big-cell point. It is
injective because `O(G_D)` embeds in `O(U⁻ × T × U)`
(`ChevalleyDatum.ofConv_symm_genericBigCellPoint_injective`)
and `O(Ω_D)` is a localization of `O(G_D)`. For surjectivity, factor the universal matrix of
`Ω_D` as a block LDU product over `O(Ω_D)`. By uniqueness of block LDU factorizations, `φ` maps its
three factors to those of the generic point. The root coordinates are recovered integrally from the
entries of ordered products of root subgroup elements
(`ChevalleyDatum.parameters_mem_of_list_prod_rootSubgroupPoints_mem`), so they lie in the image of
`φ`. The middle factor is a unit, so the values of the coordinate weights at the generic torus point
are images of units of `O(Ω_D)`. The coordinate weights span the character lattice, so the torus
coordinates are images of units too. Hence `φ` is surjective. This part of the argument,
`ChevalleyDatum.surjective_of_map_eq_rootProd_mul_diagonal_mul_rootProd`, is stated for a split
torus of any rank acting diagonally on the weight basis, so that it also applies to reductive groups
with a larger torus.

## Main results

* `ChevalleyDatum.surjective_of_map_eq_rootProd_mul_diagonal_mul_rootProd`: the coordinates of
  `U⁻ × T × U` are recovered integrally from the matrix of the generic point.
* `ChevalleyDatum.bigCellParametrization_bijective`: the parametrization of the integral big cell
  is bijective.
* `ChevalleyDatum.bigCellParametrizationInv`: the inverse of the parametrization, mapping the
  coordinates of `U⁻ × T × U` to regular functions on `Ω_D`.
* `ChevalleyDatum.bigCellParametrizationEquiv`: the parametrization as a ring isomorphism
  `O(Ω_D) ≃ O(U⁻ × T × U)`.
* `ChevalleyDatum.isIso_specMap_bigCellParametrization`: multiplication `U⁻ × T × U → Ω_D` is an
  isomorphism of schemes over `ℤ`.
* `ChevalleyDatum.mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp`: over every
  commutative ring, a point lies in the big cell exactly when its leading weight-block minors are
  units.
* `ChevalleyDatum.mem_range_bigCellMul_iff_isUnit_leadingBlockMinorProduct`: equivalently, when the
  product of these minors is a unit.
* `ChevalleyDatum.mem_range_bigCellMul_iff_isUnit_evalRingHom`: equivalently, the equation of the
  complement of `Ω_D` is a unit at the point.
* `ChevalleyDatum.bigCellMulEquiv`: over every commutative ring, multiplication is a bijection from
  `U⁻(A) × T(A) × U(A)` onto these points, so the factorization is unique.
* `ChevalleyDatum.map_mem_range_bigCellMul_iff_of_isLocalHom`: a local homomorphism of
  commutative rings detects whether a point lies in the big cell.
* `ChevalleyDatum.mem_borelSubgroup_iff_blockTriangular`: over every commutative ring, `B(A)` is
  the group of block upper triangular points.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part II, 1.9.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

local notation "ρ" => orderedWeightBlockEquiv (t.weightDegree ht) D.weight

/-- The parametrization of the integral big cell is injective. -/
theorem bigCellParametrization_injective : Function.Injective D.bigCellParametrization := by
  refine IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers (D.blockBigCellDenominator ρ)) _ D.bigCellParametrization.toRingHom
    fun a ha => ?_
  have ha' : a = 0 := by
    apply D.ofConv_symm_genericBigCellPoint_injective
    rw [map_zero, ← bigCellParametrization_comp_toAlgHom]
    exact ha
  rw [ha', map_zero]

section Recognition

variable {κ : Type} [Fintype κ] {B : Type*} [CommRing B] {φ : B →+* t.BigCellCoordinateRing κ}

/-- If a matrix over `B` maps under `φ` to an ordered product of root subgroup points at the root
coordinates, then those root coordinates lie in the image of `φ`. -/
private theorem bigCellRootCoordinate_mem_range_of_map_eq_rootProd
    {l : List (Fin t.numRoots)} (hl : l.Nodup) (degree : (Fin t.rank → ℤ) →+ ℚ)
    (hdegree : ∀ γ ∈ l, 0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    {N : Matrix (Fin D.dim) (Fin D.dim) B}
    (hN : N.map φ = ((D.rootProd l _ fun γ => t.bigCellRootCoordinate γ κ).val :
      Matrix (Fin D.dim) (Fin D.dim) (t.BigCellCoordinateRing κ)))
    {γ : Fin t.numRoots} (hγ : γ ∈ l) :
    t.bigCellRootCoordinate γ κ ∈ φ.range := by
  -- The parameter lemma uses the canonical `ℤ`-algebra structure, so the image is a subring.
  refine mem_subalgebraOfSubring.mp
    (D.parameters_mem_of_list_prod_rootSubgroupPoints_mem hl degree hdegree
      (subalgebraOfSubring φ.range) (fun γ => t.bigCellRootCoordinate γ κ) (fun r s => ?_) γ hγ)
  have h := congrFun (congrFun hN r) s
  simp only [rootProd_def, Matrix.map_apply, Subgroup.val_list_prod, List.map_map] at h
  refine ⟨N r s, h.trans ?_⟩
  rw [← Units.coeHom_apply, map_list_prod, List.map_map]
  simp only [Function.comp_def, Units.coeHom_apply]

/-- If `φ` is injective and an invertible matrix over `B` maps under `φ` to the generic point of a
split torus whose weights `wt` span the character lattice, then the torus coordinates are images of
units under `φ`. -/
private theorem exists_units_map_eq_bigCellTorusCoordinate (hφ : Function.Injective φ)
    {wt : Fin D.dim → κ → ℤ} (hwt : Submodule.span ℤ (Set.range wt) = ⊤)
    {M : Matrix (Fin D.dim) (Fin D.dim) B} (hdet : IsUnit M.det)
    (hM : M.map φ = Matrix.diagonal fun j =>
      (torusCharacter t.bigCellTorusCoordinate (wt j) : t.BigCellCoordinateRing κ)) (i : κ) :
    ∃ τ : Bˣ, Units.map (φ : B →* t.BigCellCoordinateRing κ) τ = t.bigCellTorusCoordinate i := by
  -- The diagonal entries of `M` and of its inverse are the weight characters.
  have hweight (a : Fin D.dim) : torusCharacter t.bigCellTorusCoordinate (wt a) ∈
      (Units.map (φ : B →* t.BigCellCoordinateRing κ)).range := by
    have hinv := congrArg (fun N => N.map φ) (Matrix.mul_nonsing_inv M hdet)
    simp only [Matrix.map_mul, hM, Matrix.map_one _ (map_zero _) (map_one _)] at hinv
    have haa := congrFun (congrFun hinv a) a
    rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at haa
    exact exists_units_map_eq_of_mem_range hφ
      ⟨M a a, by
        have h := congrFun (congrFun hM a) a
        rwa [Matrix.map_apply, Matrix.diagonal_apply_eq] at h⟩
      ⟨M⁻¹ a a, (Units.inv_eq_of_mul_eq_one_right haa).symm⟩
  exact MonoidHom.mem_range.mp (apply_mem_of_span_eq_top_of_torusCharacter_mem hwt hweight i)

/-- **The coordinates of the big cell are recovered from its matrix.** Let a split torus act
diagonally on the weight basis through weights `wt` spanning its character lattice. Suppose that
a matrix over `B` with unit leading weight-block minors maps under `φ : B → O(U⁻ × T × U)` to the
generic product `v * t * u`. Then `φ` is surjective: every root and torus coordinate is the image of
an element of `B`. -/
theorem surjective_of_map_eq_rootProd_mul_diagonal_mul_rootProd
    {wt : Fin D.dim → κ → ℤ} (hwt : Submodule.span ℤ (Set.range wt) = ⊤)
    {N : Matrix (Fin D.dim) (Fin D.dim) B}
    (hminor : ∀ i, IsUnit (N.toBlock
      (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤
        orderedWeightBlock (t.weightDegree ht) D.weight i)
      (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤
        orderedWeightBlock (t.weightDegree ht) D.weight i)).det)
    (hN : N.map φ =
      (((D.rootProd (t.negRootList ht) _ fun γ => t.bigCellRootCoordinate γ κ).val *
        Matrix.GeneralLinearGroup.diagonal
          (fun j => torusCharacter t.bigCellTorusCoordinate (wt j)) *
        (D.rootProd (t.posRootList ht) _ fun γ => t.bigCellRootCoordinate γ κ).val :
          Matrix.GeneralLinearGroup (Fin D.dim) (t.BigCellCoordinateRing κ)) :
            Matrix (Fin D.dim) (Fin D.dim) (t.BigCellCoordinateRing κ))) :
    Function.Surjective φ := by
  obtain ⟨L, M, U, hL, hM, hM', hU, hdet, rfl⟩ := (Matrix.exists_blockLDU_iff _).mp hminor
  rw [Matrix.map_mul, Matrix.map_mul] at hN
  obtain ⟨hL', hM₂, hU'⟩ := D.eq_of_negativePoints_mul_diagonal_mul_positivePoints_eq
    (D.rootProd_mem_negativePoints _ _) (D.rootProd_mem_positivePoints _ _) _
    (hL.map _) (hM.map _) (hM'.map _) (hU.map _) hN.symm
  rw [Matrix.GeneralLinearGroup.coe_diagonal_apply] at hM₂
  have hroot (γ : Fin t.numRoots) : t.bigCellRootCoordinate γ κ ∈ φ.range := by
    rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ with
      hγ | hγ
    · exact D.bigCellRootCoordinate_mem_range_of_map_eq_rootProd nodup_posRootList
        (t.weightDegree ht) (fun γ hγ => t.weightDegree_root_pos ht (mem_posRootList.mp hγ))
        hU'.symm (mem_posRootList.mpr hγ)
    · exact D.bigCellRootCoordinate_mem_range_of_map_eq_rootProd nodup_negRootList
        (-t.weightDegree ht)
        (fun γ hγ => neg_pos.mpr (t.weightDegree_root_neg ht (mem_negRootList.mp hγ)))
        hL'.symm (mem_negRootList.mpr hγ)
  -- Lift the coordinates to the image of `φ`, in which the torus coordinates are units.
  choose s hs using D.exists_units_map_eq_bigCellTorusCoordinate (φ := φ.range.subtype)
    Subtype.val_injective hwt (M := M.map φ.rangeRestrict)
    (by simpa only [RingHom.map_det, RingHom.mapMatrix_apply] using hdet.map φ.rangeRestrict)
    (by
      ext i j
      simpa only [Matrix.map_apply, Subring.subtype_apply, RingHom.coe_rangeRestrict] using
        congrFun (congrFun hM₂.symm i) j)
  have hid : φ.range.subtype.comp (bigCellCoordinateRingLift (fun γ => ⟨_, hroot γ⟩) s) =
      RingHom.id _ :=
    BigCellCoordinateRing.ringHom_ext (fun γ => by simp) fun i => by
      simpa using congrArg Units.val (hs i)
  refine RingHom.range_eq_top.mp (eq_top_iff.mpr fun y _ => ?_)
  rw [← RingHom.id_apply y, ← hid, RingHom.comp_apply, Subring.subtype_apply]
  exact SetLike.coe_mem _

end Recognition

/-- The parametrization of the integral big cell is surjective. -/
theorem bigCellParametrization_surjective : Function.Surjective D.bigCellParametrization := by
  refine D.surjective_of_map_eq_rootProd_mul_diagonal_mul_rootProd
    (φ := D.bigCellParametrization.toRingHom) (N := D.blockBigCellMatrix ρ)
    D.span_range_coordinateWeight_eq_top
    (by simpa only [orderedWeightBlock_def] using
      D.isUnit_det_toSquareBlockProp_blockBigCellMatrix ρ)
    ?_
  have hmatrix := D.map_blockBigCellMatrix ρ D.bigCellParametrization
  rw [blockBigCellPointsEquiv_bigCellParametrization, genericBigCellPoint_def] at hmatrix
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subgroup.coe_mul, coe_torusPoints,
    kostantTorusMatrix_apply] using hmatrix

/-- **The integral big cell.** The parametrization of the open of a Chevalley group scheme where
the leading weight-block minors are units by the ordered product `U⁻ × T × U` is bijective. -/
theorem bigCellParametrization_bijective : Function.Bijective D.bigCellParametrization :=
  ⟨D.bigCellParametrization_injective, D.bigCellParametrization_surjective⟩

/-- The parametrization of the integral big cell as an isomorphism of coordinate rings
`O(Ω_D) ≃ O(U⁻ × T × U)`, with inverse `ChevalleyDatum.bigCellParametrizationInv`. It is stated as a
ring isomorphism because `AlgEquiv` takes the `ℤ`-action from `SMul` rather than `Algebra`, and the
two actions on these localizations are not definitionally equal through their unexposed instances;
every ring isomorphism is `ℤ`-linear (`RingEquiv.toIntAlgEquiv`). -/
noncomputable def bigCellParametrizationEquiv :
    D.BlockBigCellCoordinateAlgebra ρ ≃+* t.BigCellCoordinateRing :=
  RingEquiv.ofBijective D.bigCellParametrization D.bigCellParametrization_bijective

/-- The isomorphism acts as the parametrization. -/
@[simp↓]
theorem bigCellParametrizationEquiv_apply (x : D.BlockBigCellCoordinateAlgebra ρ) :
    D.bigCellParametrizationEquiv x = D.bigCellParametrization x := by
  rw [bigCellParametrizationEquiv, RingEquiv.ofBijective_apply]

/-- The inverse of the parametrization of the integral big cell: the regular functions on the
open `Ω_D` with the values of the root and torus coordinates of `U⁻ × T × U`. -/
noncomputable def bigCellParametrizationInv :
    t.BigCellCoordinateRing →ₐ[ℤ] D.BlockBigCellCoordinateAlgebra ρ :=
  D.bigCellParametrizationEquiv.symm.toRingHom.toIntAlgHom'

/-- The inverse isomorphism acts as the inverse of the parametrization. -/
@[simp↓]
theorem bigCellParametrizationEquiv_symm_apply (y : t.BigCellCoordinateRing) :
    D.bigCellParametrizationEquiv.symm y = D.bigCellParametrizationInv y := by
  rw [bigCellParametrizationInv, RingHom.toIntAlgHom'_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]

/-- The parametrization undoes its inverse. -/
@[simp↓]
theorem bigCellParametrization_bigCellParametrizationInv (y : t.BigCellCoordinateRing) :
    D.bigCellParametrization (D.bigCellParametrizationInv y) = y := by
  rw [← bigCellParametrizationEquiv_symm_apply, ← bigCellParametrizationEquiv_apply,
    RingEquiv.apply_symm_apply]

/-- The inverse is a right inverse of the parametrization. -/
@[simp]
theorem bigCellParametrization_comp_bigCellParametrizationInv :
    D.bigCellParametrization.comp D.bigCellParametrizationInv = AlgHom.id ℤ _ :=
  AlgHom.ext D.bigCellParametrization_bigCellParametrizationInv

/-- The inverse undoes the parametrization. -/
@[simp↓]
theorem bigCellParametrizationInv_bigCellParametrization (x : D.BlockBigCellCoordinateAlgebra ρ) :
    D.bigCellParametrizationInv (D.bigCellParametrization x) = x :=
  D.bigCellParametrization_injective (D.bigCellParametrization_bigCellParametrizationInv _)

/-- The inverse is a left inverse of the parametrization. -/
@[simp]
theorem bigCellParametrizationInv_comp_bigCellParametrization :
    D.bigCellParametrizationInv.comp D.bigCellParametrization = AlgHom.id ℤ _ :=
  AlgHom.ext D.bigCellParametrizationInv_bigCellParametrization

/-- **The integral big cell.** Multiplication `U⁻ × T × U → Ω_D` is an isomorphism of schemes over
`ℤ`. -/
instance isIso_specMap_bigCellParametrization :
    IsIso (Spec.map (CommRingCat.ofHom D.bigCellParametrization.toRingHom)) := by
  have := (ConcreteCategory.isIso_iff_bijective
    (CommRingCat.ofHom D.bigCellParametrization.toRingHom)).mpr D.bigCellParametrization_bijective
  infer_instance

/-- **The big cell over a commutative ring.** Over every commutative ring, a point of a Chevalley
group is a product `v * t * u` with `v ∈ U⁻(A)`, `t ∈ T(A)` and `u ∈ U(A)` exactly when every
leading principal minor at a boundary between the weight blocks, ordered by decreasing height, is a
unit. -/
theorem mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp {A : Type*} [CommRing A]
    {g : D.points A} :
    g ∈ Set.range (D.bigCellMul A) ↔
      ∀ a : Fin (Nat.card (Set.range D.weight)),
        IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A).toBlock
            (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
            (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det := by
  refine ⟨fun h => D.isUnit_det_toSquareBlockProp_of_mem_range_bigCellMul h, fun hminor => ?_⟩
  have hg : ∀ i, IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).toBlock
        (fun j => ρ ⟨D.weight j, Set.mem_range_self j⟩ ≤ ρ ⟨D.weight i, Set.mem_range_self i⟩)
        (fun j => ρ ⟨D.weight j, Set.mem_range_self j⟩ ≤
          ρ ⟨D.weight i, Set.mem_range_self i⟩)).det := by
    simpa only [orderedWeightBlockEquiv_apply] using fun i => hminor _
  set f := (D.blockBigCellPointsEquiv ρ).symm ⟨g, hg⟩
  have hcomp : (f.comp D.bigCellParametrizationInv).comp D.bigCellParametrization = f := by
    rw [AlgHom.comp_assoc, bigCellParametrizationInv_comp_bigCellParametrization, AlgHom.comp_id]
  have hf := (D.existsUnique_comp_bigCellParametrization_iff f).mp
    ⟨_, hcomp, fun _ h => D.comp_bigCellParametrization_injective (h.trans hcomp.symm)⟩
  rwa [Equiv.apply_symm_apply] at hf

/-- Over every commutative ring, a point of a Chevalley group lies in the big cell exactly when the
product of its leading weight-block minors is a unit. -/
theorem mem_range_bigCellMul_iff_isUnit_leadingBlockMinorProduct {A : Type*} [CommRing A]
    {g : D.points A} :
    g ∈ Set.range (D.bigCellMul A) ↔
      IsUnit (Matrix.leadingBlockMinorProduct (orderedWeightBlock (t.weightDegree ht) D.weight)
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) := by
  rw [Matrix.isUnit_leadingBlockMinorProduct_iff,
    mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp,
    (orderedWeightBlock_surjective (t.weightDegree ht) D.weight).forall]

/-- A point lies in the big cell exactly when the equation of the complement of the weight-block
open is a unit at the point. -/
theorem mem_range_bigCellMul_iff_isUnit_evalRingHom {A : Type*} [CommRing A] {g : D.points A} :
    g ∈ Set.range (D.bigCellMul A) ↔
      IsUnit ((D.pointsPresentation A).evalRingHom g (D.blockBigCellDenominator ρ)) := by
  rw [mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp, map_blockBigCellDenominator,
    map_evalRingHom_coordinateMatrix, Matrix.isUnit_leadingBlockMinorProduct_iff]
  simp only [orderedWeightBlockEquiv_apply]
  exact (orderedWeightBlock_surjective (t.weightDegree ht) D.weight).forall

/-- **The points of the big cell.** Over every commutative ring, multiplication is a bijection from
`U⁻(A) × T(A) × U(A)` onto the points with unit leading weight-block minors. -/
noncomputable def bigCellMulEquiv (A : Type*) [CommRing A] :
    D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A) ≃
      {g : D.points A // ∀ a : Fin (Nat.card (Set.range D.weight)),
        IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A).toBlock
            (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
            (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det} :=
  (Equiv.ofInjective _ (D.bigCellMul_injective A)).trans
    (Equiv.subtypeEquivRight fun _ =>
      D.mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp)

/-- The bijection onto the points of the big cell is multiplication of the three factors. -/
-- Rewrite before simp normalizes the cardinality in the codomain.
@[simp↓]
theorem coe_bigCellMulEquiv_apply {A : Type*} [CommRing A]
    (x : D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A)) :
    (D.bigCellMulEquiv A x : D.points A) = D.bigCellMul A x :=
  (rfl)

/-- The factors of a point of the big cell given by the inverse bijection multiply to the point. -/
-- Rewrite before simp normalizes the cardinality in the domain of the inverse.
@[simp↓]
theorem bigCellMul_bigCellMulEquiv_symm {A : Type*} [CommRing A]
    (g : {g : D.points A // ∀ a : Fin (Nat.card (Set.range D.weight)),
      IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A).toBlock
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det}) :
    D.bigCellMul A ((D.bigCellMulEquiv A).symm g) = g := by
  rw [← coe_bigCellMulEquiv_apply, Equiv.apply_symm_apply]

/-- A local homomorphism `f` of commutative rings detects the big cell: a point lies in the big cell
exactly when its image under `f` does. This applies to field extensions and to faithfully flat
algebras. -/
theorem map_mem_range_bigCellMul_iff_of_isLocalHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) [IsLocalHom f] {g : D.points A} :
    (D.pointsPresentation A).map (D.pointsPresentation B) f g ∈ Set.range (D.bigCellMul B) ↔
      g ∈ Set.range (D.bigCellMul A) := by
  rw [mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp,
    mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp,
    GeneralLinear.IntegralPointsPresentation.coe_map]
  refine forall_congr' fun a ↦ ?_
  rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.det_map_toSquareBlockProp, isUnit_map_iff]

variable {D} in
/-- **The Borel-type subgroup is the group of block upper triangular points**, for the weight blocks
ordered by decreasing height, over every commutative ring. -/
theorem mem_borelSubgroup_iff_blockTriangular {A : Type*} [CommRing A] {g : D.points A} :
    g ∈ D.borelSubgroup A ↔
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular
          (orderedWeightBlock (t.weightDegree ht) D.weight) := by
  refine ⟨D.blockTriangular_of_mem_borelSubgroup A, fun h => ?_⟩
  obtain ⟨⟨v, s, u⟩, hg⟩ := D.mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp.mpr
    fun a => h.isUnit_det_toSquareBlockProp (Matrix.isUnits_det_units _)
      (p := fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
      fun _ _ hji hi => hji.trans hi
  rw [bigCellMul_apply, mul_assoc] at hg
  have hb : D.torusPoints A s * (u : D.points A) ∈ D.borelSubgroup A :=
    mul_mem (D.range_torusPoints_le_borelSubgroup A ⟨s, rfl⟩)
      (D.positivePoints_le_borelSubgroup A u.property)
  -- The lower unitriangular factor `v` is block upper triangular too, so it is the identity.
  have hv' : (v : D.points A) = g * (D.torusPoints A s * (u : D.points A))⁻¹ :=
    eq_mul_inv_of_mul_eq hg
  have hvtri := h.mul (D.blockTriangular_of_mem_borelSubgroup A (inv_mem hb))
  rw [← Units.val_mul, ← Subgroup.coe_mul, ← hv'] at hvtri
  have hv : (v : D.points A) = 1 := by
    refine Subtype.ext <| Units.ext ?_
    rw [Subgroup.coe_one, Units.val_one]
    simpa only [Matrix.mul_one] using Matrix.mul_eq_of_blockUnitriangular_toDual
      (D.blockUnitriangular_toDual_of_mem_negativePoints A v.property)
      Matrix.blockTriangular_one Matrix.blockTriangular_one (by rwa [Matrix.mul_one])
  rwa [← hg, hv, one_mul]

end TauCeti.DynkinType.ChevalleyDatum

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
coordinates are images of units too. These preimages define an inverse of `φ`.

## Main results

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

/-- The block LDU factors of the universal matrix of the integral open specialize under the
parametrization to the three factors of the generic big-cell point. -/
private theorem exists_map_bigCellParametrization_eq {v u : D.points t.BigCellCoordinateRing}
    (hv : v ∈ D.negativePoints _) (hu : u ∈ D.positivePoints _)
    (h : D.genericBigCellPoint = v * D.torusPoints _ t.bigCellTorusCoordinate * u) :
    ∃ L M U : Matrix (Fin D.dim) (Fin D.dim) (D.BlockBigCellCoordinateAlgebra ρ), IsUnit M.det ∧
      L.map D.bigCellParametrization =
        ((v : Matrix.GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing) :
          Matrix (Fin D.dim) (Fin D.dim) t.BigCellCoordinateRing) ∧
      M.map D.bigCellParametrization =
        ((D.torusPoints t.BigCellCoordinateRing t.bigCellTorusCoordinate :
          Matrix.GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing) :
            Matrix (Fin D.dim) (Fin D.dim) t.BigCellCoordinateRing) ∧
      U.map D.bigCellParametrization =
        ((u : Matrix.GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing) :
          Matrix (Fin D.dim) (Fin D.dim) t.BigCellCoordinateRing) := by
  let b := orderedWeightBlock (t.weightDegree ht) D.weight
  have hminor : ∀ i, IsUnit ((D.blockBigCellMatrix ρ).toBlock (fun j => b j ≤ b i)
      (fun j => b j ≤ b i)).det := by
    simpa only [b, orderedWeightBlock_def] using D.isUnit_det_toSquareBlockProp_blockBigCellMatrix ρ
  obtain ⟨L, M, U, hL, hM, hM', hU, hdet, heq⟩ := (Matrix.exists_blockLDU_iff _).mp hminor
  have hmap : ((D.genericBigCellPoint :
      Matrix.GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing) :
        Matrix (Fin D.dim) (Fin D.dim) t.BigCellCoordinateRing) =
        L.map D.bigCellParametrization * M.map D.bigCellParametrization *
          U.map D.bigCellParametrization := by
    rw [← blockBigCellPointsEquiv_bigCellParametrization, ← map_blockBigCellMatrix, heq,
      ← AlgHom.mapMatrix_apply, map_mul, map_mul]
    simp only [AlgHom.mapMatrix_apply]
  rw [h] at hmap
  simp only [Subgroup.coe_mul, Units.val_mul] at hmap
  obtain ⟨hL', hM₂, hU'⟩ := Matrix.eq_of_blockLDU_eq
    (D.blockUnitriangular_toDual_of_mem_negativePoints _ hv)
    (D.blockTriangular_torusPoints _ b _) (D.blockTriangular_torusPoints _ (OrderDual.toDual ∘ b) _)
    (D.blockUnitriangular_of_mem_positivePoints _ hu) (hL.map _) (hM.map _) (hM'.map _)
    (hU.map _) ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)) hmap
  exact ⟨L, M, U, hdet, hL'.symm, hM₂.symm, hU'.symm⟩

/-- If a matrix over the integral open maps under the parametrization to an ordered product of
root subgroup points at the root coordinates, then those root coordinates are regular functions on
the integral open. -/
private theorem bigCellRootCoordinate_mem_range_of_map_eq_list_prod
    {l : List (Fin t.numRoots)} (hl : l.Nodup) (degree : (Fin t.rank → ℤ) →+ ℚ)
    (hdegree : ∀ γ ∈ l, 0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    {N : Matrix (Fin D.dim) (Fin D.dim) (D.BlockBigCellCoordinateAlgebra ρ)}
    (hN : N.map D.bigCellParametrization =
      ((((l.map fun γ => D.rootSubgroupPoints γ _
        (Multiplicative.ofAdd (t.bigCellRootCoordinate γ))).prod : D.points _) :
          Matrix.GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing) :
            Matrix (Fin D.dim) (Fin D.dim) t.BigCellCoordinateRing))
    {γ : Fin t.numRoots} (hγ : γ ∈ l) :
    t.bigCellRootCoordinate γ ∈ Set.range D.bigCellParametrization := by
  -- The parameter lemma uses the canonical `ℤ`-algebra structure, so the image is a subring.
  let S := subalgebraOfSubring
    (D.bigCellParametrization : D.BlockBigCellCoordinateAlgebra ρ →+* t.BigCellCoordinateRing).range
  refine RingHom.mem_range.mp (mem_subalgebraOfSubring.mp
    (D.parameters_mem_of_list_prod_rootSubgroupPoints_mem hl degree hdegree S _
      (fun r s => ?_) γ hγ))
  have h := congrFun (congrFun hN r) s
  simp only [Matrix.map_apply, Subgroup.val_list_prod, List.map_map] at h
  refine ⟨N r s, h.trans ?_⟩
  rw [← Units.coeHom_apply, map_list_prod, List.map_map]
  simp only [Function.comp_def, Units.coeHom_apply]

/-- Every root coordinate of `U⁻ × T × U` is a regular function on the integral open. -/
private theorem bigCellRootCoordinate_mem_range_bigCellParametrization (γ : Fin t.numRoots) :
    t.bigCellRootCoordinate γ ∈ Set.range D.bigCellParametrization := by
  -- The universe only enters the discarded clause on specializations.
  obtain ⟨lₙ, lₚ, hlₙ, hmemₙ, hlₚ, hmemₚ, hgen, -⟩ :=
    exists_list_prod_eq_genericBigCellPoint.{0} D
  obtain ⟨L, -, U, -, hL, -, hU⟩ := D.exists_map_bigCellParametrization_eq
    ((D.negativePoints _).list_prod_mem (List.forall_mem_map.mpr fun γ hγ =>
      D.rootSubgroupPoints_mem_negativePoints _ ((hmemₙ γ).mp hγ) _))
    ((D.positivePoints _).list_prod_mem (List.forall_mem_map.mpr fun γ hγ =>
      D.rootSubgroupPoints_mem_positivePoints _ ((hmemₚ γ).mp hγ) _)) hgen
  rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ with hγ | hγ
  · exact D.bigCellRootCoordinate_mem_range_of_map_eq_list_prod hlₚ (t.weightDegree ht)
      (fun γ hγ => t.weightDegree_root_pos ht ((hmemₚ γ).mp hγ)) hU ((hmemₚ γ).mpr hγ)
  · exact D.bigCellRootCoordinate_mem_range_of_map_eq_list_prod hlₙ (-t.weightDegree ht)
      (fun γ hγ => neg_pos.mpr (t.weightDegree_root_neg ht ((hmemₙ γ).mp hγ))) hL
      ((hmemₙ γ).mpr hγ)

/-- Every torus coordinate of `U⁻ × T × U` is the image of a unit on the integral open. -/
private theorem exists_units_map_bigCellParametrization_eq (i : Fin t.rank) :
    ∃ τ : (D.BlockBigCellCoordinateAlgebra ρ)ˣ,
      Units.map (D.bigCellParametrization :
        D.BlockBigCellCoordinateAlgebra ρ →* t.BigCellCoordinateRing) τ =
        t.bigCellTorusCoordinate i := by
  obtain ⟨v, u, hgen⟩ := D.exists_genericBigCellPoint_eq_bigCellMul
  obtain ⟨-, M, -, hdet, -, hM, -⟩ :=
    D.exists_map_bigCellParametrization_eq v.property u.property (by rw [hgen, bigCellMul_apply])
  set s := t.bigCellTorusCoordinate
  set H := (Units.map (D.bigCellParametrization :
    D.BlockBigCellCoordinateAlgebra ρ →* t.BigCellCoordinateRing)).range
  rw [coe_torusPoints, kostantTorusMatrix_apply,
    Matrix.GeneralLinearGroup.coe_diagonal_apply] at hM
  -- The diagonal entries of the middle factor and of its inverse are the weight characters.
  have hweight (a : Fin D.dim) : torusCharacter s (D.coordinateWeight a) ∈ H := by
    have hinv := congrArg (fun N => N.map D.bigCellParametrization)
      (Matrix.mul_nonsing_inv M hdet)
    simp only [Matrix.map_mul, hM, Matrix.map_one _ (map_zero _) (map_one _)] at hinv
    have haa := congrFun (congrFun hinv a) a
    rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at haa
    exact exists_units_map_eq_of_mem_range D.bigCellParametrization_injective
      ⟨M a a, by
        have h := congrFun (congrFun hM a) a
        rwa [Matrix.map_apply, Matrix.diagonal_apply_eq] at h⟩
      ⟨M⁻¹ a a, (Units.inv_eq_of_mul_eq_one_right haa).symm⟩
  exact MonoidHom.mem_range.mp (apply_mem_of_span_eq_top_of_torusCharacter_mem
    D.span_range_coordinateWeight_eq_top hweight i)

/-- The inverse of the parametrization of the integral big cell: the regular functions on the
open `Ω_D` with the values of the root and torus coordinates of `U⁻ × T × U`. -/
noncomputable def bigCellParametrizationInv :
    t.BigCellCoordinateRing →ₐ[ℤ] D.BlockBigCellCoordinateAlgebra ρ :=
  (bigCellCoordinateRingLift
    (fun γ => (D.bigCellRootCoordinate_mem_range_bigCellParametrization γ).choose)
    fun i => (D.exists_units_map_bigCellParametrization_eq i).choose).toIntAlgHom'

/-- The inverse is a right inverse of the parametrization. -/
@[simp]
theorem bigCellParametrization_comp_bigCellParametrizationInv :
    D.bigCellParametrization.comp D.bigCellParametrizationInv = AlgHom.id ℤ _ := by
  apply AlgHom.toRingHom_injective
  refine BigCellCoordinateRing.ringHom_ext (fun γ => ?_) fun i => ?_
  · simp only [RingHom.coe_coe, AlgHom.comp_apply, AlgHom.id_apply]
    rw [bigCellParametrizationInv, RingHom.toIntAlgHom'_apply,
      bigCellCoordinateRingLift_bigCellRootCoordinate]
    exact (D.bigCellRootCoordinate_mem_range_bigCellParametrization γ).choose_spec
  · simp only [RingHom.coe_coe, AlgHom.comp_apply, AlgHom.id_apply]
    rw [bigCellParametrizationInv, RingHom.toIntAlgHom'_apply,
      bigCellCoordinateRingLift_bigCellTorusCoordinate]
    have h := congrArg Units.val (D.exists_units_map_bigCellParametrization_eq i).choose_spec
    rw [Units.coe_map] at h
    exact h

/-- The parametrization undoes its inverse. -/
@[simp↓]
theorem bigCellParametrization_bigCellParametrizationInv (y : t.BigCellCoordinateRing) :
    D.bigCellParametrization (D.bigCellParametrizationInv y) = y :=
  AlgHom.congr_fun D.bigCellParametrization_comp_bigCellParametrizationInv y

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

/-- The parametrization of the integral big cell as an isomorphism of coordinate rings
`O(Ω_D) ≃ O(U⁻ × T × U)`, with inverse `ChevalleyDatum.bigCellParametrizationInv`. It is stated as a
ring isomorphism because `AlgEquiv` takes the `ℤ`-action from `SMul` rather than `Algebra`, and the
two actions on these localizations are not definitionally equal through their unexposed instances;
every ring isomorphism is `ℤ`-linear (`RingEquiv.toIntAlgEquiv`). -/
noncomputable def bigCellParametrizationEquiv :
    D.BlockBigCellCoordinateAlgebra ρ ≃+* t.BigCellCoordinateRing :=
  RingEquiv.ofRingHom D.bigCellParametrization D.bigCellParametrizationInv
    (by rw [← AlgHom.comp_toRingHom, bigCellParametrization_comp_bigCellParametrizationInv,
      AlgHom.id_toRingHom])
    (by rw [← AlgHom.comp_toRingHom, bigCellParametrizationInv_comp_bigCellParametrization,
      AlgHom.id_toRingHom])

/-- The isomorphism acts as the parametrization. -/
@[simp↓]
theorem bigCellParametrizationEquiv_apply (x : D.BlockBigCellCoordinateAlgebra ρ) :
    D.bigCellParametrizationEquiv x = D.bigCellParametrization x := by
  rw [bigCellParametrizationEquiv, RingEquiv.ofRingHom_apply, AlgHom.coe_toRingHom]

/-- The inverse isomorphism acts as the inverse of the parametrization. -/
@[simp↓]
theorem bigCellParametrizationEquiv_symm_apply (y : t.BigCellCoordinateRing) :
    D.bigCellParametrizationEquiv.symm y = D.bigCellParametrizationInv y := by
  rw [bigCellParametrizationEquiv, RingEquiv.ofRingHom_symm, RingEquiv.ofRingHom_apply,
    AlgHom.coe_toRingHom]

/-- **The integral big cell.** The parametrization of the open of a Chevalley group scheme where
the leading weight-block minors are units by the ordered product `U⁻ × T × U` is bijective. -/
theorem bigCellParametrization_bijective : Function.Bijective D.bigCellParametrization :=
  ⟨D.bigCellParametrization_injective, fun y =>
    ⟨D.bigCellParametrizationInv y, D.bigCellParametrization_bigCellParametrizationInv y⟩⟩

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
    g ∈ Set.range (D.bigCellMul A) ↔ IsUnit (D.evalRingHom g (D.blockBigCellDenominator ρ)) := by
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

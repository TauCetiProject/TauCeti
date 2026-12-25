/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Open
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import Mathlib.Algebra.Group.Submonoid.Units

/-!
# The integral big cell of a Chevalley group scheme

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`, and let `Ω` be the open subscheme
of `G_D` where the leading weight-block minors are units, with the weights ordered by decreasing
height. The ordered product of the negative root groups, the torus and the positive root groups
defines a morphism `U⁻ × T × U ⟶ Ω`, whose pullback on coordinate rings is
`ChevalleyDatum.bigCellParametrization`. We prove that it is an isomorphism over `ℤ`
(`ChevalleyDatum.isIso_specMap_bigCellParametrization`). As `Ω` is open in `G_D`
(`ChevalleyDatum.isOpenImmersion_blockBigCellι`), multiplication is an open immersion
`U⁻ × T × U ⟶ G_D`.

On points this says that over every commutative ring `A`, nonreduced rings included, a point of
`G_D` is a product `v * t * u` with `v ∈ U⁻(A)`, `t ∈ T(A)` and `u ∈ U(A)` exactly when its leading
weight-block minors are units
(`ChevalleyDatum.mem_range_bigCellMul_iff_forall_isUnit_det`), and then the factorization is unique
(`ChevalleyDatum.bigCellMulEquiv`). It is not assumed that the point lies in the subgroup generated
by the root subgroups and the torus.

The pullback is injective because the big cell is schematically dense in `G_D`
(`ChevalleyDatum.ker_genericBigCellPoint`). For surjectivity, the universal matrix over `Ω` has a
block `LDU` factorization, and by uniqueness of such factorizations its image under the pullback is
the factorization of the generic point into its negative, torus and positive factors. So the
entries of these three matrices, and of the inverse of the middle one, are values of the pullback.
The root coordinates are integral polynomials in the entries of the unipotent factors
(`ChevalleyDatum.parameters_mem_of_list_prod_rootSubgroupPoints_mem`), and the torus coordinates
are Laurent monomials in the diagonal entries of the middle factor, since the weights of `D` span
the character lattice of its torus.

The coordinate ring of the source and its generic point are those of
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 5, Theorem 7.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix Multiplicative TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

local notation "ρ" => orderedWeightBlockEquiv (t.weightDegree ht) D.weight

/-- Pullback of regular functions on the weight-block open by multiplication in
ordered root and torus coordinates. -/
noncomputable def bigCellParametrization :
    D.BlockBigCellCoordinateAlgebra ρ →ₐ[ℤ] t.BigCellCoordinateRing :=
  (D.blockBigCellPointsEquiv ρ).symm ⟨D.genericBigCellPoint, fun i => by
    obtain ⟨v, u, h⟩ := D.exists_genericBigCellPoint_eq_bigCellMul
    simpa only [orderedWeightBlock_def] using D.isUnit_det_toSquareBlockProp_of_mem_range_bigCellMul
      ⟨_, h.symm⟩ (orderedWeightBlock (t.weightDegree ht) D.weight i)⟩

/-- The generic value of the parametrization in the group. -/
@[simp↓]
theorem blockBigCellPointsEquiv_bigCellParametrization :
    (D.blockBigCellPointsEquiv ρ D.bigCellParametrization).val = D.genericBigCellPoint := by
  rw [bigCellParametrization, Equiv.apply_symm_apply]

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- Evaluation of the parametrization gives the corresponding ordered product. -/
@[simp↓]
theorem blockBigCellPointsEquiv_comp_bigCellParametrization
    (f : t.BigCellCoordinateRing →ₐ[ℤ] A) :
    (D.blockBigCellPointsEquiv ρ (f.comp D.bigCellParametrization)).val =
      (D.pointsPresentation _).map (D.pointsPresentation A) f.toRingHom D.genericBigCellPoint := by
  rw [blockBigCellPointsEquiv_comp, blockBigCellPointsEquiv_bigCellParametrization]

/-- A ring-valued point of the root and torus coordinates is determined by its composite
with the parametrization. -/
theorem comp_bigCellParametrization_injective :
    Function.Injective fun f : t.BigCellCoordinateRing →ₐ[ℤ] A =>
      f.comp D.bigCellParametrization := by
  intro f g h
  apply AlgHom.toRingHom_injective
  apply D.map_genericBigCellPoint_injective A
  simpa only [blockBigCellPointsEquiv_comp_bigCellParametrization, AlgHom.toRingHom_eq_coe] using
    congrArg (fun q => (D.blockBigCellPointsEquiv ρ q).val) h

/-- Cancellation of the parametrization on ring-valued points. -/
@[simp]
theorem comp_bigCellParametrization_inj {f g : t.BigCellCoordinateRing →ₐ[ℤ] A} :
    f.comp D.bigCellParametrization = g.comp D.bigCellParametrization ↔ f = g :=
  D.comp_bigCellParametrization_injective.eq_iff

/-- A point of the open lifts uniquely to root and torus coordinates exactly when
its underlying group element admits a negative-torus-positive factorization. -/
theorem existsUnique_comp_bigCellParametrization_iff
    (g : D.BlockBigCellCoordinateAlgebra ρ →ₐ[ℤ] A) :
    (∃! f : t.BigCellCoordinateRing →ₐ[ℤ] A, f.comp D.bigCellParametrization = g) ↔
      (D.blockBigCellPointsEquiv ρ g).val ∈ Set.range (D.bigCellMul A) := by
  rw [D.comp_bigCellParametrization_injective.existsUnique_iff_exists]
  constructor
  · rintro ⟨f, rfl⟩
    rw [blockBigCellPointsEquiv_comp_bigCellParametrization]
    exact D.map_genericBigCellPoint_mem_range_bigCellMul _
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := D.exists_map_genericBigCellPoint_eq_bigCellMul x
    refine ⟨(bigCellCoordinateRingLift a x.2.1).toIntAlgHom', ?_⟩
    apply (D.blockBigCellPointsEquiv ρ).injective
    apply Subtype.ext
    rw [blockBigCellPointsEquiv_comp_bigCellParametrization, AlgHom.toRingHom_eq_coe,
      RingHom.toIntAlgHom'_toRingHom]
    exact ha.trans hx

/-! ### The pullback is an isomorphism -/

/-- The pullback sends the universal matrix over the open to the matrix of the generic point. -/
private theorem map_blockBigCellMatrix_bigCellParametrization :
    (D.blockBigCellMatrix ρ).map D.bigCellParametrization =
      ((D.genericBigCellPoint : GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing) :
        Matrix (Fin D.dim) (Fin D.dim) t.BigCellCoordinateRing) := by
  rw [D.map_blockBigCellMatrix, D.blockBigCellPointsEquiv_bigCellParametrization]

/-- **The pullback of functions to the root and torus coordinates is injective**, because the big
cell is schematically dense in the group scheme. -/
theorem bigCellParametrization_injective : Function.Injective D.bigCellParametrization := by
  have hcoord (x : D.coordinateHopfAlgebra)
      (hx : D.bigCellParametrization (algebraMap _ (D.BlockBigCellCoordinateAlgebra ρ) x) = 0) :
      x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← D.ker_genericBigCellPoint, RingHom.mem_ker]
    refine (DFunLike.congr_fun (?_ : _ = (D.bigCellParametrization.comp
      (IsScalarTower.toAlgHom ℤ D.coordinateHopfAlgebra
        (D.BlockBigCellCoordinateAlgebra ρ))).comp (Ideal.Quotient.mkₐ ℤ _)) y).trans hx
    apply GeneralLinear.coordinateHopfAlgebra_algHom_ext
    intro i j
    rw [GeneralLinear.pointsMulEquiv_symm_apply, GeneralLinear.generalLinearToPoint_apply,
      ← D.map_blockBigCellMatrix_bigCellParametrization, Matrix.map_apply, blockBigCellMatrix_apply,
      coordinateMatrix_def, Matrix.map_apply, GeneralLinear.genericMatrix_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, x, h⟩ := IsLocalization.Away.surj (D.blockBigCellDenominator ρ) z
  have hx : x = 0 := hcoord x (by rw [← h, map_mul, hz, zero_mul])
  rw [hx, map_zero] at h
  exact ((IsLocalization.Away.algebraMap_isUnit (D.blockBigCellDenominator ρ)).pow n
    |>.mul_left_eq_zero).mp h

/-- The matrices of the negative, torus and positive factors of the generic big-cell point are the
images of the block `LDU` factors of the universal matrix over the open. -/
private theorem exists_map_eq_factors {v u : D.points t.BigCellCoordinateRing}
    (hv : v ∈ D.negativePoints _) (hu : u ∈ D.positivePoints _)
    {s : Fin t.rank → t.BigCellCoordinateRingˣ}
    (hg : D.genericBigCellPoint = v * D.torusPoints _ s * u) :
    ∃ L C U : Matrix (Fin D.dim) (Fin D.dim) (D.BlockBigCellCoordinateAlgebra ρ),
      IsUnit C.det ∧
      L.map D.bigCellParametrization =
        (v : GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing).val ∧
      C.map D.bigCellParametrization =
        (D.torusPoints _ s : GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing).val ∧
      U.map D.bigCellParametrization =
        (u : GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing).val := by
  obtain ⟨L, C, U, hL, hC, hC', hU, hdet, hM⟩ := (Matrix.exists_blockLDU_iff _).mp
    (D.isUnit_det_toSquareBlockProp_blockBigCellMatrix ρ)
  have hmap := congrArg (fun M => M.map D.bigCellParametrization) hM
  simp only [D.map_blockBigCellMatrix_bigCellParametrization, hg, Matrix.map_mul,
    Subgroup.coe_mul, Units.val_mul] at hmap
  have hb : (fun j => ρ ⟨D.weight j, Set.mem_range_self j⟩) =
      orderedWeightBlock (t.weightDegree ht) D.weight :=
    funext fun j => orderedWeightBlockEquiv_apply (t.weightDegree ht) D.weight j
  rw [hb] at hL hC hC' hU
  obtain ⟨h₁, h₂, h₃⟩ := Matrix.eq_of_blockLDU_eq
    (D.blockUnitriangular_toDual_of_mem_negativePoints _ hv)
    (D.blockTriangular_torusPoints _ _ s) (D.blockTriangular_torusPoints _ _ s)
    (D.blockUnitriangular_of_mem_positivePoints _ hu)
    (hL.map D.bigCellParametrization) (hC.map D.bigCellParametrization)
    (hC'.map D.bigCellParametrization) (hU.map D.bigCellParametrization)
    (Matrix.isUnits_det_units _) hmap
  exact ⟨L, C, U, hdet, h₁.symm, h₂.symm, h₃.symm⟩

/-- If the diagonal entries of a torus point and of its inverse lie in a submonoid `S`, its
parameters are units of `S`, because the weights of `D` span the character lattice. -/
private theorem torusParameter_mem {A : Type*} [CommRing A] {S : Submonoid A}
    {s : Fin t.rank → Aˣ}
    (hs : ∀ j, (D.torusPoints A s : GeneralLinearGroup (Fin D.dim) A).val j j ∈ S)
    (hs' : ∀ j, (D.torusPoints A s⁻¹ : GeneralLinearGroup (Fin D.dim) A).val j j ∈ S)
    (i : Fin t.rank) : s i ∈ S.units := by
  have hχ (j : Fin D.dim) : torusCharacter s (D.coordinateWeight j) ∈ S.units := by
    refine ⟨?_, ?_⟩
    · have h := hs j
      rwa [coe_torusPoints, kostantTorusMatrix_apply, GeneralLinearGroup.coe_diagonal_apply,
        diagonal_apply_eq] at h
    · have h := hs' j
      rwa [coe_torusPoints, kostantTorusMatrix_apply, GeneralLinearGroup.coe_diagonal_apply,
        diagonal_apply_eq, torusCharacter_inv] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (D.span_range_coordinateWeight_eq_top ▸ Submodule.mem_top :
      (Pi.single i 1 : Fin t.rank → ℤ) ∈ Submodule.span ℤ (Set.range D.coordinateWeight))
  have hi := torusCharacter_single s i 1
  rw [zpow_one, ← hc, torusCharacter_sum] at hi
  rw [← hi]
  exact prod_mem fun j _ => by rw [torusCharacter_zsmul]; exact zpow_mem (hχ j) _

/-- If the matrix of an ordered product of root elements at the root coordinates, over roots of
positive degree, is the image of a matrix over the open, then so are its parameters. -/
private theorem bigCellRootCoordinate_mem_range {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (degree : (Fin t.rank → ℤ) →+ ℚ)
    (hdegree : ∀ γ ∈ l, 0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    {M : Matrix (Fin D.dim) (Fin D.dim) (D.BlockBigCellCoordinateAlgebra ρ)}
    (hM : M.map D.bigCellParametrization =
      ((l.map fun γ => D.rootSubgroupPoints γ _ (ofAdd (t.bigCellRootCoordinate γ))).prod :
        GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing).val) :
    ∀ γ ∈ l, t.bigCellRootCoordinate γ ∈ D.bigCellParametrization.range := by
  refine D.parameters_mem_of_list_prod_rootSubgroupPoints_mem hl degree hdegree
    (subalgebraOfSubring D.bigCellParametrization.range.toSubring) t.bigCellRootCoordinate
    fun i j => ⟨M i j, (congrFun (congrFun hM i) j).trans ?_⟩
  rw [SubmonoidClass.coe_list_prod, ← Units.coeHom_apply, map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, Units.coeHom_apply]

/-- **The root and torus coordinates are regular functions on the weight-block open**: the
pullback of functions is surjective. -/
theorem bigCellParametrization_surjective : Function.Surjective D.bigCellParametrization := by
  obtain ⟨lₙ, lₚ, hₙ, hmₙ, hₚ, hmₚ, hg, -⟩ := D.exists_list_prod_eq_genericBigCellPoint.{0}
  obtain ⟨L, C, U, hC, hLv, hCs, hUu⟩ := D.exists_map_eq_factors
    (list_prod_mem fun _ hx => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
      exact D.rootSubgroupPoints_mem_negativePoints _ ((hmₙ γ).mp hγ) _)
    (list_prod_mem fun _ hx => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
      exact D.rootSubgroupPoints_mem_positivePoints _ ((hmₚ γ).mp hγ) _) hg
  have hCinv : C⁻¹.map D.bigCellParametrization = (D.torusPoints _ t.bigCellTorusCoordinate⁻¹ :
      GeneralLinearGroup (Fin D.dim) t.BigCellCoordinateRing).val := by
    rw [map_inv, Subgroup.coe_inv, Matrix.coe_units_inv, ← hCs]
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv C hC, Matrix.map_one _ (map_zero _) (map_one _)]
  have htorus := D.torusParameter_mem (S := D.bigCellParametrization.range.toSubmonoid)
    (fun j => ⟨C j j, congrFun (congrFun hCs j) j⟩)
    (fun j => ⟨C⁻¹ j j, congrFun (congrFun hCinv j) j⟩)
  have htop := BigCellCoordinateRing.subring_eq_top (S := D.bigCellParametrization.range.toSubring)
    (fun γ => ?_) (fun i => (htorus i).1) (fun i => (htorus i).2)
  · intro x
    exact htop.ge (Subring.mem_top x)
  · by_cases hγ : γ ∈ lₚ
    · exact D.bigCellRootCoordinate_mem_range hₚ (t.weightDegree ht)
        (fun γ hγ => t.weightDegree_root_pos ht ((hmₚ γ).mp hγ)) hUu γ hγ
    · refine D.bigCellRootCoordinate_mem_range hₙ (-t.weightDegree ht)
        (fun γ hγ => neg_pos.mpr (t.weightDegree_root_neg ht ((hmₙ γ).mp hγ))) hLv γ ?_
      simpa only [hmₙ, hmₚ, mem_negRoots, mem_posRoots] using hγ

/-- The pullback of functions to the root and torus coordinates is bijective. -/
theorem bigCellParametrization_bijective : Function.Bijective D.bigCellParametrization :=
  ⟨D.bigCellParametrization_injective, D.bigCellParametrization_surjective⟩

/-- **The coordinate ring of the integral big cell**: regular functions on the weight-block open
are the polynomials in the root coordinates and the Laurent polynomials in the torus coordinates. -/
noncomputable def bigCellParametrizationEquiv :
    D.BlockBigCellCoordinateAlgebra ρ ≃+* t.BigCellCoordinateRing :=
  RingEquiv.ofBijective D.bigCellParametrization D.bigCellParametrization_bijective

/-- The identification of coordinate rings is the pullback along multiplication. -/
-- Rewrite before simp normalizes the cardinality in the ranking of the weights.
@[simp↓]
theorem bigCellParametrizationEquiv_apply (x : D.BlockBigCellCoordinateAlgebra ρ) :
    D.bigCellParametrizationEquiv x = D.bigCellParametrization x :=
  (rfl)

/-- **The integral big cell.** Multiplication `U⁻ × T × U ⟶ Ω`, in root and torus coordinates, is
an isomorphism of schemes over `ℤ` onto the weight-block open of the group scheme. -/
instance isIso_specMap_bigCellParametrization :
    IsIso (Spec.map (CommRingCat.ofHom D.bigCellParametrization.toRingHom)) := by
  have : IsIso (CommRingCat.ofHom D.bigCellParametrization.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr D.bigCellParametrization_bijective
  infer_instance

/-! ### The big cell on points -/

/-- **The big cell over a commutative ring.** A point of the group scheme of a Chevalley datum is a
product `v * t * u` with `v ∈ U⁻(A)`, `t ∈ T(A)` and `u ∈ U(A)` exactly when every leading principal
minor at a boundary between the weight blocks, ordered by decreasing height, is a unit. -/
theorem mem_range_bigCellMul_iff_forall_isUnit_det {g : D.points A} :
    g ∈ Set.range (D.bigCellMul A) ↔
      ∀ a : Fin (Nat.card (Set.range D.weight)),
        IsUnit ((g : GeneralLinearGroup (Fin D.dim) A).val.toBlock
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det := by
  refine ⟨D.isUnit_det_toSquareBlockProp_of_mem_range_bigCellMul, fun h => ?_⟩
  let f := (D.blockBigCellPointsEquiv ρ).symm ⟨g, fun i => by
    simpa only [orderedWeightBlock_def] using
      h (orderedWeightBlock (t.weightDegree ht) D.weight i)⟩
  -- The point `f` of the open lifts to root and torus coordinates along the inverse pullback.
  have hf : (f.toRingHom.comp D.bigCellParametrizationEquiv.symm.toRingHom).toIntAlgHom'.comp
      D.bigCellParametrization = f :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, RingHom.coe_toIntAlgHom', ← bigCellParametrizationEquiv_apply]
      exact congrArg f (D.bigCellParametrizationEquiv.symm_apply_apply x)
  have hg := (D.existsUnique_comp_bigCellParametrization_iff f).mp
    ⟨_, hf, fun _ hφ => D.comp_bigCellParametrization_injective (hφ.trans hf.symm)⟩
  rwa [Equiv.apply_symm_apply] at hg

variable (A) in
/-- **The points of the big cell.** Over every commutative ring, multiplication is a bijection from
`U⁻(A) × T(A) × U(A)` onto the points with unit leading weight-block minors. -/
noncomputable def bigCellMulEquiv :
    D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A) ≃
      {g : D.points A // ∀ a : Fin (Nat.card (Set.range D.weight)),
        IsUnit ((g : GeneralLinearGroup (Fin D.dim) A).val.toBlock
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
          (fun j => orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)).det} :=
  (Equiv.ofInjective _ (D.bigCellMul_injective A)).trans
    (Equiv.subtypeEquivRight fun _ => D.mem_range_bigCellMul_iff_forall_isUnit_det)

/-- The bijection onto the points of the big cell is multiplication of the three factors. -/
-- Rewrite before simp normalizes the cardinality in the codomain.
@[simp↓]
theorem coe_bigCellMulEquiv_apply
    (x : D.negativePoints A × ((Fin t.rank → Aˣ) × D.positivePoints A)) :
    (D.bigCellMulEquiv A x : D.points A) = D.bigCellMul A x :=
  (rfl)

end TauCeti.DynkinType.ChevalleyDatum

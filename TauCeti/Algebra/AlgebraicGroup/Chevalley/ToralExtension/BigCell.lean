/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Dense
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks

/-!
# The integral open cell of a toral extension

Let `G` be the group scheme over `ℤ` of a toral extension `E` of a Chevalley datum `D`, with torus
`T` of character lattice `ℤ^κ`. Multiplication `U⁻ × T × U → G` is an open immersion over `ℤ`. Its
image is the principal open subscheme where the leading weight-block minors of the universal matrix
are units: the principal minors on the initial segments of the weights, ordered by decreasing
height. The open cell is therefore smooth over `ℤ`, of relative dimension the rank of `T` plus the
number of roots.

On coordinate rings the claim is that evaluation at the generic point of the big cell identifies the
coordinate ring of `U⁻ × T × U` with the localization of that of `G` at the product `δ` of the
minors. The map from the localization is injective because the coordinate ring of `G` embeds in
that of `U⁻ × T × U` (`ToralExtension.bigCellEval_injective`). It is surjective because the
coordinates on `U⁻ × T × U` are recovered integrally from the block LDU factorization of the
universal matrix (`ChevalleyDatum.surjective_of_map_eq_rootProd_mul_diagonal_mul_rootProd`). This
uses that the weights of `T` span its character lattice.

On points over any commutative ring `A`, multiplication is a bijection from `U⁻(A) × T(A) × U(A)`
onto the points of `G` whose leading weight-block minors are units.

## Main definitions

* `ToralExtension.bigCellDenominator`: the product `δ` of the leading weight-block minors.
* `ToralExtension.bigCellι`: multiplication `U⁻ × T × U → G` as a morphism of schemes.
* `ToralExtension.bigCellMulEquiv`: the big cell on points over a commutative ring.

## Main results

* `ToralExtension.isLocalizationAway_bigCellEval`: the coordinate ring of `U⁻ × T × U` is the
  localization of that of `G` at `δ`.
* `ToralExtension.isOpenImmersion_bigCellι`: multiplication `U⁻ × T × U → G` is an open immersion.
* `ToralExtension.opensRange_bigCellι`: its image is the principal open subscheme where the leading
  weight-block minors are units.
* `ToralExtension.smoothOfRelativeDimension_bigCellι_comp_groupScheme_X_hom`: the open cell is
  smooth over `ℤ`, of relative dimension the rank of `T` plus the number of roots.
* `ToralExtension.mem_range_bigCellMul_iff_forall_isUnit_det_toBlock`: a point is in the big cell
  exactly when its leading weight-block minors are units.
* `ToralExtension.map_mem_range_bigCellMul_iff_of_isLocalHom`: a local homomorphism of commutative
  rings detects whether a point lies in the big cell.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part II, 1.9.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

universe v

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {κ : Type} [Fintype κ]
variable (E : D.ToralExtension κ)

/-- The number of the weight block of a basis vector, ordered by decreasing height of the weight. -/
local notation "β" => orderedWeightBlock (t.weightDegree ht) D.weight

/-! ### Factorizations -/

/-- **A big-cell factorization is unique**, over every commutative ring. -/
theorem bigCellMul_injective (A : Type v) [CommRing A] : Function.Injective (E.bigCellMul A) := by
  rintro ⟨v, s, u⟩ ⟨v', s', u'⟩ h
  have h := congrArg Subtype.val h
  simp only [bigCellMul_apply, Subgroup.coe_mul, coe_pointsInclusion, coe_torusPoints] at h
  obtain ⟨hv, hs, hu⟩ := (D.negativePoints_mul_diagonal_mul_positivePoints_inj v.property
    v'.property u.property u'.property).mp h
  refine Prod.ext (Subtype.ext hv) (Prod.ext (E.torusPoints_injective A (Subtype.ext ?_))
    (Subtype.ext hu))
  rw [coe_torusPoints, coe_torusPoints, hs]

/-- Equality of big-cell products is equality of their three factors. -/
@[simp]
theorem bigCellMul_inj {A : Type v} [CommRing A]
    {x y : D.negativePoints A × ((κ → Aˣ) × D.positivePoints A)} :
    E.bigCellMul A x = E.bigCellMul A y ↔ x = y :=
  (E.bigCellMul_injective A).eq_iff

/-- A big-cell product is the identity exactly when all three factors are identities. -/
@[simp]
theorem bigCellMul_eq_one {A : Type v} [CommRing A]
    {x : D.negativePoints A × ((κ → Aˣ) × D.positivePoints A)} :
    E.bigCellMul A x = 1 ↔ x = 1 :=
  (E.bigCellMul_injective A).eq_iff' (E.bigCellMul_one A)

/-- The leading weight-block minors of a point of the big cell are units. -/
theorem isUnit_det_toBlock_of_mem_range_bigCellMul {A : Type v} [CommRing A] {g : E.points A}
    (hg : g ∈ Set.range (E.bigCellMul A)) (i : Fin D.dim) :
    IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).toBlock (fun j => β j ≤ β i) (fun j => β j ≤ β i)).det := by
  obtain ⟨⟨v, s, u⟩, rfl⟩ := hg
  simpa only [bigCellMul_apply, Subgroup.coe_mul, coe_pointsInclusion, coe_torusPoints] using
    D.isUnit_det_toBlock_negativePoints_mul_diagonal_mul_positivePoints v.property u.property _ _

/-! ### The open cell as a localization -/

/-- **The denominator of the big cell**: the product of the leading weight-block minors of the
universal matrix. -/
noncomputable def bigCellDenominator : E.coordinateHopfAlgebra :=
  Matrix.leadingBlockMinorProduct β E.coordinateMatrix

/-- The denominator as a product of block minors of the universal matrix. -/
theorem bigCellDenominator_def :
    E.bigCellDenominator = Matrix.leadingBlockMinorProduct β E.coordinateMatrix :=
  (rfl)

/-- The denominator is a unit at a point exactly when the leading weight-block minors of the point
are units. -/
theorem isUnit_apply_bigCellDenominator_iff {A : Type v} [CommRing A] [Algebra ℤ A]
    (f : E.coordinateHopfAlgebra →ₐ[ℤ] A) :
    IsUnit (f E.bigCellDenominator) ↔ ∀ i, IsUnit ((E.coordinateMatrix.map f).toBlock
      (fun j => β j ≤ β i) (fun j => β j ≤ β i)).det := by
  rw [← Matrix.isUnit_leadingBlockMinorProduct_iff, bigCellDenominator_def,
    ← RingHom.coe_coe f, Matrix.leadingBlockMinorProduct_map]

/-- The denominator is a unit on `U⁻ × T × U`. -/
theorem isUnit_bigCellEval_bigCellDenominator : IsUnit (E.bigCellEval E.bigCellDenominator) := by
  rw [isUnit_apply_bigCellDenominator_iff, map_coordinateMatrix_bigCellEval]
  refine E.isUnit_det_toBlock_of_mem_range_bigCellMul ?_
  have h := E.map_genericBigCellPoint_mem_range_bigCellMul (.id (t.BigCellCoordinateRing κ))
  rwa [GeneralLinear.IntegralPointsPresentation.map_id] at h

/-- **The integral open cell on coordinate rings**: evaluation at the generic point of the big cell
makes the coordinate ring of `U⁻ × T × U` the localization of that of `G` at the product of the
leading weight-block minors. -/
theorem isLocalizationAway_bigCellEval :
    letI := E.bigCellEval.toRingHom.toAlgebra
    IsLocalization.Away E.bigCellDenominator (t.BigCellCoordinateRing κ) := by
  let := E.bigCellEval.toRingHom.toAlgebra
  let φ : Localization.Away E.bigCellDenominator →+* t.BigCellCoordinateRing κ :=
    IsLocalization.Away.lift E.bigCellDenominator E.isUnit_bigCellEval_bigCellDenominator
  have hφ (x) : φ (algebraMap _ _ x) = E.bigCellEval x := IsLocalization.Away.lift_eq _ _ x
  have hinj : Function.Injective φ :=
    IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers E.bigCellDenominator) _ φ
      fun x hx => by
        rw [hφ] at hx
        rw [E.bigCellEval_injective (hx.trans (map_zero _).symm), map_zero]
  have hsurj : Function.Surjective φ := by
    refine D.surjective_of_map_eq_rootProd_mul_diagonal_mul_rootProd
      (N := E.coordinateMatrix.map (algebraMap _ (Localization.Away E.bigCellDenominator)))
      E.span_range_weight_eq_top
      ((Matrix.isUnit_leadingBlockMinorProduct_iff _ _).mp ?_) ?_
    · rw [Matrix.leadingBlockMinorProduct_map, ← bigCellDenominator_def]
      exact IsLocalization.Away.algebraMap_isUnit _
    · have hmatrix : (E.coordinateMatrix.map (algebraMap _ _)).map φ =
          E.coordinateMatrix.map E.bigCellEval := by
        ext i j
        simp only [Matrix.map_apply, hφ]
      rw [hmatrix, map_coordinateMatrix_bigCellEval, genericBigCellPoint_def]
      simp only [Subgroup.coe_mul, coe_pointsInclusion, coe_torusPoints]
  let ψ : Localization.Away E.bigCellDenominator →ₐ[E.coordinateHopfAlgebra]
    t.BigCellCoordinateRing κ := { φ with
      commutes' := fun x => (hφ x).trans (by
        rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]) }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers E.bigCellDenominator)
    (AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩)

/-- **Multiplication `U⁻ × T × U → G` as a morphism of schemes over `ℤ`**, given on coordinate rings
by evaluation at the generic point of the big cell. -/
noncomputable def bigCellι : Spec (CommRingCat.of (t.BigCellCoordinateRing κ)) ⟶
    E.groupScheme.X.left :=
  Spec.map (CommRingCat.ofHom E.bigCellEval.toRingHom) ≫ eqToHom E.groupScheme_X_left.symm

/-- The open cell as a map of spectra, followed by the presentation of the group scheme. -/
theorem bigCellι_def :
    E.bigCellι = Spec.map (CommRingCat.ofHom E.bigCellEval.toRingHom) ≫
      eqToHom E.groupScheme_X_left.symm :=
  (rfl)

/-- In coordinate spectra, the open cell is the spectrum of evaluation at the generic point. -/
@[reassoc (attr := simp)]
theorem bigCellι_comp_eqToHom :
    E.bigCellι ≫ eqToHom E.groupScheme_X_left =
      Spec.map (CommRingCat.ofHom E.bigCellEval.toRingHom) := by
  simp [bigCellι_def]

/-- **The integral open cell**: multiplication `U⁻ × T × U → G` is an open immersion over `ℤ`. -/
instance isOpenImmersion_bigCellι : IsOpenImmersion E.bigCellι := by
  let := E.bigCellEval.toRingHom.toAlgebra
  have := E.isLocalizationAway_bigCellEval
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom E.bigCellEval.toRingHom)) :=
    -- For the algebra structure given by `E.bigCellEval`, the structure map is `E.bigCellEval`.
    RingHom.algebraMap_toAlgebra E.bigCellEval.toRingHom ▸
      IsOpenImmersion.of_isLocalization E.bigCellDenominator
  rw [bigCellι_def]
  infer_instance

/-- The image of `Spec` of the coordinate ring of `U⁻ × T × U` in that of `G` is the locus where the
leading weight-block minors are units. -/
theorem range_comap_bigCellEval :
    Set.range (PrimeSpectrum.comap E.bigCellEval.toRingHom) =
      PrimeSpectrum.basicOpen E.bigCellDenominator := by
  let := E.bigCellEval.toRingHom.toAlgebra
  have := E.isLocalizationAway_bigCellEval
  -- For the algebra structure given by `E.bigCellEval`, the structure map is `E.bigCellEval`.
  rw [← RingHom.algebraMap_toAlgebra E.bigCellEval.toRingHom]
  exact PrimeSpectrum.localization_away_comap_range _ E.bigCellDenominator

/-- **The image of the open cell** is the principal open subscheme of `G` where the leading
weight-block minors of the universal matrix are units. -/
theorem opensRange_bigCellι :
    E.bigCellι.opensRange =
      eqToHom E.groupScheme_X_left ⁻¹ᵁ PrimeSpectrum.basicOpen E.bigCellDenominator := by
  have h : (E.bigCellι ≫ eqToHom E.groupScheme_X_left).opensRange =
      PrimeSpectrum.basicOpen E.bigCellDenominator := by
    refine TopologicalSpace.Opens.ext ?_
    rw [Scheme.Hom.coe_opensRange, bigCellι_comp_eqToHom]
    -- The points of `Spec` of a ring are its prime spectrum by definition.
    rw [funext (Spec.map_apply _)]
    exact E.range_comap_bigCellEval
  rw [← h, Scheme.Hom.opensRange_comp, Scheme.Hom.preimage_image_eq]

/-- The open cell lies over `Spec ℤ` through the structure map of its coordinate ring. -/
@[reassoc (attr := simp↓)]
theorem bigCellι_comp_groupScheme_X_hom :
    E.bigCellι ≫ E.groupScheme.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (t.BigCellCoordinateRing κ))) := by
  -- The group scheme is the spectrum of its coordinate Hopf algebra by definition.
  have h : E.groupScheme.X.hom = eqToHom E.groupScheme_X_left ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℤ E.coordinateHopfAlgebra)) :=
    hopfSpec_obj_X_hom ℤ E.coordinateHopfAlgebra
  rw [h, bigCellι_comp_eqToHom_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext_int _ _)

/-- **The integral open cell is smooth over `ℤ`**, of relative dimension the rank of the torus plus
the number of roots. -/
instance smoothOfRelativeDimension_bigCellι_comp_groupScheme_X_hom :
    SmoothOfRelativeDimension (Fintype.card κ + t.numRoots) (E.bigCellι ≫ E.groupScheme.X.hom) := by
  rw [bigCellι_comp_groupScheme_X_hom,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Fintype.card κ + t.numRoots))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr
      (BigCellCoordinateRing.isStandardSmoothOfRelativeDimension_card t κ))

/-- **The big cell on points**: over every commutative ring, a point of `G` is a product `v * s * u`
with `v ∈ U⁻(A)`, `s ∈ T(A)` and `u ∈ U(A)` exactly when its leading weight-block minors are
units. -/
theorem mem_range_bigCellMul_iff_forall_isUnit_det_toBlock {A : Type v} [CommRing A]
    {g : E.points A} :
    g ∈ Set.range (E.bigCellMul A) ↔ ∀ i, IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).toBlock (fun j => β j ≤ β i) (fun j => β j ≤ β i)).det := by
  refine ⟨E.isUnit_det_toBlock_of_mem_range_bigCellMul, fun h => ?_⟩
  let f := (((E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv
  have hf : E.coordinateMatrix.map f = ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A) := by
    rw [map_coordinateMatrix, WithConv.toConv_ofConv, MulEquiv.apply_symm_apply]
  let := E.bigCellEval.toRingHom.toAlgebra
  have := E.isLocalizationAway_bigCellEval
  let F : t.BigCellCoordinateRing κ →+* A := IsLocalization.Away.lift E.bigCellDenominator
    (g := (f : E.coordinateHopfAlgebra →+* A))
    ((E.isUnit_apply_bigCellDenominator_iff f).mpr (by rwa [hf]))
  have hF : F.toIntAlgHom'.comp E.bigCellEval = f :=
    AlgHom.ext fun x => (RingHom.toIntAlgHom'_apply F _).trans (IsLocalization.Away.lift_eq _ _ x)
  have hg := E.mulEquiv_comp_bigCellEval F.toIntAlgHom'
  rw [hF, WithConv.toConv_ofConv, MulEquiv.apply_symm_apply] at hg
  exact hg ▸ E.map_genericBigCellPoint_mem_range_bigCellMul _

/-- A local homomorphism `f` of commutative rings detects the big cell: a point lies in the big cell
exactly when its image under `f` does. -/
theorem map_mem_range_bigCellMul_iff_of_isLocalHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) [IsLocalHom f] {g : E.points A} :
    (E.pointsPresentation A).map (E.pointsPresentation B) f g ∈ Set.range (E.bigCellMul B) ↔
      g ∈ Set.range (E.bigCellMul A) := by
  rw [mem_range_bigCellMul_iff_forall_isUnit_det_toBlock,
    mem_range_bigCellMul_iff_forall_isUnit_det_toBlock,
    GeneralLinear.IntegralPointsPresentation.coe_map]
  refine forall_congr' fun a ↦ ?_
  rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.det_map_toSquareBlockProp, isUnit_map_iff]

/-- A block upper triangular point lies in the big cell. -/
theorem mem_range_bigCellMul_of_blockTriangular {A : Type*} [CommRing A] {g : E.points A}
    (hg : ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular β) : g ∈ Set.range (E.bigCellMul A) :=
  E.mem_range_bigCellMul_iff_forall_isUnit_det_toBlock.mpr fun _ =>
    hg.isUnit_det_toSquareBlockProp (Matrix.isUnits_det_units _) fun _ _ hji hi => hji.trans hi

/-- **The big cell on points**: multiplication is a bijection from `U⁻(A) × T(A) × U(A)` onto the
points of `G` whose leading weight-block minors are units. -/
noncomputable def bigCellMulEquiv (A : Type v) [CommRing A] :
    D.negativePoints A × (κ → Aˣ) × D.positivePoints A ≃
      {g : E.points A // ∀ i, IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A).toBlock (fun j => β j ≤ β i) (fun j => β j ≤ β i)).det} :=
  (Equiv.ofInjective _ (E.bigCellMul_injective A)).trans
    (Equiv.subtypeEquivRight fun _ => E.mem_range_bigCellMul_iff_forall_isUnit_det_toBlock)

/-- The bijection is given by multiplication. -/
@[simp]
theorem coe_bigCellMulEquiv_apply {A : Type v} [CommRing A]
    (x : D.negativePoints A × (κ → Aˣ) × D.positivePoints A) :
    (E.bigCellMulEquiv A x : E.points A) = E.bigCellMul A x := by
  rw [bigCellMulEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    Equiv.ofInjective_apply]

/-- The inverse of the bijection recovers the factorization of a point of the big cell. -/
@[simp]
theorem bigCellMul_bigCellMulEquiv_symm {A : Type v} [CommRing A]
    (g : {g : E.points A // ∀ i, IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).toBlock (fun j => β j ≤ β i) (fun j => β j ≤ β i)).det}) :
    E.bigCellMul A ((E.bigCellMulEquiv A).symm g) = g := by
  rw [← coe_bigCellMulEquiv_apply, Equiv.apply_symm_apply]

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension

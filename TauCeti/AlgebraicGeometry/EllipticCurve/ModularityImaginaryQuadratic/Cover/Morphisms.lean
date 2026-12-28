/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Curve
import TauCeti.Algebra.Algebra.Hom.CodRestrictOfInjective
import TauCeti.AlgebraicGeometry.Curves.Restrict

/-!
# Quotient morphisms in the tower of elliptic cyclic covers

For `d ∣ m`, raising the Kummer coordinate to the power `m / d` defines a morphism
`C_m ⟶ C_d` of regular proper curves. It commutes with reflection, so
`RegularProperCurveCat.quadraticTwistMap` gives the corresponding morphism of reflection
twists. These maps allow pullback from a smaller cover over the field of definition of the
twist, even when the rotations of the original cover require extending scalars.

The maps `coverReflectionTwistCurveQuotient` commute with reflection and carry the section
`(O, 1)` to the section at the lower level. For `m ∣ N`, where the twisting character records
the action on a primitive `N`-th root in `M`, they intertwine `coverReflectionTwistCurveRotation`
at the two levels via `ζ ↦ ζ ^ (m / d)`. The theorem
`existsUnique_coverReflectionTwistCurveQuotient_comp_eq_iff` characterizes the quotient among
dominant morphisms to regular proper curves by invariance under a rotation of order `m / d`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
open _root_.AlgebraicGeometry
open scoped IntermediateField TensorProduct

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type u} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)
  {L' : Type u} [Field L'] [Algebra W.FunctionField L'] [Algebra F L']
  [IsScalarTower F W.FunctionField L'] {d : ℕ} {z : L'}
  (hgen' : W.FunctionField⟮z⟯ = ⊤)
  (hz : z ^ d = algebraMap W.FunctionField L' (W.coverFunction n R)) (hdm : d ∣ m)
  {E : Type u} [Field E] [Algebra W.FunctionField E] [Algebra F E]
  [IsScalarTower F W.FunctionField E] {e : ℕ} {x : E}
  (hgenx : W.FunctionField⟮x⟯ = ⊤)
  (hx : x ^ e = algebraMap W.FunctionField E (W.coverFunction n R)) (hed : e ∣ d)

/-! ### Quotients before twisting -/

/-- The quotient `C_m ⟶ C_d` sending `(P, Y)` to `(P, Y ^ (m / d))`. -/
noncomputable def coverCurveQuotient :
    coverCurve hgen hy hS hR hnegR ⟶ coverCurve hgen' hz hS hR hnegR :=
  homOfAlgHom <| (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).symm.toAlgHom.comp <|
    ((coverQuotient hgen' hz hy hS hR hnegR hdm).restrictScalars F).comp
      (coverCurveFunctionFieldEquiv hgen' hz hS hR hnegR).toAlgHom

/-- Pullback along the quotient of curves is the Kummer field embedding. -/
@[simp]
theorem coverCurveFunctionFieldEquiv_functionFieldMap_coverCurveQuotient
    (a : (coverCurve hgen' hz hS hR hnegR).toScheme.functionField) :
    coverCurveFunctionFieldEquiv hgen hy hS hR hnegR
        ((coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm).hom.functionFieldMap a) =
      coverQuotient hgen' hz hy hS hR hnegR hdm
        (coverCurveFunctionFieldEquiv hgen' hz hS hR hnegR a) := by
  rw [← Scheme.Hom.functionFieldAlgHom_apply F, coverCurveQuotient,
    functionFieldAlgHom_homOfAlgHom]
  simp

/-- The quotient at the same level is the identity. -/
@[simp]
theorem coverCurveQuotient_self :
    coverCurveQuotient hgen hy hS hR hnegR hgen hy (dvd_refl m) = 𝟙 _ := by
  have hm := ne_zero_of_pow_eq_coverFunction hy hS hR hnegR
  have hid : AlgHom.id W.FunctionField L = coverQuotient hgen hy hy hS hR hnegR (dvd_refl m) :=
    (eq_coverQuotient_iff ..).2 (by simp [Nat.div_self (Nat.pos_of_ne_zero hm)])
  apply functionFieldAlgHom_injective
  refine AlgHom.ext fun a ↦ (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).injective ?_
  simp [← hid]

/-- The quotient map commutes with the reflections of the two curves. -/
@[reassoc]
theorem coverCurveReflection_comp_coverCurveQuotient :
    coverCurveReflection hgen hy hS hR hnegR ≫
        coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm =
      coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm ≫
        coverCurveReflection hgen' hz hS hR hnegR := by
  apply functionFieldAlgHom_injective
  refine AlgHom.ext fun a ↦ (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).injective ?_
  simpa using DFunLike.congr_fun
    (coverReflection_comp_coverQuotient hgen' hz hgen hy hS hR hnegR hdm)
    (coverCurveFunctionFieldEquiv hgen' hz hS hR hnegR a)

/-- The quotient maps compose along `e ∣ d ∣ m`. -/
@[reassoc (attr := simp)]
theorem coverCurveQuotient_comp_coverCurveQuotient :
    coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm ≫
        coverCurveQuotient hgen' hz hS hR hnegR hgenx hx hed =
      coverCurveQuotient hgen hy hS hR hnegR hgenx hx (hed.trans hdm) := by
  apply functionFieldAlgHom_injective
  refine AlgHom.ext fun a ↦ (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).injective ?_
  simpa using DFunLike.congr_fun
    (coverQuotient_comp_coverQuotient hgen' hz hy hS hR hnegR hdm hgenx hx hed)
    (coverCurveFunctionFieldEquiv hgenx hx hS hR hnegR a)

variable [NeZero (m : F)] [NeZero (d : F)]

/-- The quotient carries the closed point of `(O, 1)` to the corresponding closed point. -/
@[simp]
theorem coverCurveQuotient_coverCurveOriginPoint :
    (coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm).hom
        (coverCurveOriginPoint hgen hy hS hR hnegR) =
      (coverCurveOriginPoint hgen' hz hS hR hnegR :
        (coverCurve hgen' hz hS hR hnegR).toScheme) := by
  let q := coverQuotient hgen' hz hy hS hR hnegR hdm
  let _ : Algebra L' L := q.toRingHom.toAlgebra
  have : IsScalarTower W.FunctionField L' L := .of_algebraMap_eq fun a ↦ (q.commutes a).symm
  have : IsScalarTower F L' L := .of_algebraMap_eq fun a ↦
    ((q.restrictScalars F).commutes a).symm
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  have : FiniteDimensional L' L := .of_restrictScalars_finite W.FunctionField L' L
  -- Compare the restricted valuation with the valuation at the lower origin.
  have hp := restrict_coverOriginPlace_of_algebraMap_eq_coverQuotient hgen hy hS hR hnegR
    (NeZero.ne _) hgen' hz hdm (fun _ ↦ rfl)
  rw [Place.restrict_eq_iff_isEquiv_comap, Valuation.isEquiv_iff_val_le_one] at hp
  rw [hom_apply_eq_iff_isEquiv_comap, Valuation.isEquiv_iff_val_le_one]
  intro a
  specialize hp (x := coverCurveFunctionFieldEquiv hgen' hz hS hR hnegR a)
  rw [← map_toPlace_coverCurveOriginPoint, ← map_toPlace_coverCurveOriginPoint] at hp
  have hq (b : L') : algebraMap L' L b = coverQuotient hgen' hz hy hS hR hnegR hdm b := rfl
  rw [Valuation.comap_apply, hq,
    ← coverCurveFunctionFieldEquiv_functionFieldMap_coverCurveQuotient hgen hy,
    Place.valuation_map_apply, Place.valuation_map_apply] at hp
  simpa only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Scheme.Hom.functionFieldAlgHom_apply] using hp

/-- The distinguished rational sections `(O, 1)` are compatible in the tower. -/
@[reassoc (attr := simp)]
theorem coverCurveOrigin_coverCurveQuotient :
    coverCurveOrigin hgen hy hS hR hnegR ≫
        (coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm).hom =
      coverCurveOrigin hgen' hz hS hR hnegR := by
  simpa using (comp_eq_comp_iff_of_section (s₁ := coverCurveOrigin hgen hy hS hR hnegR ≫
      (coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm).hom) (by simp)
    (coverCurveOrigin_over hgen' hz hS hR hnegR) (𝟙 _) (IsLocalRing.closedPoint F)).2 <| by
      rw [Scheme.Hom.comp_apply, coverCurveOrigin_apply, coverCurveOrigin_apply,
        coverCurveQuotient_coverCurveOriginPoint]

/-! ### Quotients after twisting -/

variable [PerfectField F] {M : Type u} [Field M] [Algebra F M]
  [FiniteDimensional F M] {N : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ N)
  (hN : 2 < N) (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M))

section Quotients

variable [IsGalois F M]

/-- The quotient `C_m^δ ⟶ C_d^δ` induced by the power map on cyclic covers. -/
noncomputable def coverReflectionTwistCurveQuotient :
    coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace ⟶
      coverReflectionTwistCurve hgen' hz hS hR hnegR hξ hN htrace :=
  quadraticTwistMap _ _ _ (coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm)
    (coverCurveReflection_comp_coverCurveQuotient ..)

/-- The isomorphisms over `M` identify the twisted quotient with the original quotient. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_coverReflectionTwistCurveQuotient :
    baseChangeMap M (coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm
        hξ hN htrace) ≫ (coverReflectionTwistCurveBaseChangeIso hgen' hz hS hR hnegR
          hξ hN htrace).hom =
      (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom ≫
        baseChangeMap M (coverCurveQuotient hgen hy hS hR hnegR hgen' hz hdm) := by
  rw [coverReflectionTwistCurveQuotient, baseChangeMap_quadraticTwistMap]

/-- At equal levels the twisted quotient is the identity. -/
@[simp]
theorem coverReflectionTwistCurveQuotient_self :
    coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen hy (dvd_refl m)
      hξ hN htrace = 𝟙 _ := by
  simp only [coverReflectionTwistCurveQuotient, coverCurveQuotient_self, quadraticTwistMap_id]

/-- The twisted quotient intertwines the descended reflections. -/
@[reassoc]
theorem coverReflectionTwistCurveReflection_comp_coverReflectionTwistCurveQuotient :
    coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace ≫
        coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace =
      coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace ≫
        coverReflectionTwistCurveReflection hgen' hz hS hR hnegR hξ hN htrace := by
  rw [coverReflectionTwistCurveQuotient, quadraticTwistInvolution_comp_quadraticTwistMap]

/-- The twisted quotients compose along `e ∣ d ∣ m`. -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistCurveQuotient_comp_coverReflectionTwistCurveQuotient
    [NeZero (e : F)] :
    coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace ≫
        coverReflectionTwistCurveQuotient hgen' hz hS hR hnegR hgenx hx hed hξ hN htrace =
      coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgenx hx (hed.trans hdm)
        hξ hN htrace := by
  simp only [coverReflectionTwistCurveQuotient, quadraticTwistMap_comp_quadraticTwistMap,
    coverCurveQuotient_comp_coverCurveQuotient]

/-- The descended sections `(O, 1)` are compatible in the twisted tower. -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistCurveOrigin_coverReflectionTwistCurveQuotient :
    coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace ≫
        (coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace).hom =
      coverReflectionTwistCurveOrigin hgen' hz hS hR hnegR hξ hN htrace := by
  refine quadraticTwist_point_ext (hx := by simp)
    (hy := coverReflectionTwistCurveOrigin_over ..) ?_
  rw [← baseChangePoint_baseChangeMap _ (coverReflectionTwistCurveOrigin_over ..),
    Category.assoc, ← comp_hom, baseChangeMap_coverReflectionTwistCurveQuotient, comp_hom,
    baseChangePoint_coverReflectionTwistCurveOrigin_assoc,
    baseChangePoint_coverReflectionTwistCurveOrigin, baseChangePoint_baseChangeMap]
  simp only [coverCurveOrigin_coverCurveQuotient]

/-- Pullback along the descended morphism is the quotient embedding of twisted function fields. -/
@[simp]
theorem
    coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveQuotient
    (a : (coverReflectionTwistCurve hgen' hz hS hR hnegR hξ hN htrace).toScheme.functionField) :
    haveI : NeZero m := .of_neZero_natCast F
    haveI : NeZero d := .of_neZero_natCast F
    coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace
        ((coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm
          hξ hN htrace).hom.functionFieldMap a) =
      coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hz hdm
        (coverReflectionTwistCurveFunctionFieldEquiv hgen' hz hS hR hnegR hξ hN htrace a) := by
  have : NeZero m := .of_neZero_natCast F
  have : NeZero d := .of_neZero_natCast F
  refine Subtype.ext ?_
  rw [coe_coverReflectionTwistCurveFunctionFieldEquiv_apply, coverReflectionTwistCurveQuotient,
    quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistMap,
    AlgEquiv.coe_quadraticTwistMap_apply]
  -- Both maps on the invariant subalgebras are restrictions of tensor product maps.
  refine Eq.trans ?_ (coe_kummerTwistQuotient_apply hy hgen _ _ _ hz hgen' _ hdm _ _
    (coverReflectionTwistCurveFunctionFieldEquiv hgen' hz hS hR hnegR hξ hN htrace a)).symm
  simp only [coe_coverReflectionTwistCurveFunctionFieldEquiv_apply, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp]
  congr 2
  ext b
  simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    Scheme.Hom.functionFieldAlgHom_apply, AlgHom.coe_restrictScalars',
    coverCurveFunctionFieldEquiv_functionFieldMap_coverCurveQuotient]
  rw [(eq_coverQuotient_iff hgen' hz hy hS hR hnegR hdm _).2 (kummerQuotient_apply_gen ..)]

end Quotients

/-! ### Rotations of the twisted curves -/

variable (hmN : m ∣ N)

/-- Rotation by `ζ` on the twist, defined over `F` even if `ζ` belongs only to `M`. -/
noncomputable def coverReflectionTwistCurveRotation (ζ : rootsOfUnity m M) :
    coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace ⟶
      coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace :=
  haveI : NeZero m := .of_neZero_natCast F
  let i := coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace
  homOfAlgHom <| i.symm.toAlgHom.comp <|
    (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ).toAlgHom.comp i.toAlgHom

/-- The rotation pulls rational functions back by the descended Kummer rotation. -/
@[simp]
theorem
    coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation
    (ζ : rootsOfUnity m M)
    (a : (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField) :
    haveI : NeZero m := .of_neZero_natCast F
    coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace
        ((coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace
          hmN ζ).hom.functionFieldMap a) =
      coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ
        (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace a) := by
  rw [← Scheme.Hom.functionFieldAlgHom_apply F, coverReflectionTwistCurveRotation,
    functionFieldAlgHom_homOfAlgHom]
  simp

/-- Distinct roots of unity act by distinct automorphisms of the twisted curve. -/
theorem coverReflectionTwistCurveRotation_injective :
    Function.Injective
      (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN) := by
  have : NeZero m := .of_neZero_natCast F
  intro ζ η h
  apply coverTwistRotation_injective hgen hy hS hR hnegR hξ hN htrace hmN
  refine AlgEquiv.ext fun b ↦ ?_
  obtain ⟨a, rfl⟩ :=
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace).surjective b
  simpa using congrArg (fun f ↦
    coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace
      ((Hom.hom f).functionFieldMap a)) h

/-- Rotation by `1` is the identity. -/
@[simp]
theorem coverReflectionTwistCurveRotation_one :
    coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN 1 = 𝟙 _ := by
  apply functionFieldAlgHom_injective
  refine AlgHom.ext fun a ↦
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace).injective ?_
  simp

/-- Composition of rotations multiplies their labels. -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveRotation
    (ζ η : rootsOfUnity m M) :
    coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN η =
      coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN (ζ * η) := by
  apply functionFieldAlgHom_injective
  refine AlgHom.ext fun a ↦
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace).injective ?_
  simp [AlgEquiv.mul_apply]

/-- The inverse rotation has label `ζ⁻¹`. -/
instance (ζ : rootsOfUnity m M) :
    IsIso (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) :=
  ⟨coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹,
    by simp, by simp⟩

/-- Inversion of the curve automorphism inverts its label. -/
@[simp]
theorem inv_coverReflectionTwistCurveRotation (ζ : rootsOfUnity m M) :
    inv (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) =
      coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

variable [IsGalois F M]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Over `M`, the comparison `φ` carries the descended rotation to `Y ↦ ζ Y`. Here `i` reads
a function on the base-changed twist in `L ⊗[F] M` by pulling back along `φ⁻¹`. -/
theorem functionFieldMap_baseChangeMap_coverReflectionTwistCurveRotation
    (ζ : rootsOfUnity m M)
    (a : ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).baseChange
      M).toScheme.functionField) :
    haveI : NeZero m := .of_neZero_natCast F
    let φ := coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace
    let i := fun b ↦
      Algebra.TensorProduct.congr (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR)
        (1 : M ≃ₐ[F] M) ((functionFieldBaseChangeEquiv (coverCurve hgen hy hS hR hnegR) M).symm
          (φ.inv.hom.functionFieldMap b))
    i ((baseChangeMap M (coverReflectionTwistCurveRotation hgen hy hS hR hnegR
        hξ hN htrace hmN ζ)).hom.functionFieldMap a) =
      kummerRotationBaseChange F hy hgen (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR)
        ζ (i a) := by
  have : NeZero m := .of_neZero_natCast F
  obtain ⟨b, rfl⟩ := (functionFieldBaseChangeEquiv
    (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace) M).surjective a
  dsimp only
  induction b with
  | add b c hb hc => simp only [map_add, hb, hc]
  | tmul b c =>
    rw [functionFieldMap_baseChangeMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Scheme.Hom.functionFieldAlgHom_apply,
      functionFieldMap_coverReflectionTwistCurveBaseChangeIso_inv,
      functionFieldMap_coverReflectionTwistCurveBaseChangeIso_inv]
    simp only [AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply,
     coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation,
      map_mul, kummerRotationBaseChange_one_tmul]
    exact congrArg (· * (1 ⊗ₜ[F] c)) (coe_kummerTwistRotation_apply hy hgen _ _ _ _ _ _ ζ _)

/-- The reflection conjugates each rotation to the inverse rotation. -/
@[reassoc]
theorem coverReflectionTwistCurveReflection_comp_rotation_comp_reflection (ζ : rootsOfUnity m M) :
    coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace ≫
        coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace =
      coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ := by
  apply functionFieldAlgHom_injective
  refine AlgHom.ext fun a ↦
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace).injective ?_
  have : NeZero m := .of_neZero_natCast F
  simp only [comp_hom, Scheme.Hom.functionFieldAlgHom_comp, AlgHom.comp_apply,
    Scheme.Hom.functionFieldAlgHom_apply, ← AlgEquiv.mul_apply,
   coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveReflection,
    coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation]
  exact DFunLike.congr_fun
    (quadraticTwistInvolution_mul_kummerTwistRotation_mul_quadraticTwistInvolution
      hy hgen _ _ _ _ _ _ ζ) _

/-- The quotient takes rotation by `ζ` to rotation by `ζ ^ (m / d)`. -/
@[reassoc]
theorem coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveQuotient
    (ζ : rootsOfUnity m M) (η : rootsOfUnity d M)
    (hη : ((η : Mˣ) : M) = ((ζ : Mˣ) : M) ^ (m / d)) :
    coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace =
      coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace ≫
        coverReflectionTwistCurveRotation hgen' hz hS hR hnegR hξ hN htrace (hdm.trans hmN) η := by
  have : NeZero m := .of_neZero_natCast F
  have : NeZero d := .of_neZero_natCast F
  apply functionFieldAlgHom_injective
  refine AlgHom.ext fun a ↦
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace).injective ?_
  simpa using coverTwistRotation_coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace
    hgen' hz hdm hmN ζ η hη
    (coverReflectionTwistCurveFunctionFieldEquiv hgen' hz hS hR hnegR hξ hN htrace a)

/-! ### The quotient property -/

/-- The pullbacks from `C_d^δ` are exactly the rational functions invariant under a rotation
of order `m / d`. -/
theorem mem_range_coverReflectionTwistCurveQuotient_iff
    {ζ : rootsOfUnity m M} (hζ : IsPrimitiveRoot ((ζ : Mˣ) : M) (m / d))
    (a : (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField) :
    a ∈ ((coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm
        hξ hN htrace).hom.functionFieldAlgHom F).range ↔
      (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace
        hmN ζ).hom.functionFieldMap a = a := by
  have : NeZero m := .of_neZero_natCast F
  have : NeZero d := .of_neZero_natCast F
  let i := coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace
  let j := coverReflectionTwistCurveFunctionFieldEquiv hgen' hz hS hR hnegR hξ hN htrace
  have hr : i a ∈ (coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hz hdm).range ↔
      coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ (i a) = i a :=
    mem_range_kummerTwistQuotient_iff hy hgen _ _ _ hz hgen' _ hdm _ _ _ hζ _
  rw [← i.injective.eq_iff,
    coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation,
    ← hr]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨j b, by simp [i, j]⟩
  · rintro ⟨b, hb⟩
    refine ⟨j.symm b, i.injective ?_⟩
    simpa [i, j] using hb

/-- **The quotient by a rotation of order `m / d`.** A dominant morphism from `C_m^δ` to a
regular proper curve factors uniquely through `C_d^δ` exactly when it is invariant under that
rotation. -/
theorem existsUnique_coverReflectionTwistCurveQuotient_comp_eq_iff
    {ζ : rootsOfUnity m M} (hζ : IsPrimitiveRoot ((ζ : Mˣ) : M) (m / d))
    {X : RegularProperCurveCat F}
    (f : coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace ⟶ X) :
    (∃! g : coverReflectionTwistCurve hgen' hz hS hR hnegR hξ hN htrace ⟶ X,
      coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace ≫ g = f) ↔
      coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫ f = f := by
  let q := coverReflectionTwistCurveQuotient hgen hy hS hR hnegR hgen' hz hdm hξ hN htrace
  let i := q.hom.functionFieldAlgHom F
  have hr := mem_range_coverReflectionTwistCurveQuotient_iff hgen hy hS hR hnegR
    hgen' hz hdm hξ hN htrace hmN hζ
  constructor
  · rintro ⟨g, rfl, _⟩
    apply functionFieldAlgHom_injective
    refine AlgHom.ext fun a ↦ ?_
    simp only [comp_hom, Scheme.Hom.functionFieldAlgHom_comp, AlgHom.comp_apply]
    rw [Scheme.Hom.functionFieldAlgHom_apply, ← hr]
    exact ⟨_, rfl⟩
  · intro hf
    have h (a) : f.hom.functionFieldAlgHom F a ∈ i.range := by
      rw [hr]
      simpa using DFunLike.congr_fun
        (congrArg (fun g ↦ (Hom.hom g).functionFieldAlgHom F) hf) a
    refine ⟨homOfAlgHom ((f.hom.functionFieldAlgHom F).codRestrictOfInjective i i.injective h),
      functionFieldAlgHom_injective ?_, fun g hg ↦ functionFieldAlgHom_injective ?_⟩
    · simp only [comp_hom, Scheme.Hom.functionFieldAlgHom_comp, functionFieldAlgHom_homOfAlgHom]
      exact AlgHom.codRestrictOfInjective_comp _ i i.injective h
    · dsimp only
      rw [functionFieldAlgHom_homOfAlgHom]
      apply AlgHom.eq_codRestrictOfInjective
      simp only [← hg, comp_hom, Scheme.Hom.functionFieldAlgHom_comp]
      rfl

end WeierstrassCurve.Affine

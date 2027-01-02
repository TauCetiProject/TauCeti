/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.WeilRegularity
public import TauCeti.AlgebraicGeometry.LineBundle.SerreDuality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Topology.Sets.Opens

/-!
# The differential line bundle and canonical divisors

On an integral curve over an exact constant field, with invertible differential sheaf and
discrete valuation rings at its codimension-one points, the sheaf of relative differentials is the
sheaf of a canonical divisor. A separating rational function `t` gives the rational basis
`dt`; its Weil divisor `K` identifies a regular differential `f dt` with a section `f` of
`𝒪_X(K)`. The isomorphism is characterized by this rational-coordinate formula, and changing
the separating function from `t` to `t'` composes it with multiplication by `dt/dt'`
(`relativeDifferentialsIsoDivisorSheaf_inv_hom_sheafι`); the divisor of `dt'` is
`K - div (dt/dt')` (`eq_sub_principalDivisor_derivativeOfSeparating`). The
codimension-one points need not be rational, and the constant field need not be perfect: the
local comparison only uses that the differentials of each codimension-one local ring are free of
rank one, which follows from invertibility of the differential sheaf. In particular this applies
to smooth curves over imperfect fields such as `𝔽_p(t)`.

When the divisor of `dt` agrees with the principal divisor of a rational function `g` at every
codimension-one point of `X` (for instance when the two divisors of the function field are equal,
`coeff_principalDivisor_eq_weilDifferentialOrder`), the differential `g⁻¹ dt` has neither zeros
nor poles on `X`, and reading differentials in the basis `g⁻¹ dt` identifies `Ω_{X/k}` with `𝒪_X`
(`relativeDifferentialsIsoUnitOfPrincipal`). Then `g⁻¹ dt` is a global differential that vanishes
nowhere (`exists_nonvanishingLocus_eq_top_and_rationalDifferential_eq`); this is how the invariant
differential of an elliptic curve trivializes its sheaf of differentials.

For a proper curve this identifies the differential line bundle with the canonical bundle
constructed from Weil differentials. A separating rational function exists because invertibility
of the differential sheaf makes the differentials of the function field one-dimensional.
Consequently, for every line bundle `L`, the dual of `H¹(X, L)` is linearly equivalent to
`H⁰(X, Ω_{X/k} ⊗ L⁻¹)`. This is only the existence of a noncanonical equivalence: the comparison
does not provide a natural trace pairing.

The numerical invariants of `Ω_{X/k}` follow: it has `g` independent global sections,
one-dimensional `H¹`, and degree `2g - 2`, and every line bundle `L` satisfies the Riemann–Roch
theorem `dim H⁰(X, L) - dim H⁰(X, Ω_{X/k} ⊗ L⁻¹) = deg L + 1 - g`.

## References

* R. Hartshorne, *Algebraic Geometry*, II, Section 8, and IV, Section 1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Sections I.5 and IV.3.

The local comparison is `mem_range_rationalDifferential_iff_weilDifferentialOrder_nonneg`, the
separating function comes from `exists_transcendental_and_isSeparable_adjoin_of_isInvertible`, and
the rational basis and Weil divisor are those of `kaehlerBasisOfSeparating` and
`weilDifferentialDivisor`.
-/

public section

open CategoryTheory AlgebraicGeometry Order Opposite
open scoped IntermediateField
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsIntegral X]
  {t : X.functionField} (ht : Transcendental k t)
  [Algebra.IsSeparable k⟮t⟯ X.functionField]

private def differentialCoordinateEquiv :
    Ω[X.functionField⁄k] ≃ₗ[X.functionField] X.functionField :=
  (kaehlerBasisOfSeparating ht).equivFun.trans (LinearEquiv.funUnique Unit _ _)

private lemma differentialCoordinateEquiv_apply (ω : Ω[X.functionField⁄k]) :
    differentialCoordinateEquiv ht ω = (kaehlerBasisOfSeparating ht).coord () ω := by
  simp [differentialCoordinateEquiv, Module.Basis.coord_apply]

private lemma differentialCoordinateEquiv_symm_apply (f : X.functionField) :
    (differentialCoordinateEquiv ht).symm f = f • KaehlerDifferential.D k X.functionField t := by
  simp only [differentialCoordinateEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply]
  simp [kaehlerBasisOfSeparating_apply]

private def differentialCoordinateHom : X.relativeDifferentials k ⟶ Scheme.rationalFunctions X :=
  Scheme.Modules.rationalFunctionsHomOfGenericStalkMap (X.relativeDifferentials k)
    ((relativeDifferentialsGenericStalkEquiv k).trans (differentialCoordinateEquiv ht)).toLinearMap

private lemma differentialCoordinateHom_app (U : X.Opens) [Nonempty U]
    (s : Γ(X.relativeDifferentials k, U)) :
    Scheme.rationalFunctionsEquiv U ((differentialCoordinateHom ht).app U s) =
      differentialCoordinateEquiv ht (rationalDifferential k U s) := by
  rw [differentialCoordinateHom,
    Scheme.Modules.rationalFunctionsEquiv_rationalFunctionsHomOfGenericStalkMap_app,
    LinearEquiv.coe_toLinearMap, rationalDifferential_apply, LinearEquiv.trans_apply]

private lemma differentialCoordinateHom_app_injective (U : X.Opens)
    [SheafOfModules.isInvertible X (X.relativeDifferentials k)] :
    Function.Injective ((differentialCoordinateHom ht).app U) := by
  rw [differentialCoordinateHom]
  exact Scheme.Modules.rationalFunctionsHomOfGenericStalkMap_app_injective _
    (LinearEquiv.injective _) U

section Comparison

variable [IsLocallyNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  (hF : IsFunctionField k X.functionField) (hk : IsIntegrallyClosedIn k X.functionField)

variable (hdim : ∀ y : X, coheight y ≤ 1) (K : SchemeWeilDivisor X)
  (hK : ∀ y : CodimensionOnePoint X, WeilDivisor.coeff K y =
    weilDifferentialOrder hF hk
      (weilDifferentialOfSeparating hF ht).property
      (coe_weilDifferentialOfSeparating_ne_zero hF ht) (X.toPlace (k := k) (y : X)))

include hF hdim hK in
private lemma range_differentialCoordinateHom_app (U : X.Opens)
    (s : Γ(Scheme.rationalFunctions X, U)) :
    s ∈ Set.range ((differentialCoordinateHom ht).app U) ↔
      s ∈ SchemeWeilDivisor.sections K U := by
  by_cases hU : Nonempty U
  · let := hU
    rw [SchemeWeilDivisor.mem_sections_iff]
    simp_rw [hK]
    rw [← smul_D_mem_range_rationalDifferential_iff hF hk ht U (fun y _ ↦ hdim y)
      (fun _ _ ↦ inferInstance),
      ← differentialCoordinateEquiv_symm_apply ht]
    constructor
    · rintro ⟨a, rfl⟩
      rw [differentialCoordinateHom_app, LinearEquiv.symm_apply_apply]
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, (Scheme.rationalFunctionsEquiv U).injective ?_⟩
      rw [differentialCoordinateHom_app, ha, LinearEquiv.apply_symm_apply]
  · have hbot : U = ⊥ := TopologicalSpace.Opens.eq_bot_of_not_nonempty hU
    have := Scheme.subsingleton_rationalFunctions U hbot
    simp only [SchemeWeilDivisor.sections_eq_top_of_eq_bot K hbot, Submodule.mem_top,
      iff_true]
    exact ⟨0, Subsingleton.elim _ _⟩

include hF hdim hK in
private lemma differentialCoordinateHom_mem (U : X.Opens)
    (s : Γ(X.relativeDifferentials k, U)) :
    (differentialCoordinateHom ht).app U s ∈ SchemeWeilDivisor.sections K U :=
  (range_differentialCoordinateHom_app ht hF hk hdim K hK U _).mp ⟨s, rfl⟩

/-- Reading a differential in the rational basis `dt` identifies `Ω_{X/k}` with `𝒪_X(K)`,
where `K` has the Weil orders of `dt` as its coefficients. The constant field is exact but need
not be perfect, and the differential sheaf is assumed invertible; the codimension-one places may
have any degree. -/
def relativeDifferentialsIsoDivisorSheaf :
    X.relativeDifferentials k ≅ SchemeWeilDivisor.sheaf K := by
  let φ := SchemeWeilDivisor.sheafLift K (differentialCoordinateHom ht)
    (differentialCoordinateHom_mem ht hF hk hdim K hK)
  haveI : IsIso φ := SchemeWeilDivisor.isIso_sheafLift K _ _
    (fun U ↦ differentialCoordinateHom_app_injective ht U)
    (fun U s hs ↦ (range_differentialCoordinateHom_app ht hF hk hdim K hK U s).mpr hs)
  exact asIso φ

/-- The divisor-sheaf isomorphism sends a differential to its rational coefficient in `dt`. -/
@[simp]
lemma relativeDifferentialsIsoDivisorSheaf_hom_app (U : X.Opens) [Nonempty U]
    (s : Γ(X.relativeDifferentials k, U)) :
    Scheme.rationalFunctionsEquiv U ((SchemeWeilDivisor.sheafι K).app U
      ((relativeDifferentialsIsoDivisorSheaf ht hF hk hdim K hK).hom.app U s)) =
      (kaehlerBasisOfSeparating ht).coord () (rationalDifferential k U s) := by
  rw [relativeDifferentialsIsoDivisorSheaf, asIso_hom,
    SchemeWeilDivisor.sheafι_app_sheafLift, differentialCoordinateHom_app,
    differentialCoordinateEquiv_apply]

/-- The inverse divisor-sheaf isomorphism sends a rational coefficient `f` to `f dt`. -/
@[simp]
lemma relativeDifferentialsIsoDivisorSheaf_inv_app (U : X.Opens) [Nonempty U]
    (s : Γ(SchemeWeilDivisor.sheaf K, U)) :
    rationalDifferential k U
        ((relativeDifferentialsIsoDivisorSheaf ht hF hk hdim K hK).inv.app U s) =
      Scheme.rationalFunctionsEquiv U ((SchemeWeilDivisor.sheafι K).app U s) •
        KaehlerDifferential.D k X.functionField t := by
  let e := relativeDifferentialsIsoDivisorSheaf ht hF hk hdim K hK
  have he : e.hom.app U (e.inv.app U s) = s :=
    congr($(e.inv_hom_id).val.app (op U) s)
  have h := relativeDifferentialsIsoDivisorSheaf_hom_app ht hF hk hdim K hK U
    (e.inv.app U s)
  rw [he] at h
  apply (differentialCoordinateEquiv ht).injective
  rw [← differentialCoordinateEquiv_symm_apply ht, LinearEquiv.apply_symm_apply]
  exact h.symm

section ChangeOfSeparatingFunction

variable {t' : X.functionField} (ht' : Transcendental k t')
  [Algebra.IsSeparable k⟮t'⟯ X.functionField] (K' : SchemeWeilDivisor X)
  (hK' : ∀ y : CodimensionOnePoint X, WeilDivisor.coeff K' y =
    weilDifferentialOrder hF hk
      (weilDifferentialOfSeparating hF ht').property
      (coe_weilDifferentialOfSeparating_ne_zero hF ht') (X.toPlace (k := k) (y : X)))

include hK in
omit [IsLocallyNoetherian X] [SheafOfModules.isInvertible X (X.relativeDifferentials k)] in
/-- Subtracting `div(dt/dt')` from the divisor of `dt` gives the Weil orders of `dt'`. -/
lemma coeff_sub_principalDivisor_derivativeOfSeparating [AlgebraicGeometry.IsNoetherian X]
    (y : CodimensionOnePoint X) :
    WeilDivisor.coeff (K - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
      (Additive.ofMul (Units.mk0 (derivativeOfSeparating ht' t)
        (derivativeOfSeparating_ne_zero ht')))) y =
      weilDifferentialOrder hF hk (weilDifferentialOfSeparating hF ht').property
        (coe_weilDifferentialOfSeparating_ne_zero hF ht') (X.toPlace (k := k) (y : X)) := by
  rw [SchemeWeilDivisor.coeff_sub_principalDivisor, hK, toMul_ofMul, Units.val_mk0,
    ← CodimensionOnePoint.toPlace_ord (k := k),
    Place.ord_derivativeOfSeparating_eq_sub _ hF hk ht' ht]
  ring

include hK hK' in
omit [IsLocallyNoetherian X] [SheafOfModules.isInvertible X (X.relativeDifferentials k)] in
/-- The divisors of `dt` and of `dt'` differ by the principal divisor of `dt/dt'`:
`K' = K - div (dt/dt')`, by the chain rule `dt = (dt/dt') dt'`. -/
lemma eq_sub_principalDivisor_derivativeOfSeparating [IsNoetherian X] :
    K' = K - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
      (Additive.ofMul (Units.mk0 (derivativeOfSeparating ht' t)
        (derivativeOfSeparating_ne_zero ht'))) := by
  ext y
  rw [hK', coeff_sub_principalDivisor_derivativeOfSeparating ht hF hk K hK ht']

/-- **Change of separating function.** Reading a differential in the basis `dt'` instead of
`dt` multiplies its rational coefficient by `dt/dt'`: going from `𝒪_X(K)` back to `Ω_{X/k}`
through `dt` and then to `𝒪_X(K')` through `dt'` is multiplication by `dt/dt'` on rational
functions. -/
@[reassoc]
lemma relativeDifferentialsIsoDivisorSheaf_inv_hom_sheafι :
    (relativeDifferentialsIsoDivisorSheaf ht hF hk hdim K hK).inv ≫
        (relativeDifferentialsIsoDivisorSheaf ht' hF hk hdim K' hK').hom ≫
          SchemeWeilDivisor.sheafι K' =
      SchemeWeilDivisor.sheafι K ≫
        Scheme.rationalFunctionsMul X (derivativeOfSeparating ht' t) := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  by_cases hU : Nonempty U
  · apply (Scheme.rationalFunctionsEquiv U).injective
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      relativeDifferentialsIsoDivisorSheaf_hom_app, relativeDifferentialsIsoDivisorSheaf_inv_app,
      Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app,
      kaehlerBasisOfSeparating_coord_change ht ht', map_smul, Module.Basis.coord_apply,
      kaehlerBasisOfSeparating_repr_D, derivativeOfSeparating_self, smul_eq_mul, mul_one]
    exact mul_comm _ _
  · exact (Scheme.subsingleton_rationalFunctions U
      (TopologicalSpace.Opens.eq_bot_of_not_nonempty hU)).elim _ _

end ChangeOfSeparatingFunction

end Comparison

section ShiftedDivisor

variable [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  (hF : IsFunctionField k X.functionField) (hk : IsIntegrallyClosedIn k X.functionField)
  (hdim : ∀ y : X, coheight y ≤ 1) (K : SchemeWeilDivisor X)
  (hK : ∀ y : CodimensionOnePoint X, WeilDivisor.coeff K y =
    weilDifferentialOrder hF hk (weilDifferentialOfSeparating hF ht).property
      (coe_weilDifferentialOfSeparating_ne_zero hF ht) (X.toPlace (k := k) (y : X)))
  {t' : X.functionField} (ht' : Transcendental k t')
  [Algebra.IsSeparable k⟮t'⟯ X.functionField]

/-- Changing from `dt` to `dt'` on the sheaf of `K` is multiplication by `dt/dt'`
into the sheaf of `K - div(dt/dt')`. The target divisor's coefficients follow from those
of `K`. -/
lemma relativeDifferentialsIsoDivisorSheaf_inv_hom_eq_sheafMul :
    (relativeDifferentialsIsoDivisorSheaf ht hF hk hdim K hK).inv ≫
      (relativeDifferentialsIsoDivisorSheaf ht' hF hk hdim
        (K - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
          (Additive.ofMul (Units.mk0 (derivativeOfSeparating ht' t)
            (derivativeOfSeparating_ne_zero ht'))))
        (coeff_sub_principalDivisor_derivativeOfSeparating ht hF hk K hK ht')).hom =
      SchemeWeilDivisor.sheafMul
        (Additive.ofMul (Units.mk0 (derivativeOfSeparating ht' t)
          (derivativeOfSeparating_ne_zero ht'))) K := by
  rw [← cancel_mono (SchemeWeilDivisor.sheafι _), Category.assoc,
    relativeDifferentialsIsoDivisorSheaf_inv_hom_sheafι, SchemeWeilDivisor.sheafMul_ι,
    toMul_ofMul, Units.val_mk0]

end ShiftedDivisor

section Trivialization

variable [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  (hF : IsFunctionField k X.functionField) (hk : IsIntegrallyClosedIn k X.functionField)
  (hdim : ∀ y : X, coheight y ≤ 1) (g : X.functionFieldˣ)

omit [SheafOfModules.isInvertible X (X.relativeDifferentials k)] in
/-- If the divisor of `dt` is `div g` at every place of the function field, then the scheme
divisor `div g` and the Weil orders of `dt` agree at every codimension-one point. -/
lemma coeff_principalDivisor_eq_weilDifferentialOrder
    (h : weilDifferentialDivisor hF hk (weilDifferentialOfSeparating hF ht).property
      (coe_weilDifferentialOfSeparating_ne_zero hF ht) = Divisor.principal hF g)
    (y : CodimensionOnePoint X) :
    WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul g))
        y =
      weilDifferentialOrder hF hk (weilDifferentialOfSeparating hF ht).property
        (coe_weilDifferentialOfSeparating_ne_zero hF ht) (X.toPlace (k := k) (y : X)) := by
  rw [SchemeWeilDivisor.coeff_principalDivisor, ← coeff_weilDifferentialDivisor, h,
    Divisor.coeff_principal, CodimensionOnePoint.toPlace_ord, toMul_ofMul]

variable (hg : ∀ y : CodimensionOnePoint X,
  WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul g)) y =
    weilDifferentialOrder hF hk (weilDifferentialOfSeparating hF ht).property
      (coe_weilDifferentialOfSeparating_ne_zero hF ht) (X.toPlace (k := k) (y : X)))

/-- **A rational differential without zeros or poles trivializes `Ω_{X/k}`.** If the divisor of
`dt` agrees with the principal divisor of `g` at every codimension-one point of `X`, then `g⁻¹ dt`
has neither zeros nor poles on `X`, and reading a differential in the rational basis `g⁻¹ dt`
identifies `Ω_{X/k}` with `𝒪_X`. -/
def relativeDifferentialsIsoUnitOfPrincipal :
    @Iso X.Modules _ (X.relativeDifferentials k) (SheafOfModules.unit X.ringCatSheaf) :=
  relativeDifferentialsIsoDivisorSheaf ht hF hk hdim _ hg ≪≫
    SchemeWeilDivisor.sheafPrincipalDivisorIsoUnit hdim (Additive.ofMul g)

/-- The inverse of `relativeDifferentialsIsoUnitOfPrincipal` sends a regular function `a` to the
differential `a g⁻¹ dt`. -/
@[simp]
lemma rationalDifferential_relativeDifferentialsIsoUnitOfPrincipal_inv_app (U : X.Opens)
    [Nonempty U] (a : Γ(X, U)) :
    rationalDifferential k U
        ((relativeDifferentialsIsoUnitOfPrincipal ht hF hk hdim g hg).inv.app U a) =
      (X.germToFunctionField U a * ((g⁻¹ : X.functionFieldˣ) : X.functionField)) •
        KaehlerDifferential.D k X.functionField t := by
  -- The inverse principal-divisor trivialization, read in `𝒦_X`, is multiplication by `g⁻¹`.
  have h : (SchemeWeilDivisor.sheafι _).app U
      ((SchemeWeilDivisor.sheafPrincipalDivisorIsoUnit hdim (Additive.ofMul g)).inv.app U a) =
        (Scheme.rationalFunctionsMul X ((g⁻¹ : X.functionFieldˣ) : X.functionField)).app U
          ((Scheme.toRationalFunctions X).app U a) := by
    have he := congrArg (fun φ ↦ φ.app U a)
      (SchemeWeilDivisor.sheafPrincipalDivisorIsoUnit_inv_sheafι hdim (Additive.ofMul g))
    simp only [toMul_neg, toMul_ofMul] at he
    -- A composite of module morphisms evaluated on a section is the iterated application, by
    -- definition. `Scheme.Modules.Hom.comp_app_apply` cannot state this here, because it is
    -- stated for objects of `X.Modules`, whereas `SheafOfModules.unit X.ringCatSheaf` has type
    -- `SheafOfModules X.ringCatSheaf`, so neither rewriting nor `simp` with it applies.
    exact he
  -- The inverse of a composite isomorphism is the composite of the inverses, by definition.
  have hinv : (relativeDifferentialsIsoUnitOfPrincipal ht hF hk hdim g hg).inv.app U a =
      (relativeDifferentialsIsoDivisorSheaf ht hF hk hdim _ hg).inv.app U
          ((SchemeWeilDivisor.sheafPrincipalDivisorIsoUnit hdim (Additive.ofMul g)).inv.app U a) :=
    (rfl)
  rw [hinv, relativeDifferentialsIsoDivisorSheaf_inv_app, h,
    Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app,
    Scheme.rationalFunctionsEquiv_toRationalFunctions_app, mul_comm]

/-- The trivialization `relativeDifferentialsIsoUnitOfPrincipal` sends a differential to `g` times
its rational coefficient in `dt`, which is its coefficient in the basis `g⁻¹ dt`. -/
@[simp]
lemma germToFunctionField_relativeDifferentialsIsoUnitOfPrincipal_hom_app (U : X.Opens)
    [Nonempty U] (s : Γ(X.relativeDifferentials k, U)) :
    X.germToFunctionField U
        ((relativeDifferentialsIsoUnitOfPrincipal ht hF hk hdim g hg).hom.app U s) =
      (g : X.functionField) *
        (kaehlerBasisOfSeparating ht).coord () (rationalDifferential k U s) := by
  have hinv := rationalDifferential_relativeDifferentialsIsoUnitOfPrincipal_inv_app ht hF hk hdim g
    hg U ((relativeDifferentialsIsoUnitOfPrincipal ht hF hk hdim g hg).hom.app U s)
  rw [(relativeDifferentialsIsoUnitOfPrincipal ht hF hk hdim g hg).modules_hom_inv_id_app_apply U
    s] at hinv
  -- The coordinate of `f • dt` in the basis `dt` is `f`.
  rw [hinv, map_smul, Module.Basis.coord_apply, kaehlerBasisOfSeparating_repr_D,
    derivativeOfSeparating_self, smul_eq_mul, mul_one]
  -- The scalars `g` and `g⁻¹` cancel.
  rw [mul_left_comm, Units.mul_inv, mul_one]

include hdim hg in
/-- **The global generator of a trivial `Ω_{X/k}`.** If the divisor of `dt` agrees with `div g`
at every codimension-one point of `X`, the global differential `g⁻¹ dt` vanishes nowhere. Hence
`1 ↦ g⁻¹ dt` is an isomorphism `𝒪_X ≅ Ω_{X/k}`
(`Scheme.Modules.isIso_unitHomEquivTop_symm_iff_nonvanishingLocus_eq_top`). -/
theorem exists_nonvanishingLocus_eq_top_and_rationalDifferential_eq :
    ∃ s : Γ(X.relativeDifferentials k, ⊤),
      Scheme.Modules.nonvanishingLocus (X.relativeDifferentials k) s = ⊤ ∧
      rationalDifferential k ⊤ s =
        ((g⁻¹ : X.functionFieldˣ) : X.functionField) •
          KaehlerDifferential.D k X.functionField t := by
  let e := relativeDifferentialsIsoUnitOfPrincipal ht hF hk hdim g hg
  refine ⟨e.inv.app ⊤ (1 : Γ(X, ⊤)), ?_, ?_⟩
  · have h : Scheme.Modules.nonvanishingLocus (X.relativeDifferentials k)
        (e.inv.app ⊤ (1 : Γ(X, ⊤))) = X.basicOpen (1 : Γ(X, ⊤)) :=
      (Scheme.Modules.nonvanishingLocus_hom_app e.symm (U := ⊤) (1 : Γ(X, ⊤))).trans
        (Scheme.Modules.nonvanishingLocus_unit _)
    rwa [X.basicOpen_one] at h
  · rw [rationalDifferential_relativeDifferentialsIsoUnitOfPrincipal_inv_app, map_one, one_mul]

end Trivialization

section ProperCurve

variable [IsNoetherian X] [X.IsSeparated]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  (hF : IsFunctionField k X.functionField) (hk : IsIntegrallyClosedIn k X.functionField)
  (hdim : ∀ y : X, coheight y ≤ 1)
  (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))

omit [AlgebraicGeometry.IsNoetherian X]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)] in
/-- The scheme Weil divisor of the differential of a separating rational function. -/
def canonicalDivisorOfSeparating : SchemeWeilDivisor X :=
  (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).symm
    (weilDifferentialDivisor hF hk (weilDifferentialOfSeparating hF ht).property
      (coe_weilDifferentialOfSeparating_ne_zero hF ht))

omit [AlgebraicGeometry.IsNoetherian X]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)] in
/-- The coefficient of the divisor of `dt` at a codimension-one point is its Weil order. -/
@[simp]
lemma coeff_canonicalDivisorOfSeparating (y : CodimensionOnePoint X) :
    WeilDivisor.coeff (canonicalDivisorOfSeparating ht hF hk hdim hex) y =
      weilDifferentialOrder hF hk (weilDifferentialOfSeparating hF ht).property
        (coe_weilDifferentialOfSeparating_ne_zero hF ht) (X.toPlace (k := k) (y : X)) := by
  rw [canonicalDivisorOfSeparating, SchemeWeilDivisor.coeff_equivFunctionFieldDivisor_symm,
    coeff_weilDifferentialDivisor]

omit [AlgebraicGeometry.IsNoetherian X]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)] in
/-- Under the divisor equivalence, the scheme divisor of `dt` is its function-field divisor. -/
@[simp]
lemma equivFunctionFieldDivisor_canonicalDivisorOfSeparating :
    SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim
        (canonicalDivisorOfSeparating ht hF hk hdim hex) =
      weilDifferentialDivisor hF hk (weilDifferentialOfSeparating hF ht).property
        (coe_weilDifferentialOfSeparating_ne_zero hF ht) :=
  (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).apply_symm_apply _

include hF hk hdim hex in
/-- On a curve over an exact constant field with all the places of its function field, the
invertible sheaf of relative differentials is isomorphic to the Weil-differential canonical
bundle. The constant field need not be perfect. -/
theorem nonempty_iso_relativeDifferentials_canonicalBundle :
    Nonempty (X.relativeDifferentials k ≅
      (InvertibleSheaf.canonicalBundle hex hdim hF hk).obj) := by
  obtain ⟨t, ht, hsep⟩ := exists_transcendental_and_isSeparable_adjoin_of_isInvertible hF
  let := hsep
  let ω := weilDifferentialOfSeparating hF ht
  have hω : (ω : Module.Dual k (repartitionSpace k X.functionField)) ≠ 0 :=
    coe_weilDifferentialOfSeparating_ne_zero hF ht
  let K := canonicalDivisorOfSeparating ht hF hk hdim hex
  have hK := coeff_canonicalDivisorOfSeparating ht hF hk hdim hex
  obtain ⟨e⟩ := InvertibleSheaf.nonempty_iso_canonicalBundle_sheaf hex hdim hF hk (K := K) (by
    dsimp only [K]
    rw [equivFunctionFieldDivisor_canonicalDivisorOfSeparating]
    exact divisorClass_weilDifferentialDivisor hF hk ω.property hω)
  exact ⟨relativeDifferentialsIsoDivisorSheaf ht hF hk hdim K hK ≪≫ e.symm⟩

include hF hk hdim hex in
/-- Over an exact constant field, the dual of `H¹(X, L)` is linearly equivalent to
`H⁰(X, Ω_{X/k} ⊗ L⁻¹)`, by the identification of the differential line bundle with the canonical
bundle. This asserts only the existence of a noncanonical linear equivalence, not a natural
duality pairing. -/
theorem nonempty_cohomologyOneDualEquivCohomologyZero_differentials_tensor_dual
    (L : InvertibleSheaf X) :
    Nonempty (Module.Dual k (Scheme.Modules.Cohomology L.obj 1) ≃ₗ[k]
      Scheme.Modules.Cohomology
        (InvertibleSheaf.tensorProduct ⟨X.relativeDifferentials k, inferInstance⟩
          (InvertibleSheaf.dual L)).obj 0) := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle hF hk hdim hex
  exact InvertibleSheaf.nonempty_cohomologyOneDualEquivCohomologyZero_tensor_dual
    hex hdim hF hk L
      ⟨X.relativeDifferentials k, inferInstance⟩ (LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩)

include hF hk hdim hex in
/-- **The global differentials form a space of dimension the genus.** Over an exact constant
field, `dim H⁰(X, Ω_{X/k}) = g`, where `g = dim H¹(X, 𝒪_X)`. -/
theorem finrank_cohomology_zero_relativeDifferentials :
    haveI := (Scheme.Modules.finiteDimensional_cohomology_congr k
      (SchemeWeilDivisor.sheafZeroIsoTrivial hdim) 1).mp
        (SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0)
    finrank k (Scheme.Modules.Cohomology (X.relativeDifferentials k) 0) = X.genus k := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle hF hk hdim hex
  exact InvertibleSheaf.finrank_cohomology_zero_eq_genus_of_mk_eq_canonicalBundle hex hdim hF hk
    ⟨X.relativeDifferentials k, inferInstance⟩ (LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩)

include hF hk hdim hex in
/-- Over an exact constant field, `H¹(X, Ω_{X/k})` is one-dimensional. -/
theorem finrank_cohomology_one_relativeDifferentials :
    finrank k (Scheme.Modules.Cohomology (X.relativeDifferentials k) 1) = 1 := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle hF hk hdim hex
  exact InvertibleSheaf.finrank_cohomology_one_eq_one_of_mk_eq_canonicalBundle hex hdim hF hk
    ⟨X.relativeDifferentials k, inferInstance⟩ (LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩)

include hF hk hdim hex in
/-- **The Riemann–Roch theorem with the sheaf of differentials.** Over an exact constant field,
every line bundle `L` satisfies

`dim H⁰(X, L) - dim H⁰(X, Ω_{X/k} ⊗ L⁻¹) = deg L + 1 - g`,

where `deg L = χ(L) - χ(𝒪_X)` is the Euler-characteristic degree and `g = dim H¹(X, 𝒪_X)`. -/
theorem finrank_cohomology_zero_sub_finrank_cohomology_zero_differentials_tensor_dual
    (L : InvertibleSheaf X) :
    haveI := (Scheme.Modules.finiteDimensional_cohomology_congr k
      (SchemeWeilDivisor.sheafZeroIsoTrivial hdim) 1).mp
        (SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0)
    (finrank k (Scheme.Modules.Cohomology L.obj 0) : ℤ) -
        finrank k (Scheme.Modules.Cohomology
          (InvertibleSheaf.tensorProduct ⟨X.relativeDifferentials k, inferInstance⟩
            (InvertibleSheaf.dual L)).obj 0) =
      L.eulerDegree k + 1 - X.genus k := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle hF hk hdim hex
  exact InvertibleSheaf.finrank_cohomology_zero_sub_finrank_cohomology_zero_tensor_dual
    hex hdim hF hk L
      ⟨X.relativeDifferentials k, inferInstance⟩ (LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩)

include hF hk hdim hex in
/-- **The sheaf of differentials of a proper curve has degree `2g - 2`.** Over an exact constant
field, the Euler-characteristic degree of `Ω_{X/k}` is `2g - 2`, where
`g = dim H¹(X, 𝒪_X)`. -/
theorem eulerDegree_relativeDifferentials [IsProper (X ↘ Spec (.of k))] :
    haveI := (Scheme.Modules.finiteDimensional_cohomology_congr k
      (SchemeWeilDivisor.sheafZeroIsoTrivial hdim) 1).mp
        (SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0)
    InvertibleSheaf.eulerDegree k (⟨X.relativeDifferentials k, inferInstance⟩ : InvertibleSheaf X) =
      2 * X.genus k - 2 := by
  obtain ⟨e⟩ := nonempty_iso_relativeDifferentials_canonicalBundle hF hk hdim hex
  rw [InvertibleSheaf.eulerDegree_congr k e]
  exact InvertibleSheaf.eulerDegree_canonicalBundle hex hdim hF hk

end ProperCurve

end

end TauCeti.AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Function.Frame
public import TauCeti.Geometry.Manifold.Lorentzian.Acoustical.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Generator.Basic
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Acoustical functions are optical functions, and their levels are sound-null hypersurfaces

Let `F = (c, v)` be a sound-cone field of class `C^k` with `c ≠ 0` on an open subset `U` of
`ℝ × E`, with its acoustical metric `g` on `U`, and let `u` be an acoustical function of `F` on `U`.
Then `u` is an optical function of `g`, and its null normal is

`-grad u = μ⁻¹ L`,

where `L = ∂_t + v - c N`, with `N = ∇u/|∇u|` the unit spatial normal of the levels, is the null
generator normalised by `L t = 1` and `μ` is the inverse foliation density. So the levels of `u` are
null hypersurfaces of `g` with null normal `L`. When `F` is `C¹` and `u` is `C²`, the integral
curves of `L` in `U` are the null generators of the levels: they are pregeodesics of the Levi-Civita
connection of `g`, they stay in a level of `u`, and they are parametrized by the time `t` up to a
translation. Their velocity `L` is future-directed.

The metric and the levels need an open set. An acoustical function on a slab `[t₀, t₁) × E`, for
instance that of `TauCeti.CompressibleEuler.exists_isAcousticalFunction_slab`, restricts to the open
slab by `TauCeti.CompressibleEuler.IsAcousticalFunction.mono`; see
`TauCeti.CompressibleEuler.IsAcousticalFunction.isOpticalFunctionOn_slab`.

## Main definitions

* `TauCeti.CompressibleEuler.Acoustical.nullGeneratorField`: the null generator `L` as a vector
  field on the manifold `U`.

## Main results

In the namespace `TauCeti.CompressibleEuler.IsAcousticalFunction`:

* `neg_gradient_eq_smul_nullGeneratorField`: `-grad u = μ⁻¹ L`.
* `isOpticalFunctionOn`: acoustical functions are optical functions.
* `isNullHypersurface_level`: their levels are null hypersurfaces with null normal `L`.
* `isPregeodesicOn_of_isMIntegralCurveOn_nullGeneratorField` and
  `eq_of_isMIntegralCurveOn_nullGeneratorField`: the integral curves of `L` are pregeodesics in the
  levels.

In the namespace `TauCeti.CompressibleEuler`:

* `Acoustical.fst_sub_fst_of_isMIntegralCurveOn_nullGeneratorField`: the integral curves of `L` are
  parametrized by time.
* `isOpticalFunctionOn_uniformAcousticalMetric`: the plane sound fronts of a uniform flow.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, §2.1.
-/

public section

noncomputable section

open Bundle LinearMap.BilinForm Module Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ∞ω} {F : ℝ × E → ℝ × E} {U : Opens (ℝ × E)} {u : ℝ × E → ℝ}

/-- The differential on the manifold `U` of the restriction of `u` is the derivative of `u` within
`U`, applied to the components of the tangent vector. -/
private theorem mvfderiv_restrict_apply (p : U) (w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (fun q : U ↦ u q) p w =
      fderivWithin ℝ u U p (openTangentSpaceModelSpaceEquiv p w) := by
  rw [fderivWithin_of_isOpen U.isOpen p.property, mvfderiv_comp_subtypeVal_prod_apply]

namespace Acoustical

variable [CompleteSpace E]

/-- The null generator `L = ∂_t + v - c N`, `N = ∇u/|∇u|`, of the levels of `u`, as a vector field
on the open submanifold `U` of `ℝ × E`. -/
def nullGeneratorField (F : ℝ × E → ℝ × E) (U : Opens (ℝ × E)) (u : ℝ × E → ℝ) (p : U) :
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p :=
  (openTangentSpaceModelSpaceEquiv p).symm (nullGenerator F U u p)

/-- The components in `ℝ × E` of the null generator field are the null generator. -/
@[simp]
theorem openTangentSpaceModelSpaceEquiv_nullGeneratorField (F : ℝ × E → ℝ × E) (U : Opens (ℝ × E))
    (u : ℝ × E → ℝ) (p : U) :
    openTangentSpaceModelSpaceEquiv p (nullGeneratorField F U u p) = nullGenerator F U u p :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- The null generator field vanishes nowhere, since its time component is `1`. -/
theorem nullGeneratorField_ne_zero (F : ℝ × E → ℝ × E) (U : Opens (ℝ × E)) (u : ℝ × E → ℝ)
    (p : U) : nullGeneratorField F U u p ≠ 0 := fun h ↦ by
  simpa [h] using congrArg Prod.fst (openTangentSpaceModelSpaceEquiv_nullGeneratorField F U u p)

/-- The integral curves of the null generator are parametrized by time, up to a translation: the
time elapsed along the curve is the difference of the parameters. -/
theorem fst_sub_fst_of_isMIntegralCurveOn_nullGeneratorField {γ : ℝ → U}
    {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (nullGeneratorField F U u) s) (hs : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : (γ b).val.1 - (γ a).val.1 = b - a := by
  have key : (γ a).val.1 - a = (γ b).val.1 - b := by
    refine IsPreconnected.eq_of_hasDerivWithinAt_zero (f := fun t ↦ (γ t).val.1 - t) hs
      (fun t ht ↦ ?_) ha hb
    have h := hasDerivWithinAt_comp_curve (g := fun q : U ↦ q.val.1)
      ((contMDiff_comp_subtypeVal_prod_iff.mpr (contDiff_fst (n := 1)).contDiffOn).mdifferentiable
        one_ne_zero (γ t)) (hγ t ht)
    rw [mvfderiv_restrict_apply (u := Prod.fst),
      openTangentSpaceModelSpaceEquiv_nullGeneratorField,
      fderivWithin_of_isOpen U.isOpen (γ t).property, fderiv_fst, ContinuousLinearMap.coe_fst',
      nullGenerator_fst] at h
    exact (h.sub (hasDerivWithinAt_id t s)).congr_deriv (sub_self 1)
  linarith

end Acoustical

open Acoustical

namespace IsAcousticalFunction

/-- An acoustical function is constant along the integral curves of its null generator with
preconnected parameter set, so these stay in a level. -/
theorem eq_of_isMIntegralCurveOn_nullGeneratorField [CompleteSpace E]
    (hu : IsAcousticalFunction F U u) {γ : ℝ → U} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (nullGeneratorField F U u) s) (hs : IsPreconnected s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : u (γ a) = u (γ b) := by
  refine IsPreconnected.eq_of_hasDerivWithinAt_zero (f := fun t ↦ u (γ t)) hs (fun t ht ↦ ?_) ha hb
  have h := hasDerivWithinAt_comp_curve (g := fun q : U ↦ u q)
    ((contMDiff_comp_subtypeVal_prod_iff.mpr hu.contDiffOn).mdifferentiable one_ne_zero (γ t))
    (hγ t ht)
  rwa [mvfderiv_restrict_apply, openTangentSpaceModelSpaceEquiv_nullGeneratorField,
    hu.fderivWithin_apply_nullGenerator_eq_zero (γ t).property] at h

variable [FiniteDimensional ℝ E] (hu : IsAcousticalFunction F U u)
  (hF : ContDiffOn ℝ k F U) (hF₀ : ∀ p ∈ U, (F p).1 ≠ 0)

include hu

/-- **The null normal of an acoustical function.** The metric gradient of an acoustical function `u`
for the acoustical metric satisfies `-grad u = μ⁻¹ L`, with `L` the null generator normalised by
`L t = 1` and `μ` the inverse foliation density. -/
theorem neg_gradient_eq_smul_nullGeneratorField (p : U) :
    -(euclideanAcousticalMetric hF hF₀).val.gradient (fun q : U ↦ u q) p =
      (mu F U u p)⁻¹ • nullGeneratorField F U u p := by
  rw [neg_eq_iff_eq_neg, eq_comm, ContMDiffNondegenerateMetric.eq_gradient_iff]
  intro w
  rw [LorentzianMetric.val_apply, euclideanAcousticalMetric_apply, mvfderiv_restrict_apply, map_neg,
    map_smul, openTangentSpaceModelSpaceEquiv_nullGeneratorField, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, hu.acousticalForm_nullGenerator p.property,
    smul_eq_mul, neg_mul, mul_neg, neg_neg,
    inv_mul_cancel_left₀
      (mu_ne_zero (hu.fderivWithin_comp_inr_ne_zero p p.property) (hF₀ p p.property))]

/-- The null generator is `L = μ (-grad u)`. -/
theorem nullGeneratorField_eq_smul_neg_gradient (p : U) :
    nullGeneratorField F U u p =
      mu F U u p • -(euclideanAcousticalMetric hF hF₀).val.gradient (fun q : U ↦ u q) p := by
  rw [hu.neg_gradient_eq_smul_nullGeneratorField,
    smul_inv_smul₀ (mu_ne_zero (hu.fderivWithin_comp_inr_ne_zero p p.property) (hF₀ p p.property))]

/-- The null generator is a null vector of the acoustical metric. -/
theorem isNull_nullGeneratorField (p : U) :
    (euclideanAcousticalMetric hF hF₀ p).toBilinForm.IsNull (nullGeneratorField F U u p) := by
  rw [isNull_iff, ContinuousLinearMap.toBilinForm_apply, euclideanAcousticalMetric_apply,
    openTangentSpaceModelSpaceEquiv_nullGeneratorField]
  exact ⟨(isNull_iff.mp
      (isNull_nullGenerator (hu.fderivWithin_comp_inr_ne_zero p p.property))).1,
    nullGeneratorField_ne_zero F U u p⟩

/-- The null generator is future-directed for the time orientation of the material field. -/
theorem isFutureCausal_nullGeneratorField (p : U) :
    (euclideanAcousticalTimeOrientation hF hF₀).IsFutureCausal (nullGeneratorField F U u p) := by
  rw [isFutureCausal_euclideanAcousticalTimeOrientation_iff,
    openTangentSpaceModelSpaceEquiv_nullGeneratorField, nullGenerator_fst, nullGenerator_snd,
    one_smul, sub_sub_cancel_left, norm_neg, norm_smul,
    norm_normal (hu.fderivWithin_comp_inr_ne_zero p p.property), mul_one, mul_one,
    Real.norm_eq_abs, sq_abs]
  exact ⟨one_pos, le_rfl⟩

/-- **Acoustical functions are optical functions.** An acoustical function on an open set `U` of a
sound-cone field `F = (c, v)` with `c ≠ 0`, of any class `C^k`, is an optical function of its
acoustical metric. -/
theorem isOpticalFunctionOn :
    (euclideanAcousticalMetric hF hF₀).val.IsOpticalFunctionOn (fun q : U ↦ u q) univ where
  isOpen := isOpen_univ
  contMDiffOn := (contMDiff_comp_subtypeVal_prod_iff.mpr hu.contDiffOn).contMDiffOn
  mvfderiv_ne_zero p _ h := hu.fderivWithin_comp_inr_ne_zero p p.property <| by
    ext x
    have := congr($h ((openTangentSpaceModelSpaceEquiv p).symm (0, x)))
    rwa [mvfderiv_restrict_apply, ContinuousLinearEquiv.apply_symm_apply] at this
  eikonal p _ := by
    have h := (isNull_iff.mp (hu.isNull_nullGeneratorField hF hF₀ p)).1
    rw [ContinuousLinearMap.toBilinForm_apply] at h
    rw [← neg_neg (ContMDiffNondegenerateMetric.gradient _ _ p),
      hu.neg_gradient_eq_smul_nullGeneratorField, LorentzianMetric.val_apply]
    simp [h]

/-- **The levels of an acoustical function are sound-null hypersurfaces.** Each level
`{p ∈ U | u p = a}` of an acoustical function, with its regular-level atlas, is embedded in `U` as a
null hypersurface of the acoustical metric, with null normal the null generator `L`. -/
theorem isNullHypersurface_level {n : ℕ} (hn : n = finrank ℝ E) (a : ℝ) :
    letI := (hu.isOpticalFunctionOn hF hF₀).levelChartedSpace (n := n)
      (by rw [finrank_prod, finrank_self, hn, add_comm]) a
    (euclideanAcousticalMetric hF hF₀).val.IsNullHypersurface 𝓘(ℝ, Fin n → ℝ)
        (Subtype.val : {p : U // p ∈ univ ∧ u p = a} → U) ∧
      (euclideanAcousticalMetric hF hF₀).val.IsNormalOn 𝓘(ℝ, Fin n → ℝ)
        (Subtype.val : {p : U // p ∈ univ ∧ u p = a} → U)
        (fun p ↦ nullGeneratorField F U u p.val) univ := by
  let := (hu.isOpticalFunctionOn hF hF₀).levelChartedSpace (n := n)
    (by rw [finrank_prod, finrank_self, hn, add_comm]) a
  have h := (hu.isOpticalFunctionOn hF hF₀).isNullHypersurface_level (n := n)
    (by rw [finrank_prod, finrank_self, hn, add_comm]) a
  have hμ : ContDiffOn ℝ 0 (mu F U u) U :=
    contDiffOn_mu U.isOpen.uniqueDiffOn (hF.of_le zero_le)
      (by simpa only [zero_add] using hu.contDiffOn) hu.fderivWithin_comp_inr_ne_zero
  refine ⟨h.1, ?_⟩
  simpa only [← hu.nullGeneratorField_eq_smul_neg_gradient hF hF₀] using
    h.2.smul (c := fun p ↦ mu F U u p.val)
      (hμ.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
        fun p ↦ p.val.property).continuousOn
      fun p _ ↦
        mu_ne_zero (hu.fderivWithin_comp_inr_ne_zero _ p.val.property) (hF₀ _ p.val.property)

/-- **The null generators of the levels of an acoustical function.** For a `C¹` sound-cone field and
a `C²` acoustical function, the integral curves of the null generator `L`, on parameter sets with
unique derivatives, are pregeodesics of the acoustical metric. -/
theorem isPregeodesicOn_of_isMIntegralCurveOn_nullGeneratorField {γ : ℝ → U} {s : Set ℝ}
    (hk : 1 ≤ k) (hu2 : ContDiffOn ℝ 2 u U)
    {cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × E)
      (fun p : U ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p)}
    (hcov : (euclideanAcousticalMetric hF hF₀).val.IsLeviCivitaConnection cov)
    (hγ : IsMIntegralCurveOn γ (nullGeneratorField F U u) s) (hs : UniqueDiffOn ℝ s) :
    cov.IsPregeodesicOn γ s := by
  have hu2' : ContDiffOn ℝ (1 + 1) u U := by rwa [one_add_one_eq_two]
  refine (hu.isOpticalFunctionOn hF hF₀).isPregeodesicOn_of_isMIntegralCurveOn_smul hcov hk
    (contMDiff_comp_subtypeVal_prod_iff.mpr hu2).contMDiffOn (f := fun p : U ↦ mu F U u p)
    (contMDiff_comp_subtypeVal_prod_iff.mpr (contDiffOn_mu U.isOpen.uniqueDiffOn (hF.of_le hk) hu2'
      hu.fderivWithin_comp_inr_ne_zero)).contMDiffOn
    (fun p _ ↦ mu_ne_zero (hu.fderivWithin_comp_inr_ne_zero p p.property) (hF₀ p p.property)) ?_
    hs (mapsTo_univ _ _)
  simpa only [← hu.nullGeneratorField_eq_smul_neg_gradient hF hF₀] using hγ

end IsAcousticalFunction

variable [FiniteDimensional ℝ E]

/-- **Acoustical functions on a slab.** An acoustical function on a slab `[t₀, t₁) × E`, for example
that of `exists_isAcousticalFunction_slab`, is an optical function of the acoustical metric on the
open slab `(t₀, t₁) × E`. -/
theorem IsAcousticalFunction.isOpticalFunctionOn_slab {t₀ t₁ : ℝ}
    (hu : IsAcousticalFunction F (Ico t₀ t₁ ×ˢ univ) u)
    (hF : ContDiffOn ℝ k F (Ico t₀ t₁ ×ˢ univ)) (hF₀ : ∀ p ∈ Ico t₀ t₁ ×ˢ univ, (F p).1 ≠ 0) :
    (euclideanAcousticalMetric (U := ⟨Ioo t₀ t₁ ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩)
        (hF.mono (prod_mono_left Ioo_subset_Ico_self))
        (fun p hp ↦ hF₀ p (prod_mono_left Ioo_subset_Ico_self hp))).val.IsOpticalFunctionOn
      (fun q ↦ u q) univ :=
  (hu.mono (isOpen_Ioo.prod isOpen_univ).uniqueDiffOn
    (prod_mono_left Ioo_subset_Ico_self)).isOpticalFunctionOn _ _

/-- **Plane sound fronts.** For a uniform flow of sound speed `c ≠ 0` and velocity `v`, and a unit
vector `e`, the function `(⟪v, e⟫ + c) (t - t₀) - ⟪e, x⟫` is an optical function of the acoustical
metric. Its levels are the null hyperplanes `⟪e, x⟫ = (⟪v, e⟫ + c) (t - t₀) + const`. -/
theorem isOpticalFunctionOn_uniformAcousticalMetric (U : Opens (ℝ × E)) {c : ℝ} (hc : c ≠ 0)
    (v : E) {e : E} (he : ‖e‖ = 1) (t₀ : ℝ) :
    (uniformAcousticalMetric k U c hc v).val.IsOpticalFunctionOn
      (fun q : U ↦ (⟪v, e⟫_ℝ + c) * (q.val.1 - t₀) - ⟪e, q.val.2⟫_ℝ) univ := by
  rw [uniformAcousticalMetric_def]
  exact (isAcousticalFunction_const U.isOpen.uniqueDiffOn c v he t₀).isOpticalFunctionOn _ _

end TauCeti.CompressibleEuler

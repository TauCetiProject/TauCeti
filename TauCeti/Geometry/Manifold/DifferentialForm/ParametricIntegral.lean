/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family

/-!
# Integrals of families of differential forms

Let `θ a`, for `a` in a manifold of parameters `N` carrying a measure `μ`, be differential forms on
a manifold `M`. Their **parametric integral** (`TauCeti.RoughForm.parametricIntegral`) is the form

`(∫ θ)_x (v₁, …, vₖ) = ∫ θ_a x (v₁, …, vₖ) dμ(a)`,

integrated pointwise in the space of alternating maps on the model vector space. The main instance
is the time average `θ_X = ∫₀¹ θ_(X,t) dt` of the time-dependent one-forms `θ_(X,t) = ι_(X_t) ω` of
a time-dependent symplectic vector field, for `μ` the Lebesgue measure restricted to `[0, 1]`: the
period character of the closed action one-form of a symplectomorphism perturbed by `X` is
`P(A) = −⟨[σ^f], A⟩ + ⟨[θ_X], ∂f A⟩`, whose flux term is the transgression of `θ_X`.

The family is assumed jointly regular: the section `(a, x) ↦ θ_a x` of the bundle of alternating
maps along the projection `N × M → M` is `C^n` at every point `(a, x)` with `a` in a compact set `K`
of finite measure, and `μ` is restricted to `K`. The slices of a `C^n` form on `N × M` are such a
family (`TauCeti.contMDiff_mpullback_prodMk_form`). Then:

* the integral is a `C^n` form (`TauCeti.RoughForm.isSmoothForm_parametricIntegral`): read in a
  bundle chart, it is the integral of the readings of the `θ_a`, which are jointly `C^n` in the
  point and the parameter, so `IsCompact.contMDiffAt_parametric_setIntegral` applies;
* on a boundaryless manifold, for `n ≥ 1`, the exterior derivative commutes with the integral,
  `d (∫ θ) = ∫ d θ` (`TauCeti.RoughForm.mextDeriv_parametricIntegral`): in a chart, the coordinate
  expression of the integral is the integral of the coordinate expressions, and the exterior
  derivative is taken under the integral sign
  (`IsCompact.extDeriv_setIntegral_of_contMDiffAt`). So the integral of closed forms is closed
  (`TauCeti.RoughForm.mextDeriv_parametricIntegral_eq_zero`);
* for one-forms, the line integral along a `C¹` curve is the integral of the line integrals
  (`TauCeti.RoughForm.pathIntegral_parametricIntegral`), by Fubini's theorem: pulled back to the
  parameter line, the family is jointly continuous in the parameter and the time
  (`ContMDiffAt.mpullback_form_family_of_family`).

The average `TauCeti.SmoothForm.measureAverage` of a form over a compact group action is the
parametric integral over the whole group of the family of pullbacks `(a •)^* α`.

## Main definitions

* `TauCeti.RoughForm.parametricIntegral μ θ`: the pointwise integral of a family of forms.

## Main results

* `TauCeti.RoughForm.parametricIntegral_smul`, `TauCeti.RoughForm.parametricIntegral_add`: the
  integral is linear in the family.
* `TauCeti.RoughForm.parametricIntegral_apply`: the value of the integral on tangent vectors is
  the integral of the values.
* `TauCeti.RoughForm.inChartAt_parametricIntegral_eventuallyEq`: on a boundaryless manifold, the
  coordinate expression of the integral is the integral of the coordinate expressions.
* `IsCompact.integrableOn_apply_family`: the values of a jointly continuous family are integrable
  over a compact set of parameters of finite measure.
* `TauCeti.RoughForm.isSmoothForm_parametricIntegral`: the integral of a jointly `C^n` family over
  a compact set of parameters is `C^n`.
* `TauCeti.RoughForm.mextDeriv_parametricIntegral`: on a boundaryless manifold, the exterior
  derivative of the integral is the integral of the exterior derivatives.
* `TauCeti.RoughForm.mextDeriv_parametricIntegral_eq_zero`: the integral of closed forms is closed.
* `TauCeti.RoughForm.pathIntegral_parametricIntegral`: line integrals of the integral are the
  integrals of the line integrals.
* `TauCeti.continuous_pathIntegral_family`, `TauCeti.continuousOn_pathIntegral_family`: line
  integrals of a jointly continuous family of one-forms along a jointly `C¹` family of curves depend
  continuously on the parameter.
-/

public section

noncomputable section

open Bundle MeasureTheory Function Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

variable [MeasurableSpace N]

/-- **The parametric integral of a family of differential forms**: the form whose value at `x` is
the integral `∫ θ_a x dμ(a)`, taken in the space `E [⋀^Fin k]→L[ℝ] F` of alternating maps on the
model vector space. It is meaningful for a family whose values at `x` are integrable, for instance
a jointly continuous family integrated over a compact set of finite measure. -/
def parametricIntegral (μ : Measure N) (θ : N → RoughForm I M F k) : RoughForm I M F k :=
  -- `TangentSpace I x` is definitionally `E` and `Trivial M F x` is `F`. The `@id` ascriptions
  -- read the values as alternating maps on `E`, so that they can be integrated in the normed space
  -- `E [⋀^Fin k]→L[ℝ] F`, which carries the norm that the fibre `T_x M [⋀^Fin k]→L[ℝ] F` lacks.
  fun x ↦ @id (E [⋀^Fin k]→L[ℝ] F) (∫ a, @id (E [⋀^Fin k]→L[ℝ] F) (θ a x) ∂μ)

variable (μ : Measure N) (θ : N → RoughForm I M F k)

/-- The parametric integral at `x` is the integral of the values at `x`, read as alternating maps
on the model vector space. -/
theorem parametricIntegral_def (x : M) :
    @id (E [⋀^Fin k]→L[ℝ] F) (parametricIntegral μ θ x) =
      ∫ a, @id (E [⋀^Fin k]→L[ℝ] F) (θ a x) ∂μ :=
  (rfl)

/-- The parametric integral is homogeneous in the family. -/
theorem parametricIntegral_smul (c : ℝ) :
    parametricIntegral μ (fun a ↦ c • θ a) = c • parametricIntegral μ θ :=
  funext fun x ↦ integral_smul c fun a ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ a x)

/-- The parametric integral is additive in the family, when the values at every point are
integrable. -/
theorem parametricIntegral_add (η : N → RoughForm I M F k)
    (hθ : ∀ x, Integrable (fun a ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ a x)) μ)
    (hη : ∀ x, Integrable (fun a ↦ @id (E [⋀^Fin k]→L[ℝ] F) (η a x)) μ) :
    parametricIntegral μ (fun a ↦ θ a + η a) =
      parametricIntegral μ θ + parametricIntegral μ η :=
  -- `integral_add` is elaborated on its own, in `E [⋀^Fin k]→L[ℝ] F`: against the goal it would
  -- look for a norm on the fibre `T_x M [⋀^Fin k]→L[ℝ] F`, which has none.
  funext fun x ↦ (integral_add (hθ x) (hη x) :)

variable [CompleteSpace F]

/-- **The value of the parametric integral on tangent vectors** is the integral of the values, when
the values at `x` are integrable. -/
theorem parametricIntegral_apply {x : M}
    (hθ : Integrable (fun a ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ a x)) μ)
    (v : Fin k → TangentSpace I x) :
    parametricIntegral μ θ x v = ∫ a, θ a x v ∂μ :=
  (ContinuousLinearMap.integral_comp_comm (ContinuousAlternatingMap.apply ℝ E F v) hθ).symm

end RoughForm

/-! ### Readings in bundle charts -/

variable [IsManifold I ∞ M]

/-- In the trivialization at `x₀`, the parametric integral is the integral of the trivialized
forms. -/
private theorem trivializationAt_parametricIntegral [MeasurableSpace N] (μ : Measure N)
    (θ : N → RoughForm I M F k) (x₀ : M) {x : M} (hx : x ∈ (chartAt H x₀).source) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀
        ⟨x, RoughForm.parametricIntegral μ θ x⟩).2 =
      ∫ a, (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀ ⟨x, θ a x⟩).2 ∂μ :=
  -- The trivialization at `x₀`, read on the model space, is a continuous linear automorphism of
  -- the fibre over `x`, so it commutes with the integral.
  (((trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀).continuousLinearEquivAt ℝ x
    (by simpa using hx)).integral_comp_comm fun a ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ a x)).symm

/-- Near the chart point of `x`, the coordinate expression of the parametric integral in the chart
at `x` is the integral of the coordinate expressions of the forms. -/
theorem RoughForm.inChartAt_parametricIntegral_eventuallyEq [I.Boundaryless] [MeasurableSpace N]
    (μ : Measure N) (θ : N → RoughForm I M F k) (x : M) :
    (RoughForm.parametricIntegral μ θ).inChartAt x =ᶠ[𝓝 (extChartAt I x x)]
      fun z ↦ ∫ a, (θ a).inChartAt x z ∂μ := by
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
  rw [RoughForm.inChartAt_eq_trivializationAt _ x hz]
  refine (trivializationAt_parametricIntegral _ θ x (extChartAt_symm_mem_chart_source hz)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun a ↦
    (RoughForm.inChartAt_eq_trivializationAt _ x hz).symm)

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞}

omit [IsManifold I ∞ M] in
/-- **Line integrals depend continuously on the parameter.** If the section `(p, x) ↦ θ_p x` of a
family of one-forms is jointly continuous and the curves `γ_p` are jointly `C¹` in the parameter and
the time, then the line integral of `θ_p` along `γ_p` over a fixed interval depends continuously on
`p`. -/
theorem continuous_pathIntegral_family [IsManifold I 1 M] [IsManifold J 1 N]
    {θ : N → RoughForm I M F 1} {γ : N → ℝ → M}
    (hθ : ∀ p x, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (p, x))
    (hγ : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I 1 (uncurry γ)) (a b : ℝ) :
    Continuous fun p ↦ pathIntegral (θ p) (γ p) a b := by
  simp only [pathIntegral_def]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p t ↦ θ p (γ p t) fun _ ↦ Manifold.curveVelocity I (γ p) t)
    (continuous_iff_continuousAt.2 fun q ↦
      (hθ q.1 _).continuousAt_apply_curveVelocity_family_of_family (hγ q)) a b

omit [IsManifold I ∞ M] in
/-- **Line integrals depend continuously on a parameter in an interval.** For a family of one-forms
`θ_p`, `p ∈ ℝ`, whose section `(p, x) ↦ θ_p x` is jointly continuous at the parameters
`p ∈ [a, b]`, and curves `γ_p` jointly `C¹` in the parameter and the time, the line integral of
`θ_p` along `γ_p` over a fixed interval depends continuously on `p ∈ [a, b]`. -/
theorem continuousOn_pathIntegral_family [IsManifold I 1 M] {θ : ℝ → RoughForm I M F 1}
    {γ : ℝ → ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hθ : ∀ x, ∀ p ∈ Icc a b, ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (p, x))
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 1 (uncurry γ)) (c d : ℝ) :
    ContinuousOn (fun p ↦ pathIntegral (θ p) (γ p) c d) (Icc a b) := by
  -- Clamping the parameter of the forms to `[a, b]` gives a family that is jointly continuous at
  -- every parameter, and agrees with `θ` on `[a, b]`.
  set r : ℝ → ℝ := fun p ↦ projIcc a b hab p
  have hr : Continuous r := continuous_subtypeVal.comp continuous_projIcc
  have hθr (p : ℝ) (x : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) q.2 (θ (r q.1) q.2))
      (p, x) :=
    (hθ x (r p) (projIcc a b hab p).property).comp (p, x)
      (contMDiff_zero_iff.2 ((hr.comp continuous_fst).prodMk continuous_snd)).contMDiffAt
  refine (continuous_pathIntegral_family (θ := fun p ↦ θ (r p)) hθr hγ c d).continuousOn.congr
    fun p hp ↦ ?_
  simp only [r, projIcc_of_mem hab hp]

variable [MeasurableSpace N] {μ : Measure N} {K : Set N}

/-- The values at `x` of a family of forms that is jointly continuous at the points of a compact set
`K` of parameters of finite measure are integrable over `K`. -/
theorem _root_.IsCompact.integrableOn_apply_family [T2Space N] [OpensMeasurableSpace N]
    {θ : N → RoughForm I M F k} (hK : IsCompact K) (hμK : μ K ≠ ⊤) {x : M}
    (hθ : ∀ a ∈ K, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    IntegrableOn (fun a ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ a x)) K μ :=
  (continuousOn_of_forall_continuousAt fun a ha ↦
    (hθ a ha).continuousAt_apply_family).integrableOn_of_subset_isCompact hK hK.measurableSet
      subset_rfl hμK

namespace RoughForm

variable [T2Space N] [OpensMeasurableSpace N]

/-- **The value of the parametric integral over a compact set of parameters** on tangent vectors is
the integral of the values, for a family that is jointly continuous at the points of the compact set
`K` of finite measure. -/
theorem parametricIntegral_restrict_apply [CompleteSpace F] {θ : N → RoughForm I M F k}
    (hK : IsCompact K) (hμK : μ K ≠ ⊤) {x : M}
    (hθ : ∀ a ∈ K, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x))
    (v : Fin k → TangentSpace I x) :
    parametricIntegral (μ.restrict K) θ x v = ∫ a in K, θ a x v ∂μ :=
  parametricIntegral_apply _ θ (hK.integrableOn_apply_family hμK hθ) v

/-- **The parametric integral of a jointly `C^n` family is `C^n`.** If the section
`(a, x) ↦ θ_a x` of the bundle of alternating maps along the projection `N × M → M` is `C^n` at
every point `(a, x)` with `a` in a compact set `K` of finite measure, then the integral of the
family over `K` is a `C^n` form. -/
theorem isSmoothForm_parametricIntegral [IsManifold J n N] {θ : N → RoughForm I M F k}
    (hK : IsCompact K) (hμK : μ K ≠ ⊤)
    (hθ : ∀ x, ∀ a ∈ K, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    IsSmoothForm I n (parametricIntegral (μ.restrict K) θ) := by
  refine (isSmoothForm_def _ _).mpr fun x₀ ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
  refine (hK.contMDiffAt_parametric_setIntegral (μ := μ) (J := J) hμK
    (f := fun x (a : N) ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
      (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀ ⟨x, θ a x⟩).2)
    fun a ha ↦ ?_).congr_of_eventuallyEq ?_
  · have h := ((hθ x₀ a ha).contMDiffAt_trivializationAt_family x₀ (p := (a, x₀))
      (mem_chart_source H x₀)).comp (x₀, a) (contMDiffAt_snd.prodMk contMDiffAt_fst :
        ContMDiffAt (I.prod J) (J.prod I) n (fun p : M × N ↦ (p.2, p.1)) (x₀, a))
    -- The composite with the swap of the factors is `uncurry f`, definitionally.
    exact h
  · filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
    exact trivializationAt_parametricIntegral _ θ x₀ hx

/-- **Line integrals of a parametric integral.** For a family of one-forms that is jointly
continuous at the points of `N × M` over a compact set `K` of parameters of finite measure, and an
s-finite measure `μ`, the line integral along a `C¹` curve of the integral of the family over `K` is
the integral over `K` of the line integrals, by Fubini's theorem. -/
theorem pathIntegral_parametricIntegral [IsManifold J 1 N] [CompleteSpace F] [SFinite μ]
    {θ : N → RoughForm I M F 1} (hK : IsCompact K) (hμK : μ K ≠ ⊤)
    (hθ : ∀ x, ∀ s ∈ K, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (s, x))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    pathIntegral (parametricIntegral (μ.restrict K) θ) γ a b =
      ∫ s in K, pathIntegral (θ s) γ a b ∂μ := by
  -- The integrand of the line integrals, as a function of the time and the parameter.
  set G : ℝ → N → F := fun t s ↦ θ s (γ t) fun _ ↦ Manifold.curveVelocity I γ t
  have hcont : ContinuousOn (uncurry G) (uIcc a b ×ˢ K) := fun p hp ↦
    (((hθ (γ p.1) p.2 hp.2).continuousAt_apply_curveVelocity_family (hγ p.1)).comp
      (f := Prod.swap) (x := p) continuous_swap.continuousAt).continuousWithinAt
  have hint : Integrable (uncurry G) ((volume.restrict (uIoc a b)).prod (μ.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hcont.integrableOn_of_subset_isCompact (isCompact_uIcc.prod hK)
      (measurableSet_uIoc.prod hK.measurableSet) (prod_mono uIoc_subset_uIcc subset_rfl)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp) hμK)
  have hfub := integral_integral_swap hint
  simp only [pathIntegral_def, intervalIntegral.intervalIntegral_eq_integral_uIoc,
    integral_smul]
  rw [← hfub]
  refine congrArg (_ • ·) (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
  exact parametricIntegral_restrict_apply hK hμK (fun s hs ↦ hθ (γ t) s hs) _

variable [I.Boundaryless]

variable [IsManifold J 1 N] [CompleteSpace F]

/-- **The exterior derivative commutes with the parametric integral.** On a boundaryless manifold,
for a family of forms that is jointly `C¹` at the points of `N × M` over a compact set `K` of
parameters of finite measure, the exterior derivative of the integral of the family over `K` is
the integral over `K` of the exterior derivatives, `d (∫ θ) = ∫ d θ`. -/
theorem mextDeriv_parametricIntegral {θ : N → RoughForm I M F k} (hK : IsCompact K)
    (hμK : μ K ≠ ⊤)
    (hθ : ∀ x, ∀ a ∈ K, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    mextDeriv (parametricIntegral (μ.restrict K) θ) =
      parametricIntegral (μ.restrict K) fun a ↦ mextDeriv (θ a) := by
  funext x
  have key : (∫ a in K, extDeriv (fun z ↦ (θ a).inChartAt x z) (extChartAt I x x) ∂μ :
      E [⋀^Fin (k + 1)]→L[ℝ] F) = parametricIntegral (μ.restrict K) (fun a ↦ mextDeriv (θ a)) x :=
    integral_congr_ae (Eventually.of_forall fun a ↦ (mextDeriv_eq_extDeriv_inChartAt _ x).symm)
  rw [mextDeriv_eq_extDeriv_inChartAt,
    (inChartAt_parametricIntegral_eventuallyEq (μ.restrict K) θ x).extDeriv_eq,
    hK.extDeriv_setIntegral_of_contMDiffAt hK.measurableSet hμK
      fun a ha ↦ (hθ x a ha).contMDiffAt_inChartAt_family]
  -- The sides differ by the reading of the fibre `T_x M [⋀^Fin (k + 1)]→L[ℝ] F` as
  -- `E [⋀^Fin (k + 1)]→L[ℝ] F`, definitionally.
  exact key

/-- **The parametric integral of closed forms is closed.** On a boundaryless manifold, the integral
over a compact set `K` of parameters of finite measure of a jointly `C¹` family of closed forms is
closed. -/
theorem mextDeriv_parametricIntegral_eq_zero {θ : N → RoughForm I M F k} (hK : IsCompact K)
    (hμK : μ K ≠ ⊤)
    (hθ : ∀ x, ∀ a ∈ K, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x))
    (hθc : ∀ a ∈ K, mextDeriv (θ a) = 0) :
    mextDeriv (parametricIntegral (μ.restrict K) θ) = 0 := by
  rw [mextDeriv_parametricIntegral hK hμK hθ]
  funext x
  have h : (∫ a in K, @id (E [⋀^Fin (k + 1)]→L[ℝ] F) (mextDeriv (θ a) x) ∂μ) = 0 :=
    (setIntegral_congr_fun hK.measurableSet fun a ha ↦ by rw [hθc a ha]; rfl).trans
      (integral_zero _ _)
  -- The value of the parametric integral at `x` is this integral, definitionally.
  exact h

end RoughForm

end TauCeti

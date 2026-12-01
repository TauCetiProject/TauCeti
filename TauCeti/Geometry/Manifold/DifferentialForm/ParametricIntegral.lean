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
a time-dependent symplectic vector field, for `μ` the Lebesgue measure restricted to `[0, 1]`: it is
the one-form whose flux transgression is the period character of the closed action one-form of a
symplectomorphism perturbed by `X`.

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

The construction parallels the average of a form over a compact group action,
`TauCeti.SmoothForm.measureAverage`, which integrates the family of pullbacks `(a •)^* α`.

## Main definitions

* `TauCeti.RoughForm.parametricIntegral μ θ`: the pointwise integral of a family of forms.

## Main results

* `TauCeti.RoughForm.parametricIntegral_apply`: the value of the integral on tangent vectors is
  the integral of the values.
* `TauCeti.RoughForm.isSmoothForm_parametricIntegral`: the integral of a jointly `C^n` family over
  a compact set of parameters is `C^n`.
* `TauCeti.RoughForm.mextDeriv_parametricIntegral`: on a boundaryless manifold, the exterior
  derivative of the integral is the integral of the exterior derivatives.
* `TauCeti.RoughForm.mextDeriv_parametricIntegral_eq_zero`: the integral of closed forms is closed.
* `TauCeti.RoughForm.pathIntegral_parametricIntegral`: line integrals of the integral are the
  integrals of the line integrals.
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
private theorem inChartAt_parametricIntegral_eventuallyEq [I.Boundaryless] [MeasurableSpace N]
    {μ : Measure N} {K : Set N} (θ : N → RoughForm I M F k) (x : M) :
    (RoughForm.parametricIntegral (μ.restrict K) θ).inChartAt x =ᶠ[𝓝 (extChartAt I x x)]
      fun z ↦ ∫ a in K, (θ a).inChartAt x z ∂μ := by
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
  rw [RoughForm.inChartAt_eq_trivializationAt _ x hz]
  refine (trivializationAt_parametricIntegral _ θ x (extChartAt_symm_mem_chart_source hz)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun a ↦
    (RoughForm.inChartAt_eq_trivializationAt _ x hz).symm)

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞}

/-- In the trivialization at `x₀`, a jointly `C^n` family of forms is jointly `C^n` in the
parameter and the point, at every point over the trivializing set. -/
private theorem contMDiffAt_trivializationAt_family {θ : N → RoughForm I M F k} (x₀ : M)
    {p : N × M} (hp : p.2 ∈ (chartAt H x₀).source)
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2)) p) :
    ContMDiffAt (J.prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) n
      (fun q : N × M ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀
        ⟨q.2, θ q.1 q.2⟩).2) p :=
  ((Trivialization.contMDiffAt_iff (by simpa using hp)).1 hθ).2

/-- The values at `x` of a jointly continuous family of forms depend continuously on the
parameter, at every parameter at which the family is jointly continuous. -/
private theorem continuousAt_apply_family {θ : N → RoughForm I M F k} {x : M} {a : N}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2)) (a, x)) :
    ContinuousAt (fun b ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ b x)) a := by
  let L := (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x).continuousLinearEquivAt ℝ x
    (by simp)
  have h : ContinuousAt (fun b : N ↦ L (θ b x)) a :=
    ContinuousAt.comp (f := fun b : N ↦ (b, x)) (x := a)
      (contMDiffAt_trivializationAt_family x (p := (a, x)) (mem_chart_source H x)
        hθ).continuousAt (by fun_prop)
  exact (L.symm.continuous.continuousAt.comp h).congr
    (Eventually.of_forall fun b ↦ L.symm_apply_apply _)

variable [MeasurableSpace N] {μ : Measure N} {K : Set N}

/-- The values at `x` of a family of forms that is jointly continuous at the points of a compact set
`K` of parameters of finite measure are integrable over `K`. -/
private theorem integrableOn_apply_family [T2Space N] [OpensMeasurableSpace N]
    {θ : N → RoughForm I M F k} (hK : IsCompact K) (hμK : μ K ≠ ⊤) {x : M}
    (hθ : ∀ a ∈ K, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    IntegrableOn (fun a ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ a x)) K μ :=
  (continuousOn_of_forall_continuousAt fun a ha ↦
    continuousAt_apply_family (hθ a ha)).integrableOn_of_subset_isCompact hK hK.measurableSet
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
  parametricIntegral_apply _ θ (integrableOn_apply_family hK hμK hθ) v

/-- **The parametric integral of a jointly `C^n` family is `C^n`.** If the section
`(a, x) ↦ θ_a x` of the bundle of alternating maps along the projection `N × M → M` is `C^n` at
every point `(a, x)` with `a` in a compact set `K` of finite measure, then the integral of the
family over `K` is a `C^n` form. -/
theorem isSmoothForm_parametricIntegral [IsManifold J ∞ N] {θ : N → RoughForm I M F k}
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
  · have h := (contMDiffAt_trivializationAt_family x₀ (p := (a, x₀)) (mem_chart_source H x₀)
      (hθ x₀ a ha)).comp (x₀, a) (contMDiffAt_snd.prodMk contMDiffAt_fst :
        ContMDiffAt (I.prod J) (J.prod I) n (fun p : M × N ↦ (p.2, p.1)) (x₀, a))
    -- The composite with the swap of the factors is `uncurry f`, definitionally.
    exact h
  · filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
    exact trivializationAt_parametricIntegral _ θ x₀ hx

omit [MeasurableSpace N] [T2Space N] [OpensMeasurableSpace N] in
/-- A jointly continuous family of one-forms, evaluated on the velocity of a `C¹` curve, is jointly
continuous in the parameter and the time: pulled back to the parameter line, the family is a
jointly continuous family of forms on the model space `ℝ`, whose values are their own
coordinates. -/
private theorem continuousAt_apply_curveVelocity_family [IsManifold J 1 N]
    {θ : N → RoughForm I M F 1} {γ : ℝ → M} {s : N} {t : ℝ}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (s, γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) :
    ContinuousAt (fun q : N × ℝ ↦ θ q.1 (γ q.2) fun _ ↦ Manifold.curveVelocity I γ q.2) (s, t) := by
  have hpull := ContMDiffAt.mpullback_form_family_of_family (J := J.prod 𝓘(ℝ, ℝ))
    (I := 𝓘(ℝ, ℝ)) (φ := fun q : N × ℝ ↦ θ q.1) (f := fun _ ↦ γ) (g := Prod.snd) (p₀ := (s, t))
    (m := 0) (n := 1)
    (hθ.comp ((s, t), γ t) ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    (hγ.comp ((s, t), t) contMDiffAt_snd) contMDiffAt_snd (by simp)
  refine (((contMDiffAt_totalSpace_iff.1 hpull).2.continuousAt).eval_const
    fun _ ↦ (1 : ℝ)).congr (Eventually.of_forall fun q ↦ ?_)
  -- Over the model space `ℝ` the bundle chart reads a form as its coordinate expression, which is
  -- the form itself; the extended chart of `ℝ` is the identity, definitionally.
  have h : (mpullback 𝓘(ℝ, ℝ) I γ (θ q.1)).inChartAt t q.2 =
      (trivializationAt (ℝ [⋀^Fin 1]→L[ℝ] F)
        (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] Trivial ℝ F x) t
        ⟨q.2, mpullback 𝓘(ℝ, ℝ) I γ (θ q.1) q.2⟩).2 :=
    RoughForm.inChartAt_eq_trivializationAt _ t (by simp)
  refine (congrArg (fun φ : ℝ [⋀^Fin 1]→L[ℝ] F ↦ φ fun _ ↦ (1 : ℝ)) h).symm.trans ?_
  rw [RoughForm.inChartAt_modelSpace]
  simp only [Manifold.curveVelocity_apply]
  exact mpullback_apply γ (θ q.1) q.2 _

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
    ((continuousAt_apply_curveVelocity_family (hθ (γ p.1) p.2 hp.2) (hγ p.1)).comp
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

omit [MeasurableSpace N] [T2Space N] [OpensMeasurableSpace N] in
/-- In the chart at `x`, the coordinate expressions of a jointly `C^n` family of forms are jointly
`C^n` in the chart point and the parameter, at the chart point of `x`. -/
private theorem contMDiffAt_inChartAt_family {θ : N → RoughForm I M F k} {x : M} {a : N}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) n
      (uncurry fun (z : E) (b : N) ↦ (θ b).inChartAt x z) (extChartAt I x x, a) := by
  have hchart : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x).symm (extChartAt I x x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).of_le
        (by exact_mod_cast le_top)
  have hsymm : ContMDiffAt (𝓘(ℝ, E).prod J) (J.prod I) n
      (fun q : E × N ↦ (q.2, (extChartAt I x).symm q.1)) (extChartAt I x x, a) :=
    contMDiffAt_snd.prodMk (hchart.comp (extChartAt I x x, a) contMDiffAt_fst)
  have h := (contMDiffAt_trivializationAt_family (n := n) x (p := (a, x)) (mem_chart_source H x)
    hθ).comp_of_eq hsymm (by rw [extChartAt_to_inv])
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_extChartAt_target x).prod isOpen_univ).mem_nhds
    (show (extChartAt I x x, a) ∈ (extChartAt I x).target ×ˢ (univ : Set N) from
      ⟨mem_extChartAt_target x, mem_univ a⟩)] with q hq
  exact RoughForm.inChartAt_eq_trivializationAt _ x hq.1

variable [IsManifold J ∞ N] [CompleteSpace F]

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
  rw [mextDeriv_eq_extDeriv_inChartAt, (inChartAt_parametricIntegral_eventuallyEq θ x).extDeriv_eq,
    hK.extDeriv_setIntegral_of_contMDiffAt hK.measurableSet hμK
      fun a ha ↦ contMDiffAt_inChartAt_family (hθ x a ha)]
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

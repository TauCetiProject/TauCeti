/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap.Comp
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Pullback of differential forms along smooth families of maps

Let `f : N → M → M'` be a family of maps depending jointly `C^n` on the parameter `p ∈ N` and the
point `y ∈ M`, and let `g : N → M` be `C^m`, with `m + 1 ≤ n`. For a `C^m` form `φ` on `M'`, the
pullbacks `(f p)^* φ` evaluated at `g p` form a section of the bundle of alternating maps on `TM`
along `g`, and this section is `C^m` (`ContMDiffAt.mpullback_form_family`). For the constant
family `f p = f₀` and `g = id` this is `ContMDiffAt.mpullback_form`. The form may itself vary with
the parameter: for forms `φ p` whose section `(p, y) ↦ φ p y` is jointly `C^m`, the pullbacks
`(f p)^* (φ p)` at `g p` again form a `C^m` section along `g`
(`ContMDiffAt.mpullback_form_family_of_family`).

The main instance is the family of **slices** of a form `α` on a product `N × M`: the forms
`α_t = ι_t^* α` on `M` pulled back along the inclusions `ι_t : y ↦ (t, y)`. They depend smoothly on
`(t, y)` (`TauCeti.contMDiff_mpullback_prodMk_form`). So do their exterior derivatives, which are
the slices of the exterior derivative (`TauCeti.SmoothForm.contMDiff_mextDeriv_mpullback_prodMk`).
A smooth form on `ℝ × M` is how a smooth time-dependent family of forms on `M` is represented,
and this joint smoothness is what makes pointwise constructions from the slices, such as Reeb and
Moser vector fields, into smooth time-dependent vector fields. The basic example is the linear
interpolation `α₀ + c(t) (α₁ - α₀)` of two forms (`TauCeti.SmoothForm.lineMapFamily`).

In coordinates, the coordinate expression of a slice in a chart of `M` is that of `α` in a product
chart, precomposed with the inclusion of the second factor (`TauCeti.inChartAt_mpullback_prodMk`).
So for a `C^m` form `α` the coordinate expressions of the slices are jointly `C^m` in the chart
coordinates of the parameter and the point
(`TauCeti.IsSmoothForm.contDiffOn_inChartAt_mpullback_prodMk`).

## Main results

* `ContMDiffAt.mpullback_form_family`: pullbacks along a jointly smooth family of maps, evaluated
  along a smooth map, depend smoothly on the parameter.
* `ContMDiffAt.mpullback_form_family_of_family`: the same for a jointly smooth family of forms.
* `TauCeti.isSmoothForm_of_contMDiffAt_family`: each form of a jointly `C^n` family is `C^n`.
* `ContMDiffAt.continuousAt_apply_curveVelocity_family_of_family`: a jointly continuous family of
  one-forms evaluated on the velocities of a jointly `C¹` family of curves is jointly continuous in
  the parameter and the time.
* `TauCeti.contMDiff_mpullback_prodMk_form`: the slices `ι_t^* α` of a smooth form on `N × M` are
  jointly smooth in `(t, y)`.
* `TauCeti.SmoothForm.contMDiff_mpullback_prodMk`: the same for smooth pullback of smooth forms.
* `TauCeti.SmoothForm.contMDiff_mextDeriv_mpullback_prodMk`: the exterior derivatives of the slices
  of a smooth form on `N × M` are jointly smooth in `(t, y)`.
* `TauCeti.inChartAt_mpullback_prodMk`: the coordinate expression of a slice of a form on `N × M`
  in terms of that of the form in a product chart.
* `TauCeti.IsSmoothForm.contDiffOn_inChartAt_mpullback_prodMk`: the coordinate expressions of the
  slices of a `C^m` form on `N × M` are jointly `C^m` in the chart coordinates of the parameter and
  the point, on the product chart target.
* `TauCeti.IsSmoothForm.continuousOn_inChartAt_mpullback_prodMk`: the coordinate expressions of the
  slices of a continuous form on `N × M` are jointly continuous in the parameter and the point.
* `TauCeti.IsSmoothForm.continuous_mpullback_prodMk_apply`: at a fixed point of `M`, the slices of a
  continuous form on `N × M` depend continuously on the parameter.
* `TauCeti.SmoothForm.mpullback_prodMk_mpullback_prodMap_id`: reparametrizing a family along
  `g × id` replaces the slice at `u` by the slice at `g u`.
* `TauCeti.SmoothForm.lineMapFamily`, `TauCeti.SmoothForm.mpullback_prodMk_lineMapFamily`: the
  family `t ↦ α₀ + c(t) (α₁ - α₀)` interpolating two forms, as a form on `ℝ × M`.
* `TauCeti.mpullback_prodMk_mpullback_prodMap`: the slices of the pullback of a family along
  `id × g` are the pullbacks along `g` of the slices.
* `TauCeti.SmoothForm.mpullback_smul_mpullback_prodMk`: translating a slice of a form invariant
  under a diagonal action moves the slice.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M E' H' M' EN HN N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [TopologicalSpace N] [ChartedSpace HN N] {J : ModelWithCorners ℝ EN HN}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I 1 M] [IsManifold I' 1 M']
  {k : ℕ} {m n : WithTop ℕ∞}

/-- **Pullback of a smooth family of forms along a smooth family of maps.** Let `φ : N → M' → ⋯`
be a family of forms on `M'` whose section `(p, y) ↦ φ p y` along the projection to `M'` is `C^m`
at `(p₀, f p₀ (g p₀))`, let `f : N → M → M'` be jointly `C^n` at `(p₀, g p₀)` and `g : N → M` be
`C^m` at `p₀`, with `m + 1 ≤ n`. Then the pullbacks `(f p)^* (φ p)` at `g p` form a `C^m` section
along `g` at `p₀`. -/
theorem _root_.ContMDiffAt.mpullback_form_family_of_family [IsManifold J 1 N]
    {φ : N → RoughForm I' M' F k} {f : N → M → M'} {g : N → M} {p₀ : N}
    (hφ : ContMDiffAt (J.prod I') (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun q : N × M' ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M' ↦ TangentSpace I' y [⋀^Fin k]→L[ℝ] Trivial M' F y) q.2 (φ q.1 q.2))
      (p₀, f p₀ (g p₀)))
    (hf : ContMDiffAt (J.prod I) I' n (Function.uncurry f) (p₀, g p₀))
    (hg : ContMDiffAt J I m g p₀) (hmn : m + 1 ≤ n) :
    ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) (g p)
        (mpullback I I' (f p) (φ p) (g p))) p₀ := by
  have hfg : ContMDiffAt J I' m (fun p ↦ f p (g p)) p₀ :=
    (hf.of_le ((le_add_of_nonneg_right zero_le_one).trans hmn)).comp p₀
      (contMDiffAt_id.prodMk hg)
  -- The pullback at `g p` is `φ p` at `f p (g p)` precomposed with the derivative of `f p`.
  -- The coordinates `inTangentCoordinates` of the derivative are by definition its
  -- `ContinuousLinearMap.inCoordinates` for the tangent bundles.
  refine (ContMDiffAt.compContinuousLinearMap_bundle (V₁ := TangentSpace I)
    (V₂ := TangentSpace I') (α := fun p ↦ φ p (f p (g p)))
    (L := fun p ↦ mfderiv I I' (f p) (g p)) (hφ.comp p₀ (contMDiffAt_id.prodMk hfg)) hg
    (hf.mfderiv f g hg hmn)).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
  refine congrArg (TotalSpace.mk' _ _) (ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

/-- **Pullback along a smooth family of maps.** Let `f : N → M → M'` be jointly `C^n` at
`(p₀, g p₀)` and `g : N → M` be `C^m` at `p₀`, with `m + 1 ≤ n`. If the form `φ` is `C^m` at
`f p₀ (g p₀)`, then the pullbacks `(f p)^* φ` at `g p` form a `C^m` section along `g` at `p₀`. -/
theorem _root_.ContMDiffAt.mpullback_form_family [IsManifold J 1 N] {φ : RoughForm I' M' F k}
    {f : N → M → M'} {g : N → M} {p₀ : N}
    (hφ : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (φ y)) (f p₀ (g p₀)))
    (hf : ContMDiffAt (J.prod I) I' n (Function.uncurry f) (p₀, g p₀))
    (hg : ContMDiffAt J I m g p₀) (hmn : m + 1 ≤ n) :
    ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) (g p)
        (mpullback I I' (f p) φ (g p))) p₀ :=
  ContMDiffAt.mpullback_form_family_of_family (φ := fun _ ↦ φ)
    (hφ.comp (p₀, f p₀ (g p₀)) contMDiffAt_snd) hf hg hmn

/-- **The forms of a jointly regular family are regular.** If the section `(p, x) ↦ θ_p x` of a
family of forms is `C^n` at every point `(a, x)` of the slice through `a`, then the form `θ a` is
`C^n`. -/
theorem isSmoothForm_of_contMDiffAt_family {θ : N → RoughForm I M F k} {a : N}
    (hθ : ∀ x, ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    IsSmoothForm I n (θ a) :=
  (isSmoothForm_def _ _).mpr fun x ↦ (hθ x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

/-! ### Readings of jointly regular families of forms -/

section Readings

variable [IsManifold I ∞ M] {θ : N → RoughForm I M F k}

/-- In the trivialization at `x₀`, a family of forms whose section `(a, x) ↦ θ_a x` is jointly `C^n`
at `p` is jointly `C^n` in the parameter and the point at `p`, when `p` lies over the trivializing
set. -/
theorem _root_.ContMDiffAt.contMDiffAt_trivializationAt_family {n : ℕ∞} {p : N × M}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2)) p)
    (x₀ : M) (hp : p.2 ∈ (chartAt H x₀).source) :
    ContMDiffAt (J.prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) n
      (fun q : N × M ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x₀
        ⟨q.2, θ q.1 q.2⟩).2) p :=
  ((Trivialization.contMDiffAt_iff (by simpa using hp)).1 hθ).2

/-- The values at `x` of a family of forms whose section `(a, x) ↦ θ_a x` is jointly continuous at
`(a, x)` depend continuously on the parameter at `a`. -/
theorem _root_.ContMDiffAt.continuousAt_apply_family {x : M} {a : N}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2)) (a, x)) :
    ContinuousAt (fun b ↦ @id (E [⋀^Fin k]→L[ℝ] F) (θ b x)) a := by
  let L := (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) x).continuousLinearEquivAt ℝ x
    (by simp)
  have h : ContinuousAt (fun b : N ↦ L (θ b x)) a :=
    ContinuousAt.comp (f := fun b : N ↦ (b, x)) (x := a)
      (hθ.contMDiffAt_trivializationAt_family x (mem_chart_source H x)).continuousAt
      (by fun_prop)
  exact (L.symm.continuous.continuousAt.comp h).congr
    (Eventually.of_forall fun b ↦ L.symm_apply_apply _)

/-- In the chart at `x`, the coordinate expressions of a family of forms whose section
`(a, x) ↦ θ_a x` is jointly `C^n` at `(a, x)` are jointly `C^n` in the chart point and the
parameter, at the chart point of `x`. -/
theorem _root_.ContMDiffAt.contMDiffAt_inChartAt_family [I.Boundaryless] {n : ℕ∞} {x : M} {a : N}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (a, x)) :
    ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) n
      (Function.uncurry fun (z : E) (b : N) ↦ (θ b).inChartAt x z) (extChartAt I x x, a) := by
  have hchart : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x).symm (extChartAt I x x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).of_le
        (by exact_mod_cast le_top)
  have hsymm : ContMDiffAt (𝓘(ℝ, E).prod J) (J.prod I) n
      (fun q : E × N ↦ (q.2, (extChartAt I x).symm q.1)) (extChartAt I x x, a) :=
    contMDiffAt_snd.prodMk (hchart.comp (extChartAt I x x, a) contMDiffAt_fst)
  have h := (hθ.contMDiffAt_trivializationAt_family x (mem_chart_source H x)).comp_of_eq hsymm
    (by rw [extChartAt_to_inv])
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_extChartAt_target x).prod isOpen_univ).mem_nhds
    (show (extChartAt I x x, a) ∈ (extChartAt I x).target ×ˢ (univ : Set N) from
      ⟨mem_extChartAt_target x, mem_univ a⟩)] with q hq
  exact RoughForm.inChartAt_eq_trivializationAt _ x hq.1

omit [IsManifold I ∞ M] in
/-- A family of one-forms whose section `(s, x) ↦ θ_s x` is jointly continuous at `(s, γ_s t)`,
evaluated on the velocities of a family of curves `γ_s` that is jointly `C¹` at `(s, t)`, is jointly
continuous in the parameter and the time at `(s, t)`: pulled back to the parameter line, the family
is a jointly continuous family of forms on the model space `ℝ`, whose values are their own
coordinates. -/
theorem _root_.ContMDiffAt.continuousAt_apply_curveVelocity_family_of_family [IsManifold J 1 N]
    {θ : N → RoughForm I M F 1} {γ : N → ℝ → M} {s : N} {t : ℝ}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (s, γ s t))
    (hγ : ContMDiffAt (J.prod 𝓘(ℝ, ℝ)) I 1 (Function.uncurry γ) (s, t)) :
    ContinuousAt (fun q : N × ℝ ↦ θ q.1 (γ q.1 q.2) fun _ ↦ Manifold.curveVelocity I (γ q.1) q.2)
      (s, t) := by
  have hpull := ContMDiffAt.mpullback_form_family_of_family (J := J.prod 𝓘(ℝ, ℝ))
    (I := 𝓘(ℝ, ℝ)) (φ := fun q : N × ℝ ↦ θ q.1) (f := fun q ↦ γ q.1) (g := Prod.snd)
    (p₀ := (s, t)) (m := 0) (n := 1)
    (hθ.comp ((s, t), γ s t) ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    (hγ.comp ((s, t), t) ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    contMDiffAt_snd (by simp)
  refine (((contMDiffAt_totalSpace_iff.1 hpull).2.continuousAt).eval_const
    fun _ ↦ (1 : ℝ)).congr (Eventually.of_forall fun q ↦ ?_)
  -- Over the model space `ℝ` the bundle chart reads a form as its coordinate expression, which is
  -- the form itself; the extended chart of `ℝ` is the identity, definitionally.
  have h : (mpullback 𝓘(ℝ, ℝ) I (γ q.1) (θ q.1)).inChartAt t q.2 =
      (trivializationAt (ℝ [⋀^Fin 1]→L[ℝ] F)
        (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] Trivial ℝ F x) t
        ⟨q.2, mpullback 𝓘(ℝ, ℝ) I (γ q.1) (θ q.1) q.2⟩).2 :=
    RoughForm.inChartAt_eq_trivializationAt _ t (by simp)
  refine (congrArg (fun φ : ℝ [⋀^Fin 1]→L[ℝ] F ↦ φ fun _ ↦ (1 : ℝ)) h).symm.trans ?_
  rw [RoughForm.inChartAt_modelSpace]
  simp only [Manifold.curveVelocity_apply]
  exact mpullback_apply (γ q.1) (θ q.1) q.2 _

omit [IsManifold I ∞ M] in
/-- A family of one-forms whose section `(s, x) ↦ θ_s x` is jointly continuous at `(s, γ t)`,
evaluated on the velocity of a curve `γ` that is `C¹` at `t`, is jointly continuous in the parameter
and the time at `(s, t)`. This is the case of a constant family of curves in
`ContMDiffAt.continuousAt_apply_curveVelocity_family_of_family`. -/
theorem _root_.ContMDiffAt.continuousAt_apply_curveVelocity_family [IsManifold J 1 N]
    {θ : N → RoughForm I M F 1} {γ : ℝ → M} {s : N} {t : ℝ}
    (hθ : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : N × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M F y) q.2 (θ q.1 q.2))
      (s, γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) :
    ContinuousAt (fun q : N × ℝ ↦ θ q.1 (γ q.2) fun _ ↦ Manifold.curveVelocity I γ q.2) (s, t) :=
  hθ.continuousAt_apply_curveVelocity_family_of_family (γ := fun _ ↦ γ)
    (hγ.comp (s, t) contMDiffAt_snd)

end Readings

/-- **Slices of a form on a product are jointly smooth.** For a `C^m` form `α` on `N × M`, the
slices `ι_t^* α`, pulled back along the inclusions `ι_t : y ↦ (t, y)`, form a `C^m` section along
the projection `(t, y) ↦ y`. -/
theorem contMDiff_mpullback_prodMk_form [IsManifold J 1 N]
    {α : RoughForm (J.prod I) (N × M) F k}
    (hα : ContMDiff (J.prod I) ((J.prod I).prod 𝓘(ℝ, (EN × E) [⋀^Fin k]→L[ℝ] F)) m
      (fun p ↦ TotalSpace.mk' ((EN × E) [⋀^Fin k]→L[ℝ] F) p (α p))) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun p : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2
        (mpullback I (J.prod I) (Prod.mk p.1) α p.2)) := by
  intro p
  exact ContMDiffAt.mpullback_form_family (hα (p.1, p.2))
    (f := fun q : N × M ↦ Prod.mk q.1) (g := Prod.snd) (n := ω)
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt contMDiffAt_snd le_top

/-- The slices `ι_t^* α` of a smooth form `α` on `N × M` form a smooth section along the projection
`(t, y) ↦ y`. This is `TauCeti.contMDiff_mpullback_prodMk_form` for smooth pullback. -/
theorem SmoothForm.contMDiff_mpullback_prodMk [IsManifold J ∞ N]
    (α : SmoothForm (J.prod I) (N × M) F k) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun p : N × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) p.2
        ((mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).val p.2)) := by
  simpa only [coe_mpullback] using contMDiff_mpullback_prodMk_form α.contMDiff

/-- **Exterior derivatives of slices are jointly smooth.** For a smooth form `α` on `N × M`, the
exterior derivatives `d(ι_t^* α)` of its slices form a smooth section along the projection
`(t, y) ↦ y`. -/
theorem SmoothForm.contMDiff_mextDeriv_mpullback_prodMk [IsManifold I 2 M] [IsManifold J 2 N]
    (α : SmoothForm (J.prod I) (N × M) F k) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun p : N × M ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin (k + 1)]→L[ℝ] Trivial M F y) p.2
        (mextDeriv (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).val p.2)) := by
  -- The exterior derivative of a slice is the slice of the exterior derivative.
  convert contMDiff_mpullback_prodMk_form (contMDiff_mextDeriv α) using 3 with p
  rw [← mextDerivₗ_apply, mextDerivₗ_mpullback, coe_mpullback, mextDerivₗ_apply]

/-- **Coordinates of a slice.** In the chart of `M` at `a.2`, the coordinate expression of the
slice `ι_p^* φ` of a form `φ` on `N × M`, for `p` in the chart of `N` at `a.1`, is the coordinate
expression of `φ` in the product chart at `a`, at the coordinates of `p`, precomposed with the
inclusion of the second factor. -/
theorem inChartAt_mpullback_prodMk [IsManifold J 1 N]
    (φ : RoughForm (J.prod I) (N × M) F k) (a : N × M) {p : N}
    (hp : p ∈ (extChartAt J a.1).source) {w : E} (hw : w ∈ (extChartAt I a.2).target) :
    (mpullback I (J.prod I) (Prod.mk p) φ).inChartAt a.2 w =
      (φ.inChartAt a (extChartAt J a.1 p, w)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ EN E) := by
  have hx : (extChartAt J a.1 p, w) ∈ (extChartAt (J.prod I) a).target := by
    rw [extChartAt_prod, PartialEquiv.prod_target]
    exact ⟨(extChartAt J a.1).map_source hp, hw⟩
  have hsymm : (extChartAt (J.prod I) a).symm (extChartAt J a.1 p, w) =
      (p, (extChartAt I a.2).symm w) := by
    rw [extChartAt_prod_symm_apply, (extChartAt J a.1).left_inv hp]
  have h : mfderiv I (J.prod I) (Prod.mk p) ((extChartAt I a.2).symm w) =
      ContinuousLinearMap.inr ℝ (TangentSpace J p) (TangentSpace I _) := mfderiv_prod_right
  ext v
  rw [RoughForm.inChartAt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    RoughForm.inChartAt_apply, mpullback_apply]
  refine φ.apply_congr hsymm.symm fun i ↦ ?_
  rw [TauCeti.mfderivWithin_extChartAt_symm_prod_apply hx, h]
  -- The first component of `inr ℝ _ _ u` is `0`, and the second is `u`.
  exact Prod.ext (map_zero _).symm rfl

/-- **The slices of a smooth form are jointly smooth in coordinates.** For a `C^m` form `φ` on
`N × M`, the coordinate expression in the chart of `M` at `a.2` of the slice `ι_p^* φ`, at the
point of `N` with coordinate `X.1` in the chart at `a.1` and at the coordinate `X.2`, is jointly
`C^m` in `X` on the target of the product chart at `a`. -/
theorem IsSmoothForm.contDiffOn_inChartAt_mpullback_prodMk [IsManifold J 1 N]
    [IsManifold I (m + 1) M] [IsManifold J (m + 1) N] {φ : RoughForm (J.prod I) (N × M) F k}
    (hφ : IsSmoothForm (J.prod I) m φ) (a : N × M) :
    ContDiffOn ℝ m
      (fun X : EN × E ↦
        (TauCeti.mpullback I (J.prod I) (Prod.mk ((extChartAt J a.1).symm X.1)) φ).inChartAt a.2
          X.2)
      (extChartAt (J.prod I) a).target := by
  -- Precomposition with the inclusion of the second factor, a continuous linear map.
  let L : (EN × E) [⋀^Fin k]→L[ℝ] F →L[ℝ] E [⋀^Fin k]→L[ℝ] F :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ EN E)
  have hφa : ContDiffOn ℝ m (L ∘ φ.inChartAt a) (extChartAt (J.prod I) a).target := fun X hX ↦
    (L.contDiff.comp_contDiffWithinAt
      (φ.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt hX
        (mem_extChartAt_source _) (hφ.contDiffWithinAt_inChartAt_self _))).mono
      (extChartAt_target_subset_range a)
  refine hφa.congr fun X hX ↦ ?_
  have hX' : X.1 ∈ (extChartAt J a.1).target ∧ X.2 ∈ (extChartAt I a.2).target := by
    simpa only [extChartAt_prod, PartialEquiv.prod_target, mem_prod] using hX
  rw [inChartAt_mpullback_prodMk φ a ((extChartAt J a.1).map_target hX'.1) hX'.2,
    (extChartAt J a.1).right_inv hX'.1]
  exact ContinuousAlternatingMap.compContinuousLinearMapCLM_apply _ _

/-- **The slices of a continuous form are jointly continuous in coordinates.** For a continuous form
`φ` on `N × M`, the coordinate expressions `(p, w) ↦ (ι_p^* φ).inChartAt x w` of the slices at `x`
are jointly continuous in the parameter `p ∈ N` and the point `w` of the chart target at `x`. -/
theorem IsSmoothForm.continuousOn_inChartAt_mpullback_prodMk [IsManifold J 1 N]
    {φ : RoughForm (J.prod I) (N × M) F k} (hφ : IsSmoothForm (J.prod I) 0 φ) (x : M) :
    ContinuousOn (fun q : N × E ↦
        (TauCeti.mpullback I (J.prod I) (Prod.mk q.1) φ).inChartAt x q.2)
      (univ ×ˢ (extChartAt I x).target) := by
  rintro ⟨p, w⟩ ⟨-, hw⟩
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  have : IsManifold J (0 + 1) N := by rwa [zero_add]
  have h := (hφ.contDiffOn_inChartAt_mpullback_prodMk (I := I) (J := J) (p, x)).continuousOn
  -- Near `p`, read the parameter in the chart at `p`.
  have hs : (extChartAt J p).source ×ˢ (extChartAt I x).target ∈
      𝓝[univ ×ˢ (extChartAt I x).target] (p, w) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod (extChartAt_source_mem_nhds p) self_mem_nhdsWithin
  have hmaps : MapsTo (fun q : N × E ↦ (extChartAt J p q.1, q.2))
      ((extChartAt J p).source ×ˢ (extChartAt I x).target)
      (extChartAt (J.prod I) (p, x)).target := fun q hq ↦ by
    rw [extChartAt_prod, PartialEquiv.prod_target]
    exact ⟨(extChartAt J p).map_source hq.1, hq.2⟩
  have hcont := h.comp (((continuousOn_extChartAt p).comp continuousOn_fst
    fun q (hq : q ∈ (extChartAt J p).source ×ˢ (extChartAt I x).target) ↦ hq.1).prodMk
      continuousOn_snd) hmaps
  refine ((hcont.congr fun q hq ↦ ?_) (p, w)
    ⟨mem_extChartAt_source p, hw⟩).mono_of_mem_nhdsWithin hs
  simp only [Function.comp_apply, (extChartAt J p).left_inv hq.1]

/-- The slices `ι_p^* φ` of a continuous form `φ` on `N × M`, evaluated at a fixed point of `M`,
depend continuously on the parameter `p ∈ N`. -/
theorem IsSmoothForm.continuous_mpullback_prodMk_apply [IsManifold J 1 N]
    {φ : RoughForm (J.prod I) (N × M) F k} (hφ : IsSmoothForm (J.prod I) 0 φ) (x : M) :
    Continuous fun p : N ↦ TauCeti.mpullback I (J.prod I) (Prod.mk p) φ x := by
  have h := (hφ.continuousOn_inChartAt_mpullback_prodMk x).comp_continuous
    (Continuous.prodMk_left (extChartAt I x x)) fun p ↦ ⟨mem_univ p, mem_extChartAt_target x⟩
  simp only [Function.comp_def, RoughForm.inChartAt_extChartAt_self] at h
  -- The tangent space at `x` is the model space `E`.
  exact h

/-! ### Linear interpolation of two forms -/

/-- **The linear interpolation of two forms, as a form on `ℝ × M`.** For smooth forms `α₀`, `α₁`
on `M` and a smooth function `c : ℝ → ℝ`, the smooth form on `ℝ × M` whose slice at time `t` is
`α₀ + c(t) (α₁ - α₀)` (`TauCeti.SmoothForm.mpullback_prodMk_lineMapFamily`). It is the pullback
of `α₀` along the projection to `M`, plus `c(t)` times the pullback of `α₁ - α₀`. Reparametrizing
the segment by a smooth step function `c` gives a family which is constant for `t ≤ 0` and for
`t ≥ 1`, as Moser's and Gray's arguments use. -/
def SmoothForm.lineMapFamily (α₀ α₁ : SmoothForm I M F k) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k :=
  mpullback Prod.snd contMDiff_snd α₀ +
    funSMulₗ ⟨fun p ↦ c p.1, by exact hc.contMDiff.comp contMDiff_fst⟩
      (mpullback Prod.snd contMDiff_snd (α₁ - α₀))

/-- The slices of the pullback of a form `τ` on `M` along the projection `N × M → M` are `τ`:
`ι_t^* pr₂^* τ = τ`, since `Prod.snd ∘ Prod.mk t` is the identity of `M`. -/
@[simp]
theorem SmoothForm.mpullback_prodMk_mpullback_snd [IsManifold J 1 N] (τ : SmoothForm I M F k)
    (t : N) :
    mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      (mpullback Prod.snd contMDiff_snd τ : SmoothForm (J.prod I) (N × M) F k) = τ :=
  (mpullback_mpullback (Prod.mk t) Prod.snd (I' := J.prod I)
    (contMDiff_const.prodMk contMDiff_id) contMDiff_snd τ).trans
      (LinearMap.congr_fun mpullback_id τ)

/-- **Reparametrizing a family.** The slices of the pullback of a form `β` on `N' × M` along
`g × id` are slices of `β`: `ι_u^* (g × id)^* β = ι_(g u)^* β`, since
`Prod.map g id ∘ Prod.mk u = Prod.mk (g u)`. -/
theorem SmoothForm.mpullback_prodMk_mpullback_prodMap_id {EN' HN' N' : Type*}
    [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN'] [TopologicalSpace N']
    [ChartedSpace HN' N'] {J' : ModelWithCorners ℝ EN' HN'} [IsManifold J 1 N] [IsManifold J' 1 N']
    (β : SmoothForm (J'.prod I) (N' × M) F k) {g : N → N'} (hg : ContMDiff J J' ∞ g) (u : N) :
    mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
        (mpullback (Prod.map g id) (hg.prodMap contMDiff_id) β :
          SmoothForm (J.prod I) (N × M) F k) =
      mpullback (Prod.mk (g u)) (contMDiff_const.prodMk contMDiff_id) β :=
  mpullback_mpullback (Prod.mk u) (Prod.map g id) (I' := J.prod I)
    (contMDiff_const.prodMk contMDiff_id) (hg.prodMap contMDiff_id) β

/-- The slices of `TauCeti.SmoothForm.lineMapFamily α₀ α₁ hc` are the forms
`α₀ + c(t) (α₁ - α₀)`. -/
@[simp]
theorem SmoothForm.mpullback_prodMk_lineMapFamily (α₀ α₁ : SmoothForm I M F k) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) (lineMapFamily α₀ α₁ hc) =
      α₀ + c t • (α₁ - α₀) := by
  rw [lineMapFamily, map_add, mpullback_prodMk_mpullback_snd]
  congr 1
  apply Subtype.ext
  -- `erw`: the coercion of `funSMulₗ` carries the `IsManifold _ 1` instance derived from the
  -- product, which differs syntactically from the one in the goal.
  erw [coe_mpullback, coe_funSMulₗ, mpullback_fun_smul,
    ← coe_mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id),
    mpullback_prodMk_mpullback_snd]
  -- The bundled function evaluates at `(t, x)` to `c t` by definition, and the scalar multiple of
  -- a smooth form is computed pointwise.
  rfl

omit [IsManifold I 1 M] [IsManifold I' 1 M'] in
/-- The slices of the pullback of a family of forms along `id × g` are the pullbacks along `g` of
the slices: `ι_p^* (id × g)^* η = g^* ι_p^* η`, for a differentiable map `g`. -/
theorem mpullback_prodMk_mpullback_prodMap {g : M → M'} (hg : MDifferentiable I I' g)
    (η : RoughForm (J.prod I') (N × M') F k) (p : N) :
    mpullback I (J.prod I) (Prod.mk p) (mpullback (J.prod I) (J.prod I') (Prod.map id g) η) =
      mpullback I I' g (mpullback I' (J.prod I') (Prod.mk p) η) := by
  have hι : MDifferentiable I (J.prod I) (Prod.mk p : M → N × M) :=
    mdifferentiable_const.prodMk mdifferentiable_id
  have hι' : MDifferentiable I' (J.prod I') (Prod.mk p : M' → N × M') :=
    mdifferentiable_const.prodMk mdifferentiable_id
  have hcomp : Prod.map id g ∘ (Prod.mk p : M → N × M) = Prod.mk p ∘ g := (rfl)
  rw [← mpullback_comp hι (mdifferentiable_id.prodMap hg), hcomp, mpullback_comp hg hι']

section Action

variable {G : Type*} [Group G] [MulAction G N] [MulAction G M] [ContMDiffConstSMul J ∞ G N]
  [ContMDiffConstSMul I ∞ G M]

/-- **Translating a slice of an invariant form.** If a form `β` on `N × M` is invariant under the
diagonal action of `a`, then the translate by `a` of its slice at `y` is its slice at `a⁻¹ • y`:
`(a •)^* ι_y^* β = ι_{a⁻¹ • y}^* β`, since `(y, a • x) = a • (a⁻¹ • y, x)`. The group `G` need
carry no topology: each `a` acts by smooth maps. -/
theorem SmoothForm.mpullback_smul_mpullback_prodMk [IsManifold J 1 N]
    {β : SmoothForm (J.prod I) (N × M) F k} {a : G}
    (hβ : mpullback (fun p : N × M ↦ a • p) (contMDiff_const_smul a) β = β) (y : N) :
    mpullback (fun x : M ↦ a • x) (contMDiff_const_smul a)
        (mpullback (Prod.mk y) (contMDiff_const.prodMk contMDiff_id) β) =
      mpullback (Prod.mk (a⁻¹ • y)) (contMDiff_const.prodMk contMDiff_id) β := by
  conv_rhs => rw [← hβ]
  rw [mpullback_mpullback, mpullback_mpullback]
  exact mpullback_congr _ _
    (funext fun x : M ↦ (Prod.ext (smul_inv_smul a y).symm rfl : (y, a • x) = a • (a⁻¹ • y, x))) β

end Action

end TauCeti

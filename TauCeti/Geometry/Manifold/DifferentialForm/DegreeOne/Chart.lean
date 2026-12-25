/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# The coordinate expression of a one-form in the charts of the cotangent bundle

A smooth real one-form `α` on a manifold `M` is a smooth section `x ↦ α_x` of the cotangent
bundle `T*M` (`TauCeti.SmoothForm.degreeOneEquiv`). Let `φ` be the extended chart of `M` at a
point `c`. The preferred chart `ψ` of `T*M` at any covector over `c` sends the covector `α_x` to
`(φ x, α_x ∘ d(φ⁻¹))` (`TauCeti.CotangentBundle.extChartAt_apply`), so the fibre coordinate of
the section at the chart coordinate `z = φ x` is the coordinate expression of the form at `z`,
read as a linear functional rather than as an alternating map of one argument
(`TauCeti.SmoothForm.inChartAt_eq_ofSubsingleton_extChartAt_snd`). On the chart target,

`α.inChartAt c = L ∘ pr₂ ∘ ψ ∘ α ∘ φ⁻¹`,

where `L` is the linear isometry `ContinuousAlternatingMap.ofSubsingletonLIE` and `α` stands for
its section `M → T*M` (`TauCeti.SmoothForm.eqOn_inChartAt_ofSubsingletonLIE_comp`). Hence
one-forms `α_p` whose sections depend jointly continuously on a parameter `p` and the base point
have jointly continuous coordinate expressions
(`TauCeti.SmoothForm.continuousOn_inChartAt_of_continuous_degreeOneEquiv`). Likewise, the
coordinate derivatives of a one-form are those of the fibre component of its section in the
charts of `T*M`, the coordinate derivatives that define the weak Whitney topology on smooth maps
`M → T*M` (`ContMDiffMap.manifoldWeakWhitneyTopology`). Consequently, if the sections of smooth
one-forms `α_p` depend continuously on a parameter `p` in the weak Whitney topology, then the
coordinate derivatives of `α_p` of every order converge uniformly on compact subsets of the chart
targets (`TauCeti.SmoothForm.tendstoUniformlyOn_iteratedFDerivWithin_inChartAt`). These are the
bounds that finite-atlas estimates of operators on one-forms consume.

## References

* M. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the weak `C^r` topology through coordinate derivatives).
-/

public section

open Bundle Filter Set Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Chart

variable [IsManifold I 1 M]

/-- **The coordinate expression of a one-form is the fibre coordinate of its section.** Let `z₀`
be a covector over `c`, and `z` a point of the target of the extended chart `φ` of `M` at `c`.
The fibre coordinate of the covector `α_x`, `x = φ⁻¹ z`, in the preferred chart of the cotangent
bundle at `z₀` is the coordinate expression `α.inChartAt c z`, read as a linear functional. -/
theorem inChartAt_eq_ofSubsingleton_extChartAt_snd (α : SmoothForm I M ℝ 1)
    (z₀ : CotangentBundle I M) {z : E} (hz : z ∈ (extChartAt I z₀.proj).target) :
    RoughForm.inChartAt (α : RoughForm I M ℝ 1) z₀.proj z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀
          (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I z₀.proj).symm z)
            (degreeOneEquiv α ((extChartAt I z₀.proj).symm z)))).2 := by
  have hb : (extChartAt I z₀.proj).symm z ∈ (chartAt H z₀.proj).source := by
    simpa [extChartAt_source] using (extChartAt I z₀.proj).map_target hz
  ext v
  rw [RoughForm.inChartAt_apply, CotangentBundle.extChartAt_apply]
  dsimp only
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
    degreeOneEquiv_apply_apply, TangentBundle.symmL_trivializationAt hb,
    (extChartAt I z₀.proj).right_inv hz]
  exact congrArg _ (funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl)

/-- **The coordinate expression of a one-form in the charts of its section.** Let `f : M → T*M`
be the section of the smooth one-form `α`, `φ` the extended chart of `M` at the base point of a
covector `z₀` and `ψ` the preferred chart of `T*M` at `z₀`. On the target of `φ`, the coordinate
expression `α.inChartAt` is the fibre component of `ψ ∘ f ∘ φ⁻¹` followed by the linear isometry
`ContinuousAlternatingMap.ofSubsingletonLIE`. -/
theorem eqOn_inChartAt_ofSubsingletonLIE_comp (α : SmoothForm I M ℝ 1)
    {f : M → CotangentBundle I M}
    (hf : ∀ x, f x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x))
    (z₀ : CotangentBundle I M) :
    EqOn (RoughForm.inChartAt (α : RoughForm I M ℝ 1) z₀.proj)
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1) ∘
        Prod.snd ∘ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f ∘ (extChartAt I z₀.proj).symm)
      (extChartAt I z₀.proj).target := fun z hz ↦ by
  rw [inChartAt_eq_ofSubsingleton_extChartAt_snd α z₀ hz]
  simp only [Function.comp_apply, hf, ContinuousAlternatingMap.ofSubsingletonLIE_apply]

/-- **One-forms with jointly continuous cotangent sections have jointly continuous coordinate
expressions.** Let `θ_p`, for `p` in a topological space, be smooth one-forms whose sections
`(p, x) ↦ θ_p x` of the cotangent bundle are jointly continuous. Then their coordinate expressions
`(p, z) ↦ (θ_p).inChartAt c z` are jointly continuous on the target of the extended chart at `c`:
they are the fibre coordinates of the sections in a chart of the cotangent bundle. -/
theorem continuousOn_inChartAt_of_continuous_degreeOneEquiv {P : Type*} [TopologicalSpace P]
    {θ : P → SmoothForm I M ℝ 1}
    (hθ : Continuous fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q.2 (degreeOneEquiv (θ q.1) q.2))
    (c : M) :
    ContinuousOn (fun q : P × E ↦ RoughForm.inChartAt (θ q.1).val c q.2)
      (univ ×ˢ (extChartAt I c).target) := by
  let z₀ : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) c 0
  -- The sections, read through the inverse chart of `M` at `c`.
  have hsec : ContinuousOn (fun q : P × E ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ((extChartAt I c).symm q.2)
      (degreeOneEquiv (θ q.1) ((extChartAt I c).symm q.2))) (univ ×ˢ (extChartAt I c).target) :=
    hθ.comp_continuousOn (continuousOn_fst.prodMk ((continuousOn_extChartAt_symm c).comp
      continuousOn_snd fun q (hq : q ∈ univ ×ˢ (extChartAt I c).target) ↦ hq.2))
  refine ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).continuous.comp_continuousOn ((continuousOn_extChartAt z₀).comp hsec
      fun q hq ↦ CotangentBundle.mk'_mem_extChartAt_source z₀
        ((extChartAt I c).map_target hq.2) _).snd).congr fun q hq ↦ ?_
  rw [Function.comp_apply, ContinuousAlternatingMap.ofSubsingletonLIE_apply]
  exact inChartAt_eq_ofSubsingleton_extChartAt_snd (θ q.1) z₀ hq.2

end Chart

section WeakWhitney

variable [IsManifold I ∞ M]

/-- The linear map `(q, p) ↦ ofSubsingleton p` reading the fibre coordinate of a chart of the
cotangent bundle as an alternating map of one argument. -/
private noncomputable def fiberCoordCLM : (E × (E →L[ℝ] ℝ)) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))

/-- The chart expression `ψ ∘ f ∘ φ⁻¹` of a smooth map `f : M → T*M` equal to the section of a
one-form is smooth on the target of `φ`: `f` sends `φ⁻¹` of that target into the source of `ψ`. -/
private theorem contDiffWithinAt_extChartAt_comp (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯)
    (hf : ∀ x, f x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x))
    (z₀ : CotangentBundle I M) {z : E} (hz : z ∈ (extChartAt I z₀.proj).target) :
    ContDiffWithinAt ℝ ∞ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f ∘
      (extChartAt I z₀.proj).symm) (extChartAt I z₀.proj).target z :=
  f.contDiffWithinAt_extChartAt hz (by
    rw [hf]
    exact CotangentBundle.mk'_mem_extChartAt_source z₀ ((extChartAt I z₀.proj).map_target hz) _)

/-- The coordinate derivatives of a one-form are those of the chart expression of any smooth map
`f : M → T*M` equal to its section, followed by `fiberCoordCLM`. -/
private theorem iteratedFDerivWithin_inChartAt_eq (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯)
    (hf : ∀ x, f x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x))
    (z₀ : CotangentBundle I M) (l : ℕ) {z : E} (hz : z ∈ (extChartAt I z₀.proj).target) :
    iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α : RoughForm I M ℝ 1) z₀.proj)
        (extChartAt I z₀.proj).target z =
      fiberCoordCLM.compContinuousMultilinearMap (iteratedFDerivWithin ℝ l
        (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f ∘ (extChartAt I z₀.proj).symm)
        (extChartAt I z₀.proj).target z) := by
  rw [iteratedFDerivWithin_congr (eqOn_inChartAt_ofSubsingletonLIE_comp α hf z₀) hz]
  exact fiberCoordCLM.iteratedFDerivWithin_comp_left
    (contDiffWithinAt_extChartAt_comp α f hf z₀ hz) (uniqueDiffOn_extChartAt_target _) hz
    ENat.LEInfty.out

/-- **Weak Whitney convergence of one-forms gives uniform convergence of their coordinate
derivatives.** Let `α_p`, for `p` in a topological space, be smooth one-forms whose sections
`f_p : M → T*M` depend continuously on `p` in the weak Whitney topology. Then on every compact
subset `C` of the target of the extended chart at `c`, the coordinate derivatives of order `l` of
`α_p` converge to those of `α_{p₀}` uniformly on `C` as `p → p₀`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_inChartAt {P : Type*} [TopologicalSpace P]
    {f : P → C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hf : Continuous f)
    {α : P → SmoothForm I M ℝ 1}
    (hfα : ∀ p x, f p x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv (α p) x)) (p₀ : P)
    (c : M) {C : Set E} (hC : IsCompact C) (hCc : C ⊆ (extChartAt I c).target) (l : ℕ) :
    TendstoUniformlyOn
      (fun p z ↦ iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α p : RoughForm I M ℝ 1) c)
        (extChartAt I c).target z)
      (fun z ↦ iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α p₀ : RoughForm I M ℝ 1) c)
        (extChartAt I c).target z) (𝓝 p₀) C := by
  let z₀ : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) c 0
  have hD (p : P) {z : E} (hz : z ∈ (extChartAt I c).target) :
      iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α p : RoughForm I M ℝ 1) c)
          (extChartAt I c).target z =
        fiberCoordCLM.compContinuousMultilinearMap (iteratedFDerivWithin ℝ l
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f p ∘ (extChartAt I c).symm)
          (extChartAt I c).target z) :=
    iteratedFDerivWithin_inChartAt_eq (α p) (f p) (hfα p) z₀ l hz
  -- The chart expressions of the sections converge with their derivatives, uniformly on `C`.
  have hR := ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt (f₀ := f p₀)
    (y := z₀) hC hCc (fun w hw ↦ by
      rw [hfα]
      exact CotangentBundle.mk'_mem_extChartAt_source z₀ ((extChartAt I c).map_target (hCc hw)) _)
    (m := l) ENat.LEInfty.out
  -- Post-composing with the continuous linear map `fiberCoordCLM` preserves uniform convergence.
  -- Naming `E₁` and `E₂` fixes the uniform structures before the topologies are unified.
  have hT : UniformContinuous fun a : E [×l]→L[ℝ] (E × (E →L[ℝ] ℝ)) ↦
      (fiberCoordCLM (E := E)).compContinuousMultilinearMap a :=
    ContinuousLinearMap.uniformContinuous (E₁ := E [×l]→L[ℝ] (E × (E →L[ℝ] ℝ)))
      (E₂ := E [×l]→L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ)) (ContinuousLinearMap.compContinuousMultilinearMapL
        ℝ (fun _ : Fin l ↦ E) (E × (E →L[ℝ] ℝ)) (E [⋀^Fin 1]→L[ℝ] ℝ) fiberCoordCLM)
  refine (TendstoUniformlyOn.congr ?_ (Eventually.of_forall fun p z hz ↦
    (hD p (hCc hz)).symm)).congr_right fun z hz ↦ (hD p₀ (hCc hz)).symm
  exact fun u hu ↦ hf.continuousAt (hT.comp_tendstoUniformlyOn hR u hu)

end WeakWhitney

end TauCeti.SmoothForm

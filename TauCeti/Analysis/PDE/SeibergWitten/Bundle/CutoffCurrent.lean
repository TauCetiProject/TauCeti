/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-!
# The cutoff current of a Hermitian line

Let `(V, J, ∇)` be a Hermitian line (`CovariantDerivative.IsHermitianLine`), with real curvature
form `f` (`CovariantDerivative.lineCurvatureForm`), so that `i F_∇ = -f`. For a section `α` put
`s = |α|²` and `τ = ⟪J α, ∇α⟫ / s`, the connection form of `∇` in the unitary frame `α / |α|` away
from the zeros of `α`. For a smooth cutoff `χ` vanishing near `0`, `χ(s) τ` extends by zero to a
smooth one-form across the zeros of `α` (`CovariantDerivative.cutoffPhaseForm`,
`CovariantDerivative.isSmoothForm_cutoffPhaseForm`). The **cutoff current** of Taubes is

`Θ = i F_∇ + d(χ(s) τ) = d(χ(s) τ) - f`

(`CovariantDerivative.cutoffCurrent`). It is a smooth closed two-form
(`CovariantDerivative.IsHermitianLine.isSmoothForm_cutoffCurrent`,
`CovariantDerivative.IsHermitianLine.mextDeriv_cutoffCurrent`) differing from `i F_∇ = -f` by an
exact form. Where `χ = 1` near `s` and `α ≠ 0`, `χ(s) τ` is the phase form of the unit section
`α / |α|`, whose exterior derivative is `f`, so `Θ` vanishes there
(`CovariantDerivative.IsHermitianLine.cutoffCurrent_eq_zero`). If `χ = 1` on `(c, ∞)`, `Θ` is
therefore supported in `{s ≤ c}`
(`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a symplectic four-manifold
to pseudoholomorphic curves, `V` is the twisting line `E`, `α` is the component of the rescaled
spinor along the canonical unit spinor, and `Θ` is the closed form, supported near the zeros of
`α`, through which `i F_∇ / (2 π)` is compared with the current of the limiting curve. The same
construction for a connection form on a trivial line over a vector space, with its estimates, is
`TauCeti.SeibergWitten.cutoffCurrent`.

## Main definitions

* `CovariantDerivative.cutoffPhaseForm`: the one-form `χ(|α|²) τ`.
* `CovariantDerivative.cutoffCurrent`: the cutoff current `Θ = d(χ(|α|²) τ) - f`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

section CutoffPhaseForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]

/-- The **cutoff phase form** `χ(|α|²) τ` of a section `α`, where `τ = ⟪J α, ∇α⟫ / |α|²` is the
connection form of `∇` in the unitary frame `α / |α|` away from the zeros of `α`. When `χ`
vanishes near `0` this is the extension by zero of `χ(|α|²) τ` across the zeros of `α`. -/
def cutoffPhaseForm (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
    (χ : ℝ → ℝ) (α : Π x : M, V x) : RoughForm I M ℝ 1 :=
  fun x ↦ (χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (cov.phaseForm J α x)

/-- The cutoff phase form evaluates as `χ(|α|²) ⟪J α, ∇_v α⟫ / |α|²`. -/
@[simp]
theorem cutoffPhaseForm_apply (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
    (χ : ℝ → ℝ) (α : Π x : M, V x) (x : M) (v : Fin 1 → TangentSpace I x) :
    cov.cutoffPhaseForm J χ α x v = χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2 * cov.phaseForm J α x (v 0) := by
  simp [cutoffPhaseForm]

end CutoffPhaseForm

/-! ### The cutoff current -/

section CutoffCurrent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

variable {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
/-- **The cutoff phase form is smooth**, for a smooth section and a smooth cutoff vanishing near
`0`. -/
theorem isSmoothForm_cutoffPhaseForm
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) : IsSmoothForm I ∞ (cov.cutoffPhaseForm J χ α) := by
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J α hJ hα
  have hg : ContDiff ℝ ∞ fun t ↦ χ t / t := by
    refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        (hχ₀.mono fun s hs ↦ by simp [hs])
    · exact hχ.contDiffAt.div contDiffAt_id ht
  have h : cov.cutoffPhaseForm J χ α = fun x ↦ (χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2) • θ.val x := by
    funext x
    ext v
    have hv : ![v 0] = v := FinVec.etaExpand_eq v
    rw [cutoffPhaseForm_apply, smul_apply, smul_eq_mul, ← hθ, hv]
  rw [h]
  exact θ.isSmoothForm.fun_smul (hg.comp_contMDiff ((contMDiff_norm_sq_bundle I ∞ F V).comp hα))

/-- The **cutoff current** `Θ = i F_∇ + d(χ(|α|²) τ)` of a section `α` of a Hermitian line, where
`i F_∇ = -f` for the curvature form `f` (`CovariantDerivative.lineCurvatureForm`). It differs from
`-f` by an exact form, and for a cutoff `χ` equal to `1` above `c` it is supported where
`|α|² ≤ c` (`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`). -/
def cutoffCurrent (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (J : Π x : M, V x →L[ℝ] V x) (χ : ℝ → ℝ) (α : Π x : M, V x) : RoughForm I M ℝ 2 :=
  mextDeriv (cov.cutoffPhaseForm J χ α) - cov.lineCurvatureForm J

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The cutoff current is `d(χ(|α|²) τ) - f`. -/
theorem cutoffCurrent_apply (χ : ℝ → ℝ) (α : Π x : M, V x) (x : M) :
    cov.cutoffCurrent J χ α x =
      mextDeriv (cov.cutoffPhaseForm J χ α) x - cov.lineCurvatureForm J x :=
  (rfl)

namespace IsHermitianLine

/-- **The cutoff current is smooth.** -/
theorem isSmoothForm_cutoffCurrent (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    IsSmoothForm I ∞ (cov.cutoffCurrent J χ α) := by
  rw [cutoffCurrent, sub_eq_add_neg]
  exact (isSmoothForm_mextDeriv (isSmoothForm_cutoffPhaseForm hL.contMDiff hα hχ hχ₀)
    (by simp)).add hL.isSmoothForm_lineCurvatureForm.neg

/-- **The cutoff current is closed.** -/
theorem mextDeriv_cutoffCurrent (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    mextDeriv (cov.cutoffCurrent J χ α) = 0 := by
  have hτ := isSmoothForm_cutoffPhaseForm (cov := cov) hL.contMDiff hα hχ hχ₀
  have hdτ : IsSmoothForm I 1 (mextDeriv (cov.cutoffPhaseForm J χ α)) :=
    isSmoothForm_mextDeriv hτ (by simp)
  have hf : IsSmoothForm I 1 (-cov.lineCurvatureForm J) :=
    hL.isSmoothForm_lineCurvatureForm.neg.of_le (by simp)
  rw [cutoffCurrent, sub_eq_add_neg, hdτ.mextDeriv_add hf, mextDeriv_neg,
    hL.mextDeriv_lineCurvatureForm, TauCeti.mextDeriv_mextDeriv _
      ((isSmoothBundleForm_def _ _).mpr (hτ.of_le (m := 2) (by simp)).contMDiff)]
  simp

/-- **The cutoff current vanishes where `χ = 1`**: at a point `x` with `α x ≠ 0` where `χ` is `1`
near `|α x|²`, the cutoff phase form is near `x` the phase form of the unit section `α / |α|`, whose
exterior derivative is the curvature form. -/
theorem cutoffCurrent_eq_zero (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {x : M} (hx : α x ≠ 0) (hχ : χ =ᶠ[𝓝 (‖α x‖ ^ 2)] 1) :
    cov.cutoffCurrent J χ α x = 0 := by
  have hs : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := (contMDiff_norm_sq_bundle I ∞ F V).comp hα
  have hpos : 0 < ‖α x‖ ^ 2 := by positivity
  obtain ⟨g, hg, hgα⟩ := VectorBundle.exists_contMDiff_eq_inv_norm hα (half_pos hpos)
  set U := {y | ‖α x‖ ^ 2 / 2 < ‖α y‖ ^ 2} with hU_def
  have hU : IsOpen U := isOpen_lt continuous_const hs.continuous
  have hxU : x ∈ U := half_lt_self hpos
  have hα₀ : ∀ y ∈ U, α y ≠ 0 := fun y hy h ↦ by
    rw [hU_def, mem_ofPred_eq, h, norm_zero, zero_pow two_ne_zero] at hy
    linarith
  have hu : CMDiff ∞ (T% (g • α)) := hg.smul_section hα
  have hu₁ : ∀ y ∈ U, ‖(g • α) y‖ = 1 := fun y hy ↦ by
    rw [Pi.smul_apply', hgα y hy.le]
    exact norm_smul_inv_norm (hα₀ y hy)
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J (g • α) hL.contMDiff hu
  -- Near `x`, the cutoff phase form is the phase form `⟪J α, ∇α⟫ / |α|²` of `g • α`.
  have hτ : ∀ᶠ y in 𝓝 x, cov.cutoffPhaseForm J χ α y = θ.val y := by
    filter_upwards [hU.mem_nhds hxU, hs.continuous.continuousAt.eventually hχ] with y hy hχy
    ext v
    have hv : ![v 0] = v := FinVec.etaExpand_eq v
    rw [cutoffPhaseForm_apply, ← hv, hθ,
      phaseForm_smul cov J α (hL.inner_apply_left y) (hg.mdifferentiableAt (by simp))
        (hα.mdifferentiableAt (by simp)),
      hgα y hy.le, smul_apply, Matrix.cons_val_zero, show χ (‖α y‖ ^ 2) = 1 from hχy, inv_pow,
      smul_eq_mul, one_div]
  rw [cutoffCurrent_apply, mextDeriv_congr_of_eventuallyEq hτ,
    hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hxU, sub_self]

/-- **Support of the cutoff current.** If `χ = 1` on `(c, ∞)` with `c ≥ 0`, the cutoff current is
supported in `{|α|² ≤ c}`. -/
theorem tsupport_cutoffCurrent_subset (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hχ : EqOn χ 1 (Ioi c)) :
    tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) (cov.cutoffCurrent J χ α) ⊆ {x | ‖α x‖ ^ 2 ≤ c} := by
  have hs : Continuous fun y ↦ ‖α y‖ ^ 2 := ((contMDiff_norm_sq_bundle I ∞ F V).comp hα).continuous
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_le hs continuous_const)
  by_contra hlt
  have hlt : c < ‖α x‖ ^ 2 := not_le.1 hlt
  have h₀ : α x ≠ 0 := by
    rintro h
    rw [h, norm_zero, zero_pow two_ne_zero] at hlt
    linarith
  exact hx (hL.cutoffCurrent_eq_zero hα h₀ (eventuallyEq_of_mem (Ioi_mem_nhds hlt) hχ))

end IsHermitianLine

end CutoffCurrent

end CovariantDerivative

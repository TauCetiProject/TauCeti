/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Plane
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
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
exact form (`CovariantDerivative.IsHermitianLine.`
`cutoffCurrent_add_lineCurvatureForm_mem_exactForms`). Where `χ = 1` near `s` and `α ≠ 0`,
`χ(s) τ` is the phase form of the unit section `α / |α|`, whose exterior derivative is `f`, so `Θ`
vanishes there
(`CovariantDerivative.IsHermitianLine.cutoffCurrent_eq_zero`); if `χ 0 = 0`, then `χ = 1` at `s`
already forces `α ≠ 0` (`TauCeti.ne_zero_of_apply_norm_sq_eq_one`). For a smooth section `α`, if
`χ = 1` on `(c, ∞)` with `c ≥ 0`, `Θ` is therefore supported in `{s ≤ c}`
(`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`). A cutoff vanishing near `0`
and equal to `1` on `(c, ∞)` already forces `c ≥ 0`, so for such a cutoff `Θ` is supported in
`{s ≤ c}` with no separate assumption on `c`
(`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset_of_eventuallyEq_zero`), and
for a continuous map `Φ` with compact preimage `Φ⁻¹{s ≤ c}` the preimage of the support of `Θ` is
compact (`CovariantDerivative.IsHermitianLine.isCompact_preimage_tsupport_cutoffCurrent`).

At every point, including the zeros of `α`, the cutoff current is
`Θ(v, w) = -(1 - χ(s)) f(v, w) + 2 χ'(s) ⟪J ∇_v α, ∇_w α⟫`
(`CovariantDerivative.IsHermitianLine.cutoffCurrent_apply_pair`): away from the zeros,
`d(χ(s) τ) = χ'(s) ds ∧ τ + χ(s) f`, and in the orthogonal frame `(α, J α)` of the fibre
`(ds ∧ τ)(v, w) = 2 ⟪J ∇_v α, ∇_w α⟫`
(`TauCeti.norm_sq_mul_inner_apply_of_skew`). This splits `Θ` into a multiple of the
curvature and a two-form in `∇α` alone. For the trivial line over a vector space the same
splitting (`TauCeti.SeibergWitten.cutoffCurrent_apply_pair`) is the form in which the distance of
`Θ` to the cone of positive `(1,1)`-forms is estimated
(`TauCeti.SeibergWitten.infDist_positiveCone_cutoffCurrent_le`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a symplectic four-manifold
to pseudoholomorphic curves, `V` is the twisting line `E`, `α` is the component of the rescaled
spinor along the canonical unit spinor, and `Θ` is the closed form, supported near the zeros of
`α`, through which `i F_∇ / (2 π)` is compared with the current of the limiting curve. The same
construction for a connection form on a trivial line over a vector space, with its estimates, is
`TauCeti.SeibergWitten.cutoffCurrent`.

## Main definitions

* `CovariantDerivative.cutoffPhaseForm`: the one-form `χ(|α|²) τ`.
* `CovariantDerivative.cutoffCurrent`: the cutoff current `Θ = d(χ(|α|²) τ) - f`.

## Main results

* `CovariantDerivative.cutoffPhaseForm_apply_eq_phaseForm`: where `χ(|α|²) = 1`, the cutoff phase
  form is the phase form of `α / |α|`.
* `CovariantDerivative.IsHermitianLine.cutoffCurrent_apply_pair`: the cutoff current on a pair of
  tangent vectors.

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

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative cov ∞] in
/-- **The cutoff phase form where `χ = 1`.** At a point `x` with `α x ≠ 0` and `χ(|α x|²) = 1`,
for a smooth section `α` and a skew-adjoint `J x`, the cutoff phase form is the phase form
`⟪J u, ∇u⟫` of the unit section `u = α / |α|`. -/
theorem cutoffPhaseForm_apply_eq_phaseForm {x : M}
    (hJ : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b)) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hx : α x ≠ 0) (hχ : χ (‖α x‖ ^ 2) = 1)
    (v : TangentSpace I x) :
    cov.cutoffPhaseForm J χ α x ![v] = cov.phaseForm J (fun y ↦ ‖α y‖⁻¹ • α y) x v := by
  have hpos : 0 < ‖α x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  obtain ⟨n, hn, hnα⟩ := VectorBundle.exists_contMDiff_eq_inv_norm hα (half_pos hpos)
  -- Near `x`, `‖α‖⁻¹` agrees with the smooth function `n`.
  have hev : (fun y ↦ ‖α y‖⁻¹) =ᶠ[𝓝 x] n :=
    ((((contMDiff_norm_sq_bundle I ∞ F V).comp hα).continuous.continuousAt).eventually
      (lt_mem_nhds (half_lt_self hpos))).mono fun y hy ↦ (hnα y hy.le).symm
  have hps : cov.phaseForm J (fun y ↦ ‖α y‖⁻¹ • α y) x = ‖α x‖⁻¹ ^ 2 • cov.phaseForm J α x :=
    phaseForm_smul cov J α hJ ((hn.mdifferentiableAt (by simp)).congr_of_eventuallyEq hev)
      (hα.mdifferentiableAt (by simp))
  rw [hps, cutoffPhaseForm_apply, hχ]
  simp [div_eq_inv_mul, inv_pow]

/-- The **cutoff current** `Θ = i F_∇ + d(χ(|α|²) τ)` of a section `α` of a Hermitian line, where
`i F_∇ = -f` for the curvature form `f` (`CovariantDerivative.lineCurvatureForm`). It differs from
`-f` by an exact form, and for a smooth section `α` and a cutoff `χ` equal to `1` above `c ≥ 0`
it is supported where `|α|² ≤ c`
(`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`). -/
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

/-- **The cutoff current plus the curvature form is exact.** For a smooth section `α` of a
Hermitian line and a smooth cutoff `χ` vanishing near `0`, the smooth two-forms `Θ` and `f`
underlying the cutoff current and the curvature form satisfy `Θ + f = d(χ(|α|²) τ)`, so
`Θ + f` is exact. -/
theorem cutoffCurrent_add_lineCurvatureForm_mem_exactForms (hL : cov.IsHermitianLine J)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {Θ f : SmoothForm I M ℝ 2}
    (hΘ : (Θ : RoughForm I M ℝ 2) = cov.cutoffCurrent J χ α)
    (hf : (f : RoughForm I M ℝ 2) = cov.lineCurvatureForm J) :
    Θ + f ∈ exactForms I M 2 := by
  rw [exactForms_succ]
  refine ⟨⟨_, (isSmoothForm_cutoffPhaseForm (cov := cov) hL.contMDiff hα hχ hχ₀)
    |>.mem_smoothBundleForms⟩, Subtype.ext ?_⟩
  rw [mextDerivₗ_apply, Submodule.coe_add, hΘ, hf]
  funext x
  rw [Pi.add_apply, cutoffCurrent_apply, sub_add_cancel]

/-- Near a point `x` where `α x ≠ 0`, the cutoff phase form is `χ(|α|²) θ` for a smooth one-form
`θ`, the phase form of the unit section `α / |α|`, which is `⟪J α, ∇α⟫ / |α|²` at `x` and whose
exterior derivative at `x` is the curvature form. -/
private theorem exists_cutoffPhaseForm_eventuallyEq_smul (hL : cov.IsHermitianLine J)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {x : M} (hx : α x ≠ 0) :
    ∃ θ : SmoothForm I M ℝ 1, cov.lineCurvatureForm J x = mextDeriv θ.val x ∧
      (∀ v, θ.val x ![v] = cov.phaseForm J α x v / ‖α x‖ ^ 2) ∧
      ∀ χ : ℝ → ℝ, ∀ᶠ y in 𝓝 x, cov.cutoffPhaseForm J χ α y = χ (‖α y‖ ^ 2) • θ.val y := by
  have hs : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := (contMDiff_norm_sq_bundle I ∞ F V).comp hα
  have hpos : 0 < ‖α x‖ ^ 2 := by positivity
  obtain ⟨g, hg, hgα⟩ := VectorBundle.exists_contMDiff_eq_inv_norm hα (half_pos hpos)
  set U := {y | ‖α x‖ ^ 2 / 2 < ‖α y‖ ^ 2}
  have hU : IsOpen U := isOpen_lt continuous_const hs.continuous
  have hxU : x ∈ U := half_lt_self hpos
  have hα₀ : ∀ y ∈ U, α y ≠ 0 := fun y hy ↦
    norm_ne_zero_iff.mp (sq_pos_iff.mp ((half_pos hpos).trans hy))
  have hu : CMDiff ∞ (T% (g • α)) := hg.smul_section hα
  have hu₁ : ∀ y ∈ U, ‖(g • α) y‖ = 1 := fun y hy ↦ by
    rw [Pi.smul_apply', hgα y hy.le]
    exact norm_smul_inv_norm (hα₀ y hy)
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J (g • α) hL.contMDiff hu
  -- On `U`, the phase form of `g • α = α / |α|` is `⟪J α, ∇α⟫ / |α|²`.
  have hθα : ∀ y ∈ U, ∀ v, θ.val y ![v] = cov.phaseForm J α y v / ‖α y‖ ^ 2 := by
    intro y hy v
    rw [hθ, phaseForm_smul cov J α (hL.inner_apply_left y) (hg.mdifferentiableAt (by simp))
      (hα.mdifferentiableAt (by simp)), hgα y hy.le]
    simp [div_eq_inv_mul]
  refine ⟨θ, hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hxU, hθα x hxU, fun χ ↦ ?_⟩
  filter_upwards [hU.mem_nhds hxU] with y hy
  ext v
  have hv : ![v 0] = v := FinVec.etaExpand_eq v
  have hθv := hθα y hy (v 0)
  rw [hv] at hθv
  rw [cutoffPhaseForm_apply, smul_apply, smul_eq_mul, hθv]
  ring

/-- A section has no zero where a cutoff `χ` with `χ 0 = 0` takes the value `1` at its norm
squared. -/
theorem _root_.TauCeti.ne_zero_of_apply_norm_sq_eq_one {W : Type*} [SeminormedAddGroup W]
    {χ : ℝ → ℝ} (hχ₀ : χ 0 = 0) {v : W} (hv : χ (‖v‖ ^ 2) = 1) : v ≠ 0 := by
  rintro rfl
  simp [hχ₀] at hv

/-- **The cutoff current vanishes where `χ = 1`**: for a smooth section `α` of a Hermitian line, the
cutoff current vanishes at a point `x` with `α x ≠ 0` where `χ` is `1` near `|α x|²`. -/
theorem cutoffCurrent_eq_zero (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {x : M} (hx : α x ≠ 0) (hχ : χ =ᶠ[𝓝 (‖α x‖ ^ 2)] 1) :
    cov.cutoffCurrent J χ α x = 0 := by
  have hs : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := (contMDiff_norm_sq_bundle I ∞ F V).comp hα
  obtain ⟨θ, hf, -, hτ⟩ := hL.exists_cutoffPhaseForm_eventuallyEq_smul hα hx
  -- Near `x`, `χ(|α|²) = 1`, so the cutoff phase form is `θ`, whose exterior derivative is the
  -- curvature form.
  have hτ' : ∀ᶠ y in 𝓝 x, cov.cutoffPhaseForm J χ α y = θ.val y := by
    filter_upwards [hτ χ, hs.continuous.continuousAt.eventually hχ] with y hy hχy
    rw [hy, hχy, Pi.one_apply, one_smul]
  rw [cutoffCurrent_apply, mextDeriv_congr_of_eventuallyEq hτ', hf, sub_self]

/-- **The cutoff current on a pair of tangent vectors.** For a smooth section `α` of a Hermitian
line and a cutoff `χ` vanishing near `0` and differentiable at `s = |α(x)|²`,

`Θ(v, w) = -(1 - χ(s)) f(v, w) + 2 χ'(s) ⟪J ∇_v α, ∇_w α⟫`,

where `-f = i F_∇`. Away from the zeros of `α` the second term is `χ'(s) (ds ∧ τ)(v, w)`, with
`ds = 2 ⟪α, ∇α⟫` and `τ = ⟪J α, ∇α⟫ / s`; near the zeros of `α` it vanishes and `Θ = -f`. The
identity holds at every point, including the zeros of `α`. -/
theorem cutoffCurrent_apply_pair (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {x : M} (hχ : DifferentiableAt ℝ χ (‖α x‖ ^ 2))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (v w : TangentSpace I x) :
    cov.cutoffCurrent J χ α x ![v, w] =
      -(1 - χ (‖α x‖ ^ 2)) * cov.lineCurvatureForm J x ![v, w] +
        2 * deriv χ (‖α x‖ ^ 2) * inner ℝ (J x (cov α x v)) (cov α x w) := by
  have hs : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := (contMDiff_norm_sq_bundle I ∞ F V).comp hα
  rcases eq_or_ne (α x) 0 with h | h
  · -- Near a zero of `α` the cutoff phase form vanishes, and so do `χ(0)` and `χ'(0)`.
    have hs₀ : (fun y ↦ ‖α y‖ ^ 2) x = 0 := by simp [h]
    have hz : ∀ᶠ y in 𝓝 x, cov.cutoffPhaseForm J χ α y = (0 : RoughForm I M ℝ 1) y := by
      filter_upwards [hs.continuous.continuousAt.eventually (hs₀ ▸ hχ₀)] with y hy
      ext u
      simp [hy]
    have hd : deriv χ 0 = 0 := by
      rw [hχ₀.deriv_eq]
      simp
    rw [cutoffCurrent_apply, mextDeriv_congr_of_eventuallyEq hz, mextDeriv_zero]
    simp [h, hχ₀.self_of_nhds, hd]
  · -- Away from the zeros, `d(χ(s) θ) = χ'(s) ds ∧ θ + χ(s) dθ` with `dθ = f` and
    -- `ds = 2 ⟪α, ∇α⟫`.
    obtain ⟨θ, hf, hθx, hτ⟩ := hL.exists_cutoffPhaseForm_eventuallyEq_smul hα h
    have hc : MDiffAt (fun y ↦ χ (‖α y‖ ^ 2)) x :=
      DifferentiableAt.comp_mdifferentiableAt (f := fun y ↦ ‖α y‖ ^ 2) hχ
        (hs.mdifferentiableAt (by simp))
    have hdc : ∀ u, mvfderiv I (fun y ↦ χ (‖α y‖ ^ 2)) x u =
        deriv χ (‖α x‖ ^ 2) * (2 * inner ℝ (cov α x u) (α x)) := fun u ↦ by
      -- The chain rule is stated for `χ ∘ g`; unfold it to the pointwise form used here.
      have hcomp := mvfderiv_scalar_comp (I := I) (hs.mdifferentiableAt (by simp)) hχ
      rw [Function.comp_def] at hcomp
      rw [hcomp, smul_apply, smul_eq_mul,
        hL.isMetricCompatible.mvfderiv_norm_sq (hα.mdifferentiableAt (by simp))]
    rw [cutoffCurrent_apply, sub_apply, mextDeriv_congr_of_eventuallyEq (hτ χ),
      mextDeriv_fun_smul_apply hc (θ.mdifferentiableAt x) v w, ← hf]
    -- In the frame `(α, J α)` of the fibre, `|α|² ⟪J a, b⟫ = ⟪α, a⟫ ⟪J α, b⟫ - ⟪α, b⟫ ⟪J α, a⟫`.
    have key := TauCeti.norm_sq_mul_inner_apply_of_skew (hL.finrank_fiber x)
      (hL.inner_apply_left x) (α x) (cov α x v) (cov α x w)
    simp only [hdc, hθx, phaseForm_apply, real_inner_comm] at key ⊢
    field_simp
    linear_combination -2 * deriv χ (‖α x‖ ^ 2) * key

/-- **Support of the cutoff current.** If `χ = 1` on `(c, ∞)` with `c ≥ 0`, the cutoff current is
supported in `{|α|² ≤ c}`. -/
theorem tsupport_cutoffCurrent_subset (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hχ : EqOn χ 1 (Ioi c)) :
    tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) (cov.cutoffCurrent J χ α) ⊆ {x | ‖α x‖ ^ 2 ≤ c} := by
  have hs : Continuous fun y ↦ ‖α y‖ ^ 2 := ((contMDiff_norm_sq_bundle I ∞ F V).comp hα).continuous
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_le hs continuous_const)
  by_contra hlt
  have hlt : c < ‖α x‖ ^ 2 := not_le.1 hlt
  have h₀ : α x ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp (hc.trans_lt hlt))
  exact hx (hL.cutoffCurrent_eq_zero hα h₀ (eventuallyEq_of_mem (Ioi_mem_nhds hlt) hχ))

/-- **Support of the cutoff current, for a cutoff vanishing near `0`.** If `χ` vanishes near `0`
and `χ = 1` on `(c, ∞)`, the cutoff current is supported in `{|α|² ≤ c}`. This is
`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`, since such a cutoff forces
`c ≥ 0` (`TauCeti.nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one`). -/
theorem tsupport_cutoffCurrent_subset_of_eventuallyEq_zero (hL : cov.IsHermitianLine J)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {c : ℝ} (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ₁ : EqOn χ 1 (Ioi c)) :
    tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) (cov.cutoffCurrent J χ α) ⊆ {x | ‖α x‖ ^ 2 ≤ c} :=
  hL.tsupport_cutoffCurrent_subset hα
    (TauCeti.nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁) hχ₁

/-- If `χ` vanishes near `0` and `χ = 1` on `(c, ∞)`, and `Φ : N → M` is a continuous map such
that the preimage `Φ⁻¹{|α|² ≤ c}` is compact, then the preimage under `Φ` of the support of the
cutoff current is compact. -/
theorem isCompact_preimage_tsupport_cutoffCurrent {N : Type*} [TopologicalSpace N]
    (hL : cov.IsHermitianLine J) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {c : ℝ}
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi c)) {Φ : N → M} (hΦ : Continuous Φ)
    (hK : IsCompact (Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c})) :
    IsCompact (Φ ⁻¹' tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) (cov.cutoffCurrent J χ α)) :=
  hK.of_isClosed_subset ((isClosed_tsupport _).preimage hΦ)
    (preimage_mono (hL.tsupport_cutoffCurrent_subset_of_eventuallyEq_zero hα hχ₀ hχ₁))

end IsHermitianLine

end CutoffCurrent

end CovariantDerivative

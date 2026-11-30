/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.FlatLimit
public import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Hurwitz
import TauCeti.Analysis.PDE.SeibergWitten.LogModulusRatio
import TauCeti.Data.Fin.VecNotation

/-!
# Confined flat limits are plane vortices, zero-free ones the vacuum

Rescaling a large-parameter Seiberg–Witten solution near a pseudoholomorphic curve at the scale
`h = (2 r)^(-1/2)` produces, in the limit, a solution of the flat equations on
`V = ℂ_base × ℂ_normal` with parameter `r = 1 / 2`. With the spinor on the canonical line,
`χ = α u₀`, and the connection `a = i b` on the line `E`, these equations read

`∑ₖ c(eₖ) ∇_{eₖ} (α u₀) = 0`,  `F + ⋆F = ω / 8 - q(α u₀) / 2`,  `F = i F_a = -db`,

the case `r = 1 / 2` of `TauCeti.Analysis.PDE.SeibergWitten.FlatLimit`, in a positively oriented
unitary frame `e` whose vectors `e₂`, `e₃` span the normal factor. The pullbacks of normalized plane
vortices (`TauCeti.Vortex.equation`) along the normal coordinate `z` solve them
(`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff`). This
file proves Taubes's classification of the solutions arising as such limits: a smooth solution whose
section tends to the vacuum `|α| → 1` as `|z| → ∞`, uniformly along the base, and whose normal
curvature component `db(e₂, e₃)` is bounded, is the gauge transform of the pullback of a smooth
framed plane vortex by a smooth unimodular function
(`TauCeti.SeibergWitten.exists_vortex_norm_eq_one_and_eq_normalConnection_sub_phaseForm`). In
particular it does not depend on the base coordinates up to gauge, and its zero set is the product
of the base with the zero divisor of the vortex.

The proof assembles three steps.

* **Holomorphic gauge.** The Dirac equation is `∂bar_a α = 0`
  (`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_iff`) and the curvature equation
  makes `db` invariant under `J`
  (`TauCeti.SeibergWitten.extDeriv_apply_apply_eq_of_add_hodgeStar_eq_smul`).
  Read in the complex coordinates `(z_base, z_normal)` of the frame, where `J` is multiplication by
  `i`, `α` becomes holomorphic in a complex gauge, and its zeros, confined to a bounded normal disc
  by the vacuum condition, are those of the pulled-back section `α'` of a smooth framed plane vortex
  with the same transverse divisor: `α = h · (α' ∘ z)` for a smooth nowhere vanishing `h`
  (`TauCeti.SeibergWitten.exists_vortex_eq_mul_sectionValue_normalCoord`, from
  `TauCeti.SeibergWitten.exists_vortex_contDiff_eq_mul_sectionValue_of_covariantDBar_eq_zero`).
* **Boundedness of the log-modulus ratio.** The curvature of the pulled-back vortex is
  `(|α'|² - 1) / 8`, which lies in `[-1 / 8, 0]`, so the normal curvature components of the two
  connections differ by a bounded function, and both sections satisfy the transverse vacuum
  condition. Hence `log |h|²` is bounded
  (`TauCeti.SeibergWitten.isBounded_range_log_norm_sq_of_eq_mul_sectionValue_normalCoord`, from
  `TauCeti.SeibergWitten.isBounded_range_log_norm_sq_of_abs_extDeriv_sub_le`).
* **Comparison.** Taubes's maximum principle for the log-modulus ratio then gives `|h| = 1` and
  `b = b' - Im (h⁻¹ dh)` for the pulled-back connection `b'` of the vortex
  (`TauCeti.SeibergWitten.norm_eq_one_and_eq_normalConnection_sub_phaseForm`).

**Zero-free limits.** A solution whose section vanishes nowhere, with `|α| ≤ 1` and with defect
`1 - |α|²` of integral at most `C R²` over every ball of radius `R ≥ 1`, is the gauge transform of
the vacuum `(0, u₀)` by the unimodular function `α`
(`TauCeti.SeibergWitten.norm_eq_one_and_eq_neg_phaseForm_of_sum_covariantDeriv_smul_eq_zero`).
Here no vacuum condition at infinity is assumed: the quadratic bound on the defect, which a
rescaled limit inherits from the monotonicity of the defect energy, replaces it
(`TauCeti.SeibergWitten.norm_eq_one_and_eq_neg_phaseForm_of_setIntegral_ball_le`).

**Limits of zero-free sections.** In a complex gauge a flat section is a nowhere vanishing
function times a holomorphic one, so it obeys unique continuation: if it vanishes near a point, it
vanishes identically
(`TauCeti.SeibergWitten.eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero`).
Combined with Hurwitz's alternative for flat pairs
(`TauCeti.SeibergWitten.forall_ne_zero_or_forall_eq_zero_of_tendstoLocallyUniformlyOn`), it shows
that a flat section which is the locally uniform limit of continuous functions without zeros on an
open set `U` either vanishes identically or has no zeros on `U`
(`TauCeti.SeibergWitten.eq_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn`).
Hence a smooth solution with quadratic defect growth has no zeros on such a set `U`
(`TauCeti.SeibergWitten.forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le`).
Otherwise it would vanish identically, and its defect `1 - |α|²` would be `1`
everywhere, with integral growing like `R⁴` over balls of radius `R`, against the bound `C R²`. For
rescaled large-parameter solutions this says that a limit taken about points that stay a fixed
rescaled distance away from the zeros of the solutions has no zero on the corresponding ball.

Limits of blown-up large-parameter solutions, in radial gauge, are extracted in
`TauCeti.Analysis.PDE.SeibergWitten.Rescaling.Compactness` from uniform bounds on the blown-up
fields; those bounds for actual solutions, and the vacuum bounds used here, are not treated
here.

## Main results

* `TauCeti.SeibergWitten.exists_vortex_eq_mul_sectionValue_normalCoord`: a section with
  `∂bar_a α = 0`, for a smooth connection of `J`-invariant curvature, with zeros confined to a
  bounded normal disc, is a smooth nowhere vanishing multiple of the pulled-back section of a
  smooth framed plane vortex with the same transverse divisor.
* `TauCeti.SeibergWitten.isBounded_range_log_norm_sq_of_eq_mul_sectionValue_normalCoord`: the
  log-modulus ratio of such a section to the vortex section is bounded under a bound on the normal
  curvature and the transverse vacuum condition.
* `TauCeti.SeibergWitten.exists_vortex_norm_eq_one_and_eq_normalConnection_sub_phaseForm`: the
  classification of confined flat limits as gauge transforms of pulled-back plane vortices.
* `TauCeti.SeibergWitten.norm_eq_one_and_eq_neg_phaseForm_of_sum_covariantDeriv_smul_eq_zero`:
  zero-free flat limits with quadratic defect growth are gauge transforms of the vacuum.
* `TauCeti.SeibergWitten.eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero`: unique
  continuation for the sections of flat pairs.
* `TauCeti.SeibergWitten.eq_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn`: a locally uniform
  limit of zero-free functions that is the section of a flat pair either vanishes identically or has
  no zeros.
* `TauCeti.SeibergWitten.forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le`: a
  flat limit with quadratic defect growth has no zeros where it is a locally uniform limit of
  functions without zeros.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex Filter
open scoped RealInnerProductSpace InnerProductSpace Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

/-! ### Complex coordinates of a unitary frame -/

variable (e) in
/-- The real-linear map `ℂ_base × ℂ_normal → V`,
`(z, w) ↦ Re z e₀ + Im z e₁ + Re w e₂ + Im w e₃`. -/
private def frameMap : ℂ × ℂ →L[ℝ] V :=
  (reCLM.smulRight (e 0) + imCLM.smulRight (e 1)).comp (.fst ℝ ℂ ℂ) +
    (reCLM.smulRight (e 2) + imCLM.smulRight (e 3)).comp (.snd ℝ ℂ ℂ)

private theorem frameMap_apply (p : ℂ × ℂ) :
    frameMap e p = p.1.re • e 0 + p.1.im • e 1 + (p.2.re • e 2 + p.2.im • e 3) := by
  simp [frameMap]

variable (e) in
/-- The inverse coordinates `y ↦ (⟪e₀, y⟫ + i ⟪e₁, y⟫, z(y))` of `frameMap`. -/
private def frameCoord : V →L[ℝ] ℂ × ℂ :=
  ((innerSL ℝ (e 0)).smulRight (1 : ℂ) + (innerSL ℝ (e 1)).smulRight I).prod (normalCoord e)

/-- The second coordinate of `frameCoord e` is the normal coordinate. -/
private theorem frameCoord_apply_snd (y : V) : (frameCoord e y).2 = normalCoord e y := by
  simp [frameCoord]

private theorem frameMap_frameCoord (y : V) : frameMap e (frameCoord e y) = y := by
  conv_rhs => rw [← e.sum_repr' y]
  simp [frameMap_apply, frameCoord, Fin.sum_univ_four, add_assoc]

/-- The normal coordinate of `frameMap e (z, w)` is `w`. -/
private theorem normalCoord_frameMap (p : ℂ × ℂ) : normalCoord e (frameMap e p) = p.2 := by
  apply Complex.ext <;> simp [frameMap_apply]

/-- In a unitary frame, `frameMap e` intertwines multiplication by `i` with `J`. -/
private theorem frameMap_I_smul (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (p : ℂ × ℂ) :
    frameMap e (I • p) = J (frameMap e p) := by
  have h₁ : J (e 1) = -e 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (e 3) = -e 2 := by rw [← h₂₃, J.apply_apply]
  simp only [frameMap_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_re, mul_im, I_re,
    I_im, map_add, map_smul, h₀, h₁, h₂₃, h₃]
  module

/-! ### The holomorphic gauge in a unitary frame -/

section HolomorphicGauge

variable [FiniteDimensional ℝ V] {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ}

/-- A flat pair read in the complex coordinates `(z_base, z_normal)` of a unitary frame: the
pullbacks of `b` and `α` along `frameMap e` are a smooth connection form of `J`-invariant
curvature and a real-differentiable section with `∂bar_a α = 0`, for the complex structure of
`ℂ × ℂ`. -/
private theorem frameMap_pullback (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3)
    (hb : ContDiff ℝ ∞ b) (hJF : ∀ y u w, extDeriv b y ![J u, J w] = extDeriv b y ![u, w])
    (hα : Differentiable ℝ α) (hD : ∀ y, covariantDBar J b α y = 0) :
    ContDiff ℝ ∞ (fun p ↦ (b (frameMap e p)).compContinuousLinearMap (frameMap e)) ∧
      (∀ p v w, extDeriv (fun p ↦ (b (frameMap e p)).compContinuousLinearMap (frameMap e)) p
          ![I • v, I • w] =
        extDeriv (fun p ↦ (b (frameMap e p)).compContinuousLinearMap (frameMap e)) p ![v, w]) ∧
      Differentiable ℝ (α ∘ frameMap e) ∧
      ∀ p, covariantDBar (AlmostComplexStructure.ofComplexModule (ℂ × ℂ))
        (fun p ↦ (b (frameMap e p)).compContinuousLinearMap (frameMap e)) (α ∘ frameMap e) p =
          0 := by
  set Φ := frameMap e
  have hΦJ (v : ℂ × ℂ) : Φ (AlmostComplexStructure.ofComplexModule (ℂ × ℂ) v) = J (Φ v) := by
    rw [AlmostComplexStructure.ofComplexModule_apply, frameMap_I_smul h₀ h₂₃]
  have hpull : (fun p ↦ (b (Φ p)).compContinuousLinearMap (fderiv ℝ Φ p)) =
      fun p ↦ (b (Φ p)).compContinuousLinearMap Φ := by
    simp only [Φ.fderiv]
  refine ⟨contDiff_iff_contDiffAt.2 fun p ↦
    contDiffAt_pullback_continuousLinearMap Φ hb.contDiffAt, fun p v w ↦ ?_,
    hα.comp Φ.differentiable, fun p ↦ ?_⟩
  · rw [Φ.extDeriv_pullback (hb.differentiable (by simp) _)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [Matrix.comp_vec2, Matrix.comp_vec2]
    simp only [Φ, frameMap_I_smul h₀ h₂₃, hJF]
  · rw [← hpull, covariantDBar_comp J _ (hα _) Φ.differentiableAt
      (fun v ↦ by rw [Φ.fderiv]; exact hΦJ v), hD, ContinuousLinearMap.zero_comp]

/-- **A flat pair with confined zeros is a multiple of a pulled-back plane vortex.** Let `J` have
a unitary frame `e`, `J e₀ = e₁` and `J e₂ = e₃`, let `b` be a smooth connection form whose
curvature is `J`-invariant, `db(J u, J w) = db(u, w)`, and let `α` be a real-differentiable section
with `∂bar_a α = 0`. If `α y ≠ 0` whenever the normal coordinate satisfies `K ≤ |z(y)|`, then there
are a multiset `s` of points of norm less than `K`, a smooth plane vortex `x` with the
degree-`card s` end framing whose section `α'` vanishes exactly at the points of `s`, with their
multiplicities, and a smooth nowhere vanishing `h` with `α = h · (α' ∘ z)`. -/
theorem exists_vortex_eq_mul_sectionValue_normalCoord (h₀ : J (e 0) = e 1)
    (h₂₃ : J (e 2) = e 3) (hb : ContDiff ℝ ∞ b)
    (hJF : ∀ y u w, extDeriv b y ![J u, J w] = extDeriv b y ![u, w])
    (hα : Differentiable ℝ α) (hD : ∀ y, covariantDBar J b α y = 0) {K : ℝ}
    (hK : ∀ y, K ≤ ‖normalCoord e y‖ → α y ≠ 0) :
    ∃ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ < K) ∧ ∃ x : ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ x ∧ (∀ z, Vortex.equation x z = 0) ∧
      Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ Multiset.card s)⁻¹)
        (cocompact ℂ) (𝓝 1) ∧
      IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ s.count z) ∧
      ∃ h : V → ℂ, ContDiff ℝ ∞ h ∧ (∀ y, h y ≠ 0) ∧
        α = h * (Vortex.sectionValue x ∘ normalCoord e) := by
  -- Read the pair in the complex coordinates `(z_base, z_normal)` of the frame.
  obtain ⟨hb', hJ', hα', hD'⟩ := frameMap_pullback h₀ h₂₃ hb hJF hα hD
  obtain ⟨s, hsK, x, hx, hsol, hframe, hzero, h, hh, hh₀, hαh⟩ :=
    exists_vortex_contDiff_eq_mul_sectionValue_of_covariantDBar_eq_zero hb' hJ' hα' hD'
      (fun y w hw ↦ hK _ (by rwa [normalCoord_frameMap]))
  refine ⟨s, hsK, x, hx, hsol, hframe, hzero, fun y ↦ h (frameCoord e y),
    hh.comp (frameCoord e).contDiff, fun y ↦ hh₀ _, funext fun y ↦ ?_⟩
  have hy := hαh (frameCoord e y)
  rw [Function.comp_apply, frameMap_frameCoord, frameCoord_apply_snd] at hy
  rw [hy, Pi.mul_apply, Function.comp_apply]

/-- **Unique continuation for flat pairs.** Let `J` have a unitary frame `e`, `J e₀ = e₁` and
`J e₂ = e₃`, let `b` be a smooth connection form whose curvature is `J`-invariant, and let `α` be a
real-differentiable section with `∂bar_a α = 0`. If `α` vanishes near some point, it vanishes
identically. -/
theorem eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero (h₀ : J (e 0) = e 1)
    (h₂₃ : J (e 2) = e 3) (hb : ContDiff ℝ ∞ b)
    (hJF : ∀ y u w, extDeriv b y ![J u, J w] = extDeriv b y ![u, w])
    (hα : Differentiable ℝ α) (hD : ∀ y, covariantDBar J b α y = 0) {y₀ : V}
    (hαy₀ : α =ᶠ[𝓝 y₀] 0) : α = 0 := by
  obtain ⟨hb', hJ', hα', hD'⟩ := frameMap_pullback h₀ h₂₃ hb hJF hα hD
  -- In a complex gauge, `e^g (α ∘ frameMap e)` is holomorphic on `ℂ × ℂ`.
  obtain ⟨g, -, -, hf⟩ := exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero hb' hJ'
    hα' hD'
  -- It vanishes near the coordinates of `y₀`, hence everywhere.
  have hev : (fun p ↦ cexp (g p) * (α ∘ frameMap e) p) =ᶠ[𝓝 (frameCoord e y₀)] 0 := by
    have hcont := (frameMap e).continuous.tendsto (frameCoord e y₀)
    rw [frameMap_frameCoord] at hcont
    filter_upwards [hcont.eventually hαy₀] with p hp
    simp [hp]
  have hzero := (hf.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _) hev
  funext y
  simpa [frameMap_frameCoord, Complex.exp_ne_zero] using hzero (Set.mem_univ (frameCoord e y))

/-- **Hurwitz's alternative for flat pairs, globally.** Let `J` have a unitary frame `e`,
`J e₀ = e₁` and `J e₂ = e₃`, let `b` be a smooth connection form whose curvature is `J`-invariant,
and let `α` be a real-differentiable section with `∂bar_a α = 0`. If `α` is the locally uniform
limit, on an open set `U`, of functions `F i` that, for infinitely many `i` (frequently along `l`),
are continuous and without zeros on `U`, then either `α` vanishes identically or `α` has no zeros on
`U`. -/
theorem eq_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn (h₀ : J (e 0) = e 1)
    (h₂₃ : J (e 2) = e 3) (hb : ContDiff ℝ ∞ b)
    (hJF : ∀ y u w, extDeriv b y ![J u, J w] = extDeriv b y ![u, w])
    (hα : Differentiable ℝ α) (hD : ∀ y, covariantDBar J b α y = 0)
    {ι : Type*} {l : Filter ι} {U : Set V} (hU : IsOpen U) {F : ι → V → ℂ}
    (hconv : TendstoLocallyUniformlyOn F α l U)
    (hFU : ∃ᶠ i in l, ContinuousOn (F i) U ∧ ∀ x ∈ U, F i x ≠ 0) :
    α = 0 ∨ ∀ x ∈ U, α x ≠ 0 := by
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  simp only [not_forall, not_not] at h
  obtain ⟨x₀, hx₀, hαx₀⟩ := h
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  -- Hurwitz's alternative, in the complex coordinates of the frame, on the ball `ball x₀ δ ⊆ U`.
  obtain ⟨hb', hJ', hα', hD'⟩ := frameMap_pullback h₀ h₂₃ hb hJF hα hD
  set T := frameMap e ⁻¹' Metric.ball x₀ δ with hTdef
  have hmem (y : V) : frameCoord e y ∈ T ↔ y ∈ Metric.ball x₀ δ := by
    rw [hTdef, Set.mem_preimage, frameMap_frameCoord]
  have hmaps : Set.MapsTo (frameMap e) T U := fun _ hp ↦ hδU hp
  rcases forall_ne_zero_or_forall_eq_zero_of_tendstoLocallyUniformlyOn hb' hJ' hα' hD'
      (Metric.isOpen_ball.preimage (frameMap e).continuous)
      ((convex_ball x₀ δ).linear_preimage (frameMap e).toLinearMap).isPreconnected
      (hconv.comp (frameMap e) hmaps (frameMap e).continuous.continuousOn)
      (hFU.mono fun i ⟨hc, h0⟩ ↦ ⟨hc.comp (frameMap e).continuous.continuousOn hmaps,
        fun _ hp ↦ h0 _ (hmaps hp)⟩) with hne | hzero
  · exact absurd (by simpa [frameMap_frameCoord] using hαx₀)
      (hne _ ((hmem x₀).2 (Metric.mem_ball_self hδ)))
  -- So `α` vanishes on the ball, hence everywhere by unique continuation.
  exact eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero h₀ h₂₃ hb hJF hα hD
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x₀ hδ) fun y hy ↦ by
      simpa [frameMap_frameCoord] using hzero _ ((hmem y).2 hy))

end HolomorphicGauge

/-! ### The log-modulus ratio to a pulled-back vortex -/

section LogModulusRatio

variable [FiniteDimensional ℝ V] {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ}
  {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- **The log-modulus ratio to a pulled-back vortex is bounded.** Let `J` have a unitary frame
`e`, `J e₀ = e₁` and `J e₂ = e₃`, and let `(b, α)` satisfy `∂bar_a α = 0` with a differentiable
connection form whose normal curvature component is bounded, `|db(e₂, e₃)| ≤ C`, and with the
transverse vacuum condition `|α| → 1` as `|z| → ∞`, uniformly along the base. Let `x` be a `C²`
plane vortex whose section `α'` satisfies `|α'| → 1` at infinity and is nonzero on a dense set. If
`α = h · (α' ∘ z)` for a nowhere vanishing `C²` function `h`, then the log-modulus ratio `log |h|²`
is bounded. -/
theorem isBounded_range_log_norm_sq_of_eq_mul_sectionValue_normalCoord (h₀ : J (e 0) = e 1)
    (h₂₃ : J (e 2) = e 3) (hb : Differentiable ℝ b) (hD : ∀ y, covariantDBar J b α y = 0)
    {C : ℝ} (hC : ∀ y, |extDeriv b y ![e 2, e 3]| ≤ C)
    (hlim : Tendsto (fun y ↦ ‖α y‖) (comap (fun y ↦ ‖normalCoord e y‖) atTop) (𝓝 1))
    (hx : ContDiff ℝ 2 x) (hsol : ∀ z, Vortex.equation x z = 0)
    (hframe : Tendsto (fun z ↦ ‖Vortex.sectionValue x z‖) (cocompact ℂ) (𝓝 1))
    (hdense : Dense {z | Vortex.sectionValue x z ≠ 0}) {h : V → ℂ} (hh : ContDiff ℝ 2 h)
    (hh₀ : ∀ y, h y ≠ 0) (hα : α = h * (Vortex.sectionValue x ∘ normalCoord e)) :
    Bornology.IsBounded (Set.range fun y ↦ Real.log (‖h y‖ ^ 2)) := by
  have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hα' : Differentiable ℝ (Vortex.sectionValue x ∘ normalCoord e) := fun y ↦
    (Vortex.differentiableAt_sectionValue_of_differentiableAt (hxd _)).comp y
      (normalCoord e).differentiableAt
  -- The curvature of the vortex is `(|α'|² - 1) / 8`, which lies in `[-1 / 8, 0]`.
  have hcurv (z : ℂ) : |Vortex.curvature x z| ≤ 1 / 8 := by
    have h0 := congrArg (· 0) (hsol z)
    have h1 := Vortex.normSq_le_one_of_tendsto ((contDiff_piLp 2).1 hx 2)
      ((contDiff_piLp 2).1 hx 3) hsol
      (by simpa only [Vortex.sq_norm_sectionValue, one_pow] using hframe.pow 2) z
    simp only [Vortex.equation_apply_zero, PiLp.zero_apply] at h0
    rw [Vortex.curvature_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (x z 2), sq_nonneg (x z 3)]
  -- Transverse limits along the normal plane are limits as `|z| → ∞`.
  have hfilter : comap (fun y ↦ ‖(Submodule.span ℝ {e 2, J (e 2)}).starProjection y‖) atTop =
      comap (fun y ↦ ‖normalCoord e y‖) atTop := by
    simp only [h₂₃, norm_normalCoord]
  have hz : Tendsto (normalCoord e) (comap (fun y ↦ ‖normalCoord e y‖) atTop) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_comap
  refine isBounded_range_log_norm_sq_of_abs_extDeriv_sub_le
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃) (e.orthonormal.1 2)
    (C := C + 1 / 8) hb (fun y ↦ differentiableAt_normalConnection (hxd _)) hh hα' hh₀ hα
    (hdense.preimage ((normalCoord e).isOpenMap normalCoord_surjective)) hD
    (fun y ↦ (covariantDBar_normalConnection_eq_zero_iff h₀ h₂₃ (hxd _)).2
      ⟨by simp [hsol], by simp [hsol]⟩)
    (fun y ↦ ?_) (hfilter ▸ hlim) (hfilter ▸ (hframe.comp hz))
  rw [h₂₃, extDeriv_normalConnection_apply_two_three (hxd _)]
  exact (abs_sub _ _).trans (add_le_add (hC y) (hcurv _))

end LogModulusRatio

/-- For `0 < m`, the bound `R⁴ m ≤ C R²` fails for some `R ≥ 1`. -/
private theorem not_forall_pow_four_mul_le {m C : ℝ} (hm : 0 < m) :
    ¬ ∀ R : ℝ, 1 ≤ R → R ^ 4 * m ≤ C * R ^ 2 := by
  intro h
  set R := max 1 (|C| / m + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRm : |C| + m ≤ R * m := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (|C| / m + 1)) hm.le
    rwa [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at this
  -- `C R² ≤ |C| R² < R³ m ≤ R⁴ m`
  have hR2 : 0 < R ^ 2 := by positivity
  nlinarith [h R hR1, le_abs_self C, mul_nonneg (mul_nonneg hR2.le (sub_nonneg.2 hR1)) hm.le]

/-! ### The classification of confined flat limits -/

section Classification

variable [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ}

/-- The curvature equation of the flat limit, in the form of `FlatLimit` at `r = 1 / 2`. -/
private theorem add_hodgeStar_eq_sub_quadraticTwoForm_sqrt_half
    (hF : ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (1 / 8 : ℝ) • J.kahlerForm -
        (1 / 2 : ℝ) • (quadraticTwoForm o ρ hkl (α y • u₀) : ⋀[ℝ]^2 V)) (y : V) :
    (alternatingFormEquiv V 2).symm (-extDeriv b y) +
      o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        ((1 / 2 : ℝ) / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√(1 / 2 : ℝ) : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V) := by
  rw [quadraticTwoForm_sqrt_smul o ρ hkl (by norm_num), Submodule.coe_smul, hF y]
  norm_num

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- A solution `(b, α u₀)` of the flat limiting equations has `∂bar_a α = 0`, and its curvature is
`J`-invariant, since its self-dual part is a multiple of `ω`. -/
private theorem covariantDBar_eq_zero_and_extDeriv_eq_of_flat
    (hD : ∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (1 / 8 : ℝ) • J.kahlerForm -
        (1 / 2 : ℝ) • (quadraticTwoForm o ρ hkl (α y • u₀) : ⋀[ℝ]^2 V)) :
    (∀ y, covariantDBar J b α y = 0) ∧
      ∀ y u w, extDeriv b y ![J u, J w] = extDeriv b y ![u, w] := by
  have hu₀' : (u₀ : W) ≠ 0 := by
    have hu : u₀ ≠ 0 := by
      rintro rfl
      simp at hu₀₁
    simpa using hu
  refine ⟨fun y ↦ (sum_covariantDeriv_smul_ι_apply_eq_zero_iff hQ
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃) hu₀ hu₀' b α y).1
      (hD y), fun y u w ↦ ?_⟩
  have hP : cliffordProjection o ρ J.kahlerForm (α y • u₀) = α y • u₀ := by
    rw [map_smul, hu₀]
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  exact extDeriv_apply_apply_eq_of_add_hodgeStar_eq_smul hkl he h₀ h₂₃
    ((add_hodgeStar_eq_sub_quadraticTwoForm_iff hQ hkl hω h₂ hρ (by norm_num) hP _).1
      (add_hodgeStar_eq_sub_quadraticTwoForm_sqrt_half hkl hF y)) u w

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **Confined flat limits are plane vortices up to gauge.** Let `e` be a positively oriented
unitary frame of `V = ℂ_base × ℂ_normal`, `J e₀ = e₁` and `J e₂ = e₃`, and `u₀` a unit spinor of
the canonical line. Let `(b, α u₀)` be a smooth solution of the flat limiting equations

`∑ₖ c(eₖ) ∇_{eₖ} (α u₀) = 0`,  `F + ⋆F = ω / 8 - q(α u₀) / 2`,  `F = -db`,

whose normal curvature component is bounded, `|db(e₂, e₃)| ≤ C`, and whose section satisfies the
transverse vacuum condition `|α| → 1` as `|z| → ∞`, uniformly along the base. Then there are a
multiset `s` and a smooth plane vortex `x` with the degree-`card s` end framing, whose section `α'`
vanishes exactly at the points of `s`, with their multiplicities, and a smooth function `h` with
`|h| = 1` such that `α = h · (α' ∘ z)` and `b = b' - Im (h⁻¹ dh)`, where `b'` is the connection of
`x` pulled back along the normal coordinate `z`: the solution is the gauge transform by `h` of the
base-independent pullback of a plane vortex. -/
theorem exists_vortex_norm_eq_one_and_eq_normalConnection_sub_phaseForm (hb : ContDiff ℝ ∞ b)
    (hα : Differentiable ℝ α)
    (hD : ∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (1 / 8 : ℝ) • J.kahlerForm -
        (1 / 2 : ℝ) • (quadraticTwoForm o ρ hkl (α y • u₀) : ⋀[ℝ]^2 V))
    {C : ℝ} (hC : ∀ y, |extDeriv b y ![e 2, e 3]| ≤ C)
    (hlim : Tendsto (fun y ↦ ‖α y‖) (comap (fun y ↦ ‖normalCoord e y‖) atTop) (𝓝 1)) :
    ∃ s : Multiset ℂ, ∃ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x ∧
      (∀ z, Vortex.equation x z = 0) ∧
      Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ Multiset.card s)⁻¹)
        (cocompact ℂ) (𝓝 1) ∧
      IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ s.count z) ∧
      ∃ h : V → ℂ, ContDiff ℝ ∞ h ∧ (∀ y, ‖h y‖ = 1) ∧
        α = h * (Vortex.sectionValue x ∘ normalCoord e) ∧
        b = normalConnection e x - phaseForm h := by
  obtain ⟨hdbar, hJF⟩ :=
    covariantDBar_eq_zero_and_extDeriv_eq_of_flat hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ hD hF
  -- The vacuum condition confines the zeros of `α` to a bounded normal disc.
  obtain ⟨R, -, hR⟩ := (atTop_basis.comap fun y ↦ ‖normalCoord e y‖).tendsto_left_iff.1 hlim
    (Metric.ball 1 1) (Metric.ball_mem_nhds 1 one_pos)
  obtain ⟨s, -, x, hx, hsol, hframe, hzero, h, hh, hh₀, hαh⟩ :=
    exists_vortex_eq_mul_sectionValue_normalCoord h₀ h₂₃ hb hJF hα hdbar (K := R)
      fun y hy hαy ↦ by simpa [hαy] using hR (Set.mem_Ici.2 hy)
  have hnorm := Vortex.tendsto_norm_sectionValue_of_tendsto_sectionValue_mul_inv_pow hframe
  have hdense := Vortex.dense_setOf_sectionValue_ne_zero (k := ⊤) le_top
    ((contDiff_piLp 2).1 hx 0) ((contDiff_piLp 2).1 hx 1)
    (((contDiff_piLp 2).1 hx 2).differentiable (by simp))
    (((contDiff_piLp 2).1 hx 3).differentiable (by simp)) (fun w ↦ by simp [hsol w])
    (Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe)
  have hbdd := isBounded_range_log_norm_sq_of_eq_mul_sectionValue_normalCoord h₀ h₂₃
    (hb.differentiable (by simp)) hdbar hC hlim (hx.of_le (by simp)) hsol hnorm hdense
    (hh.of_le (by simp)) hh₀ hαh
  obtain ⟨h1, hbh⟩ := norm_eq_one_and_eq_normalConnection_sub_phaseForm hkl he h₀ h₂₃ hQ h₂ hρ hu₀
    hu₀₁ (by norm_num) (hb.differentiable (by simp)) hD
    (add_hodgeStar_eq_sub_quadraticTwoForm_sqrt_half hkl hF) (hx.differentiable (by simp))
    (fun z ↦ by norm_num [hsol z]) hdense hnorm
    (hh.of_le (by simp)) hh₀ hαh hbdd hlim
  exact ⟨s, x, hx, hsol, hframe, hzero, h, hh, h1, hαh, hbh⟩

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **Zero-free flat limits are the vacuum up to gauge.** Let `e` be a positively oriented unitary
frame of `V = ℂ_base × ℂ_normal`, `J e₀ = e₁` and `J e₂ = e₃`, and `u₀` a unit spinor of the
canonical line. Let `(b, α u₀)` be a solution of the flat limiting equations

`∑ₖ c(eₖ) ∇_{eₖ} (α u₀) = 0`,  `F + ⋆F = ω / 8 - q(α u₀) / 2`,  `F = -db`,

with a differentiable connection form and a `C²` section `α` that vanishes nowhere and has
`|α| ≤ 1`. If the defect `1 - |α|²` has integral at most `C R²` over every ball of radius `R ≥ 1`,
then `|α| = 1` and `b = -Im (α⁻¹ dα)`: the solution is the gauge transform of the vacuum
`(0, u₀)` by the unimodular function `α`. -/
theorem norm_eq_one_and_eq_neg_phaseForm_of_sum_covariantDeriv_smul_eq_zero
    [MeasurableSpace V] [BorelSpace V] {μ : MeasureTheory.Measure V} [μ.IsAddHaarMeasure]
    (hb : Differentiable ℝ b) (hα : ContDiff ℝ 2 α) (hα₀ : ∀ y, α y ≠ 0) (hα₁ : ∀ y, ‖α y‖ ≤ 1)
    (hD : ∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (1 / 8 : ℝ) • J.kahlerForm -
        (1 / 2 : ℝ) • (quadraticTwoForm o ρ hkl (α y • u₀) : ⋀[ℝ]^2 V))
    {C : ℝ} (hC : ∀ y R, 1 ≤ R → ∫ x in Metric.ball y R, (1 - ‖α x‖ ^ 2) ∂μ ≤ C * R ^ 2) :
    (∀ y, ‖α y‖ = 1) ∧ b = -phaseForm α := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [← hkl]; norm_num)
  have hu₀' : (u₀ : W) ≠ 0 := by
    have hu : u₀ ≠ 0 := by
      rintro rfl
      simp at hu₀₁
    simpa using hu
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  -- The Dirac equation is `∂bar_a α = 0`, and the curvature equation, in the form of `FlatLimit` at
  -- `r = 1 / 2`, gives the flat vortex curvature equation with coupling `1 / 4`.
  have hdbar (y : V) : covariantDBar J b α y = 0 :=
    (sum_covariantDeriv_smul_ι_apply_eq_zero_iff hQ hJ hu₀ hu₀' b α y).1 (hD y)
  have hF' (y : V) : ∑ i, extDeriv b y ![e i, J (e i)] = 1 / 4 * (‖α y‖ ^ 2 - 1) := by
    have h := sum_extDeriv_apply_eq_of_add_hodgeStar_eq_sub_quadraticTwoForm hkl he h₀ h₂₃ hQ h₂
      hρ hu₀ hu₀₁ e (r := 1 / 2) (by norm_num) (α := α) (y := y)
      (add_hodgeStar_eq_sub_quadraticTwoForm_sqrt_half hkl hF y)
    rw [h]
    norm_num
  have hz : (finrank ℝ V : ℤ) - 2 = 2 := by
    rw [← hkl]
    norm_num
  exact norm_eq_one_and_eq_neg_phaseForm_of_setIntegral_ball_le hJ e (by norm_num) hb hα hα₀ hα₁
    hdbar hF' fun y R hR ↦ by
      rw [hz, zpow_ofNat]
      exact hC y R hR

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **Flat limits have no zeros where the approximating sections have none.** Let `e` be a
positively oriented unitary frame of `V = ℂ_base × ℂ_normal`, `J e₀ = e₁` and `J e₂ = e₃`, and `u₀`
a unit spinor of the canonical line. Let `(b, α u₀)` be a solution of the flat limiting equations

`∑ₖ c(eₖ) ∇_{eₖ} (α u₀) = 0`,  `F + ⋆F = ω / 8 - q(α u₀) / 2`,  `F = -db`,

with a smooth connection form and a real-differentiable section, whose defect `1 - |α|²` has
integral at most `C R²` over the balls of radius `R ≥ 1` about some point. If `α` is the locally
uniform limit, on an open set `U`, of functions `F i` that, for infinitely many `i` (frequently
along `l`), are continuous and without zeros on `U`, then `α` has no zeros on `U`. -/
theorem forall_ne_zero_of_tendstoLocallyUniformlyOn_of_setIntegral_ball_le
    [MeasurableSpace V] [BorelSpace V] {μ : MeasureTheory.Measure V} [μ.IsAddHaarMeasure]
    (hb : ContDiff ℝ ∞ b) (hα : Differentiable ℝ α)
    (hD : ∀ y, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (1 / 8 : ℝ) • J.kahlerForm -
        (1 / 2 : ℝ) • (quadraticTwoForm o ρ hkl (α y • u₀) : ⋀[ℝ]^2 V))
    {y₀ : V} {C : ℝ}
    (hC : ∀ R, 1 ≤ R → ∫ x in Metric.ball y₀ R, (1 - ‖α x‖ ^ 2) ∂μ ≤ C * R ^ 2)
    {ι : Type*} {l : Filter ι} {U : Set V} (hU : IsOpen U) {F : ι → V → ℂ}
    (hconv : TendstoLocallyUniformlyOn F α l U)
    (hFU : ∃ᶠ i in l, ContinuousOn (F i) U ∧ ∀ x ∈ U, F i x ≠ 0) :
    ∀ x ∈ U, α x ≠ 0 := by
  obtain ⟨hdbar, hJF⟩ :=
    covariantDBar_eq_zero_and_extDeriv_eq_of_flat hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ hD hF
  refine (eq_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn h₀ h₂₃ hb hJF hα hdbar hU hconv
    hFU).resolve_left fun hα0 ↦ ?_
  -- If `α = 0`, the defect is `1` everywhere, and the measure of balls grows like `R⁴`, not `R²`.
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [← hkl]; norm_num)
  have hm : 0 < μ.real (Metric.ball (0 : V) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos μ 0 one_pos).ne' MeasureTheory.measure_ball_lt_top.ne
  refine not_forall_pow_four_mul_le (C := C) hm fun R hR ↦ ?_
  have h := hC R hR
  rw [hα0] at h
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at h
  rwa [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_ball μ y₀ (by linarith),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hkl] at h

end Classification

end TauCeti.SeibergWitten

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.Normed.Module.DualitySet
import Mathlib.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.InnerProductSpace.ExtremalRpow
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Moment.Transfer
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Integral pairings of `Lᵖ` functions

This file proves Hölder's inequality for the integral pairings `∫ u v` and `∫ ⟪u, v⟫`, the
convergence of these pairings when one factor converges in `Lᵖ` or in a mixed norm, and the
pairing functional `f ↦ ∫ ⟪G, f⟫` of `G ∈ L^q` on `L^{q'}`. It also gives elements that attain
the norm in such a pairing: exact norming of `L¹(μ)` by `L∞(μ)`, and the extremal function of an
`Lᵖ` function. The converse duality bounds, which bound a norm by testing against functions, are
in `TauCeti.MeasureTheory.Function.Lp.Duality.Norming` and
`TauCeti.MeasureTheory.Function.Lp.Duality.L2`.

For `1 ≤ p < ∞` and `u ∈ Lᵖ(μ)` with values in an inner product space, the extremal function
`|u| ^ (p - 2) u` of `L^{p'}`, read with the convention `0 ^ s = 0` for `s ≠ 0` so that it vanishes
where `u` does, gives an explicit element of the duality set `J(u) = {f | f u = ‖u‖², ‖f‖ = ‖u‖}`:
the functional `v ↦ ‖u‖_p ^ (2 - p) ∫ ⟪|u| ^ (p - 2) u, v⟫ dμ`. For `1 < p < ∞` it is the only
element of `J(u)`; for `p = 1` the duality set is in general larger. This is the element through
which dissipativity of concrete operators on `Lᵖ` is verified: an operator `A` is dissipative
when `∫ ⟪|u| ^ (p - 2) u, A u⟫ ≤ 0` on its domain.

The integral Hölder bounds apply to arbitrary functions, using the convention that `eLpNorm`
is `∞` outside the almost everywhere strongly measurable functions.

## Main declarations

* `TauCeti.enorm_integral_mul_le`: Hölder's inequality `‖∫ u v‖ ≤ ‖u‖_p ‖v‖_q` for an integral.
* `TauCeti.eNorm_integral_mul_sq_le`: the Cauchy–Schwarz inequality
  `‖∫ u v‖² ≤ (∫⁻ ‖u‖²) (∫⁻ ‖v‖²)`.
* `MeasureTheory.Lp.exists_norm_le_one_integral_mul_eq`,
  `MeasureTheory.Lp.exists_ae_sum_norm_sq_le_one_sum_integral_mul_eq`: exact norming of elements
  and finite `ℓ²(L¹)` families in `L¹(μ)` by `L∞(μ)` test functions on any measure space.
* `TauCeti.enorm_integral_inner_le`: Hölder's inequality `‖∫ ⟪u, v⟫‖ ≤ ‖u‖_p ‖v‖_q`.
* `TauCeti.enorm_integral_inner_comm`: `‖∫ ⟪u, v⟫‖ = ‖∫ ⟪v, u⟫‖`.
* `TauCeti.two_mul_abs_integral_inner_le_of_sq_le_mul`: an `L²` pairing `∫ ⟪f, g⟫` with
  `‖f‖₂² ≤ A ‖g‖₂` absorbed into `ν ‖g‖₂²`, as in parabolic energy estimates.
* `TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub`: if `Gᵢ → F` in `Lᵖ` then
  `∫ ⟪Gᵢ, g⟫ → ∫ ⟪F, g⟫` for every `g ∈ L^q`.
* `TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub`: the same when
  both factors converge, in `Lᵖ` and in `L^q`.
* `TauCeti.aestronglyMeasurable_integral_inner_of_tendsto_eLpNorm_sub`: the pairing
  `b ↦ ∫ ⟪χ, U(b)⟫` of an almost everywhere limit `U(b)` in `Lˢ` of a family `uᵢ(b)` is almost
  everywhere strongly measurable when those of the `uᵢ` are.
* `TauCeti.tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub`: the same for
  families converging in a mixed norm `L^q_b Lˢ_x` and almost everywhere in `b`, tested against
  `θ(b) χ(x)`.
* `TauCeti.tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub`: the same for
  `L²`-valued families, with the pairings written as `L²` inner products.
* `MeasureTheory.MemLp.innerLpCLM`: integration against `G ∈ L^q`, `f ↦ ∫ ⟪G, f⟫`, as a
  continuous linear functional on `L^{q'}` of norm at most `‖G‖_q`.
* `MeasureTheory.MemLp.memLp_integral_inner`: pairing `G ∈ L^q` with every value of
  `Φ ∈ Lᵖ(ν; L^{q'})` gives `b ↦ ∫ ⟪G, Φ(b)⟫` in `Lᵖ(ν)`.
* `MeasureTheory.Lp.exists_norm_le_rpow_and_ae_eq_rpow_sub_two_smul`: the extremal function
  `|u| ^ (p - 2) u` of `u ∈ Lᵖ` as an element of `L^{p'}` of norm at most `‖u‖_p ^ (p - 1)`.
* `MeasureTheory.Lp.exists_mem_dualitySet_apply_eq_integral`: integration against
  `‖u‖_p ^ (2 - p) |u| ^ (p - 2) u` lies in the duality set of `u ∈ Lᵖ`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Example II.3.26 (the duality set of an `Lᵖ` function).
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Chapter 7, §7.3 (the duality map of `Lᵖ`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace TauCeti

variable {α E F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Hölder's inequality** for the integral of a product: `‖∫ u v‖ ≤ ‖u‖_p ‖v‖_q` for Hölder
conjugate exponents `p` and `q`. -/
theorem enorm_integral_mul_le {𝕜 : Type*} [NonUnitalNormedRing 𝕜] [NormedSpace ℝ 𝕜]
    {p q : ℝ≥0∞} [p.HolderConjugate q] {u v : α → 𝕜} :
    ‖∫ x, u x * v x ∂μ‖ₑ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  simpa only [smul_eq_mul] using enorm_integral_smul_le (μ := μ) (p := p) (a := u) (f := v)

/-- **Cauchy–Schwarz inequality** for the integral of a product, in squared form:
`‖∫ u v‖² ≤ (∫⁻ ‖u‖²) (∫⁻ ‖v‖²)`. Only the first factor is required to be measurable. -/
theorem eNorm_integral_mul_sq_le {𝕜 : Type*} [NonUnitalNormedRing 𝕜] [NormedSpace ℝ 𝕜]
    {u v : α → 𝕜} (hu : AEStronglyMeasurable u μ) :
    ‖∫ x, u x * v x ∂μ‖ₑ ^ 2 ≤ (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ := by
  by_cases huv : Integrable (fun x ↦ u x * v x) μ
  swap
  · simp [integral_undef huv]
  -- where `u` does not vanish, the measurable function `‖u v‖ / ‖u‖` is a lower bound of `‖v‖`
  calc ‖∫ x, u x * v x ∂μ‖ₑ ^ 2 ≤ (∫⁻ x, ‖u x * v x‖ₑ ∂μ) ^ 2 := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) * ∫⁻ x, (‖u x * v x‖ₑ / ‖u x‖ₑ) ^ 2 ∂μ := by
        refine sq_lintegral_le (hu.eNorm.pow_const 2)
          ((huv.aestronglyMeasurable.eNorm.div hu.eNorm).pow_const 2) (.of_forall fun x ↦ ?_)
        rw [← mul_pow]
        gcongr
        refine (ENNReal.mul_div_cancel' (fun h ↦ ?_) fun h ↦ (eNorm_ne_top h).elim).ge
        simp [eNorm_eq_zero.1 h]
    _ ≤ _ := by
        gcongr with x
        refine ENNReal.div_le_of_le_mul' ?_
        simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using
          nnNorm_mul_le (u x) (v x)

/-- **Hölder's inequality** for the integral of an inner product: `‖∫ ⟪u, v⟫‖ ≤ ‖u‖_p ‖v‖_q` for
Hölder conjugate exponents `p` and `q`. -/
theorem enorm_integral_inner_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {p q : ℝ≥0∞} [p.HolderConjugate q] {u v : α → H} :
    ‖∫ x, ⟪u x, v x⟫_𝕜 ∂μ‖ₑ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  calc ‖∫ x, ⟪u x, v x⟫_𝕜 ∂μ‖ₑ ≤ eLpNorm (fun x => ⟪u x, v x⟫_𝕜) 1 μ :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm u p μ * eLpNorm v q μ := by
        simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun a b => ⟪a, b⟫_𝕜) 1
          continuous_inner (ae_of_all _ fun x => by simpa using norm_inner_le_norm (u x) (v x))
          zero_lt_one

/-- Swapping the arguments of the pairing `∫ ⟪u, v⟫` conjugates it, so its norm is unchanged. -/
theorem enorm_integral_inner_comm {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (u v : α → H) :
    ‖∫ x, ⟪u x, v x⟫_𝕜 ∂μ‖ₑ = ‖∫ x, ⟪v x, u x⟫_𝕜 ∂μ‖ₑ := by
  rw [← RCLike.eNorm_conj, ← integral_conj]
  simp_rw [inner_conj_symm]

/-- **Absorbing an `L²` pairing into the dissipation.** Let `f, g ∈ L²(μ)` satisfy
`‖f‖₂² ≤ A ‖g‖₂`. For every `ν > 0`,

`2 |∫ ⟪f, g⟫| ≤ ν ‖g‖₂² + 2 A² ν⁻³`.

This is the Cauchy–Schwarz inequality in `L²` followed by Young's inequality, applied twice. For
the convective term `f = (b · ∇) u` and the Laplacian `g = Δu`, it is the step of the `H¹` energy
estimate of the Navier–Stokes equations that absorbs the nonlinear term into the dissipation; the
dimension enters only through the bound `A`. -/
theorem two_mul_abs_integral_inner_le_of_sq_le_mul {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {f g : α → G} {ν A : ℝ}
    (hν : 0 < ν) (hf : eLpNorm f 2 μ ≠ ∞) (hg : eLpNorm g 2 μ ≠ ∞)
    (hA : (eLpNorm f 2 μ).toReal ^ 2 ≤ A * (eLpNorm g 2 μ).toReal) :
    2 * |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ ν * (eLpNorm g 2 μ).toReal ^ 2 + 2 * A ^ 2 / ν ^ 3 := by
  -- Cauchy–Schwarz in `L²`: `|∫ ⟪f, g⟫| ≤ ‖f‖₂ ‖g‖₂`.
  have hI : |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf hg)
      (enorm_integral_inner_le (𝕜 := ℝ) (p := 2) (q := 2) (μ := μ) (u := f) (v := g))
    rwa [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs] at h
  set N := (eLpNorm f 2 μ).toReal
  set d := (eLpNorm g 2 μ).toReal
  -- `2 N d ≤ ν d² / 2 + 2 N² / ν`, then `2 N² / ν ≤ 2 A d / ν ≤ ν d² / 2 + 2 A² / ν³`.
  have h₁ : ν / 2 * d ^ 2 + 2 * N ^ 2 / ν - 2 * N * d = (ν * d - 2 * N) ^ 2 / (2 * ν) := by
    field_simp
    ring
  have h₂ : 2 * N ^ 2 / ν ≤ 2 * (A * d) / ν := div_le_div_of_nonneg_right (by linarith) hν.le
  have h₃ : ν / 2 * d ^ 2 + 2 * A ^ 2 / ν ^ 3 - 2 * (A * d) / ν =
      (ν ^ 2 * d - 2 * A) ^ 2 / (2 * ν ^ 3) := by
    field_simp
    ring
  linarith [div_nonneg (sq_nonneg (ν * d - 2 * N)) (by positivity : (0 : ℝ) ≤ 2 * ν),
    div_nonneg (sq_nonneg (ν ^ 2 * d - 2 * A)) (by positivity : (0 : ℝ) ≤ 2 * ν ^ 3)]

open Filter Topology in
/-- **Joint continuity of the pairing `∫ ⟪u, v⟫`.** If `Gᵢ → F` in `Lᵖ` and `Gᵢ' → F'` in `L^q`,
with `p` and `q` Hölder conjugate, then `∫ ⟪Gᵢ, Gᵢ'⟫ → ∫ ⟪F, F'⟫`. The `Gᵢ` and `Gᵢ'` need only
lie in `Lᵖ` and `L^q` eventually. -/
theorem tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub {𝕜 H β : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p q : ℝ≥0∞} [p.HolderConjugate q]
    {l : Filter β} {F F' : α → H} {G G' : β → α → H} (hG : ∀ᶠ i in l, MemLp (G i) p μ)
    (hG' : ∀ᶠ i in l, MemLp (G' i) q μ)
    (h : Tendsto (fun i => eLpNorm (G i - F) p μ) l (𝓝 0))
    (h' : Tendsto (fun i => eLpNorm (G' i - F') q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ⟪G i x, G' i x⟫_𝕜 ∂μ) l (𝓝 (∫ x, ⟪F x, F' x⟫_𝕜 ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hF : MemLp F p μ := memLp_of_tendsto_eLpNorm_sub (by positivity) hG h
  have hF' : MemLp F' q μ := memLp_of_tendsto_eLpNorm_sub (by positivity) hG' h'
  -- The integrands `⟪Gᵢ, Gᵢ'⟫` converge in `L¹`, as the inner product is bounded and bilinear.
  let _ : NormedSpace ℝ H := .restrictScalars ℝ 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := .restrictScalars ℝ 𝕜 H
  refine tendsto_integral_of_L1' _ ?_
    ((isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := H)).toContinuousLinearMap.tendsto_eLpNorm_bilin_sub
      (r := 1) hF hF' h h')
  filter_upwards [hG, hG'] with i hi hi' using hi.integrable_inner_of_holderConjugate hi'

open Filter Topology in
/-- **Continuity of the pairing `∫ ⟪u, v⟫` in `Lᵖ`.** If `Gᵢ → F` in `Lᵖ`, then
`∫ ⟪Gᵢ, g⟫ → ∫ ⟪F, g⟫` for every `g ∈ L^q`, `q` the Hölder conjugate exponent. The `Gᵢ` need only
lie in `Lᵖ` eventually. -/
theorem tendsto_integral_inner_of_tendsto_eLpNorm_sub {𝕜 H β : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p q : ℝ≥0∞} [p.HolderConjugate q]
    {l : Filter β} {F g : α → H} {G : β → α → H} (hG : ∀ᶠ i in l, MemLp (G i) p μ)
    (hg : MemLp g q μ) (hGF : Tendsto (fun i => eLpNorm (F - G i) p μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ⟪G i x, g x⟫_𝕜 ∂μ) l (𝓝 (∫ x, ⟪F x, g x⟫_𝕜 ∂μ)) :=
  tendsto_integral_inner_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub hG
    (.of_forall fun _ => hg) (by simpa only [eLpNorm_sub_comm] using hGF)
    (by simp [tendsto_const_nhds])

/-- Hölder's inequality for the difference of the pairings with `χ` of `U(b)` and of `uᵢ(b)`, at
almost every `b`. -/
private theorem ae_forall_enorm_integral_inner_sub_integral_inner_le {𝕜 H β ι : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {mβ : MeasurableSpace β}
    {ρ : Measure β} {r s : ℝ≥0∞} [r.HolderConjugate s] {χ : α → H} {U : β → α → H}
    {u : ι → β → α → H} (hχ : MemLp χ r μ) (hU : ∀ᵐ b ∂ρ, MemLp (U b) s μ)
    (hu : ∀ᵐ b ∂ρ, ∀ i, Integrable (fun x ↦ ⟪χ x, u i b x⟫_𝕜) μ) :
    ∀ᵐ b ∂ρ, ∀ i, ‖∫ x, ⟪χ x, U b x⟫_𝕜 ∂μ - ∫ x, ⟪χ x, u i b x⟫_𝕜 ∂μ‖ₑ ≤
      eLpNorm χ r μ * eLpNorm (U b - u i b) s μ := by
  filter_upwards [hU, hu] with b hb hb' i
  rw [← integral_sub (hχ.integrable_inner_of_holderConjugate hb) (hb' i)]
  simp_rw [← inner_sub_right]
  exact enorm_integral_inner_le (u := χ) (v := U b - u i b)

open Filter Topology in
/-- **Pairings with a fixed function are measurable at almost everywhere limits in `Lˢ`.** Let
`uᵢ, U : β → α → H` be families of functions such that, along a countably generated filter,
`uᵢ(b) → U(b)` in `Lˢ(μ)` for `ρ`-almost every `b`, where `U(b) ∈ Lˢ(μ)` for almost every `b`.
For `χ ∈ L^r(μ)`, `r` and `s` Hölder conjugate, if the pairings `b ↦ ∫ ⟪χ, uᵢ(b)⟫ dμ` exist and
are almost everywhere strongly measurable, then so is `b ↦ ∫ ⟪χ, U(b)⟫ dμ`, their almost
everywhere limit. -/
theorem aestronglyMeasurable_integral_inner_of_tendsto_eLpNorm_sub {𝕜 H β ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {mβ : MeasurableSpace β} {ρ : Measure β}
    {r s : ℝ≥0∞} [r.HolderConjugate s] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {χ : α → H} {U : β → α → H} {u : ι → β → α → H} (hχ : MemLp χ r μ)
    (hU : ∀ᵐ b ∂ρ, MemLp (U b) s μ) (hu : ∀ᵐ b ∂ρ, ∀ i, Integrable (fun x ↦ ⟪χ x, u i b x⟫_𝕜) μ)
    (hum : ∀ i, AEStronglyMeasurable (fun b ↦ ∫ x, ⟪χ x, u i b x⟫_𝕜 ∂μ) ρ)
    (hae : ∀ᵐ b ∂ρ, Tendsto (fun i ↦ eLpNorm (U b - u i b) s μ) l (𝓝 0)) :
    AEStronglyMeasurable (fun b ↦ ∫ x, ⟪χ x, U b x⟫_𝕜 ∂μ) ρ := by
  refine aestronglyMeasurable_of_tendsto_ae l hum ?_
  -- Hölder's inequality in `x` bounds the pairings with `U(b) - uᵢ(b)`.
  filter_upwards [ae_forall_enorm_integral_inner_sub_integral_inner_le hχ hU hu, hae] with b hb hb'
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hb' (Or.inr hχ.eLpNorm_ne_top)) (fun _ ↦ zero_le)
    fun i ↦ ?_
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact hb i

open Filter Topology in
/-- **Continuity of the pairings `∫ θ(b) ∫ ⟪χ, u(b)⟫` in mixed norm.** Let `uᵢ, U : β → α → H` be
families of functions such that, along a countably generated filter, `uᵢ(b) → U(b)` in `Lˢ(μ)` for
`ρ`-almost every `b` and `uᵢ → U` in the mixed norm `L^q_b Lˢ_x`, where `U(b) ∈ Lˢ(μ)` for almost
every `b`. For `θ ∈ Lᵖ(ρ)` and `χ ∈ L^r(μ)`, with `p, q` and `r, s` Hölder conjugate, the
pairings `∫ θ(b) ∫ ⟪χ, uᵢ(b)⟫ dμ dρ` then converge to `∫ θ(b) ∫ ⟪χ, U(b)⟫ dμ dρ`. The functions
`uᵢ(b)` need not lie in `Lˢ(μ)`: their pairings with `χ` are only assumed to exist, to be
measurable in `b`, and to be integrable against `θ`. -/
theorem tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub {𝕜 H β ι : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {mβ : MeasurableSpace β}
    {ρ : Measure β} {p q r s : ℝ≥0∞} [p.HolderConjugate q] [r.HolderConjugate s] {l : Filter ι}
    [l.IsCountablyGenerated] {θ : β → 𝕜} {χ : α → H} {U : β → α → H} {u : ι → β → α → H}
    (hθ : MemLp θ p ρ) (hχ : MemLp χ r μ) (hU : ∀ᵐ b ∂ρ, MemLp (U b) s μ)
    (hu : ∀ᵐ b ∂ρ, ∀ i, Integrable (fun x ↦ ⟪χ x, u i b x⟫_𝕜) μ)
    (hum : ∀ i, AEStronglyMeasurable (fun b ↦ ∫ x, ⟪χ x, u i b x⟫_𝕜 ∂μ) ρ)
    (hθu : ∀ i, Integrable (fun b ↦ θ b * ∫ x, ⟪χ x, u i b x⟫_𝕜 ∂μ) ρ)
    (hae : ∀ᵐ b ∂ρ, Tendsto (fun i ↦ eLpNorm (U b - u i b) s μ) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun b ↦ eLpNorm (U b - u i b) s μ) q ρ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ b, θ b * ∫ x, ⟪χ x, u i b x⟫_𝕜 ∂μ ∂ρ) l
      (𝓝 (∫ b, θ b * ∫ x, ⟪χ x, U b x⟫_𝕜 ∂μ ∂ρ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  set P : β → 𝕜 := fun b ↦ ∫ x, ⟪χ x, U b x⟫_𝕜 ∂μ
  set w : ι → β → 𝕜 := fun i b ↦ ∫ x, ⟪χ x, u i b x⟫_𝕜 ∂μ
  have hχ' : eLpNorm χ r μ ≠ ⊤ := hχ.eLpNorm_ne_top
  -- Hölder's inequality in `x` bounds the pairings with `U(b) - uᵢ(b)`.
  have hle : ∀ᵐ b ∂ρ, ∀ i, ‖P b - w i b‖ₑ ≤ eLpNorm χ r μ * eLpNorm (U b - u i b) s μ :=
    ae_forall_enorm_integral_inner_sub_integral_inner_le hχ hU hu
  have hP : AEStronglyMeasurable P ρ :=
    aestronglyMeasurable_integral_inner_of_tendsto_eLpNorm_sub hχ hU hu hum hae
  -- Hölder's inequality in `b` then bounds the pairings against `θ` by the mixed norm.
  have hmix (i : ι) : eLpNorm (P - w i) q ρ ≤
      eLpNorm χ r μ * eLpNorm (fun b ↦ eLpNorm (U b - u i b) s μ) q ρ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q (hP.sub (hum i)) (by
      filter_upwards [hle] with b hb
      simpa using hb i)
  have hlim' := ENNReal.Tendsto.const_mul hlim (Or.inr hχ')
  rw [mul_zero] at hlim'
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim' (Or.inr hθ.eLpNorm_ne_top))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hlim'.eventually_lt_const ENNReal.zero_lt_top] with i hi
  have hPw : MemLp (P - w i) q ρ :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero q p)).2 ((hmix i).trans_lt hi)
  have hint : Integrable (θ * (P - w i)) ρ := hθ.integrable_mul hPw
  have hθP : Integrable (fun b ↦ θ b * P b) ρ :=
    (hint.add (hθu i)).congr (ae_of_all _ fun b ↦ by simp [w, mul_sub])
  rw [edist_comm, eDist_eq_eNorm_sub, ← integral_sub hθP (hθu i)]
  simp_rw [← mul_sub]
  exact enorm_integral_mul_le.trans (by gcongr; exact hmix i)

open Filter Topology in
/-- **Pairings of `L²`-valued families pass to mixed-norm limits.** Let `vᵢ : β → L²(μ)`, indexed
along a countably generated filter, converge to `U : β → Lʳ(μ)` in `Lʳ(μ)` at `ρ`-almost every
`b` and in the mixed norm `L^q_b Lʳ_x`, for some `1 ≤ q, r ≤ ∞`. Then for every class
`χ' ∈ L²(μ)` with a representative `χ ∈ L^{r'}(μ)` and every `ϑ ∈ L^{q'}(ρ)` with each
`b ↦ ϑ(b) ⟪χ', vᵢ(b)⟫` integrable,

`∫ ϑ(b) ⟪χ', vᵢ(b)⟫ dρ → ∫ ϑ(b) ∫ ⟪χ(x), U(b)(x)⟫ dμ dρ`. -/
theorem tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub {𝕜 H β ι : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {mβ : MeasurableSpace β}
    {ρ : Measure β} {l : Filter ι} [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hq : 1 ≤ q) {v : ι → β → Lp H 2 μ} {U : β → Lp H r μ}
    (hae : ∀ᵐ b ∂ρ, Tendsto (fun i ↦ eLpNorm (⇑(U b) - ⇑(v i b)) r μ) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(v i b)) r μ) q ρ) l (𝓝 0))
    {χ' : Lp H 2 μ} {χ : α → H} (hχ' : χ' =ᵐ[μ] χ) (hχr : MemLp χ r.conjExponent μ)
    {ϑ : β → 𝕜} (hϑ : MemLp ϑ q.conjExponent ρ) (hv : ∀ i, AEStronglyMeasurable (v i) ρ)
    (hint : ∀ i, Integrable (fun b ↦ ϑ b * ⟪χ', v i b⟫_𝕜) ρ) :
    Tendsto (fun i ↦ ∫ b, ϑ b * ⟪χ', v i b⟫_𝕜 ∂ρ) l
      (𝓝 (∫ b, ϑ b * ∫ x, ⟪χ x, U b x⟫_𝕜 ∂μ ∂ρ)) := by
  have hχ : MemLp χ 2 μ := (Lp.memLp χ').ae_eq hχ'
  obtain rfl : χ' = hχ.toLp χ := Lp.ext (hχ'.trans hχ.coeFn_toLp.symm)
  have := (ENNReal.HolderConjugate.conjExponent hq).symm
  have := (ENNReal.HolderConjugate.conjExponent (Fact.out : (1 : ℝ≥0∞) ≤ r)).symm
  have hpair (h : Lp H 2 μ) : ∫ x, ⟪χ x, h x⟫_𝕜 ∂μ = ⟪hχ.toLp χ, h⟫_𝕜 :=
    (L2.toLp_inner_of_ae_eq hχ EventuallyEq.rfl).symm
  simp_rw [← hpair]
  refine tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub
    (p := q.conjExponent) (r := r.conjExponent) hϑ hχr (ae_of_all _ fun b ↦ Lp.memLp (U b))
    (ae_of_all _ fun b i ↦ MemLp.integrable_inner_of_holderConjugate (q := 2) (q' := 2)
      hχ (Lp.memLp _)) (fun i ↦ ?_) (fun i ↦ ?_) hae hlim
  · simp_rw [hpair]
    exact (continuous_const.inner continuous_id).comp_aestronglyMeasurable (hv i)
  · simp_rw [hpair]
    exact hint i

end TauCeti

namespace MeasureTheory

variable {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

open TauCeti


namespace MemLp

variable (𝕜) in
/-- Integration against a fixed `G ∈ L^q`, `f ↦ ∫ ⟪G, f⟫`, as a continuous linear functional on
the conjugate space `L^{q'}`: Mathlib's pairing `ContinuousLinearMap.lpPairing` of `L^{q'}` with
the field `x ↦ ⟪G x, ·⟫` of functionals. Its norm is at most `‖G‖_q`
(`MemLp.norm_innerLpCLM_le`). -/
noncomputable def innerLpCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {q q' : ℝ≥0∞} [Fact (1 ≤ q')] [hqq : q.HolderConjugate q'] {G : α → H} (hG : MemLp G q μ) :
    Lp H q' μ →L[𝕜] 𝕜 :=
  haveI : Fact (1 ≤ q) := ⟨hqq.one_le⟩
  (ContinuousLinearMap.id 𝕜 (H →L[𝕜] 𝕜)).lpPairing μ q q'
    ((hG.of_le ((innerSL 𝕜).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
      (ae_of_all _ fun x => (innerSL_apply_norm 𝕜 (G x)).le)).toLp _)

/-- The pairing functional of `G` sends `f` to `∫ ⟪G, f⟫`. -/
@[simp]
theorem innerLpCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {q q' : ℝ≥0∞} [Fact (1 ≤ q')] [q.HolderConjugate q'] {G : α → H} (hG : MemLp G q μ)
    (f : Lp H q' μ) : hG.innerLpCLM 𝕜 f = ∫ x, ⟪G x, f x⟫_𝕜 ∂μ := by
  rw [innerLpCLM, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (f := fun x => innerSL 𝕜 (G x)) (p := q) (μ := μ) _] with x hx
  rw [ContinuousLinearMap.id_apply, hx, innerSL_apply_apply]

/-- **Hölder's inequality** for the pairing functional: `‖f ↦ ∫ ⟪G, f⟫‖ ≤ ‖G‖_q`. -/
theorem norm_innerLpCLM_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {q q' : ℝ≥0∞} [Fact (1 ≤ q')] [q.HolderConjugate q'] {G : α → H} (hG : MemLp G q μ) :
    ‖hG.innerLpCLM 𝕜 (q' := q')‖ ≤ (eLpNorm G q μ).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => ?_
  rw [innerLpCLM_apply, Lp.norm_def, ← ENNReal.toReal_mul, ← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hG.eLpNorm_ne_top (Lp.eLpNorm_ne_top f))
    (TauCeti.enorm_integral_inner_le (p := q) (q := q'))

/-- Pairing a fixed `G ∈ L^q` with every value of `Φ ∈ Lᵖ(ν; L^{q'})` gives the function
`b ↦ ∫ ⟪G, Φ(b)⟫` in `Lᵖ(ν)`: it is `Φ` composed with the pairing functional
`MemLp.innerLpCLM`. -/
theorem memLp_integral_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {q q' p : ℝ≥0∞} [Fact (1 ≤ q')] [q.HolderConjugate q'] {G : α → H} (hG : MemLp G q μ)
    {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β} (Φ : Lp (Lp H q' μ) p ν) :
    MemLp (fun b ↦ ∫ x, ⟪G x, (Φ b : α → H) x⟫_𝕜 ∂μ) p ν := by
  convert (hG.innerLpCLM 𝕜 (q' := q')).comp_memLp Φ using 2 with b
  exact (innerLpCLM_apply hG (Φ b)).symm

end MemLp

end MeasureTheory

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}

section NormingByLinfty

/-- Every `v : Lp 𝕜 1 μ` on any measure space is normed by some `u : Lp 𝕜 ∞ μ` of norm at most `1`:
`∫ x, v x * u x ∂μ = ‖v‖`. -/
theorem exists_norm_le_one_integral_mul_eq (v : Lp 𝕜 1 μ) :
    ∃ u : Lp 𝕜 ∞ μ, ‖u‖ ≤ 1 ∧ ∫ x, v x * u x ∂μ = ((‖v‖ : ℝ) : 𝕜) := by
  have hv_ae := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hv_sm := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk
  set v' : α → 𝕜 := (Lp.aestronglyMeasurable v).mk v
  set u₀ : α → 𝕜 := fun x ↦ ((‖v' x‖⁻¹ : ℝ) : 𝕜) * star (v' x)
  have hu₀_sm : StronglyMeasurable u₀ :=
    (RCLike.continuous_ofReal.comp_stronglyMeasurable
      hv_sm.norm.measurable.inv.stronglyMeasurable).mul
      (continuous_star.comp_stronglyMeasurable hv_sm)
  have hu₀_le (x : α) : ‖u₀ x‖ ≤ 1 := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), norm_star]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  have hu_mem : MemLp u₀ ∞ μ :=
    memLp_top_of_bound hu₀_sm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hu₀_le)
  refine ⟨hu_mem.toLp u₀, Lp.norm_le_of_ae_bound_top zero_le_one ?_, ?_⟩
  · filter_upwards [hu_mem.coeFn_toLp] with x hx
    rw [hx]
    exact hu₀_le x
  · have hvu : (fun x ↦ v x * (hu_mem.toLp u₀) x) =ᵐ[μ] fun x ↦ ((‖v x‖ : ℝ) : 𝕜) := by
      filter_upwards [hv_ae, hu_mem.coeFn_toLp] with x hvx hux
      rw [hvx, hux]
      dsimp only [u₀]
      rcases eq_or_ne (v' x) 0 with h0 | h0
      · simp [h0]
      · have hn0 : ‖v' x‖ ≠ 0 := norm_ne_zero_iff.2 h0
        calc
          v' x * (((‖v' x‖⁻¹ : ℝ) : 𝕜) * star (v' x)) =
              ((‖v' x‖⁻¹ : ℝ) : 𝕜) * (v' x * starRingEnd 𝕜 (v' x)) := by
            rw [starRingEnd_apply]
            ring
          _ = ((‖v' x‖⁻¹ : ℝ) : 𝕜) * ((‖v' x‖ ^ 2 : ℝ) : 𝕜) := by
            rw [RCLike.mul_conj, RCLike.ofReal_pow]
          _ = ((‖v' x‖ : ℝ) : 𝕜) := by
            push_cast
            field_simp [RCLike.ofReal_ne_zero.2 hn0]
    rw [integral_congr_ae hvu, integral_ofReal, L1.norm_eq_integral_norm]

/-- Every finite family `y : ι → Lp 𝕜 1 μ` on any measure space is normed in `ℓ²(L¹)` by a family
`g : ι → Lp 𝕜 ∞ μ` with `∑ i, ‖g i x‖ ^ 2 ≤ 1` almost everywhere:
`∑ i, ∫ x, y i x * g i x ∂μ = ‖WithLp.toLp 2 y‖`. -/
theorem exists_ae_sum_norm_sq_le_one_sum_integral_mul_eq {ι : Type*} [Fintype ι]
    (y : ι → Lp 𝕜 1 μ) :
    ∃ g : ι → Lp 𝕜 ∞ μ, (∀ᵐ x ∂μ, ∑ i, ‖g i x‖ ^ 2 ≤ 1) ∧
      ∑ i, ∫ x, y i x * g i x ∂μ = ((‖WithLp.toLp 2 y‖ : ℝ) : 𝕜) := by
  set N : ℝ := ‖WithLp.toLp 2 y‖
  rcases (norm_nonneg (WithLp.toLp 2 y)).eq_or_lt with hN0 | hN
  · refine ⟨0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero 𝕜 ∞ μ] with x hx
      simp only [Pi.zero_apply]
      rw [hx]
      simp
    · simp only [Pi.zero_apply, ← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := 𝕜),
        map_zero, Finset.sum_const_zero, N, ← hN0]
  · choose u hu_norm hu_int using fun i ↦ exists_norm_le_one_integral_mul_eq (y i)
    have hu_le (i : ι) : ∀ᵐ x ∂μ, ‖u i x‖ ≤ 1 :=
      (Lp.ae_norm_le_norm_top (u i)).mono fun _ hx ↦ hx.trans (hu_norm i)
    set g : ι → Lp 𝕜 ∞ μ := fun i ↦ ((‖y i‖ / N : ℝ) : 𝕜) • u i
    have hN_sq : N ^ 2 = ∑ i, ‖y i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ Lp 𝕜 1 μ) (WithLp.toLp 2 y)
    refine ⟨g, ?_, ?_⟩
    · filter_upwards [Filter.eventually_all.mpr fun i ↦
          Lp.coeFn_smul (((‖y i‖ / N : ℝ) : 𝕜)) (u i),
        Filter.eventually_all.mpr hu_le] with x hsmul hle
      calc
        ∑ i, ‖g i x‖ ^ 2 ≤ ∑ i, (‖y i‖ / N) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hgi : ‖g i x‖ ≤ ‖y i‖ / N := by
            rw [hsmul i, Pi.smul_apply, norm_smul, RCLike.norm_ofReal,
              abs_of_nonneg (div_nonneg (norm_nonneg _) hN.le)]
            exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hN.le) (hle i)
          exact sq_le_sq'
            ((neg_nonpos.2 (div_nonneg (norm_nonneg _) hN.le)).trans (norm_nonneg _)) hgi
        _ = (∑ i, ‖y i‖ ^ 2) / N ^ 2 := by
          simp_rw [div_pow]
          rw [← Finset.sum_div]
        _ = 1 := by rw [← hN_sq, div_self (pow_ne_zero 2 hN.ne')]
    · have hterm (i : ι) :
          ∫ x, y i x * g i x ∂μ = ((‖y i‖ ^ 2 / N : ℝ) : 𝕜) := by
        rw [← ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := 𝕜), map_smul,
          ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := 𝕜), hu_int i, smul_eq_mul,
          ← RCLike.ofReal_mul]
        congr 1
        ring
      simp_rw [hterm]
      rw [← RCLike.ofReal_sum, ← Finset.sum_div, ← hN_sq]
      congr 1
      field_simp [hN.ne']

end NormingByLinfty

section DualitySet

open TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p : ℝ≥0∞}

variable (𝕜) in
/-- **The extremal function of an `Lᵖ` function.** For `1 ≤ p < ∞`, `q` Hölder conjugate to `p`
and `u ∈ Lᵖ(μ)`, the function `|u| ^ (p - 2) u`, which vanishes where `u` does, is an element `Φ`
of `L^q` with `‖Φ‖ ≤ ‖u‖ ^ (p - 1)` and `⟪u, Φ⟫ = |u| ^ p` almost everywhere. -/
theorem exists_norm_le_rpow_and_ae_eq_rpow_sub_two_smul {q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp : p ≠ ∞) (u : Lp H p μ) :
    ∃ Φ : Lp H q μ, ‖Φ‖ ≤ ‖u‖ ^ (p.toReal - 1) ∧
      (Φ =ᵐ[μ] fun x ↦ ((‖u x‖ ^ (p.toReal - 2) : ℝ) : 𝕜) • u x) ∧
      ∀ᵐ x ∂μ, ⟪u x, Φ x⟫_𝕜 = ((‖u x‖ ^ p.toReal : ℝ) : 𝕜) := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hpq.one_le
  have hwq := (Lp.memLp u).eLpNorm_ofReal_rpow_sub_two_smul_le 𝕜 (q := q) hp
  have hwmem := (Lp.memLp u).ofReal_rpow_sub_two_smul 𝕜 (q := q) hp
  refine ⟨hwmem.toLp, ?_, hwmem.coeFn_toLp, ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_def, ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (Lp.eLpNorm_ne_top u)) hwq
  · filter_upwards [hwmem.coeFn_toLp] with x hx
    rw [hx]
    exact inner_ofReal_rpow_sub_two_smul (by linarith) (u x)

variable (𝕜) in
/-- **An element of the duality set of an `Lᵖ` function.** For `1 ≤ p < ∞` and `u ∈ Lᵖ(μ)`, some
element `f` of the duality set of `u` is the functional
`v ↦ ‖u‖ ^ (2 - p) ∫ ⟪|u| ^ (p - 2) u, v⟫ dμ`, where `|u| ^ (p - 2) u` vanishes where `u` does. -/
theorem exists_mem_dualitySet_apply_eq_integral [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Lp H p μ) :
    ∃ f ∈ dualitySet 𝕜 u, ∀ v : Lp H p μ, f v = ((‖u‖ ^ (2 - p.toReal) : ℝ) : 𝕜) *
      ∫ x, ⟪((‖u x‖ ^ (p.toReal - 2) : ℝ) : 𝕜) • u x, v x⟫_𝕜 ∂μ := by
  have hp1 : 1 ≤ p := Fact.out
  -- The conjugate exponent `q`, with `1 / p + 1 / q = 1`.
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp1
  -- `Φ = |u| ^ (p - 2) u` lies in `L^q`, with `‖Φ‖_q ≤ ‖u‖_p ^ (p - 1)`.
  obtain ⟨Φ, hΦ, hΦw, hΦu⟩ := exists_norm_le_rpow_and_ae_eq_rpow_sub_two_smul 𝕜 (q := q) hp u
  -- Integration against `Φ` has norm at most `‖u‖ ^ (p - 1)`, by Hölder.
  have hgnorm : ‖(Lp.memLp Φ).innerLpCLM 𝕜 (q' := p)‖ ≤ ‖u‖ ^ (p.toReal - 1) :=
    (MemLp.norm_innerLpCLM_le _).trans hΦ
  refine ⟨((‖u‖ ^ (2 - p.toReal) : ℝ) : 𝕜) • (Lp.memLp Φ).innerLpCLM 𝕜 (q' := p),
    mem_dualitySet_iff_norm_le.2 ⟨?_, ?_⟩, fun v ↦ ?_⟩
  · have hwu : ∫ x, ⟪Φ x, u x⟫_𝕜 ∂μ = ((‖u‖ ^ p.toReal : ℝ) : 𝕜) := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans_le hp1).ne' hp,
        ← integral_ofReal]
      refine integral_congr_ae (hΦu.mono fun x hx ↦ ?_)
      dsimp only
      rw [← inner_conj_symm, hx, RCLike.conj_ofReal]
    rw [smul_apply, MemLp.innerLpCLM_apply, hwu, smul_eq_mul, ← RCLike.ofReal_mul,
      ← Real.rpow_add' (norm_nonneg _) (by norm_num)]
    norm_num
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    calc ‖u‖ ^ (2 - p.toReal) * ‖(Lp.memLp Φ).innerLpCLM 𝕜 (q' := p)‖
        ≤ ‖u‖ ^ (2 - p.toReal) * ‖u‖ ^ (p.toReal - 1) := by gcongr
      _ = ‖u‖ := by
        rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]
        norm_num
  · rw [smul_apply, MemLp.innerLpCLM_apply, smul_eq_mul]
    exact congrArg _ (integral_congr_ae (hΦw.mono fun x hx ↦ by simp only [hx]))

end DualitySet

end MeasureTheory.Lp

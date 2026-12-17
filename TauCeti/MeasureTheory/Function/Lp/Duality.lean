/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.Normed.Module.DualitySet
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.ExtremalRpow
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SpanningSets
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Order.CountableSup

/-!
# Norming `Lᵖ` functions by test functions

For Hölder conjugate exponents `1 / q + 1 / q' = 1`, the `L^q` norm of a function `h` is the
supremum of the pairings `|∫ h g|` over simple functions `g` of `L^{q'}` norm at most one. This
file proves the half of that duality which is used to bound a norm: if
`‖∫ h g‖ ≤ C ‖g‖_{q'}` for every simple `g ∈ L^{q'}`, then `‖h‖_q ≤ C`.

For `q < ∞` this holds for every `h ∈ L^q`, on any measure space. The test function is the
extremal one `conj g * |g| ^ (q - 2)` of a simple approximation `g` of `h`; the scalar statement
is the case `H = 𝕜` of the inner product version below, applied to `conj h`. For `q = ∞` it
needs the measure to be semifinite, for instance σ-finite: every measurable set of nonzero measure
must contain one of finite nonzero measure (on a measure with an atom of infinite measure every
integrable `g` vanishes on the atom). It then reduces to the case `q = 1` on a set of finite
positive measure where `‖h‖` is close to its essential supremum.

Testing against simple functions only, rather than against all of `L^{q'}`, is what makes the
statement usable when the pairings can only be computed on simple functions, as in the
Riesz–Thorin theorem. Together with Hölder's inequality, the duality bound shows that the
integral pairing `g ↦ (f ↦ ∫ g f dμ)` is a linear isometry from `L^q(μ)` to the continuous dual
of `L^q'(μ)` on a σ-finite measure space.

For functions with values in an inner product space, paired by `∫ ⟪h, g⟫`, the file proves the
duality bound for `q < ∞` against integrable simple test functions, as needed for the complex
interpolation spaces of the Lebesgue couple, where the pairings can only be computed on those:
first for `h ∈ L^q`, then, on a σ-finite measure space, for an arbitrary `h`, by applying the
first version to the truncations of `h` to the sets where it is bounded inside a spanning set.
As a corollary, for every `1 ≤ q ≤ ∞` the same bound holds against bounded test functions that
vanish off a set of finite measure, again without assuming `h ∈ L^q` in advance; the case `q = ∞`
tests `‖h‖` through `g • (h / ‖h‖)`. This is the form needed to prove that an operator defined on
`L²` maps `L² ∩ Lᵖ` into `L^q` by duality.

For functions `h` with values in a normed space `X`, paired with `X⋆`-valued test functions by
`∫ g x (h x)`, the same duality bound holds against simple test functions with values in any
linear subspace `Y ⊆ X⋆` that norms `X`: for `q < ∞` on any measure space, and for every
`1 ≤ q ≤ ∞` on a σ-finite one. For `q < ∞`, a simple approximation `φ` of `h` is tested against
functionals of `Y` that almost norm its finitely many values, which reduces the bound to the
scalar case; for `q = ∞` the case `q = 1` is applied on the sets where `h` is bounded. On an
arbitrary measure space the bound holds for every `q` when `h` is almost everywhere finitely
strongly measurable, by restricting to a set off which `h` vanishes and on which the measure is
σ-finite. With `Y = X⋆` this says that the integral pairing of `L^{q'}(μ; X⋆)` with `L^q(μ; X)` is
norming. The arbitrary-measure statement follows MatyMal (Tau Ceti PR
[#55120](https://github.com/TauCetiProject/TauCeti/pull/55120)).

For `h ∈ L²` and every `1 ≤ q ≤ ∞`, the `L^q` norm of `h` is the supremum of the real parts
of the `L²` pairings `⟪h, g⟫` over the `g ∈ L²` in the unit ball of `L^{q'}`, the form used to
norm mixed norms `L^p_t L^q_x`.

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
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top`: the duality bound
  for `q < ∞`.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_semifinite`
  and `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le`: the
  duality bound for `q = ∞` on a semifinite and on a σ-finite measure space, without assuming
  `h ∈ L^∞` in advance.
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`: the duality bound for every
  `1 ≤ q ≤ ∞` on a σ-finite measure space.
* `MeasureTheory.Lp.enorm_integral_mul_le_of_apply_eq`: a continuous linear functional on
  `L^q'` that is integration against `h` satisfies the hypothesis of these duality bounds.
* `MeasureTheory.Lp.toDual`: on a σ-finite measure space, the integral pairing is a linear
  isometry `L^q(μ) → L^q'(μ)*`.
* `MeasureTheory.Lp.toDual_indicatorConstLp`: the value of the pairing at an indicator function.
* `MeasureTheory.Lp.exists_norm_le_one_integral_mul_eq`,
  `MeasureTheory.Lp.exists_ae_sum_norm_sq_le_one_sum_integral_mul_eq`: exact norming of elements
  and finite `ℓ²(L¹)` families in `L¹(μ)` by `L∞(μ)` test functions on any measure space.
* `TauCeti.enorm_integral_inner_le`: Hölder's inequality `‖∫ ⟪u, v⟫‖ ≤ ‖u‖_p ‖v‖_q`.
* `TauCeti.enorm_integral_inner_comm`: `‖∫ ⟪u, v⟫‖ = ‖∫ ⟪v, u⟫‖`.
* `TauCeti.two_mul_abs_integral_inner_le_of_sq_le_mul`: an `L²` pairing `∫ ⟪f, g⟫` with
  `‖f‖₂² ≤ A ‖g‖₂` absorbed into `ν ‖g‖₂²`, as in parabolic energy estimates.
* `TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub`: if `Gᵢ → F` in `Lᵖ` then
  `∫ ⟪Gᵢ, g⟫ → ∫ ⟪F, g⟫` for every `g ∈ L^q`.
* `TauCeti.aestronglyMeasurable_integral_inner_of_tendsto_eLpNorm_sub`: the pairing
  `b ↦ ∫ ⟪χ, U(b)⟫` of an almost everywhere limit `U(b)` in `Lˢ` of a family `uᵢ(b)` is almost
  everywhere strongly measurable when those of the `uᵢ` are.
* `TauCeti.tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub`: the same for
  families converging in a mixed norm `L^q_b Lˢ_x` and almost everywhere in `b`, tested against
  `θ(b) χ(x)`.
* `TauCeti.tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub`: the same for
  `L²`-valued families, with the pairings written as `L²` inner products.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_inner_le`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`: the duality
  bound for `q = ∞` and for every `1 ≤ q ≤ ∞`, on a σ-finite measure space, for inner product
  space valued functions, against bounded test functions of finite-measure support, without
  assuming `h ∈ L^q`.
* `AEMeasurable.eLpNorm_le_of_forall_lintegral_mul_le`: on a σ-finite measure space, an
  `ℝ≥0∞`-valued `U` with `∫⁻ U f ≤ K ‖f‖_p` for every `f` of finite `L^p` norm has
  `‖U‖_{p'} ≤ K`.
* `MeasureTheory.MemLp.innerLpCLM`: integration against `G ∈ L^q`, `f ↦ ∫ ⟪G, f⟫`, as a
  continuous linear functional on `L^{q'}` of norm at most `‖G‖_q`.
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le`:
  the duality bound for `q < ∞` for inner product space valued functions, against integrable
  simple test functions, for `h ∈ L^q` and, on a σ-finite measure space, without assuming
  `h ∈ L^q`.
* `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_apply_le`,
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le`,
  `MeasureTheory.AEFinStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le`: the duality
  bound for functions with values in a normed space `X`, against simple test functions with values
  in a norming subspace of `X⋆`, for `h ∈ L^q` with `q < ∞` on any measure space, on a σ-finite
  measure space for `q = ∞` and for every `1 ≤ q ≤ ∞` without assuming `h ∈ L^q`, and for every
  `1 ≤ q ≤ ∞` on any measure space when `h` is almost everywhere finitely strongly measurable.
* `MeasureTheory.MemLp.exists_simpleFunc_lt_enorm_integral_apply_of_lt_eLpNorm`: on any measure
  space, the `Y`-valued integrable simple functions of essential norm at most one norm
  `L¹(μ; X)`.
* `MeasureTheory.Lp.exists_eLpNorm_le_one_and_lt_re_inner`: for `1 ≤ q ≤ ∞`, the `L^q` norm of
  `h ∈ L²`, finite or not, is the supremum of `re ⟪h, g⟫` over the `g ∈ L²` in the unit ball of
  `L^{q'}`.
* `TopologicalSpace.IsSeparable.exists_seq_eLpNorm_eq_iSup_ofReal_re_inner`: a countable family
  of such `g` norms every element of a separable subset of `L²` in `L^q`.
* `MeasureTheory.Lp.exists_norm_le_rpow_and_ae_eq_rpow_sub_two_smul`: the extremal function
  `|u| ^ (p - 2) u` of `u ∈ Lᵖ` as an element of `L^{p'}` of norm at most `‖u‖_p ^ (p - 1)`.
* `MeasureTheory.Lp.exists_mem_dualitySet_apply_eq_integral`: integration against
  `‖u‖_p ^ (2 - p) |u| ^ (p - 2) u` lies in the duality set of `u ∈ Lᵖ`.

## References

* G. B. Folland, *Real Analysis*, second edition, Theorem 6.14.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Proposition 1.3.1 (the norming property of the duality pairing of Bochner spaces).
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
/-- **Continuity of the pairing `∫ ⟪u, v⟫` in `Lᵖ`.** If `Gᵢ → F` in `Lᵖ`, then
`∫ ⟪Gᵢ, g⟫ → ∫ ⟪F, g⟫` for every `g ∈ L^q`, `q` the Hölder conjugate exponent. -/
theorem tendsto_integral_inner_of_tendsto_eLpNorm_sub {𝕜 H β : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p q : ℝ≥0∞} [p.HolderConjugate q]
    {l : Filter β} {F g : α → H} {G : β → α → H} (hF : MemLp F p μ) (hG : ∀ i, MemLp (G i) p μ)
    (hg : MemLp g q μ) (hGF : Tendsto (fun i => eLpNorm (F - G i) p μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ⟪G i x, g x⟫_𝕜 ∂μ) l (𝓝 (∫ x, ⟪F x, g x⟫_𝕜 ∂μ)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.mul_const hGF (Or.inr hg.eLpNorm_ne_top))
    (fun _ => zero_le) fun i => ?_
  rw [eDist_eq_eNorm_sub, ← integral_sub ((hG i).integrable_inner_of_holderConjugate hg)
    (hF.integrable_inner_of_holderConjugate hg), eLpNorm_sub_comm]
  simp_rw [← inner_sub_left]
  exact enorm_integral_inner_le (u := G i - F)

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

end MemLp

/-- The extremal test function of a simple function `φ ∈ L^q`, `q < ∞`: the integrable simple
function `g = |φ| ^ (q - 2) φ`, with `⟪φ, g⟫ = |φ| ^ q` and `‖g‖_{q'} ≤ ‖φ‖_q ^ (q - 1)`. -/
private theorem exists_simpleFunc_inner_eq_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q'] (hq : q ≠ ∞)
    {φ : SimpleFunc α H} (hφ : MemLp φ q μ) :
    ∃ g : SimpleFunc α H, Integrable g μ ∧ MemLp g q' μ ∧
      eLpNorm g q' μ ≤ eLpNorm φ q μ ^ (q.toReal - 1) ∧
      ∀ x, ⟪φ x, g x⟫_𝕜 = ((‖φ x‖ ^ q.toReal : ℝ) : 𝕜) := by
  have hr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hqq.one_le
  set g : SimpleFunc α H := φ.map fun c => ((‖c‖ ^ (q.toReal - 2) : ℝ) : 𝕜) • c
  have hg : ⇑g = fun x ↦ ((‖φ x‖ ^ (q.toReal - 2) : ℝ) : 𝕜) • φ x := by
    ext x
    simp [g]
  -- The extremal function vanishes where `φ` does, so it has finite-measure support.
  refine ⟨g, SimpleFunc.FinMeasSupp.integrable ?_,
    by rw [hg]; exact hφ.ofReal_rpow_sub_two_smul 𝕜 hq,
    by rw [hg]; exact hφ.eLpNorm_ofReal_rpow_sub_two_smul_le 𝕜 hq, fun x => ?_⟩
  · exact ((SimpleFunc.memLp_iff_finMeasSupp hq).1 hφ).map (by simp)
  · simpa [g] using inner_ofReal_rpow_sub_two_smul (𝕜 := 𝕜) (by linarith : q.toReal ≠ 0) (φ x)

/-- **Norming by simple functions, inner product version, `q < ∞`.** Let `q < ∞` and `q'` be
Hölder conjugate. If `h ∈ L^q` with values in an inner product space satisfies
`‖∫ ⟪h, g⟫‖ ≤ C ‖g‖_{q'}` for every integrable simple function `g`, then `‖h‖_q ≤ C`. -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    {h : α → H} (hh : MemLp h q μ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α H, Integrable g μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  -- Approximate `h` by a simple function `φ` and test against the extremal function of `φ`.
  obtain ⟨φ, hφ, hφmem⟩ := hh.exists_simpleFunc_eLpNorm_sub_lt hq hε2
  obtain ⟨g, hgint, hgmem, hgX, hφg⟩ := exists_simpleFunc_inner_eq_rpow (𝕜 := 𝕜) (q' := q') hq hφmem
  set X := eLpNorm φ q μ
  have hX : X ≠ ∞ := hφmem.eLpNorm_lt_top.ne
  -- The pairing of `φ` with its extremal function is `‖φ‖_q ^ q`.
  have hXr : X ^ q.toReal ≤ ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ := by
    simp_rw [hφg]
    exact (hφmem.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := 𝕜) hqq.ne_zero hq).le
  -- Replacing `φ` by `h` costs at most `‖h - φ‖_q ‖g‖_{q'}`.
  have hsplit : ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ ≤ (C + ε / 2) * X ^ (q.toReal - 1) := by
    have heq : ∫ x, ⟪φ x, g x⟫_𝕜 ∂μ =
        ∫ x, ⟪h x, g x⟫_𝕜 ∂μ - ∫ x, ⟪h x - φ x, g x⟫_𝕜 ∂μ := by
      rw [← integral_sub (hh.integrable_inner_of_holderConjugate hgmem)
        ((hh.sub hφmem).integrable_inner_of_holderConjugate hgmem)]
      congr 1 with x
      rw [inner_sub_left, sub_sub_cancel]
    calc ‖∫ x, ⟪φ x, g x⟫_𝕜 ∂μ‖ₑ
        ≤ ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ + ‖∫ x, ⟪h x - φ x, g x⟫_𝕜 ∂μ‖ₑ := by
          rw [heq]
          exact eNorm_sub_le
      _ ≤ C * eLpNorm g q' μ + eLpNorm (h - ⇑φ) q μ * eLpNorm g q' μ :=
          add_le_add (hC g hgint) (TauCeti.enorm_integral_inner_le (u := h - ⇑φ))
      _ ≤ (C + ε / 2) * X ^ (q.toReal - 1) := by
          rw [← add_mul]
          gcongr
  -- Hence `‖φ‖_q ≤ C + ε / 2`, and `‖h‖_q ≤ ‖φ‖_q + ε / 2`.
  have hXle : X ≤ C + ε / 2 := ENNReal.le_of_rpow_le_mul_rpow_sub_one hX (hXr.trans hsplit)
  calc eLpNorm h q μ = eLpNorm ((h - ⇑φ) + ⇑φ) q μ := by simp
    _ ≤ eLpNorm (h - ⇑φ) q μ + X := eLpNorm_add_le hqq.one_le
    _ ≤ ε / 2 + (C + ε / 2) := by gcongr
    _ = C + ε := by rw [add_comm, add_assoc, ENNReal.add_halves]

/-- **Norming by simple functions, inner product version.** On a σ-finite measure space, let
`q < ∞` and `q'` be Hölder conjugate. If an almost everywhere strongly measurable `h` with values
in an inner product space satisfies `‖∫ ⟪h, g⟫‖ ≤ C ‖g‖_{q'}` for every integrable simple function
`g`, then `‖h‖_q ≤ C`.

Unlike `MemLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top`, `h` is not assumed to lie
in `L^q`: the bound is first proved for the truncations of `h` to the sets where it is bounded
inside a spanning set of the measure, which lie in `L^q`. -/
theorem AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [SigmaFinite μ] {q q' : ℝ≥0∞}
    [hqq : q.HolderConjugate q'] (hq : q ≠ ∞) {h : α → H} (hh : AEStronglyMeasurable h μ)
    {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α H, Integrable g μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  set h' := hh.mk h
  have hh' : StronglyMeasurable h' := hh.stronglyMeasurable_mk
  rw [eLpNorm_congr_ae hh.ae_eq_mk]
  refine Lp.eLpNorm_le_of_ae_tendsto (u := Filter.atTop)
    (f := fun N => (spanningSets μ N ∩ {x | ‖h' x‖ ≤ N}).indicator h')
    (Filter.Eventually.of_forall fun N => ?_)
    (fun N => (hh'.indicator (measurableSet_spanningSets_inter_norm_le hh' N)).aestronglyMeasurable)
    hh'.aestronglyMeasurable
    (ae_of_all _ fun x => tendsto_indicator_spanningSets_inter_norm_le h' x)
  -- The truncation `1_S h` lies in `L^q`; testing it against `g` tests `h` against `1_S g`.
  set S := spanningSets μ N ∩ {x | ‖h' x‖ ≤ N}
  have hS : MeasurableSet S := measurableSet_spanningSets_inter_norm_le hh' N
  have hmem : MemLp (S.indicator h') q μ :=
    memLp_indicator_of_forall_norm_le hh'.aestronglyMeasurable hS
      ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ N)).ne
      (fun _ hx => hx.2) q
  refine hmem.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top (𝕜 := 𝕜) (q' := q') hq
    fun g hg => ?_
  calc ‖∫ x, ⟪S.indicator h' x, g x⟫_𝕜 ∂μ‖ₑ = ‖∫ x, ⟪h x, g.restrict S x⟫_𝕜 ∂μ‖ₑ := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hh.ae_eq_mk] with x hx
        rw [g.restrict_apply hS]
        by_cases hxS : x ∈ S <;> simp [hxS, hx, h']
    _ ≤ C * eLpNorm (g.restrict S) q' μ :=
        hC _ (by rw [g.coe_restrict hS]; exact hg.indicator hS)
    _ ≤ C * eLpNorm g q' μ := by
        rw [g.coe_restrict hS]
        gcongr
        exact eLpNorm_indicator_le _ hS.nullMeasurableSet

/-- **Norming by simple functions, `q < ∞`.** Let `q < ∞` and `q'` be Hölder conjugate. If
`h ∈ L^q` satisfies `‖∫ h g‖ ≤ C ‖g‖_{q'}` for every simple function `g ∈ L^{q'}`, then
`‖h‖_q ≤ C`. -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {h : α → 𝕜} (hh : MemLp h q μ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g q' μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  -- This is the inner product version for `H = 𝕜`, applied to `conj h`.
  rw [← eLpNorm_star]
  refine hh.star.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top (𝕜 := 𝕜) (q' := q') hq
    fun g hg => ?_
  simpa [RCLike.inner_apply', mul_comm] using
    hC g (SimpleFunc.memLp_of_finite_measure_preimage _ (SimpleFunc.integrable_iff.1 hg))

/-- The finite-measure step of the `q = ∞` norming lemmas: if `h` is normed against simple
functions in `L¹` with the constant `C`, then for a measurable set `F` of finite measure with
`1_F h ∈ L¹`, testing `1_F h` against simple functions in `L∞` gives `‖1_F h‖₁ ≤ C μ(F)`. -/
private theorem eLpNorm_indicator_le_mul_measure_of_forall_enorm_integral_mul_le {h : α → 𝕜}
    {F : Set α} (hFm : MeasurableSet F) (hFtop : μ F < ∞) (hk : MemLp (F.indicator h) 1 μ)
    {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g 1 μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm (F.indicator h) 1 μ ≤ C * μ F := by
  refine hk.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := ∞) ENNReal.one_ne_top
    fun g _ => ?_
  have hgF : eLpNorm (g.restrict F) 1 μ ≤ μ F * eLpNorm g ∞ μ := by
    rw [SimpleFunc.coe_restrict _ hFm]
    refine (eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top (f := g)
      (g.aestronglyMeasurable.indicator hFm) 1).trans ?_
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    gcongr
    exact Measure.restrict_le_self
  have hgmem : MemLp (g.restrict F) 1 μ :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      (hgF.trans_lt (ENNReal.mul_lt_top hFtop (g.memLp_top μ).eLpNorm_lt_top))
  calc ‖∫ x, F.indicator h x * g x ∂μ‖ₑ = ‖∫ x, h x * g.restrict F x ∂μ‖ₑ := by
        congr 2 with x
        rw [SimpleFunc.restrict_apply _ hFm]
        by_cases hx : x ∈ F <;> simp [hx]
    _ ≤ C * eLpNorm (g.restrict F) 1 μ := hC _ hgmem
    _ ≤ C * (μ F * eLpNorm g ∞ μ) := by gcongr
    _ = C * μ F * eLpNorm g ∞ μ := (mul_assoc _ _ _).symm

/-- **Norming by simple functions, `q = ∞`, on a semifinite measure space.** Let `μ` be
semifinite, in the sense that every measurable set of nonzero measure contains a measurable
subset of finite nonzero measure, and let `h` be almost everywhere strongly measurable. If `h`
satisfies `‖∫ h g‖ ≤ C ‖g‖₁` for every simple function `g ∈ L¹`, then `‖h‖_∞ ≤ C`. In particular
`h ∈ L^∞` as soon as `C < ∞`.

Some hypothesis on `μ` is needed: if `μ` takes only the values `0` and `∞`, then every simple
function in `L¹` vanishes almost everywhere, so the hypothesis on `h` holds with `C = 0` for every
`h`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_semifinite
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    {h : α → 𝕜} (hmeas : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g 1 μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  by_contra! hlt
  obtain ⟨t, hCt, htN⟩ := exists_between hlt
  set h' := hmeas.mk h
  have hhh' : h =ᵐ[μ] h' := hmeas.ae_eq_mk
  -- The set `{t < ‖h‖}` has positive measure, so by semifiniteness it contains a set of finite
  -- positive measure; we first cut it down to a set on which `h` is bounded.
  have hE : MeasurableSet {x | t < ‖h' x‖ₑ} :=
    measurableSet_lt measurable_const hmeas.stronglyMeasurable_mk.measurable.eNorm
  have hG (N : ℕ) : MeasurableSet {x | ‖h' x‖ₑ ≤ N} :=
    measurableSet_le hmeas.stronglyMeasurable_mk.measurable.eNorm measurable_const
  have hpos : 0 < μ {x | t < ‖h' x‖ₑ} := by
    refine pos_iff_ne_zero.2 fun hnull => htN.not_ge ?_
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hhh', measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
    rw [hx]
    simpa using hx'
  -- some bounded slice `{t < ‖h' x‖ₑ} ∩ {‖h' x‖ₑ ≤ N}` has positive measure
  have hcover : {x | t < ‖h' x‖ₑ} ⊆ ⋃ N : ℕ, {x | t < ‖h' x‖ₑ} ∩ {x | ‖h' x‖ₑ ≤ N} := fun x hx ↦ by
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (eNorm_ne_top (x := h' x))
    exact Set.mem_iUnion.2 ⟨N, hx, hN.le⟩
  obtain ⟨N, hNpos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (hpos.trans_le (measure_mono hcover)).ne'
  obtain ⟨F, hFE, hFm, hF0, hFtop⟩ := hμ _ (hE.inter (hG N)) hNpos.ne'
  -- The case `q = 1`, applied to `1_F h`, bounds `∫_F ‖h‖` by `C μ(F)`.
  have hk : MemLp (F.indicator h) 1 μ := by
    rw [memLp_indicator_iff_restrict hFm.nullMeasurableSet, memLp_one_iff_integrable]
    refine Measure.integrableOn_of_bounded (M := N) hFtop.ne hmeas ?_
    filter_upwards [ae_restrict_of_ae hhh', ae_restrict_mem hFm] with x hx hxF
    have h2 : ‖h' x‖ₑ ≤ (N : ℝ≥0∞) := (hFE hxF).2
    rw [hx]
    simpa [← ofReal_norm] using h2
  have hkC := eLpNorm_indicator_le_mul_measure_of_forall_enorm_integral_mul_le hFm hFtop hk hC
  -- On the other hand `‖h‖ > t` on `F`, so `t μ(F) ≤ C μ(F)`, contradicting `C < t`.
  have hlow : t * μ F ≤ eLpNorm (F.indicator h) 1 μ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hFm.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm hmeas.restrict, ← setLIntegral_const]
    refine setLIntegral_mono_ae hmeas.eNorm.restrict ?_
    filter_upwards [hhh'] with x hx hxF
    rw [hx]
    exact (hFE hxF).1.le
  exact ((ENNReal.mul_le_mul_iff_left hF0 hFtop.ne).1 (hlow.trans hkC)).not_gt hCt

/-- **Norming by simple functions, `q = ∞`.** On a σ-finite measure space, let `h` be almost
everywhere strongly measurable. If `h` satisfies
`‖∫ h g‖ ≤ C ‖g‖₁` for every simple function `g ∈ L¹`, then `‖h‖_∞ ≤ C`. In particular `h ∈ L^∞`
as soon as `C < ∞`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le [SigmaFinite μ]
    {h : α → 𝕜} (hmeas : AEStronglyMeasurable h μ)
    {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g 1 μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  refine hmeas.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_semifinite (fun s hs hs0 ↦ ?_) hC
  obtain ⟨t, ht, hts, ht0, htop⟩ :=
    Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.2 hs0)
  exact ⟨t, hts, ht, ht0.ne', htop⟩

/-- **Norming by simple functions, `q = ∞`, on a σ-finite support.** On an arbitrary measure
space, let `h` be almost everywhere strongly measurable and vanish almost everywhere off a
measurable set `t` on which `μ` is σ-finite. If `h` satisfies `‖∫ h g‖ₑ ≤ C * eLpNorm g 1 μ` for
every simple function `g ∈ L¹` and some `C : ℝ≥0∞`, then the extended essential supremum
`eLpNorm h ∞ μ` is at most `C`. -/
theorem
    AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le_of_restrict_compl_ae_eq_zero
    {t : Set α} (ht : MeasurableSet t) [SigmaFinite (μ.restrict t)] {h : α → 𝕜}
    (hmeas : AEStronglyMeasurable h μ) (hvan : h =ᵐ[μ.restrict tᶜ] 0) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g 1 μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  rw [eLpNorm_congr_ae (indicator_ae_eq_of_restrict_compl_ae_eq_zero ht hvan).symm,
    eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]
  -- On `μ.restrict t` the σ-finite case applies, tested through the simple functions `1_t g`.
  refine hmeas.restrict.eLpNorm_top_le_of_forall_enorm_integral_mul_le fun g hg ↦ ?_
  have hgt : MemLp (g.restrict t) 1 μ := by
    rwa [SimpleFunc.coe_restrict _ ht, memLp_indicator_iff_restrict ht.nullMeasurableSet]
  calc ‖∫ x in t, h x * g x ∂μ‖ₑ = ‖∫ x, h x * g.restrict t x ∂μ‖ₑ := by
        simp only [SimpleFunc.coe_restrict _ ht, ← integral_indicator ht, Set.indicator_mul_right]
    _ ≤ C * eLpNorm (g.restrict t) 1 μ := hC _ hgt
    _ = C * eLpNorm g 1 (μ.restrict t) := by
        rw [SimpleFunc.coe_restrict _ ht,
          eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]

/-- **Norming by bounded functions of finite-measure support, `q = ∞`.** On a σ-finite measure
space, if an almost everywhere strongly measurable `h` with values in an inner product space
satisfies `‖∫ ⟪h, g⟫‖ ≤ C ‖g‖₁` for every bounded `g` vanishing off a set of finite measure, then
`‖h‖_∞ ≤ C`. Test `‖h‖` against simple functions `g ∈ L¹` through `g • (h / ‖h‖)`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_inner_le
    [SigmaFinite μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {h : α → H}
    (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ (g : α → H) (s : Set α), μ s ≠ ∞ → (∀ x, x ∉ s → g x = 0) → MemLp g ∞ μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  have hn : AEStronglyMeasurable (fun x ↦ ((‖h x‖ : ℝ) : 𝕜)) μ :=
    (RCLike.continuous_ofReal.comp continuous_norm).comp_aestronglyMeasurable hh
  rw [← eLpNorm_congr_norm_ae hn hh (ae_of_all _ fun x ↦ by simp)]
  refine hn.eLpNorm_top_le_of_forall_enorm_integral_mul_le fun g hg ↦ ?_
  set g₁ : α → H := fun x ↦ g x • ((‖h x‖⁻¹ : ℝ) : 𝕜) • h x
  -- `‖h x‖⁻¹ • h x` is the extremal vector `‖h x‖ ^ (r - 2) • h x` of the case `r = 1`.
  have hext : ∀ x, ((‖h x‖⁻¹ : ℝ) : 𝕜) • h x = ((‖h x‖ ^ ((1 : ℝ) - 2) : ℝ) : 𝕜) • h x :=
    fun x ↦ by norm_num [Real.rpow_neg_one]
  have hg₁ : ∀ x, ‖g₁ x‖ ≤ ‖g x‖ := fun x ↦ by
    dsimp only [g₁]
    rw [norm_smul, hext]
    refine mul_le_of_le_one_right (norm_nonneg _)
      ((norm_ofReal_rpow_sub_two_smul_le (𝕜 := 𝕜) 1 (h x)).trans ?_)
    norm_num
  have hinv : AEStronglyMeasurable (fun x ↦ ((‖h x‖⁻¹ : ℝ) : 𝕜)) μ :=
    (RCLike.continuous_ofReal.measurable.comp_aemeasurable
      hh.norm.aemeasurable.inv).aestronglyMeasurable
  have hg₁m : AEStronglyMeasurable g₁ μ := g.aestronglyMeasurable.smul (hinv.smul hh)
  have hint : ∫ x, ⟪h x, g₁ x⟫_𝕜 ∂μ = ∫ x, ((‖h x‖ : ℝ) : 𝕜) * g x ∂μ := by
    congr 1 with x
    dsimp only [g₁]
    rw [hext, inner_smul_right, inner_ofReal_rpow_sub_two_smul one_ne_zero, Real.rpow_one,
      mul_comm]
  calc ‖∫ x, ((‖h x‖ : ℝ) : 𝕜) * g x ∂μ‖ₑ = ‖∫ x, ⟪h x, g₁ x⟫_𝕜 ∂μ‖ₑ := by rw [hint]
    _ ≤ C * eLpNorm g₁ 1 μ :=
        hC g₁ _ (g.measure_support_lt_top_of_memLp hg ENNReal.one_ne_top).ne
          (fun x hx ↦ by simp [g₁, Function.notMem_support.1 hx])
          ((g.memLp_top μ).of_le hg₁m (ae_of_all _ hg₁))
    _ ≤ C * eLpNorm g 1 μ := by gcongr; exact eLpNorm_mono hg₁m hg₁

/-- **Norming by bounded functions of finite-measure support.** On a σ-finite measure space, let
`q` and `q'` be Hölder conjugate. If an almost everywhere strongly measurable `h` with values in
an inner product space satisfies `‖∫ ⟪h, g⟫‖ ≤ C ‖g‖_{q'}` for every bounded `g` vanishing off a
set of finite measure, then `‖h‖_q ≤ C`.

Unlike `MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`, `h` is not assumed to lie in `L^q`:
when `C < ∞`, membership in `L^q` follows from the conclusion. The test functions lie in every
`Lˢ`, so the hypothesis only involves pairings that are defined, for instance, for every
`h ∈ L²`. -/
theorem AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {h : α → H} (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ (g : α → H) (s : Set α), μ s ≠ ∞ → (∀ x, x ∉ s → g x = 0) → MemLp g ∞ μ →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').1 rfl
    exact hh.eLpNorm_top_le_of_forall_enorm_integral_inner_le hC
  · exact hh.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le hq fun g hg =>
      hC g (Function.support g)
        (SimpleFunc.finMeasSupp_iff_support.1 (SimpleFunc.integrable_iff_finMeasSupp.1 hg)).ne
        (fun _ => Function.notMem_support.1) (g.memLp_top μ)

/-- **Norming by simple functions.** On a σ-finite measure space, let `q` and `q'` be Hölder
conjugate. If `h ∈ L^q` satisfies `‖∫ h g‖ ≤ C ‖g‖_{q'}` for every simple function
`g ∈ L^{q'}`, then `‖h‖_q ≤ C`. -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {h : α → 𝕜} (hh : MemLp h q μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α 𝕜, MemLp g q' μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').1 rfl
    exact hh.aestronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le hC
  · exact hh.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top hq hC

/-- If `∫ U f ≤ K ‖f‖_p` for every `f` of finite `L^p` norm, with `K < ∞`, then `U < ∞` almost
everywhere. -/
private theorem ae_lt_top_of_forall_lintegral_mul_le [SigmaFinite μ] {p : ℝ≥0∞}
    {U : α → ℝ≥0∞} (hU : AEMeasurable U μ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ f : α → ℝ≥0∞, AEMeasurable f μ → eLpNorm f p μ ≠ ∞ →
      ∫⁻ x, U x * f x ∂μ ≤ K * eLpNorm f p μ) :
    ∀ᵐ x ∂μ, U x < ∞ := by
  refine ae_of_forall_measure_lt_top_ae_restrict _ fun E hE hEfin ↦ ae_lt_top' hU.restrict ?_
  have hUE : (fun x ↦ U x * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = E.indicator U := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  have h1 : eLpNorm (E.indicator fun _ ↦ (1 : ℝ≥0∞)) p μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (eLpNorm_indicator_const_le (1 : ℝ≥0∞) p hE.nullMeasurableSet)
    exact ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEfin.ne)
  have hE1 := h _ (aemeasurable_const.indicator hE) h1
  rw [hUE, lintegral_indicator hE] at hE1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK h1) hE1

/-- **Norming of a nonnegative function.** On a σ-finite measure space, let `p` and `p'` be
Hölder conjugate. If an almost everywhere measurable `U : α → ℝ≥0∞` satisfies
`∫ U f ≤ K ‖f‖_p` for every almost everywhere measurable `f : α → ℝ≥0∞` with `‖f‖_p < ∞`, then
`‖U‖_{p'} ≤ K`. -/
theorem _root_.AEMeasurable.eLpNorm_le_of_forall_lintegral_mul_le [SigmaFinite μ]
    {p p' : ℝ≥0∞} [hpp : p.HolderConjugate p'] {U : α → ℝ≥0∞} (hU : AEMeasurable U μ)
    {K : ℝ≥0∞}
    (h : ∀ f : α → ℝ≥0∞, AEMeasurable f μ → eLpNorm f p μ ≠ ∞ →
      ∫⁻ x, U x * f x ∂μ ≤ K * eLpNorm f p μ) :
    eLpNorm U p' μ ≤ K := by
  rcases eq_or_ne K ∞ with rfl | hK
  · exact le_top
  have : p'.HolderConjugate p := hpp.symm
  -- `U` is finite almost everywhere, so it has the norm of the real function `U.toReal`.
  have hfin := ae_lt_top_of_forall_lintegral_mul_le hU hK h
  have hUh : eLpNorm U p' μ = eLpNorm (fun x ↦ (U x).toReal) p' μ := by
    refine eLpNorm_congr_eNorm_ae hU.aestronglyMeasurable
      hU.ennreal_toReal.aestronglyMeasurable (hfin.mono fun x hx ↦ ?_)
    rw [eNorm_eq_self, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  rw [hUh]
  refine hU.ennreal_toReal.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := ℝ) (q' := p) fun w s hs hws hw ↦ ?_
  have hwp : eLpNorm w p μ ≠ ∞ :=
    (hw.mono_exponent_of_measure_support_ne_top hws hs le_top).eLpNorm_ne_top
  -- The one real step: `|⟪U.toReal, w⟫| = U.toReal |w| ≤ U |w|`.
  have hpt : ∀ x, ‖⟪(U x).toReal, w x⟫_ℝ‖ₑ ≤ U x * ‖w x‖ₑ := fun x ↦ by
    calc ‖⟪(U x).toReal, w x⟫_ℝ‖ₑ = ENNReal.ofReal (U x).toReal * ‖w x‖ₑ := by
          simp [eNorm_mul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      _ ≤ U x * ‖w x‖ₑ := by gcongr; exact ENNReal.ofReal_toReal_le
  have hw' := h (fun x ↦ ‖w x‖ₑ) hw.aestronglyMeasurable.eNorm
    (by rwa [eLpNorm_eNorm w hw.aestronglyMeasurable])
  rw [eLpNorm_eNorm w hw.aestronglyMeasurable] at hw'
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hpt).trans hw')

section NormingSubspace

/-! ### Norming by simple functions with values in a norming subspace of the dual

Let `Y` be a linear subspace of `X⋆` that norms `X`, that is, `‖x‖` is the supremum of `‖y x‖`
over the `y ∈ Y` with `‖y‖ ≤ 1`. Then the simple functions with values in `Y`, paired with
`h : α → X` by `∫ g x (h x) dμ`, already norm `h` in `L^q`: for `q < ∞` on any measure space,
for every `q` on a σ-finite one, and for every `q` on any measure space when `h` is almost
everywhere finitely strongly measurable. The case `Y = X⋆` says that the integral pairing of
`L^{q'}(μ; X⋆)` with `L^q(μ; X)` is norming. -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y : Submodule 𝕜 (StrongDual 𝕜 X)}

/-- Let `φ` be a simple function vanishing off a set of finite measure, and let `ψ` send each
value of `φ` to a functional in `Y` of norm at most one, with `ψ 0 = 0`. Under the hypothesis of
the norming theorems, the scalar function `x ↦ ψ (φ x) (h x)` has `L^q` norm at most `C`: pairing
it with a scalar simple function `g` is pairing `h` with the `Y`-valued simple function
`x ↦ g x • ψ (φ x)`. -/
private theorem eLpNorm_apply_comp_le {q q' : ℝ≥0∞} [q.HolderConjugate q'] {h : α → X}
    (hh : MemLp h q μ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g q' μ)
    {φ : SimpleFunc α X} (hφ : μ (Function.support φ) < ∞) {ψ : X → StrongDual 𝕜 X}
    (hψ0 : ψ 0 = 0) (hψY : ∀ c, ψ c ∈ Y) (hψ1 : ∀ c, ‖ψ c‖ ≤ 1) :
    eLpNorm (fun x ↦ (φ.map ψ) x (h x)) q μ ≤ C := by
  have hkm : AEStronglyMeasurable (fun x ↦ (φ.map ψ) x (h x)) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (φ.map ψ).aestronglyMeasurable hh.aestronglyMeasurable
  have hk : MemLp (fun x ↦ (φ.map ψ) x (h x)) q μ := hh.of_le hkm <| ae_of_all _ fun x ↦
    (((φ.map ψ) x).le_of_opNorm_le (by simpa using hψ1 (φ x)) (h x)).trans_eq (one_mul _)
  refine hk.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := q') hq fun g _ ↦ ?_
  set G : SimpleFunc α (StrongDual 𝕜 X) := (g.pair φ).map fun p ↦ p.1 • ψ p.2
  have hG (x : α) : G x = g x • ψ (φ x) := by simp [G]
  -- `G` vanishes where `φ` does, hence off a set of finite measure.
  have hGint : Integrable G μ := by
    refine SimpleFunc.integrable_iff_finMeasSupp.2 (SimpleFunc.finMeasSupp_iff_support.2 ?_)
    have hGfun : (G : α → StrongDual 𝕜 X) = (g : α → 𝕜) • (ψ ∘ φ) := funext hG
    refine (measure_mono ?_).trans_lt hφ
    rw [hGfun]
    exact (Function.support_smul_subset_right (g : α → 𝕜) _).trans
      (Function.support_comp_subset hψ0 _)
  have hGg (x : α) : ‖G x‖ ≤ ‖g x‖ := by
    rw [hG, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ1 _)
  calc ‖∫ x, (φ.map ψ) x (h x) * g x ∂μ‖ₑ = ‖∫ x, G x (h x) ∂μ‖ₑ := by
        congr 2 with x
        simp [hG, mul_comm]
    _ ≤ C * eLpNorm G q' μ := hC G (fun x ↦ hG x ▸ Y.smul_mem _ (hψY _)) hGint
    _ ≤ C * eLpNorm g q' μ := by gcongr; exact eLpNorm_mono G.aestronglyMeasurable hGg

/-- The main step of `MemLp.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top`: a simple
function `φ ∈ L^q` satisfies `‖φ‖_q ≤ C + ‖h - φ‖_q`. Test `h` against functionals `ψ (φ x) ∈ Y`
with `a ‖φ x‖ ≤ ‖ψ (φ x) (φ x)‖` for `a < 1`, and let `a` tend to one. -/
private theorem eLpNorm_simpleFunc_le_add_eLpNorm_sub
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {q q' : ℝ≥0∞}
    [hqq : q.HolderConjugate q'] {h : α → X} (hh : MemLp h q μ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g q' μ)
    {φ : SimpleFunc α X} (hφ : MemLp φ q μ) :
    eLpNorm φ q μ ≤ C + eLpNorm (h - ⇑φ) q μ := by
  have hφfin : μ (Function.support φ) < ∞ := SimpleFunc.finMeasSupp_iff_support.1
    ((SimpleFunc.memLp_iff_finMeasSupp hq).1 hφ)
  have hsub : AEStronglyMeasurable (h - ⇑φ) μ :=
    hh.aestronglyMeasurable.sub φ.aestronglyMeasurable
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  have ha' : a ≠ ∞ := ne_top_of_lt ha
  obtain ⟨ψ, hψ0, hψ⟩ := exists_norming_selection hY (t := a.toReal)
    (by simpa using (ENNReal.toReal_lt_toReal ha' ENNReal.one_ne_top).2 ha)
  set k : α → 𝕜 := fun x ↦ (φ.map ψ) x (h x)
  have hkm : AEStronglyMeasurable k μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (φ.map ψ).aestronglyMeasurable hh.aestronglyMeasurable
  have hkC : eLpNorm k q μ ≤ C := eLpNorm_apply_comp_le hh hq hC hφfin hψ0 (fun c ↦ (hψ c).1)
    (fun c ↦ (hψ c).2.1)
  -- Pointwise, `a ‖φ x‖ ≤ ‖ψ (φ x) (φ x)‖ ≤ ‖k x‖ + ‖h x - φ x‖`.
  have hpt (x : α) : ‖a.toReal * ‖φ x‖‖ ≤ ‖k x‖ + ‖(h - ⇑φ) x‖ := by
    have hsplit : ψ (φ x) (φ x) = k x - ψ (φ x) ((h - ⇑φ) x) := by simp [k]
    rw [Real.norm_of_nonneg (by positivity)]
    calc a.toReal * ‖φ x‖ ≤ ‖ψ (φ x) (φ x)‖ := (hψ (φ x)).2.2
      _ ≤ ‖k x‖ + ‖ψ (φ x) ((h - ⇑φ) x)‖ := hsplit ▸ norm_sub_le _ _
      _ ≤ ‖k x‖ + ‖(h - ⇑φ) x‖ := by
          gcongr
          simpa using (ψ (φ x)).le_of_opNorm_le (hψ (φ x)).2.1 ((h - ⇑φ) x)
  have hscale : eLpNorm (fun x ↦ a.toReal * ‖φ x‖) q μ = a * eLpNorm φ q μ := by
    have hfun : (fun x ↦ a.toReal * ‖φ x‖) = a.toReal • fun x ↦ ‖φ x‖ := by
      ext x
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha', eLpNorm_norm _ φ.aestronglyMeasurable]
  calc a * eLpNorm φ q μ = eLpNorm (fun x ↦ a.toReal * ‖φ x‖) q μ := hscale.symm
    _ ≤ eLpNorm ((fun x ↦ ‖k x‖) + fun x ↦ ‖(h - ⇑φ) x‖) q μ :=
        eLpNorm_mono_real (by fun_prop) hpt
    _ ≤ eLpNorm (fun x ↦ ‖k x‖) q μ + eLpNorm (fun x ↦ ‖(h - ⇑φ) x‖) q μ :=
        eLpNorm_add_le hqq.one_le
    _ = eLpNorm k q μ + eLpNorm (h - ⇑φ) q μ := by
        rw [eLpNorm_norm _ hkm, eLpNorm_norm _ hsub]
    _ ≤ C + eLpNorm (h - ⇑φ) q μ := by gcongr

/-- **Norming by simple functions with values in a norming subspace, `q < ∞`.** Let `Y` be a
linear subspace of `X⋆` that norms `X`, and let `q < ∞` and `q'` be Hölder conjugate. If
`h ∈ L^q(μ; X)` satisfies `‖∫ g x (h x) dμ‖ ≤ C ‖g‖_{q'}` for every integrable simple function
`g` with values in `Y`, then `‖h‖_q ≤ C`. This holds on any measure space. -/
theorem MemLp.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {q q' : ℝ≥0∞}
    [hqq : q.HolderConjugate q'] {h : α → X} (hh : MemLp h q μ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  -- Approximate `h` by a simple function `φ`, and bound `‖φ‖_q` by `C + ‖h - φ‖_q`.
  obtain ⟨φ, hφ, hφmem⟩ := hh.exists_simpleFunc_eLpNorm_sub_lt hq hε2
  have key := eLpNorm_simpleFunc_le_add_eLpNorm_sub hY hh hq hC hφmem
  calc eLpNorm h q μ = eLpNorm ((h - ⇑φ) + ⇑φ) q μ := by simp
    _ ≤ eLpNorm (h - ⇑φ) q μ + eLpNorm φ q μ := eLpNorm_add_le hqq.one_le
    _ ≤ ε / 2 + (C + ε / 2) := by
        gcongr
        exact key.trans (by gcongr)
    _ = C + ε := by rw [add_comm, add_assoc, ENNReal.add_halves]

/-- **Norming `L¹` by simple functions of essential norm at most one.** Let `Y` be a linear
subspace of `X⋆` that norms `X`. On any measure space, for `h ∈ L¹(μ; X)` and every
`r < ‖h‖₁` there is an integrable simple function `g` with values in `Y` and `‖g‖_∞ ≤ 1` such
that `r < ‖∫ g x (h x) dμ‖`. -/
theorem MemLp.exists_simpleFunc_lt_enorm_integral_apply_of_lt_eLpNorm
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {h : α → X} (hh : MemLp h 1 μ)
    {r : ℝ≥0∞} (hr : r < eLpNorm h 1 μ) :
    ∃ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) ∧ Integrable g μ ∧
      eLpNorm g ∞ μ ≤ 1 ∧ r < ‖∫ x, g x (h x) ∂μ‖ₑ := by
  by_contra! H
  -- Otherwise `‖∫ g x (h x)‖ ≤ r ‖g‖_∞` for every test `g`, so `‖h‖₁ ≤ r`.
  refine hr.not_ge (hh.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top hY (q' := ∞)
    ENNReal.one_ne_top fun g hgY hg ↦ ?_)
  set a := eLpNorm g ∞ μ
  have ha : a ≠ ∞ := (g.memLp_top μ).eLpNorm_ne_top
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hg0 : (g : α → StrongDual 𝕜 X) =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (f := (g : α → StrongDual 𝕜 X)) (p := ∞) (μ := μ)
        ENNReal.top_ne_zero).1 ha0
    have hI : ∫ x, g x (h x) ∂μ = ∫ _, (0 : 𝕜) ∂μ :=
      integral_congr_ae (hg0.mono fun x hx ↦ by simp [hx])
    simp [hI]
  -- Rescale `g` to essential norm one.
  set c : 𝕜 := ((a.toReal⁻¹ : ℝ) : 𝕜)
  have hc : ‖c‖ₑ = a⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos ha0 ha), ENNReal.ofReal_toReal ha]
  have hcg : eLpNorm ⇑(c • g) ∞ μ ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul c (g : α → StrongDual 𝕜 X), hc,
      ENNReal.inv_mul_cancel ha0 ha]
  have hint : ∫ x, (c • g) x (h x) ∂μ = c • ∫ x, g x (h x) ∂μ := by
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp)
  have key := H (c • g) (fun x ↦ Y.smul_mem c (hgY x)) (by simpa using hg.smul c) hcg
  rw [hint, eNorm_smul, hc] at key
  calc ‖∫ x, g x (h x) ∂μ‖ₑ = a * (a⁻¹ * ‖∫ x, g x (h x) ∂μ‖ₑ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 ha, one_mul]
    _ ≤ a * r := by gcongr
    _ = r * a := mul_comm _ _

/-- Testing `h` against a `Y`-valued simple function `g` on a measurable set `S` is testing `h`
against `1_S g` on the whole space. -/
private theorem enorm_setIntegral_apply_le {r : ℝ≥0∞} {h : α → X} {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g r μ)
    {S : Set α} (hS : MeasurableSet S) {g : SimpleFunc α (StrongDual 𝕜 X)} (hgY : ∀ x, g x ∈ Y)
    (hg : IntegrableOn g S μ) :
    ‖∫ x in S, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm (S.indicator g) r μ := by
  have hgS (x : α) : g.restrict S x (h x) = S.indicator (fun x ↦ g x (h x)) x := by
    rw [g.restrict_apply hS]
    by_cases hx : x ∈ S <;> simp [hx]
  calc ‖∫ x in S, g x (h x) ∂μ‖ₑ = ‖∫ x, g.restrict S x (h x) ∂μ‖ₑ := by
        simp only [hgS, integral_indicator hS]
    _ ≤ C * eLpNorm (g.restrict S) r μ := by
        refine hC _ (fun x ↦ ?_)
          (by rw [g.coe_restrict hS]; exact (integrable_indicator_iff hS).2 hg)
        rw [g.restrict_apply hS]
        by_cases hxS : x ∈ S
        · simpa [hxS] using hgY x
        · simp [hxS]
    _ = C * eLpNorm (S.indicator g) r μ := by rw [g.coe_restrict hS]

/-- Testing the truncation `1_S h'` of a representative `h'` of `h` against a `Y`-valued simple
function `g` is testing `h` against `1_S g`. -/
private theorem enorm_integral_apply_indicator_le {r : ℝ≥0∞} {h : α → X}
    (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g r μ)
    {S : Set α} (hS : MeasurableSet S) {g : SimpleFunc α (StrongDual 𝕜 X)} (hgY : ∀ x, g x ∈ Y)
    (hg : Integrable g μ) :
    ‖∫ x, g x (S.indicator (hh.mk h) x) ∂μ‖ₑ ≤ C * eLpNorm (S.indicator g) r μ := by
  calc ‖∫ x, g x (S.indicator (hh.mk h) x) ∂μ‖ₑ = ‖∫ x in S, g x (h x) ∂μ‖ₑ := by
        rw [← integral_indicator hS]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hh.ae_eq_mk] with x hx
        by_cases hxS : x ∈ S <;> simp [hxS, hx]
    _ ≤ C * eLpNorm (S.indicator g) r μ := enorm_setIntegral_apply_le hC hS hgY hg.integrableOn

/-- **Norming by simple functions with values in a norming subspace, `q = ∞`.** On a σ-finite
measure space, let `Y` be a linear subspace of `X⋆` that norms `X`. If an almost everywhere
strongly measurable `h` satisfies `‖∫ g x (h x) dμ‖ ≤ C ‖g‖₁` for every integrable simple function
`g` with values in `Y`, then `‖h‖_∞ ≤ C`. In particular `h ∈ L^∞(μ; X)` as soon as `C < ∞`. -/
theorem AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_apply_le [SigmaFinite μ]
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {h : α → X}
    (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm h ∞ μ ≤ C := by
  set h' := hh.mk h
  have hh' : StronglyMeasurable h' := hh.stronglyMeasurable_mk
  rw [eLpNorm_congr_ae hh.ae_eq_mk]
  -- Exhaust `h'` by its restrictions to the sets `{‖h'‖ ≤ N}`, which contain every point
  -- eventually.
  refine TauCeti.eLpNorm_le_of_forall_eLpNorm_indicator_le hh'.aestronglyMeasurable
    (A := fun N : ℕ ↦ {x | ‖h' x‖ ≤ N})
    (fun N ↦ measurableSet_le hh'.norm.measurable measurable_const) (fun N ↦ ?_)
    (ae_of_all _ fun x _ ↦ tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖h' x‖)
  set G := {x | ‖h' x‖ ≤ (N : ℝ)}
  have hG : MeasurableSet G := measurableSet_le hh'.norm.measurable measurable_const
  -- On each set `s` of finite measure, the case `q = 1` gives `‖1_s 1_G h'‖₁ ≤ C μ s`.
  refine eLpNorm_top_le_of_forall_eLpNorm_indicator_le (hh'.indicator hG).aestronglyMeasurable
    one_ne_zero fun s hs hμs ↦ ?_
  have hF : MeasurableSet (s ∩ G) := hs.inter hG
  have hFmem : MemLp ((s ∩ G).indicator h') 1 μ :=
    memLp_indicator_of_forall_norm_le hh'.aestronglyMeasurable hF
      ((measure_mono Set.inter_subset_left).trans_lt hμs).ne (fun _ hx ↦ hx.2) 1
  rw [Set.indicator_indicator]
  calc eLpNorm ((s ∩ G).indicator h') 1 μ ≤ C * μ (s ∩ G) := by
        -- A test function `1_{s ∩ G} g` has `L¹` norm at most `μ (s ∩ G) ‖g‖_∞`.
        refine hFmem.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top hY (q' := ∞)
          ENNReal.one_ne_top fun g hgY hg ↦
            (enorm_integral_apply_indicator_le hh hC hF hgY hg).trans ?_
        rw [mul_assoc]
        gcongr
        simpa using (eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top (f := g)
          (g.aestronglyMeasurable.indicator hF) 1).trans
            (mul_le_mul_right (eLpNorm_mono_measure (g : α → _) Measure.restrict_le_self) _)
    _ ≤ C * μ s ^ (1 / (1 : ℝ≥0∞).toReal) := by
        rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
        gcongr
        exact Set.inter_subset_left

/-- **Norming by simple functions with values in a norming subspace.** On a σ-finite measure
space, let `Y` be a linear subspace of `X⋆` that norms `X`, and let `q` and `q'` be Hölder
conjugate. If an almost everywhere strongly measurable `h` satisfies
`‖∫ g x (h x) dμ‖ ≤ C ‖g‖_{q'}` for every integrable simple function `g` with values in `Y`, then
`‖h‖_q ≤ C`.

Unlike `MemLp.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top`, `h` is not assumed to lie
in `L^q`: for `q < ∞` the bound is first proved for the truncations of `h` to the sets where it is
bounded inside a spanning set of the measure. -/
theorem AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le [SigmaFinite μ]
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {q q' : ℝ≥0∞}
    [hqq : q.HolderConjugate q'] {h : α → X} (hh : AEStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').1 rfl
    exact hh.eLpNorm_top_le_of_forall_enorm_integral_apply_le hY hC
  set h' := hh.mk h
  have hh' : StronglyMeasurable h' := hh.stronglyMeasurable_mk
  rw [eLpNorm_congr_ae hh.ae_eq_mk]
  refine Lp.eLpNorm_le_of_ae_tendsto (u := Filter.atTop)
    (f := fun N ↦ (spanningSets μ N ∩ {x | ‖h' x‖ ≤ N}).indicator h')
    (Filter.Eventually.of_forall fun N ↦ ?_)
    (fun N ↦ (hh'.indicator (measurableSet_spanningSets_inter_norm_le hh' N)).aestronglyMeasurable)
    hh'.aestronglyMeasurable
    (ae_of_all _ fun x ↦ tendsto_indicator_spanningSets_inter_norm_le h' x)
  -- Each truncation `1_S h'` lies in `L^q`, so the case `h ∈ L^q` applies to it.
  set S := spanningSets μ N ∩ {x | ‖h' x‖ ≤ N}
  have hS : MeasurableSet S := measurableSet_spanningSets_inter_norm_le hh' N
  have hmem : MemLp (S.indicator h') q μ :=
    memLp_indicator_of_forall_norm_le hh'.aestronglyMeasurable hS
      ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ N)).ne
      (fun _ hx ↦ hx.2) q
  exact hmem.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top hY (q' := q') hq
    fun g hgY hg ↦ (enorm_integral_apply_indicator_le hh hC hS hgY hg).trans
      (by gcongr; exact eLpNorm_indicator_le (⇑g) hS.nullMeasurableSet)

/-- **Norming by simple functions with values in a norming subspace, arbitrary measure.** Let `Y`
be a linear subspace of `X⋆` that norms `X`, and let `q` and `q'` be Hölder conjugate. If an
almost everywhere finitely strongly measurable `h` satisfies `‖∫ g x (h x) dμ‖ ≤ C ‖g‖_{q'}` for
every integrable simple function `g` with values in `Y`, then `‖h‖_q ≤ C`, on an arbitrary
measure space. The function `h` is not assumed to lie in `L^q`.

Finite strong measurability cannot be weakened to strong measurability: if `μ` gives infinite
measure to a measurable set with no measurable subset of finite positive measure, every integrable
function vanishes almost everywhere on it, so the indicator of that set times a nonzero vector
pairs to zero with every test function although its `L^q` norm is positive. -/
theorem AEFinStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {h : α → X} (hh : AEFinStronglyMeasurable h μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm g q' μ) :
    eLpNorm h q μ ≤ C := by
  -- `h` vanishes off a measurable set `t` on which `μ` is σ-finite, so the σ-finite case
  -- applies to `μ.restrict t`.
  obtain ⟨t, ht, hvan, hσ⟩ := hh.exists_set_sigmaFinite
  rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero ((ae_restrict_iff' ht.compl).1 hvan)]
  refine hh.aestronglyMeasurable.restrict.eLpNorm_le_of_forall_enorm_integral_apply_le hY
    (q' := q') fun g hgY hg ↦ ?_
  -- Testing `h` against `g` on `t` is testing it against `1_t g` on the whole space.
  calc ‖∫ x in t, g x (h x) ∂μ‖ₑ ≤ C * eLpNorm (t.indicator g) q' μ :=
        enorm_setIntegral_apply_le hC ht hgY hg
    _ = C * eLpNorm g q' (μ.restrict t) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (f := (g : α → StrongDual 𝕜 X))
          ht.nullMeasurableSet]

end NormingSubspace

/-- If a continuous linear functional `Λ` on `L^q'(μ)` is integration against `h` at the class of
`σ`, then `‖∫ h σ‖ ≤ ‖Λ‖ ‖σ‖_q'`. This is the hypothesis of the norming lemmas above. -/
theorem Lp.enorm_integral_mul_le_of_apply_eq {q' : ℝ≥0∞} [Fact (1 ≤ q')]
    (Λ : StrongDual 𝕜 (Lp 𝕜 q' μ)) {h σ : α → 𝕜} (hσ : MemLp σ q' μ)
    (hΛ : Λ (hσ.toLp σ) = ∫ x, h x * hσ.toLp σ x ∂μ) :
    ‖∫ x, h x * σ x ∂μ‖ₑ ≤ ‖Λ‖ₑ * eLpNorm σ q' μ :=
  calc ‖∫ x, h x * σ x ∂μ‖ₑ = ‖Λ (hσ.toLp σ)‖ₑ := by
        rw [hΛ]
        congr 1
        exact integral_congr_ae (by filter_upwards [hσ.coeFn_toLp] with x hx; rw [hx])
    _ ≤ ‖Λ‖ₑ * ‖hσ.toLp σ‖ₑ := Λ.le_opENorm _
    _ = ‖Λ‖ₑ * eLpNorm σ q' μ := by rw [Lp.eNorm_def, eLpNorm_congr_ae hσ.coeFn_toLp]

/-- Under a bound `re ⟪h, g⟫ ≤ c` on the pairings of `h ∈ L²` with the functions `g ∈ L²` of
`L^{q'}` norm at most one, every `g ∈ L²` of finite `L^{q'}` norm satisfies
`‖⟪h, g⟫‖ ≤ c ‖g‖_{q'}`: rescale `g` to norm one and rotate the pairing onto the real axis. -/
private theorem Lp.enorm_inner_le_of_forall_re_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {q' : ℝ≥0∞} (hq' : q' ≠ 0) {h : Lp E 2 μ} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ g : Lp E 2 μ, eLpNorm g q' μ ≤ 1 → RCLike.re ⟪h, g⟫_𝕜 ≤ c) (g : Lp E 2 μ)
    (hg : eLpNorm g q' μ ≠ ∞) :
    ‖⟪h, g⟫_𝕜‖ₑ ≤ ENNReal.ofReal c * eLpNorm g q' μ := by
  set a := eLpNorm g q' μ
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hg0 : g = 0 := Lp.ext ((eLpNorm_eq_zero_iff hq').1 ha0
      |>.trans (Lp.coeFn_zero E 2 μ).symm)
    simp [hg0]
  set z := ⟪h, g⟫_𝕜
  rcases eq_or_ne z 0 with hz0 | hz0
  · simp [hz0]
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 hg
  have : 0 < ‖z‖ := norm_pos_iff.2 hz0
  -- The rescaled and rotated test function `k • g` has norm one and pairing `‖z‖ / ‖g‖_{q'}`.
  set k : 𝕜 := ((a.toReal⁻¹ * ‖z‖⁻¹ : ℝ) : 𝕜) * (starRingEnd 𝕜) z
  have hk : ‖k‖ = a.toReal⁻¹ := by
    rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_conj, abs_of_pos (by positivity)]
    field_simp
  have hkg : eLpNorm (k • g) q' μ ≤ 1 := by
    have ha : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal hg
    rw [eLpNorm_congr_ae (Lp.coeFn_smul k g), eLpNorm_const_smul, ← ofReal_norm, hk]
    calc ENNReal.ofReal a.toReal⁻¹ * a = ENNReal.ofReal a.toReal⁻¹ * ENNReal.ofReal a.toReal := by
          rw [ha]
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hapos.ne', ENNReal.ofReal_one]
      _ ≤ 1 := le_rfl
  have hre : RCLike.re ⟪h, k • g⟫_𝕜 = ‖z‖ / a.toReal := by
    rw [inner_smul_right, mul_assoc, RCLike.conj_mul, RCLike.re_ofReal_mul]
    norm_cast
    field_simp
  have hle : ‖z‖ ≤ c * a.toReal := by
    have := H _ hkg
    rw [hre, div_le_iff₀ hapos] at this
    exact this
  calc ‖z‖ₑ = ENNReal.ofReal ‖z‖ := (ofReal_norm z).symm
    _ ≤ ENNReal.ofReal (c * a.toReal) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal c * a := by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hg]

/-- Under the bound of `Lp.enorm_inner_le_of_forall_re_inner_le`, every bounded `g` vanishing off
a set of finite measure satisfies `‖∫ ⟪h, g⟫‖ ≤ c ‖g‖_{q'}`: such a `g` is square integrable, and
the integral is its pairing with `h` in `L²`. -/
private theorem Lp.enorm_integral_inner_le_of_forall_re_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {q' : ℝ≥0∞} (hq' : q' ≠ 0) {h : Lp E 2 μ}
    {c : ℝ} (hc : 0 ≤ c) (H : ∀ g : Lp E 2 μ, eLpNorm g q' μ ≤ 1 → RCLike.re ⟪h, g⟫_𝕜 ≤ c)
    {g : α → E} {s : Set α} (hs : μ s ≠ ∞) (hgs : ∀ x, x ∉ s → g x = 0) (hg : MemLp g ∞ μ) :
    ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ‖ₑ ≤ ENNReal.ofReal c * eLpNorm g q' μ := by
  have hg2 : MemLp g 2 μ := hg.mono_exponent_of_measure_support_ne_top hgs hs le_top
  have hnorm : eLpNorm (hg2.toLp g) q' μ = eLpNorm g q' μ := eLpNorm_congr_ae hg2.coeFn_toLp
  rw [← L2.inner_toLp h hg2, ← hnorm]
  exact Lp.enorm_inner_le_of_forall_re_inner_le hq' hc H _
    (hnorm ▸ (hg.mono_exponent_of_measure_support_ne_top hgs hs le_top).eLpNorm_ne_top)

/-- **Norming `Lᵠ` norms by square-integrable functions.** Let `q` and `q'` be Hölder conjugate,
`1 ≤ q ≤ ∞`. For every `h ∈ L²`, the `L^q` norm of `h`, finite or not, is the supremum of
`re ⟪h, g⟫` over the functions `g ∈ L²` in the unit ball of `L^{q'}`: below every `c` with
`c < ‖h‖_q` there is such a `g` with `c < re ⟪h, g⟫`. The converse bound
`re ⟪h, g⟫ ≤ ‖h‖_q ‖g‖_{q'}` is Hölder's inequality (`TauCeti.enorm_integral_inner_le`). -/
theorem Lp.exists_eLpNorm_le_one_and_lt_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q'] (h : Lp E 2 μ) {c : ℝ}
    (hc : ENNReal.ofReal c < eLpNorm h q μ) :
    ∃ g : Lp E 2 μ, eLpNorm g q' μ ≤ 1 ∧ c < RCLike.re ⟪h, g⟫_𝕜 := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact ⟨0, (eLpNorm_eq_zero_of_ae_zero (Lp.coeFn_zero _ _ _)).trans_le zero_le_one,
      by simpa using hc0⟩
  by_contra! H
  refine hc.not_ge ?_
  -- `h` vanishes off a measurable set `t` on which `μ` is σ-finite: argue on `μ|_t`.
  have hfin := MemLp.aefinStronglyMeasurable (Lp.memLp h) ENNReal.ofNat_ne_top
  have ht : MeasurableSet hfin.sigmaFiniteSet := hfin.measurableSet
  have := hfin.sigmaFinite_restrict
  rw [← eLpNorm_congr_ae (indicator_ae_eq_of_restrict_compl_ae_eq_zero ht hfin.ae_eq_zero_compl),
    eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]
  -- Test functions for `μ|_t`, extended by zero, are test functions for `μ`.
  have hC : ∀ (g : α → E) (s : Set α), μ.restrict hfin.sigmaFiniteSet s ≠ ∞ →
      (∀ x, x ∉ s → g x = 0) → MemLp g ∞ (μ.restrict hfin.sigmaFiniteSet) →
      ‖∫ x, ⟪h x, g x⟫_𝕜 ∂μ.restrict hfin.sigmaFiniteSet‖ₑ ≤
        ENNReal.ofReal c * eLpNorm g q' (μ.restrict hfin.sigmaFiniteSet) := by
    intro g s hs hgs hg
    have hint : ∫ x, ⟪h x, hfin.sigmaFiniteSet.indicator g x⟫_𝕜 ∂μ =
        ∫ x in hfin.sigmaFiniteSet, ⟪h x, g x⟫_𝕜 ∂μ := by
      rw [← integral_indicator ht]
      congr 1 with x
      by_cases hx : x ∈ hfin.sigmaFiniteSet <;> simp [hx]
    rw [← hint, ← eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]
    refine Lp.enorm_integral_inner_le_of_forall_re_inner_le hqq.symm.ne_zero hc0 H
      (s := s ∩ hfin.sigmaFiniteSet) (by rwa [Measure.restrict_apply' ht] at hs) (fun x hx ↦ ?_)
      ((memLp_indicator_iff_restrict ht.nullMeasurableSet).2 hg)
    by_cases hxt : x ∈ hfin.sigmaFiniteSet
    · rw [Set.indicator_of_mem hxt]
      exact hgs x fun hxs ↦ hx ⟨hxs, hxt⟩
    · exact Set.indicator_of_notMem hxt _
  exact (Lp.aestronglyMeasurable h).restrict.eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := 𝕜) hC

end MeasureTheory

namespace TopologicalSpace.IsSeparable

variable {X 𝕜 E : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Countable norming families.** Let `q` and `q'` be Hölder conjugate. For every separable set
`S` of square-integrable functions there is a sequence `gₙ` of square-integrable functions in the
unit ball of `L^{q'}` which norms every element of `S` in `L^q`:

`‖h‖_q = supₙ re ⟪h, gₙ⟫` for every `h ∈ S`,

whether `‖h‖_q` is finite or not. -/
theorem exists_seq_eLpNorm_eq_iSup_ofReal_re_inner {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    {S : Set (Lp E 2 μ)} (hS : IsSeparable S) :
    ∃ g : ℕ → Lp E 2 μ, (∀ n, eLpNorm (g n) q' μ ≤ 1) ∧
      ∀ h ∈ S, eLpNorm h q μ = ⨆ n, ENNReal.ofReal (RCLike.re ⟪h, g n⟫_𝕜) := by
  have := hS.separableSpace
  set Γ := {g : Lp E 2 μ // eLpNorm g q' μ ≤ 1}
  -- A countable set `D` of test functions realizes the supremum over all of `Γ` on `S`.
  obtain ⟨D, hDc, hD⟩ := TauCeti.exists_countable_iSup_eq_of_continuous
    (f := fun (γ : Γ) (h : S) ↦ ENNReal.ofReal (RCLike.re ⟪(h : Lp E 2 μ), (γ : Lp E 2 μ)⟫_𝕜))
    fun γ ↦ ENNReal.continuous_ofReal.comp
      (RCLike.continuous_re.comp (continuous_subtypeVal.inner continuous_const))
  obtain ⟨g, hg⟩ := ((hDc.image Subtype.val).insert 0).exists_eq_range (Set.insert_nonempty _ _)
  have hgΓ : ∀ n, eLpNorm (g n) q' μ ≤ 1 := by
    intro n
    have hn : g n ∈ insert 0 (Subtype.val '' D) := hg ▸ Set.mem_range_self n
    rcases hn with hn | ⟨γ, -, hγ⟩
    · exact hn ▸ (eLpNorm_eq_zero_of_ae_zero (Lp.coeFn_zero _ _ _)).trans_le zero_le_one
    · exact hγ ▸ γ.property
  refine ⟨g, hgΓ, fun h hh ↦ le_antisymm ?_ (iSup_le fun n ↦ ?_)⟩
  · calc eLpNorm h q μ ≤ ⨆ γ : Γ, ENNReal.ofReal (RCLike.re ⟪h, (γ : Lp E 2 μ)⟫_𝕜) := by
          -- Below `‖h‖_q`, the pairing with some test function is larger.
          refine le_of_forall_lt fun b hb ↦ ?_
          obtain ⟨γ, hγ, hbγ⟩ := Lp.exists_eLpNorm_le_one_and_lt_re_inner (𝕜 := 𝕜) (q' := q') h
            (c := b.toReal) (by rwa [ENNReal.ofReal_toReal hb.ne_top])
          exact lt_iSup_iff.2 ⟨⟨γ, hγ⟩, (ENNReal.ofReal_toReal hb.ne_top).symm.trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hbγ)⟩
      _ = ⨆ γ ∈ D, ENNReal.ofReal (RCLike.re ⟪h, (γ : Lp E 2 μ)⟫_𝕜) := hD ⟨h, hh⟩
      _ ≤ ⨆ n, ENNReal.ofReal (RCLike.re ⟪h, g n⟫_𝕜) := by
          refine iSup₂_le fun γ hγ ↦ ?_
          obtain ⟨n, hn⟩ : (γ : Lp E 2 μ) ∈ Set.range g :=
            hg ▸ Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hγ)
          exact le_iSup_of_le n (by rw [hn])
  · -- Hölder's inequality bounds each pairing.
    calc ENNReal.ofReal (RCLike.re ⟪h, g n⟫_𝕜) ≤ ‖⟪h, g n⟫_𝕜‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (RCLike.re_le_norm _)
      _ ≤ eLpNorm h q μ * eLpNorm (g n) q' μ := by
          rw [L2.inner_def]
          exact TauCeti.enorm_integral_inner_le
      _ ≤ eLpNorm h q μ := mul_le_of_le_one_right' (hgΓ n)

end TopologicalSpace.IsSeparable

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}

section toDual

variable {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [q.HolderConjugate q']

variable (𝕜 μ q q') in
/-- On a σ-finite measure space, for Hölder conjugate exponents `q` and `q'`, the integral pairing
`g ↦ (f ↦ ∫ g f dμ)` is a linear isometry from `L^q(μ)` to the continuous dual of `L^q'(μ)`:
integration against `g` is a continuous linear functional on `L^q'(μ)` of norm `‖g‖_q`. -/
noncomputable def toDual [SigmaFinite μ] : Lp 𝕜 q μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q' μ) where
  toLinearMap := ((ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q q' :
    Lp 𝕜 q μ →ₗ[𝕜] StrongDual 𝕜 (Lp 𝕜 q' μ))
  norm_map' g := by
    set Λ := (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q q' g
    -- Both norms are the real parts of the extended norms, so it suffices to compare those.
    rw [ContinuousLinearMap.coe_coe, ← toReal_eNorm, ← toReal_eNorm]
    congr 1
    -- Hölder's inequality gives `‖Λ‖ ≤ ‖g‖_q`; testing `Λ` on simple functions gives the converse.
    refine le_antisymm (Λ.opENorm_le_bound fun f => ?_) ?_
    · rw [ContinuousLinearMap.lpPairing_mul_eq_integral, Lp.eNorm_def, Lp.eNorm_def]
      exact TauCeti.enorm_integral_mul_le
    · rw [Lp.eNorm_def]
      exact (Lp.memLp g).eLpNorm_le_of_forall_enorm_integral_mul_le fun σ hσ =>
        enorm_integral_mul_le_of_apply_eq Λ hσ
          (ContinuousLinearMap.lpPairing_mul_eq_integral g _)

@[simp]
theorem toDual_apply [SigmaFinite μ] (g : Lp 𝕜 q μ) (f : Lp 𝕜 q' μ) :
    toDual 𝕜 μ q q' g f = ∫ x, g x * f x ∂μ := by
  rw [toDual, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.lpPairing_mul_eq_integral]

/-- Pairing `g ∈ L^q(μ)` with the indicator function of a set `s` of finite measure, scaled by
`c`, gives `c` times the integral of `g` over `s`. -/
-- High priority, so that `simp` uses this lemma before unfolding the pairing by `toDual_apply`.
@[simp high]
theorem toDual_indicatorConstLp [SigmaFinite μ] (g : Lp 𝕜 q μ) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : 𝕜) :
    toDual 𝕜 μ q q' g (indicatorConstLp q' hs hμs c) = (∫ x in s, g x ∂μ) * c := by
  rw [toDual_apply, ← integral_mul_const, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := q') (hs := hs) (hμs := hμs) (c := c)] with x hx
  by_cases hxs : x ∈ s <;> simp [hx, hxs]

end toDual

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

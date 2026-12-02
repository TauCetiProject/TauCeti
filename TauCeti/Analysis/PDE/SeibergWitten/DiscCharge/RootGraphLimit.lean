/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.SliceMeasure
public import TauCeti.Analysis.Polynomial.ContinuityOfRoots.RootGraph
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Holder

/-!
# The limit of the normalized slices is the root multigraph with its multiplicities

In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic curves, the fields are read
in a tube `E × ℂ` about a curve, with base coordinate `z` and dilated normal coordinate `w`. Over
each base point the normal slice of the cutoff current is a signed measure `F (z, ·) dλ / 2π` on
the closed disc of radius `R`, where `F (z, ·)` is the slice density of the normal disc over `z`
(`TauCeti.SeibergWitten.sliceDensity`). Its moments define a Newton polynomial `P_z` of degree
`m`, and the candidate position of the limiting curve is the root graph of these polynomials.
This file identifies the limit of the normalized slices integrated over the base, tested against
functions on the tube: it is the integral over the base of the counting measures of the roots of
the limiting polynomials, that is, integration over the root multigraph with the multiplicities of
the roots.

**One slice.** The compact moment lemma
(`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`) compares a slice with
the counting measure of the roots of its Newton polynomial against `1`-Lipschitz functions bounded
by `1`. A comparison within `ε` against such functions is one within `ε K` against `K`-Lipschitz
functions bounded by `K`
(`TauCeti.SeibergWitten.abs_inv_mul_setIntegral_mul_sub_sum_map_le_mul`).

**Uniform convergence of the slices.** Let `F i` be densities along a filter, with slices of mass
`m` over a compact set `s` of base points, whose negative masses and Newton variances tend to zero
uniformly over `s`, and whose Newton coefficients converge uniformly on `s` to those of monic
polynomials `q z` of degree `m` with continuous coefficients. Then the slices converge to the
counting measures of the roots of `q z`, counted with multiplicity, in the bounded-Lipschitz
distance and uniformly over `s`
(`TauCeti.SeibergWitten.eventually_forall_abs_inv_mul_setIntegral_mul_sub_sum_map_roots_le`). The
slices are close to the counting measures of the roots of their own Newton polynomials by the
compact moment lemma, and these roots are matched with the roots of `q z` within a uniform
distance by the continuity of roots (`Polynomial.eventually_forall_rel_roots_norm_sub_lt`).

**The normalized current.** Let `ψ` be a test function on the tube which over each base point `z`
is supported in the closed disc of radius `R`, `K z`-Lipschitz and bounded by `K z`, for an
integrable weight `K` vanishing off `s`, such as `ψ (z, w) = φ z g w` for a `1`-Lipschitz `g`
bounded by `1` and supported in the disc. Integrating the slice comparison over the base by
Fubini's theorem,

`(2π)⁻¹ ∫ ψ F i d(μ × λ) → ∫ ∑_{V ∈ roots (q z)} ψ (z, V) dμ(z)`

(`TauCeti.SeibergWitten.tendsto_inv_mul_integral_mul_integral_sum_map_roots`), and the limit
integrand is integrable (`TauCeti.SeibergWitten.integrable_sum_map_roots`). For a product
`ψ (z, w) = φ z g w` the limit is `∫ φ(z) ∑_{V ∈ roots (q z)} g V dμ(z)`. So, tested against such
functions, the limit of the normalized slices integrated over the base is integration over the
root multigraph `{(z, V) | z ∈ s, V a root of q z}`, each branch counted with the multiplicity of
its root: the limit is determined by the polynomials `q z`, and not only supported on their root
graph.

The smallness of the negative mass and of the Newton variance and the uniform convergence of the
Newton coefficients are inputs that the coupled equations have to supply, as in
`TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.TubeSupport`, where the same hypotheses, together
with the off-zero bound and the winding of the field around its zeros, make the zero sets of the
fields converge to the root graph of `q`.

## Main results

* `TauCeti.SeibergWitten.abs_inv_mul_setIntegral_mul_sub_sum_map_le_mul`: a bounded-Lipschitz
  comparison of a slice with a counting measure, tested against a `K`-Lipschitz function bounded
  by `K`.
* `TauCeti.SeibergWitten.eventually_forall_abs_inv_mul_setIntegral_mul_sub_sum_map_roots_le`: the
  slices converge to the counting measures of the roots of the limiting polynomials, uniformly
  over the base.
* `TauCeti.SeibergWitten.tendsto_inv_mul_integral_mul_integral_sum_map_roots`: the normalized
  current, tested on the tube, converges to integration over the root multigraph.
* `TauCeti.SeibergWitten.integrable_sum_map_roots`: integrability of the limit integrand.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Polynomial Set Topology
open scoped NNReal Real

namespace TauCeti.SeibergWitten

/-! ### One slice -/

/-- **A bounded-Lipschitz comparison tested with a weight.** Let the normalized slice
`f dλ / 2π` on the closed disc of radius `R` be within `ε` of the counting measure of a multiset
`S`, against every `1`-Lipschitz function bounded by `1`. Then against a `K`-Lipschitz function
`g` bounded by `K` it is within `ε K`. -/
theorem abs_inv_mul_setIntegral_mul_sub_sum_map_le_mul {f : ℂ → ℝ} {R ε : ℝ} {S : Multiset ℂ}
    (hS : ∀ g : ℂ → ℝ, LipschitzWith 1 g → (∀ w, |g w| ≤ 1) →
      |(2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * g w) - (S.map g).sum| ≤ ε)
    {g : ℂ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hgK : ∀ w, |g w| ≤ K) :
    |(2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * g w) - (S.map g).sum| ≤ ε * K := by
  rcases eq_or_ne K 0 with rfl | hK
  · -- A function bounded by `0` vanishes.
    have hg₀ : g = 0 := funext fun w ↦ abs_nonpos_iff.1 (by simpa using hgK w)
    simp [hg₀]
  have hK₀ : (0 : ℝ) < K := by positivity
  -- Apply the comparison to `g / K`, which is `1`-Lipschitz and bounded by `1`.
  have h := hS (fun w ↦ (K : ℝ)⁻¹ * g w)
    (LipschitzWith.of_dist_le_mul fun w w' ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_inv, abs_of_pos hK₀, NNReal.coe_one, one_mul,
        inv_mul_le_iff₀ hK₀, ← Real.dist_eq]
      exact hg.dist_le_mul w w')
    fun w ↦ by
      rw [abs_mul, abs_inv, abs_of_pos hK₀, inv_mul_le_iff₀ hK₀, mul_one]
      exact hgK w
  have hscale : (2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * ((K : ℝ)⁻¹ * g w)) -
      (S.map fun w ↦ (K : ℝ)⁻¹ * g w).sum =
        (K : ℝ)⁻¹ * ((2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * g w) - (S.map g).sum) := by
    simp_rw [mul_left_comm (f _), integral_const_mul, Multiset.sum_map_mul_left]
    ring
  rw [hscale, abs_mul, abs_inv, abs_of_pos hK₀, inv_mul_le_iff₀ hK₀] at h
  linarith

/-! ### Uniform convergence of the slices -/

/-- **The slices converge to the counting measures of the limiting roots.** Along a filter `l`,
let `F i z` be densities on `ℂ`, indexed by base points `z` of a compact set `s`, whose normalized
slices `F i z dλ / 2π` on the closed disc of radius `R` eventually have mass `m` over every point
of `s`, with negative masses and Newton variances tending to zero uniformly over `s`. Suppose that
the coefficients of their Newton polynomials of degree `m` converge uniformly on `s` to those of
monic polynomials `q z` of degree `m` with coefficients continuous on `s`. Then for every `η > 0`,
eventually over every point `z` of `s` the slice is within `η` of the counting measure of the
roots of `q z`, counted with multiplicity, against every `1`-Lipschitz function bounded by `1`. -/
theorem eventually_forall_abs_inv_mul_setIntegral_mul_sub_sum_map_roots_le {ι X : Type*}
    [TopologicalSpace X] {l : Filter ι} {F : ι → X → ℂ → ℝ} {m : ℕ} {R : ℝ} {s : Set X}
    {q : X → ℂ[X]} (hs : IsCompact s) (hq : ∀ z ∈ s, (q z).Monic ∧ (q z).natDegree = m)
    (hqc : ∀ k < m, ContinuousOn (fun z ↦ (q z).coeff k) s)
    (hf : ∀ᶠ i in l, ∀ z ∈ s, IntegrableOn (F i z) (closedBall 0 R))
    (hmass : ∀ᶠ i in l, ∀ z ∈ s,
      (posSliceMeasure (F i z) R).real univ - (negSliceMeasure (F i z) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s, (negSliceMeasure (F i z) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (F i z) R - ∫ w, w ^ k ∂negSliceMeasure (F i z) R)
          m).eval w‖ ^ 2 ∂posSliceMeasure (F i z) R ≤ δ)
    (hpq : ∀ j < m, TendstoUniformlyOn (fun i z ↦ (newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (F i z) R - ∫ w, w ^ k ∂negSliceMeasure (F i z) R) m).coeff j)
      (fun z ↦ (q z).coeff j) l s)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ z ∈ s, ∀ g : ℂ → ℝ, LipschitzWith 1 g → (∀ w, |g w| ≤ 1) →
      |(2 * π)⁻¹ * (∫ w in closedBall 0 R, F i z w * g w) - ((q z).roots.map g).sum| ≤ η := by
  -- The slices are `η / 2`-close to the counting measures of the roots of their own Newton
  -- polynomials, and these roots are matched with those of `q z` within `d`, with `m d < η / 2`.
  obtain ⟨δ, hδ, hmoment⟩ := exists_forall_abs_setIntegral_mul_sub_sum_roots_le m R (half_pos hη)
  set d : ℝ := η / (2 * (m + 1)) with hd
  have hd₀ : 0 < d := by positivity
  have hmd : m * d < η / 2 := by
    rw [hd, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  filter_upwards [hf, hmass, hneg δ hδ, hvar δ hδ,
    eventually_forall_rel_roots_norm_sub_lt hs hq
      (Eventually.of_forall fun _ _ _ ↦
        ⟨monic_newtonPolynomial _ _, natDegree_newtonPolynomial _ _⟩)
      hqc hpq hd₀] with i hfi hmassi hnegi hvari hrel z hz g hg hg₁
  have h₁ := hmoment _ (hfi z hz) (hmassi z hz) (hnegi z hz) (hvari z hz) g hg hg₁
  -- Over `ℂ` the monic polynomial `q z` of degree `m` has exactly `m` roots.
  have hcard : Multiset.card (q z).roots = m := by
    rw [← (IsAlgClosed.splits (q z)).natDegree_eq_card_roots, (hq z hz).2]
  have h₂ := Multiset.Rel.norm_sum_map_sub_sum_map_le hg
    ((hrel z hz).mono fun a _ b _ hab ↦ (dist_eq_norm a b).trans_le hab.le)
  rw [hcard, NNReal.coe_one, one_mul, Real.norm_eq_abs] at h₂
  calc |(2 * π)⁻¹ * (∫ w in closedBall 0 R, F i z w * g w) - ((q z).roots.map g).sum|
      ≤ |(2 * π)⁻¹ * (∫ w in closedBall 0 R, F i z w * g w) - ((newtonPolynomial (fun k ↦
          ∫ w, w ^ k ∂posSliceMeasure (F i z) R - ∫ w, w ^ k ∂negSliceMeasure (F i z) R)
            m).roots.map g).sum| +
        |((q z).roots.map g).sum - ((newtonPolynomial (fun k ↦
          ∫ w, w ^ k ∂posSliceMeasure (F i z) R - ∫ w, w ^ k ∂negSliceMeasure (F i z) R)
            m).roots.map g).sum| := by
        rw [abs_sub_comm (((q z).roots.map g).sum)]
        exact abs_sub_le _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add h₁ (h₂.trans hmd.le)
    _ = η := add_halves η

/-! ### The normalized current on the tube -/

/-- The tested slice over `z` of a density on the tube equals the normalized slice tested on the
closed disc of radius `R`, when the test function is supported in that disc over `z`. -/
private theorem integral_mul_eq_setIntegral_mul {E : Type*} {F ψ : E × ℂ → ℝ} {R : ℝ}
    (hψR : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, ψ (z, w) = 0) (z : E) :
    ∫ w, ψ (z, w) * F (z, w) = ∫ w in closedBall 0 R, F (z, w) * ψ (z, w) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by simp [hψR z w hw]]
  simp_rw [mul_comm]

/-- **The tested slices converge with a weight.** Under the hypotheses of
`TauCeti.SeibergWitten.eventually_forall_abs_inv_mul_setIntegral_mul_sub_sum_map_roots_le` for
the slices `F i (z, ·)`, let `ψ` be a test function on the tube which over each base point `z` is
supported in the closed disc of radius `R`, `K z`-Lipschitz and bounded by `K z`, with `K`
vanishing off `s`. Then for every `η > 0`, eventually at every base point `z` the tested slice
`(2π)⁻¹ ∫ ψ (z, w) F i (z, w) dw` is within `η K z` of `∑_{V ∈ roots (q z)} ψ (z, V)`. -/
private theorem eventually_forall_abs_inv_mul_integral_mul_sub_sum_map_roots_le {ι E : Type*}
    [TopologicalSpace E] {l : Filter ι} {F : ι → E × ℂ → ℝ} {m : ℕ} {R : ℝ} {s : Set E}
    {q : E → ℂ[X]} {ψ : E × ℂ → ℝ} {K : E → ℝ≥0}
    (hs : IsCompact s) (hq : ∀ z ∈ s, (q z).Monic ∧ (q z).natDegree = m)
    (hqc : ∀ k < m, ContinuousOn (fun z ↦ (q z).coeff k) s)
    (hf : ∀ᶠ i in l, ∀ z ∈ s, IntegrableOn (fun w ↦ F i (z, w)) (closedBall 0 R))
    (hmass : ∀ᶠ i in l, ∀ z ∈ s, (posSliceMeasure (fun w ↦ F i (z, w)) R).real univ -
      (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s,
      (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
        ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (fun w ↦ F i (z, w)) R ≤ δ)
    (hpq : ∀ j < m, TendstoUniformlyOn (fun i z ↦ (newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
        ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).coeff j)
      (fun z ↦ (q z).coeff j) l s)
    (hψ : ∀ z, LipschitzWith (K z) fun w ↦ ψ (z, w)) (hψK : ∀ z w, |ψ (z, w)| ≤ K z)
    (hKs : ∀ z ∉ s, K z = 0) (hψR : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, ψ (z, w) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ z, |(2 * π)⁻¹ * (∫ w, ψ (z, w) * F i (z, w)) -
      ((q z).roots.map fun w ↦ ψ (z, w)).sum| ≤ η * K z := by
  filter_upwards [eventually_forall_abs_inv_mul_setIntegral_mul_sub_sum_map_roots_le
    (F := fun i z w ↦ F i (z, w)) hs hq hqc hf hmass hneg hvar hpq hη] with i hi z
  by_cases hz : z ∈ s
  · rw [integral_mul_eq_setIntegral_mul hψR z]
    exact abs_inv_mul_setIntegral_mul_sub_sum_map_le_mul (hi z hz) (hψ z) (hψK z)
  · -- Off `s` the test function vanishes over `z`.
    have hψ₀ : ∀ w, ψ (z, w) = 0 := fun w ↦ abs_nonpos_iff.1 (by simpa [hKs z hz] using hψK z w)
    simp [hψ₀, hKs z hz]

section Tube

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

/-- **Integrability of the root-graph integrand.** Under the hypotheses of
`TauCeti.SeibergWitten.tendsto_inv_mul_integral_mul_integral_sum_map_roots`, the sum
`∑_{V ∈ roots (q z)} ψ (z, V)` of the test function over the roots of the limiting polynomials,
counted with multiplicity, is integrable over the base. It is a limit of the tested slices, which
are measurable by Fubini's theorem, and it is bounded by `m K z`. -/
theorem integrable_sum_map_roots {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → E × ℂ → ℝ}
    {m : ℕ} {R : ℝ} {s : Set E} {q : E → ℂ[X]} {ψ : E × ℂ → ℝ} {K : E → ℝ≥0}
    (hs : IsCompact s) (hq : ∀ z ∈ s, (q z).Monic ∧ (q z).natDegree = m)
    (hqc : ∀ k < m, ContinuousOn (fun z ↦ (q z).coeff k) s)
    (hf : ∀ᶠ i in l, ∀ z ∈ s, IntegrableOn (fun w ↦ F i (z, w)) (closedBall 0 R))
    (hmass : ∀ᶠ i in l, ∀ z ∈ s, (posSliceMeasure (fun w ↦ F i (z, w)) R).real univ -
      (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s,
      (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
        ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (fun w ↦ F i (z, w)) R ≤ δ)
    (hpq : ∀ j < m, TendstoUniformlyOn (fun i z ↦ (newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
        ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).coeff j)
      (fun z ↦ (q z).coeff j) l s)
    (hψ : ∀ z, LipschitzWith (K z) fun w ↦ ψ (z, w)) (hψK : ∀ z w, |ψ (z, w)| ≤ K z)
    (hKs : ∀ z ∉ s, K z = 0) (hψR : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, ψ (z, w) = 0)
    (hK : Integrable (fun z ↦ (K z : ℝ)) μ)
    (hFi : ∀ᶠ i in l, Integrable (fun p ↦ ψ p * F i p) (μ.prod volume)) :
    Integrable (fun z ↦ ((q z).roots.map fun w ↦ ψ (z, w)).sum) μ := by
  set G : ι → E → ℝ := fun i z ↦ (2 * π)⁻¹ * ∫ w, ψ (z, w) * F i (z, w)
  set L : E → ℝ := fun z ↦ ((q z).roots.map fun w ↦ ψ (z, w)).sum
  -- Choose `i n` with `|G (i n) - L| ≤ K / (n + 1)` and `G (i n)` measurable.
  have hex (n : ℕ) : ∃ i, AEStronglyMeasurable (G i) μ ∧
      ∀ z, |G i z - L z| ≤ (1 / (n + 1 : ℝ)) * K z :=
    ((hFi.and (eventually_forall_abs_inv_mul_integral_mul_sub_sum_map_roots_le hs hq hqc hf hmass
      hneg hvar hpq hψ hψK hKs hψR (by positivity : (0 : ℝ) < 1 / (n + 1)))).mono
        fun i hi ↦ ⟨(hi.1.integral_prod_left.const_mul _).aestronglyMeasurable, hi.2⟩).exists
  choose i hiG hiL using hex
  have hL : AEStronglyMeasurable L μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hiG (ae_of_all _ fun z ↦ ?_)
    -- `|G (i n) z - L z| ≤ K z / (n + 1) → 0`.
    have hlim : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * K z) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (K z : ℝ)
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (Real.norm_eq_abs _).trans_le (hiL n z)) hlim)
  -- The integrand is bounded by `m K z`.
  refine (hK.const_mul m).mono' hL (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ s
  · have hcard : Multiset.card (q z).roots = m := by
      rw [← (IsAlgClosed.splits (q z)).natDegree_eq_card_roots, (hq z hz).2]
    calc ‖L z‖ = |((q z).roots.map fun w ↦ ψ (z, w)).sum| := Real.norm_eq_abs _
      _ ≤ (((q z).roots.map fun w ↦ ψ (z, w)).map abs).sum := Multiset.abs_sum_le_sum_abs
      _ ≤ ((q z).roots.map fun _ ↦ (K z : ℝ)).sum := by
          rw [Multiset.map_map]
          exact Multiset.sum_map_le_sum_map _ _ fun w _ ↦ hψK z w
      _ = m * K z := by simp [hcard]
  · have hψ₀ : ∀ w, ψ (z, w) = 0 := fun w ↦ abs_nonpos_iff.1 (by simpa [hKs z hz] using hψK z w)
    simp [L, hψ₀, hKs z hz]

/-- **The normalized current converges to the root multigraph.** Along a filter `l`, let `F i`
be densities on the tube `E × ℂ` whose normalized slices `F i (z, ·) dλ / 2π` on the closed disc
of radius `R` eventually have mass `m` over every base point of a compact set `s`, with negative
masses and Newton variances tending to zero uniformly over `s`. Suppose that the coefficients of
their Newton polynomials of degree `m` converge uniformly on `s` to those of monic polynomials
`q z` of degree `m` with coefficients continuous on `s`. Let `ψ` be a test function on the tube
which over each base point `z` is supported in the closed disc of radius `R`, `K z`-Lipschitz and
bounded by `K z`, for an integrable weight `K` vanishing off `s`, and suppose that `ψ F i` is
eventually integrable. Then the pairings of the normalized currents with `ψ` converge to the
integral over the base of the sums of `ψ` over the roots of `q z`, counted with multiplicity:

`(2π)⁻¹ ∫ ψ F i d(μ × λ) → ∫ ∑_{V ∈ roots (q z)} ψ (z, V) dμ(z)`. -/
theorem tendsto_inv_mul_integral_mul_integral_sum_map_roots [SFinite μ] {ι : Type*}
    {l : Filter ι} {F : ι → E × ℂ → ℝ} {m : ℕ} {R : ℝ} {s : Set E} {q : E → ℂ[X]} {ψ : E × ℂ → ℝ}
    {K : E → ℝ≥0}
    (hs : IsCompact s) (hq : ∀ z ∈ s, (q z).Monic ∧ (q z).natDegree = m)
    (hqc : ∀ k < m, ContinuousOn (fun z ↦ (q z).coeff k) s)
    (hf : ∀ᶠ i in l, ∀ z ∈ s, IntegrableOn (fun w ↦ F i (z, w)) (closedBall 0 R))
    (hmass : ∀ᶠ i in l, ∀ z ∈ s, (posSliceMeasure (fun w ↦ F i (z, w)) R).real univ -
      (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s,
      (negSliceMeasure (fun w ↦ F i (z, w)) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
        ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (fun w ↦ F i (z, w)) R ≤ δ)
    (hpq : ∀ j < m, TendstoUniformlyOn (fun i z ↦ (newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (fun w ↦ F i (z, w)) R -
        ∫ w, w ^ k ∂negSliceMeasure (fun w ↦ F i (z, w)) R) m).coeff j)
      (fun z ↦ (q z).coeff j) l s)
    (hψ : ∀ z, LipschitzWith (K z) fun w ↦ ψ (z, w)) (hψK : ∀ z w, |ψ (z, w)| ≤ K z)
    (hKs : ∀ z ∉ s, K z = 0) (hψR : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, ψ (z, w) = 0)
    (hK : Integrable (fun z ↦ (K z : ℝ)) μ)
    (hFi : ∀ᶠ i in l, Integrable (fun p ↦ ψ p * F i p) (μ.prod volume)) :
    Tendsto (fun i ↦ (2 * π)⁻¹ * ∫ p, ψ p * F i p ∂μ.prod volume) l
      (𝓝 (∫ z, ((q z).roots.map fun w ↦ ψ (z, w)).sum ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hL := integrable_sum_map_roots hs hq hqc hf hmass hneg hvar hpq hψ hψK hKs hψR hK hFi
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Test the slices with accuracy `η = ε / (2 (∫ K + 1))`, so that `η ∫ K < ε`.
  have hK₀ : 0 ≤ ∫ z, (K z : ℝ) ∂μ := integral_nonneg fun z ↦ (K z).coe_nonneg
  set η : ℝ := ε / (2 * (∫ z, (K z : ℝ) ∂μ + 1)) with hη
  have hη₀ : 0 < η := by positivity
  have hηK : η * ∫ z, (K z : ℝ) ∂μ < ε := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hFi, eventually_forall_abs_inv_mul_integral_mul_sub_sum_map_roots_le hs hq hqc hf
    hmass hneg hvar hpq hψ hψK hKs hψR hη₀] with i hFi hi
  -- By Fubini's theorem the pairing is the integral of the tested slices over the base.
  have hG := hFi.integral_prod_left.const_mul (2 * π)⁻¹
  rw [integral_prod _ hFi, ← integral_const_mul, Real.dist_eq, ← integral_sub hG hL]
  calc |∫ z, ((2 * π)⁻¹ * (∫ w, ψ (z, w) * F i (z, w)) -
          ((q z).roots.map fun w ↦ ψ (z, w)).sum) ∂μ|
      ≤ ∫ z, η * (K z : ℝ) ∂μ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hK.const_mul η)
          (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hi z))
    _ = η * ∫ z, (K z : ℝ) ∂μ := integral_const_mul _ _
    _ < ε := hηK

end Tube

end TauCeti.SeibergWitten

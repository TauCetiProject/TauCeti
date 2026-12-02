/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Averaging.Basic
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.ChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution

/-!
# Averaged quantizations as Bochner integrals on Sobolev spaces

For a compact family `y ↦ a y` of symbols of order `m` over a finite measure `μ`, with jointly
continuous jets and estimates uniform in `y` (the hypotheses of `TauCeti.Symbol.integral`), the
coefficient integral `∫ a y dμ(y)` is a symbol of order `m`. This file compares its quantization
with the Bochner integral of the quantizations in the Banach space of bounded operators between
Sobolev spaces `H^s(ℝⁿ; V) → H^{s - m'}(ℝⁿ; W)`, for Hilbert spaces `V`, `W`:

`Op(∫ a y dμ(y)) = ∫ Op(a y) dμ(y)`

whenever every `a y` vanishes at the positions outside one compact set and `m < m'`
(`TauCeti.Symbol.quantizeSobolev_inclusion_integral`). The quantizations are continuous in `y` in
operator norm (`TauCeti.Symbol.integrable_quantizeSobolev_inclusion`), because the family is
continuous into the symbols of order `m'`
(`TauCeti.Symbol.continuous_inclusion_of_continuous_jets`): at large frequencies the gap
`m' - m` makes the difference of two members small in every seminorm of `S^{m'}`, and at bounded
frequencies the jets are uniformly continuous in `y`. This is why the comparison is made in the
operator space of order `m'` rather than `m`. Composing with the inclusion
`H^{s - m} ⊆ H^{s - m'}` (`TauCeti.Symbol.quantizeSobolev_inclusion`) reads it for the operator
`H^s → H^{s - m}` of the integral.

The main application is averaging over a compact group `G` acting linearly by `ρ` on `ℝⁿ` and by
`σ`, `τ` on `V`, `W` (`TauCeti.Symbol.average`). The group acts on `H^s(ℝⁿ; V)` by
`g • u = σ(g) ∘ u ∘ ρ(g)⁻¹` (`TauCeti.besselPotentialRep`), and the quantization of a transported
symbol is the conjugated operator, `Op(g • a) = g • Op(a) • g⁻¹`
(`TauCeti.Symbol.quantizeSobolev_transport_eq_besselPotentialRep`; for general isomorphisms
`TauCeti.Symbol.quantizeSobolev_transport_comp`). Hence, for symbols with compact spatial support,
the averaged quantization is the Bochner average of the conjugated operators,

`Op(avg a) = ∫ g • Op(a) • g⁻¹ dμ(g)` as operators `H^s → H^{s - m'}`

(`TauCeti.Symbol.quantizeSobolev_inclusion_average`), the operator form of averaging in
Atiyah–Singer. For a left-invariant measure the averaged operator `H^s → H^{s - m}` is equivariant,
`Op(avg a) (g • u) = g • Op(avg a) u`
(`TauCeti.Symbol.quantizeSobolev_average_comp_besselPotentialRep`).

## Main declarations

* `TauCeti.Symbol.continuous_inclusion_of_continuous_jets`: a family of symbols of order `m` with
  jointly continuous jets and parameter-uniform estimates is continuous into the symbols of every
  order `m' > m`.
* `TauCeti.Symbol.quantizeSobolev_inclusion_integral`: quantization of a compact parameter integral
  of symbols is the Bochner integral of the quantizations on Sobolev spaces.
* `TauCeti.besselPotentialRep`: the representation `g • u = σ(g) ∘ u ∘ ρ(g)⁻¹` of `G` on
  `H^s(ℝⁿ; V)`.
* `TauCeti.Symbol.quantizeSobolev_transport_eq_besselPotentialRep`: `Op(g • a) = g • Op(a) • g⁻¹`.
* `TauCeti.Symbol.quantizeSobolev_inclusion_average`: the averaged quantization is the Bochner
  average of the conjugated quantizations.
* `TauCeti.Symbol.quantizeSobolev_average_comp_besselPotentialRep`: the averaged quantization is
  equivariant on Sobolev spaces.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Chapter III, proof of Theorem 9.7,
  p. 214: compact-group averaging of operators.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff SchwartzMap BesselPotentialSpace FourierTransform RealInnerProductSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ}

/-! ### Continuity of compact families in a larger symbol class -/

section Continuity

variable {Y : Type*} [TopologicalSpace Y] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ} (a : Y → Symbol n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a y).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))

include hjets in
/-- The mixed derivatives `∂ₓ^α ∂_ξ^β (a y)(x, ξ)` of a family with jointly continuous jets are
jointly continuous in `y`, `x` and `ξ`. -/
private theorem continuous_mixedDeriv_family (α β : List (Fin n)) :
    Continuous fun q : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      mixedDeriv α β (a q.1).coefficient q.2.1 q.2.2 :=
  ((ContinuousMultilinearMap.apply ℝ _ _ fun i ↦ (mixedDirections α β).get i).continuous.comp
    (hjets _)).congr fun q ↦
      (mixedDeriv_eq_iteratedFDeriv α β ((a q.1).contDiff_coefficient.of_le (by simp))
        q.2.1 q.2.2).symm

omit [TopologicalSpace Y] in
include hbound in
/-- **High frequencies.** For `m < m'` and `ε > 0`, beyond some radius `R` any two members of a
family with parameter-uniform estimates have derivatives `∂ₓ^α ∂_ξ^β` differing by at most
`ε ⟨ξ⟩ ^ (m' - |β|)` at the positions of a compact set: each is at most `C ⟨ξ⟩ ^ (m - |β|)`, and
`⟨ξ⟩ ^ (m - m')` tends to `0`. -/
private theorem exists_norm_sub_mixedDeriv_le_of_le_norm (h : m < m')
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ y y₀ : Y, ∀ x ∈ K, ∀ ξ : CoordinateSpace n, R ≤ ‖ξ‖ →
      ‖mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y₀).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  obtain ⟨C, -, hC⟩ := hbound K hK α β
  have ht : Tendsto (fun R : ℝ ↦ 2 * C * (1 + R ^ 2) ^ ((m - m') / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ 1 + R ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 := (tendsto_rpow_neg_atTop (y := (m' - m) / 2) (by linarith)).comp h1
    simpa [Function.comp_def, show -((m' - m) / 2) = (m - m') / 2 by ring] using
      h2.const_mul (2 * C)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨R, fun y y₀ x hx ξ hξ ↦ ?_⟩
  have hsplit : (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((m - m') / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  calc _ ≤ ‖mixedDeriv α β (a y).coefficient x ξ‖ + ‖mixedDeriv α β (a y₀).coefficient x ξ‖ :=
        norm_sub_le _ _
    _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) + C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
        add_le_add (hC y x hx ξ) (hC y₀ x hx ξ)
    _ = 2 * C * (1 + ‖ξ‖ ^ 2) ^ ((m - m') / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
        rw [hsplit]
        ring
    _ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) :=
        mul_le_mul_of_nonneg_right (hR ‖ξ‖ hξ) (by positivity)

include hjets in
/-- **Bounded frequencies.** Near `y₀`, the derivatives `∂ₓ^α ∂_ξ^β` of `a y` and `a y₀` differ
by less than `ε ⟨ξ⟩ ^ r` at the positions of a compact set and the frequencies of a ball, by
uniform continuity of the jets on a compact set. -/
private theorem eventually_norm_sub_mixedDeriv_lt_of_norm_le {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (α β : List (Fin n)) (y₀ : Y) {ε : ℝ} (hε : 0 < ε) (r R : ℝ) :
    ∀ᶠ y in 𝓝 y₀, ∀ x ∈ K, ∀ ξ : CoordinateSpace n, ‖ξ‖ ≤ R →
      ‖mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y₀).coefficient x ξ‖ <
        ε * (1 + ‖ξ‖ ^ 2) ^ r := by
  -- The derivatives divided by `⟨ξ⟩ ^ (2 r)` are jointly continuous.
  set G : Y → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W := fun y q ↦
    ((1 + ‖q.2‖ ^ 2) ^ r)⁻¹ • mixedDeriv α β (a y).coefficient q.1 q.2
  have hG : ContinuousOn (Function.uncurry G) (univ ×ˢ (K ×ˢ Metric.closedBall 0 R)) :=
    (((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).inv₀
      fun _ ↦ by positivity).smul (continuous_mixedDeriv_family a hjets α β)).continuousOn
  obtain ⟨v, hv, hvG⟩ := (hK.prod (isCompact_closedBall 0 R)).mem_uniformity_of_prod hG
    (mem_univ y₀) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with y hyv x hx ξ hξ
  have hw : 0 < (1 + ‖ξ‖ ^ 2) ^ r := by positivity
  have h' := hvG y hyv (x, ξ) ⟨hx, mem_closedBall_zero_iff.2 hξ⟩
  rw [Set.mem_ofPred_eq, dist_eq_norm] at h'
  have h'' : ((1 + ‖ξ‖ ^ 2) ^ r)⁻¹ *
      ‖mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y₀).coefficient x ξ‖ < ε := by
    simpa only [G, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw.le)] using h'
  rwa [inv_mul_lt_iff₀ hw, mul_comm] at h''

include hjets hbound in
/-- **Continuity into a larger symbol class.** A family `y ↦ a y` of symbols of order `m` whose
jets are jointly continuous in `y` and the position-frequency variables, and whose estimates on each
compact set of positions hold with constants independent of `y`, is continuous into the symbols of
every order `m' > m`. At frequencies beyond a large radius the gap `m' - m` makes every seminorm of
the difference of two members small; on the remaining compact set the jets are uniformly continuous
in `y`. -/
theorem continuous_inclusion_of_continuous_jets (h : m < m') :
    Continuous fun y ↦ inclusion h.le (a y) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  rw [seminormFamily_apply]
  -- Split the frequencies at a radius `R` beyond which the order gap makes both terms small.
  obtain ⟨R, hR⟩ :=
    exists_norm_sub_mixedDeriv_le_of_le_norm a hbound h K.isCompact α β (half_pos hε)
  filter_upwards [eventually_norm_sub_mixedDeriv_lt_of_norm_le a hjets K.isCompact α β y₀
    (half_pos hε) ((m' - β.length) / 2) R] with y hy
  refine (seminorm_le_bound K α β _ (half_pos hε).le fun x hx ξ ↦ ?_).trans_lt (half_lt_self hε)
  have hsub : mixedDeriv α β (inclusion h.le (a y) - inclusion h.le (a y₀)).coefficient x ξ =
      mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y₀).coefficient x ξ := by
    simpa using map_sub (mixedDerivCLM n V W m' α β x ξ) (inclusion h.le (a y))
      (inclusion h.le (a y₀))
  rw [hsub]
  rcases le_or_gt R ‖ξ‖ with hξ | hξ
  · exact hR y y₀ x hx ξ hξ
  · exact (hy x hx ξ hξ.le).le

end Continuity

/-! ### Compact parameter integrals -/

section Integral

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

section Support

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ} (a : Y → Symbol n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a y).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))

/-- If all the members of a compact family vanish at the positions outside a compact set `K`, so
does their integral, which therefore has compact spatial support. -/
theorem hasCompactSpatialSupport_integral {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0) :
    (integral μ a hjets hbound).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by simp [haK _ x hx]⟩

end Support

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m m' : ℝ}
  (a : Y → Symbol n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a y).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))

omit [IsFiniteMeasure μ] [CompleteSpace V] [CompleteSpace W] in
include hjets in
/-- The values `Op(a y) u (x)` on a Schwartz function `u` are jointly measurable in the position
and the parameter, as frequency integrals of a jointly continuous integrand. -/
private theorem aestronglyMeasurable_quantizeSchwartzValue_family (u : 𝓢(CoordinateSpace n, V)) :
    AEStronglyMeasurable (fun p : CoordinateSpace n × Y ↦
      quantizeSchwartzValue (a p.2).coefficient u p.1) (volume.prod μ) := by
  have hc : Continuous fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      (a p.1).coefficient p.2 := by
    simpa only [iteratedFDeriv_zero_apply] using
      (hjets 0).eval (continuous_const (y := (0 : Fin 0 → CoordinateSpace n × CoordinateSpace n)))
  have hF : Continuous fun q : (CoordinateSpace n × Y) × CoordinateSpace n ↦
      𝐞 ⟪q.2, q.1.1⟫ • (a q.1.2).coefficient (q.1.1, (2 * π) • q.2) (𝓕 u q.2) :=
    (Real.continuous_fourierChar.comp (continuous_snd.inner (continuous_fst.comp continuous_fst))
      ).smul (isBoundedBilinearMap_apply.continuous.comp
        ((hc.comp (f := fun q : (CoordinateSpace n × Y) × CoordinateSpace n ↦
          (q.1.2, (q.1.1, (2 * π) • q.2))) (by fun_prop)).prodMk
            ((𝓕 u).continuous.comp continuous_snd)))
  -- The range of the continuous integrand is separable, being sigma-compact.
  have hmeas : AEStronglyMeasurable (fun q : (CoordinateSpace n × Y) × CoordinateSpace n ↦
      𝐞 ⟪q.2, q.1.1⟫ • (a q.1.2).coefficient (q.1.1, (2 * π) • q.2) (𝓕 u q.2))
      ((volume.prod μ).prod volume) := by
    borelize W
    refine (stronglyMeasurable_iff_measurable_separable.2 ⟨hF.measurable, ?_⟩).aestronglyMeasurable
    obtain ⟨K, hK, hcover⟩ := isSigmaCompact_range hF
    rw [← hcover]
    exact TopologicalSpace.IsSeparable.iUnion fun k ↦ (hK k).isSeparable
  exact hmeas.integral_prod_right'.congr (.of_forall fun p ↦ by
    simp only [quantizeSchwartzValue_def])

omit [CompleteSpace V] [CompleteSpace W] in
include hjets hbound in
/-- **The quantized integral against a test function.** If every member of a compact family
vanishes at the positions outside a compact set `K`, then for a Schwartz function `u` and an
integrable function `φ`,

`∫ φ(x) Op(∫ a y dμ(y)) u (x) dx = ∫ ∫ φ(x) Op(a y) u (x) dx dμ(y)`. -/
private theorem integral_smul_quantizeSchwartzValue_integral {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0)
    (u : 𝓢(CoordinateSpace n, V)) {φ : CoordinateSpace n → ℂ} (hφ : Integrable φ) :
    ∫ x, φ x • quantizeSchwartzValue (integral μ a hjets hbound).coefficient u x =
      ∫ y, (∫ x, φ x • quantizeSchwartzValue (a y).coefficient u x) ∂μ := by
  obtain ⟨C, hC0, hC⟩ := hbound K hK [] []
  set M := ∫ ζ, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖
  -- The values `Op(a y) u (x)` are bounded uniformly in `y` and `x`, and vanish outside `K`.
  have hb (y : Y) (x : CoordinateSpace n) :
      ‖quantizeSchwartzValue (a y).coefficient u x‖ ≤ C * M := by
    by_cases hx : x ∈ K
    · exact norm_quantizeSchwartzValue_le (fun ξ ↦ by simpa using hC y x hx ξ) u
    · have h0 : quantizeSchwartzValue (a y).coefficient u x = 0 := by
        simp [quantizeSchwartzValue_def, haK y x hx]
      rw [h0, norm_zero]
      exact mul_nonneg hC0 (integral_nonneg fun _ ↦ by positivity)
  have hH : Integrable (fun p : CoordinateSpace n × Y ↦
      φ p.1 • quantizeSchwartzValue (a p.2).coefficient u p.1) (volume.prod μ) := by
    refine (hφ.norm.mul_prod (integrable_const (C * M))).mono'
      (hφ.aestronglyMeasurable.comp_fst.smul
        (aestronglyMeasurable_quantizeSchwartzValue_family μ a hjets u))
      (.of_forall fun p ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  calc _ = ∫ x, ∫ y, φ x • quantizeSchwartzValue (a y).coefficient u x ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only
          rw [quantizeSchwartzValue_integral, MeasureTheory.integral_smul])
    _ = _ := integral_integral_swap hH

include hjets hbound in
/-- **The quantizations are Bochner integrable.** If every member of a compact family of symbols of
order `m` vanishes at the positions outside a compact set `K`, and `m < m'`, the operators
`Op(a y) : H^s → H^{s - m'}` are Bochner integrable in operator norm: they depend continuously on
`y`. -/
theorem integrable_quantizeSobolev_inclusion (h : m < m') (K : TopologicalSpace.Compacts
    (CoordinateSpace n)) (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0) (s : ℝ) :
    Integrable (fun y ↦ (inclusion h.le (a y)).quantizeSobolev
      ((hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩).inclusion h.le) s) μ :=
  (continuous_quantizeSobolev (continuous_inclusion_of_continuous_jets a hjets hbound h)
    (K := K) (fun y x hx ξ ↦ by rw [coefficient_inclusion]; exact haK y x hx ξ)
    s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hjets hbound in
/-- **Quantization of a compact parameter integral, on Sobolev spaces.** If every member of a
compact family of symbols of order `m` vanishes at the positions outside a compact set `K`, and
`m < m'`, then as bounded operators `H^s → H^{s - m'}` the quantization of the integral is the
Bochner integral of the quantizations:

`Op(∫ a y dμ(y)) = ∫ Op(a y) dμ(y)`. -/
theorem quantizeSobolev_inclusion_integral (h : m < m') (K : TopologicalSpace.Compacts
    (CoordinateSpace n)) (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0) (s : ℝ) :
    (inclusion h.le (integral μ a hjets hbound)).quantizeSobolev
        ((hasCompactSpatialSupport_integral μ a hjets hbound K.isCompact haK).inclusion h.le) s =
      ∫ y, (inclusion h.le (a y)).quantizeSobolev
        ((hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩).inclusion h.le) s ∂μ := by
  have hint := integrable_quantizeSobolev_inclusion μ a hjets hbound h K haK s
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  refine BesselPotentialSpace.ext ?_
  ext φ
  -- Pairing with `φ` after evaluating at `u` is a continuous linear functional of the operator.
  set L := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) W φ ∘L
    BesselPotentialSpace.toDistrCLM (CoordinateSpace n) W (s - m') 2) ∘L
      ContinuousLinearMap.apply ℂ _ (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
  have hL (T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m'}(CoordinateSpace n, W)) :
      L T = (T (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      BesselPotentialSpace.evalCLM_comp_toDistrCLM_apply]
  rw [← hL, ← hL, ← L.integral_comp_comm hint]
  simp only [hL, toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, coefficient_inclusion]
  exact integral_smul_quantizeSchwartzValue_integral μ a hjets hbound K.isCompact haK u
    φ.integrable

end Integral

/-! ### Transport on Sobolev spaces -/

section Transport

variable {V W V' W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V'] [CompleteSpace V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  [CompleteSpace W'] {m : ℝ}

/-- **Quantization of a transported symbol, on Sobolev spaces.** For a linear automorphism `A` of
`ℝⁿ` and isomorphisms `e : V ≃ V'`, `f : W ≃ W'`, the operator `Op(transport A e f a)` intertwines
the actions `u ↦ e ∘ u ∘ A⁻¹` on `H^s(ℝⁿ; V)` and `w ↦ f ∘ w ∘ A⁻¹` on `H^{s - m}(ℝⁿ; W)` with
`Op(a)`. This is the Sobolev form of `TauCeti.Symbol.quantizeSchwartzValue_transport`. -/
theorem quantizeSobolev_transport_comp (A : CoordinateSpace n ≃L[ℝ] CoordinateSpace n)
    (e : V ≃L[ℂ] V') (f : W ≃L[ℂ] W') {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (s : ℝ) :
    (transport A e f a).quantizeSobolev (ha.transport A e f) s ∘L
        BesselPotentialSpace.postcomp _ s 2 (e : V →L[ℂ] V') ∘L
          (BesselPotentialSpace.compContinuousLinearEquiv V ENNReal.one_lt_two
            ENNReal.ofNat_ne_top s A.symm :
              H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V)) =
      BesselPotentialSpace.postcomp _ (s - m) 2 (f : W →L[ℂ] W') ∘L
        (BesselPotentialSpace.compContinuousLinearEquiv W ENNReal.one_lt_two
          ENNReal.ofNat_ne_top (s - m) A.symm :
            H^{s - m}(CoordinateSpace n, W) →L[ℂ] H^{s - m}(CoordinateSpace n, W)) ∘L
          a.quantizeSobolev ha s := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    BesselPotentialSpace.compContinuousLinearEquiv_toBesselPotentialSpaceCLM,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM]
  congr 1
  ext y
  simp [quantizeSchwartzValue_transport]

end Transport

end Symbol

/-! ### The representation on Sobolev spaces -/

section BesselPotentialRep

variable {G : Type*} [Group G] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The action `u ↦ σ(g) ∘ u ∘ ρ(g)⁻¹` on `H^s(ℝⁿ; V)` of an element `g`. -/
private def besselPotentialRepFun (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (s : ℝ) (g : G) :
    H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
  BesselPotentialSpace.postcomp _ s 2 (σ g : V →L[ℂ] V) ∘L
    (BesselPotentialSpace.compContinuousLinearEquiv V ENNReal.one_lt_two ENNReal.ofNat_ne_top s
      (ρ g).symm : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V))

private theorem besselPotentialRepFun_toBesselPotentialSpaceCLM
    (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)) (σ : G →* (V ≃L[ℂ] V)) (s : ℝ) (g : G)
    (u : 𝓢(CoordinateSpace n, V)) :
    besselPotentialRepFun ρ σ s g (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzRep ρ σ g u) := by
  simp only [besselPotentialRepFun, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    BesselPotentialSpace.compContinuousLinearEquiv_toBesselPotentialSpaceCLM,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
  congr 1
  ext x
  simp

/-- The representation of `G` on the Sobolev space `H^s(ℝⁿ; V)` induced by actions `ρ` on `ℝⁿ`
and `σ` on `V`: `(g • u)(x) = σ(g) u(ρ(g)⁻¹ x)`. On Schwartz functions it is
`TauCeti.schwartzRep` (`TauCeti.besselPotentialRep_toBesselPotentialSpaceCLM`). -/
def besselPotentialRep (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (s : ℝ) :
    G →* (H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V)) where
  toFun := besselPotentialRepFun ρ σ s
  map_one' := BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ by
    rw [besselPotentialRepFun_toBesselPotentialSpaceCLM, map_one, one_apply_eq_self,
      one_apply_eq_self]
  map_mul' g h := BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ by
    rw [mul_apply_eq_comp, besselPotentialRepFun_toBesselPotentialSpaceCLM, map_mul,
      mul_apply_eq_comp, besselPotentialRepFun_toBesselPotentialSpaceCLM,
      besselPotentialRepFun_toBesselPotentialSpaceCLM]

/-- The action of `g` on `H^s(ℝⁿ; V)` is `u ↦ σ(g) ∘ u ∘ ρ(g)⁻¹`: the pullback along `ρ(g)⁻¹`
followed by `σ(g)`. -/
theorem besselPotentialRep_apply (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (s : ℝ) (g : G) :
    besselPotentialRep ρ σ s g =
      BesselPotentialSpace.postcomp _ s 2 (σ g : V →L[ℂ] V) ∘L
        (BesselPotentialSpace.compContinuousLinearEquiv V ENNReal.one_lt_two ENNReal.ofNat_ne_top s
          (ρ g).symm : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V)) :=
  (rfl)

/-- On Schwartz functions the representation on `H^s(ℝⁿ; V)` is `TauCeti.schwartzRep`. -/
@[simp]
theorem besselPotentialRep_toBesselPotentialSpaceCLM
    (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)) (σ : G →* (V ≃L[ℂ] V)) (s : ℝ) (g : G)
    (u : 𝓢(CoordinateSpace n, V)) :
    besselPotentialRep ρ σ s g (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzRep ρ σ g u) :=
  besselPotentialRepFun_toBesselPotentialSpaceCLM ρ σ s g u

/-- On distributions the representation on `H^s(ℝⁿ; V)` is the pullback along `ρ(g)⁻¹` followed
by `σ(g)`. -/
@[simp]
theorem toDistr_besselPotentialRep (ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n))
    (σ : G →* (V ≃L[ℂ] V)) (s : ℝ) (g : G) (u : H^{s}(CoordinateSpace n, V)) :
    (besselPotentialRep ρ σ s g u).toDistr =
      PointwiseConvergenceCLM.postcomp _ (σ g : V →L[ℂ] V)
        (TemperedDistribution.compCLMOfContinuousLinearEquiv V (ρ g).symm u.toDistr) := by
  simp only [besselPotentialRep_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,
    BesselPotentialSpace.toDistr_postcomp, BesselPotentialSpace.toDistr_compContinuousLinearEquiv]

end BesselPotentialRep

namespace Symbol

/-! ### Averages on Sobolev spaces -/

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m m' : ℝ}
  {ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)} {σ : G →* (V ≃L[ℂ] V)}
  {τ : G →* (W ≃L[ℂ] W)}
  (hρ : Continuous fun g ↦ (ρ g : CoordinateSpace n →L[ℝ] CoordinateSpace n))
  (hσ : Continuous fun g ↦ (σ g : V →L[ℂ] V)) (hτ : Continuous fun g ↦ (τ g : W →L[ℂ] W))

omit [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [IsFiniteMeasure μ] in
/-- **Quantization of a transported symbol is the conjugated operator**:
`Op(g • a) = g • Op(a) • g⁻¹` on Sobolev spaces, for the representations
`TauCeti.besselPotentialRep` on `H^s(ℝⁿ; V)` and `H^{s - m}(ℝⁿ; W)`. -/
theorem quantizeSobolev_transport_eq_besselPotentialRep {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (g : G) :
    (transport (ρ g) (σ g) (τ g) a).quantizeSobolev (ha.transport _ _ _) s =
      besselPotentialRep ρ τ (s - m) g ∘L a.quantizeSobolev ha s ∘L
        besselPotentialRep ρ σ s g⁻¹ := by
  -- The intertwining relation `Op(g • a) ∘ g = g ∘ Op(a)`, composed on the right with `g⁻¹`.
  have h : (transport (ρ g) (σ g) (τ g) a).quantizeSobolev (ha.transport _ _ _) s ∘L
      besselPotentialRep ρ σ s g = besselPotentialRep ρ τ (s - m) g ∘L a.quantizeSobolev ha s := by
    simpa only [besselPotentialRep_apply, ContinuousLinearMap.comp_assoc] using
      quantizeSobolev_transport_comp (ρ g) (σ g) (τ g) ha s
  have hg : besselPotentialRep ρ σ s g ∘L besselPotentialRep ρ σ s g⁻¹ =
      ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel, map_one,
      ContinuousLinearMap.one_def]
  rw [← ContinuousLinearMap.comp_assoc, ← h, ContinuousLinearMap.comp_assoc, hg,
    ContinuousLinearMap.comp_id]

include hρ hσ hτ in
/-- **The averaged quantization is the average of the conjugated quantizations.** For a symbol
`a` of order `m` with compact spatial support and `m < m'`, as bounded operators
`H^s → H^{s - m'}`, the quantization of the average of `a` is the Bochner integral

`Op(avg a) = ∫ g • Op(a) • g⁻¹ dμ(g)`,

for the representations `TauCeti.besselPotentialRep` of `G` on `H^s(ℝⁿ; V)` and
`H^{s - m'}(ℝⁿ; W)`. -/
theorem quantizeSobolev_inclusion_average (h : m < m') {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    (inclusion h.le (average μ hρ hσ hτ a)).quantizeSobolev
        ((ha.average μ hρ hσ hτ).inclusion h.le) s =
      ∫ g, besselPotentialRep ρ τ (s - m') g ∘L
        (inclusion h.le a).quantizeSobolev (ha.inclusion h.le) s ∘L
          besselPotentialRep ρ σ s g⁻¹ ∂μ := by
  -- All the transported symbols `g • a` vanish outside the compact set `ρ(G) K`.
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  set K' : TopologicalSpace.Compacts (CoordinateSpace n) :=
    ⟨(fun q : G × CoordinateSpace n ↦ ρ q.1 q.2) '' (univ ×ˢ K),
      (isCompact_univ.prod hK).image ((hρ.comp continuous_fst).clm_apply continuous_snd)⟩
  have hK'a : ∀ g, ∀ x ∉ K', ∀ ξ, (transport (ρ g) (σ g) (τ g) a).coefficient (x, ξ) = 0 := by
    intro g x hx ξ
    have hg : (ρ g).symm x ∉ K := fun hgx ↦
      hx ⟨(g, (ρ g).symm x), ⟨mem_univ _, hgx⟩, by simp⟩
    simp [hKa _ hg]
  have h₁ := quantizeSobolev_inclusion_integral μ (fun g ↦ transport (ρ g) (σ g) (τ g) a)
    (continuous_iteratedFDeriv_transport hρ hσ hτ a) (exists_bound_transport hρ hσ hτ a) h K'
    hK'a s
  have hav : average μ hρ hσ hτ a = integral μ (fun g ↦ transport (ρ g) (σ g) (τ g) a)
      (continuous_iteratedFDeriv_transport hρ hσ hτ a) (exists_bound_transport hρ hσ hτ a) :=
    Symbol.ext (funext fun p ↦ by simp)
  refine Eq.trans (by congr 1; rw [hav]) (h₁.trans (integral_congr_ae (.of_forall fun g ↦ ?_)))
  dsimp only
  rw [← quantizeSobolev_transport_eq_besselPotentialRep]
  congr 1
  exact (transport_inclusion h.le _ _ _ a).symm

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

include hρ hσ hτ in
/-- **The averaged quantization is equivariant on Sobolev spaces.** For a left-invariant measure
and a symbol `a` with compact spatial support, the quantization `H^s → H^{s - m}` of the average of
`a` intertwines the representations `TauCeti.besselPotentialRep` of `G`:
`Op(avg a) (h • u) = h • Op(avg a) u`. -/
theorem quantizeSobolev_average_comp_besselPotentialRep {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (h : G) :
    (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s ∘L
        besselPotentialRep ρ σ s h =
      besselPotentialRep ρ τ (s - m) h ∘L
        (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s := by
  have h₁ := quantizeSobolev_transport_comp (ρ h) (σ h) (τ h) (ha.average μ hρ hσ hτ) s
  have h₂ : (transport (ρ h) (σ h) (τ h) (average μ hρ hσ hτ a)).quantizeSobolev
      ((ha.average μ hρ hσ hτ).transport _ _ _) s =
        (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s := by
    congr 1
    exact transport_average μ hρ hσ hτ a h
  rw [h₂] at h₁
  simpa only [besselPotentialRep_apply, ContinuousLinearMap.comp_assoc] using h₁

end Average

end Symbol

end TauCeti

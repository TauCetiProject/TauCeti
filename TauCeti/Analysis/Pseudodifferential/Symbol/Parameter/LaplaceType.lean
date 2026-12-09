/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Frequency.Cutoff
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.BoundedSupport
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Differential
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft

/-!
# Seeley's cut-off symbol of a Laplace-type operator minus a spectral parameter

Let `P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order `2` on `ℝⁿ` of Laplace type:
its principal symbol is `q(x, ξ) • id` with `q` real and `q(x, ξ) ≥ μ ‖ξ‖²`, `μ > 0`. Seeley's
construction of the complex powers `P ^ (-σ)` integrates a parametrix of the resolvent
`(P - z)⁻¹` along the negative real axis (`TauCeti.ParameterSymbol.balakrishnanIntegral`), so it
needs the leading symbol `q(x, ξ) - z` to be elliptic with parameter
(`TauCeti.ParameterSymbol.IsElliptic`) on a set of spectral parameters containing the closed
negative real axis, including `z = 0`. This
fails at `(ξ, z) = (0, 0)`, where `q(x, ξ) - z` vanishes, and no symbol that is quasi-homogeneous
of degree `2` under `(ξ, z) ↦ (t ξ, t² z)` can avoid it. The remedy is to modify the leading symbol
near the origin, jointly in the frequency and the spectral parameter.

The modification is the *cutoff at the origin* `TauCeti.ParameterSymbol.originCutoff`, the symbol
`ψ(ξ, z) • id` for a smooth `ψ` with values in `[0, 1]`, equal to `1` where `‖ξ‖ ≤ 1` and `‖z‖ ≤ 1`
and to `0` where `‖ξ‖ ≥ 2` or `‖z‖ ≥ 2`. Its support is bounded in `(ξ, z)`, and such symbols are
smoothing (`TauCeti.ParameterSymbol.isSmoothing_ofBoundedSupport`): they have every order, because
the weight `1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)` is bounded on their support. The corrected leading symbol

`a₀((x, ξ), z) = q(x, ξ) - z + ψ(ξ, z)`

has the following properties.

* It is elliptic with parameter on every open set of spectral parameters in a half plane
  `Re z ≤ r₀` with `r₀ ≤ min (1 / 8) (μ / 4)`
  (`TauCeti.ParameterSymbol.isElliptic_sub_spectralParameter_add_originCutoff`). For
  `0 < r₀ ≤ min (1 / 8) (μ / 4)` such a half plane contains a neighbourhood of the closed negative
  real axis.
* It is quasi-homogeneous of degree `2` above the radius `2`, since `ψ` vanishes there (the
  theorem `isQuasiHomogeneousAbove_sub_spectralParameter_add_originCutoff` in the namespace
  `TauCeti.ParameterSymbol.IsQuasiHomogeneous`). Along the negative real axis it is
  `q(x, ξ) + t` at such frequencies.
* Hence the Balakrishnan integral of its inverse is the power `q(x, ξ) ^ (-σ)` at frequencies
  `‖ξ‖ ≥ 2`, for `0 < σ < 1` (the theorem
  `coefficient_balakrishnanIntegral_inverse_sub_spectralParameter_add_originCutoff` in the
  namespace `TauCeti.ParameterSymbol`): this is the principal symbol `σ(P) ^ (-σ)` of the negative
  power.

For a differential operator of Laplace type the symbol of `P - z` is then the sum
`a₀ + a₁ + a₂ - ψ` (`TauCeti.ParameterSymbol.ofDifferentialSymbol_sub_spectralParameter_eq`), where
`a₁` and `a₂` are the symbols of the summands of orders `1` and `0`, quasi-homogeneous of degrees
`1` and `0` (`TauCeti.ParameterSymbol.isQuasiHomogeneous_ofDifferentialSymbol`), and the remainder
`ψ` is smoothing. This is the cut-off expansion of `P - z` from which Seeley's resolvent parametrix
is built: its leading term is elliptic with parameter on a neighbourhood of the negative real axis,
and every term is quasi-homogeneous at large frequencies. The sequence `(a₀, a₁, a₂, 0, 0, …)` is
`TauCeti.ParameterSymbol.cutoffExpansion`.

**Seeley's resolvent parametrix.** The formal right inverse `q₀, q₁, …` of the cut-off expansion
(`TauCeti.ParameterSymbol.expansionRightInverseTerms`), with `qⱼ` of order `-2 - j`, gives
Seeley's resolvent parametrix of `P - z` on all of `Λ`, including `z = 0`:

* its truncations `Bₙ = ∑_{j < N} qⱼ` invert the symbol of `P - z` from the right up to order `-N`,
  `∑_{k < 3} sharpTerm (p - z) Bₙ k = 1 + rₙ`
  (`exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add` in the
  namespace `TauCeti.ParameterSymbol`), because `ψ` only contributes terms of arbitrarily low
  order and the composition expansion with the polynomial `p - z` on the left stops after three
  terms;
* for `0 < σ < 1` there is an asymptotic sum `B ∼ ∑ⱼ qⱼ` whose Balakrishnan integral
  `(sin (π σ) / π) ∫₀^∞ t ^ (-σ) B(-t) dt`, Seeley's candidate symbol for `P ^ (-σ)`, is a
  classical symbol of order `-2 σ` whose principal symbol is `q(x, ξ) ^ (-σ) • id` at frequencies
  `‖ξ‖ > 2`
  (`TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion`);
* this classical symbol `c` describes the Balakrishnan integrals of all the truncations: for every
  `N`, the integral of `Bₙ` is `c` up to a symbol of order `-N - 2 σ`, and the principal symbol of
  `c` is `q(x, ξ) ^ (-σ) • id` at every nonzero frequency, both being homogeneous of degree `-2 σ`
  (`exists_classicalSymbol_forall_balakrishnanIntegral_expansionRightParametrix_eq_sub` in the
  namespace `TauCeti.ParameterSymbol`). So the integral of `Bₙ` is classical of order `-2 σ` with
  principal symbol `q ^ (-σ) • id` up to order `-N - 2 σ`, with the same `c` for every `N`.
* multiplying by a smooth function `ψ` of the position, such as a chart cutoff, the integral of
  `ψ Bₙ` is a classical symbol with principal symbol `ψ(x) q(x, ξ) ^ (-σ) • id`, independent of
  `N`, up to order `-N - 2 σ`, both vanishing where `ψ` does
  (`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_expansionRightParametrix` in
  the namespace `TauCeti.ParameterSymbol`).

Since the principal symbol `q(x, ξ) • id` is scalar, these statements about Seeley's symbol hold
for matrix symbols on any complex Banach space, not only on a Hilbert space:
the power `q(x, ξ) ^ (-σ)` is a real number, not a functional calculus.

Comparing the quantization of this symbol with the spectral power of a realization of `P`, which
needs the operator form of the parametrix identity with remainders bounded uniformly in `z`, is
not done here.

## Main declarations

* `TauCeti.ParameterSymbol.originCutoff`: the cutoff `ψ(ξ, z) • id` at the origin.
* `TauCeti.ParameterSymbol.isElliptic_sub_spectralParameter_add_originCutoff`,
  `TauCeti.ParameterSymbol.isElliptic_ofDifferentialSymbol_sub_spectralParameter_add_originCutoff`:
  the corrected leading symbol of an operator of Laplace type is elliptic with parameter on half
  planes `Re z ≤ r₀`.
* `coefficient_balakrishnanIntegral_inverse_sub_spectralParameter_add_originCutoff`: the
  Balakrishnan integral of its inverse is `q(x, ξ) ^ (-σ)` at large frequencies.
* `TauCeti.ParameterSymbol.cutoffExpansion`: the cut-off expansion `(a₀, a₁, a₂, 0, …)` of `P - z`,
  with `TauCeti.ParameterSymbol.sum_coefficient_cutoffExpansion`,
  `TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero` and
  `TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_cutoffExpansion`.
* `exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add` (namespace
  `TauCeti.ParameterSymbol`): the truncated Seeley parametrix inverts `P - z` up to order `-N`.
* `TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion`: some
  asymptotic sum of Seeley's resolvent parametrix has a Balakrishnan integral which is classical of
  order `-2 σ`, with principal symbol `q ^ (-σ) • id`.
* `exists_classicalSymbol_forall_balakrishnanIntegral_expansionRightParametrix_eq_sub` (namespace
  `TauCeti.ParameterSymbol`): one classical symbol of order `-2 σ`, with principal symbol
  `q ^ (-σ) • id` at every nonzero frequency, is the Balakrishnan integral of every truncation `Bₙ`
  up to order `-N - 2 σ`.
* `exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_expansionRightParametrix`
  (namespace `TauCeti.ParameterSymbol`): the same for the truncations `ψ Bₙ` cut off in the
  position, with principal symbol `ψ(x) q(x, ξ) ^ (-σ) • id`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §§9–11.
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### The cutoff at the origin -/

/-- The profile `1 - χ(ξ, z)` of the cutoff at the origin, for the default frequency cutoff `χ` on
`ℝⁿ × ℂ` with its sup norm. -/
private theorem contDiff_originProfile :
    ContDiff ℝ ∞ fun p : (CoordinateSpace n × CoordinateSpace n) × ℂ =>
      1 - (default : FrequencyCutoff (CoordinateSpace n × ℂ)) (p.1.2, p.2) :=
  contDiff_const.sub ((default : FrequencyCutoff (CoordinateSpace n × ℂ)).contDiff.comp
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))

variable (V) in
/-- **The cutoff at the origin** `ψ(ξ, z) • id`, a smoothing parameter-dependent symbol. The
scalar `ψ = 1 - χ`, for the default frequency cutoff `χ` on `ℝⁿ × ℂ` with its sup norm, is smooth
with values in `[0, 1]`; it is `1` where `‖ξ‖ ≤ 1` and `‖z‖ ≤ 1`
(`TauCeti.ParameterSymbol.coefficient_originCutoff_of_norm_le_one`) and `0` where `‖ξ‖ ≥ 2` or
`‖z‖ ≥ 2` (`TauCeti.ParameterSymbol.coefficient_originCutoff_of_two_le_norm`). Added to the symbol
`q(x, ξ) - z` of an operator of Laplace type minus a spectral parameter, it makes it elliptic with
parameter near `(ξ, z) = (0, 0)`. -/
def originCutoff : ParameterSymbol n Λ V V m :=
  ofBoundedSupport
    (fun p => (((1 - (default : FrequencyCutoff (CoordinateSpace n × ℂ)) (p.1.2, p.2) : ℝ) :
      ℂ) • ContinuousLinearMap.id ℂ V))
    ((Complex.ofRealCLM.contDiff.comp contDiff_originProfile).smul contDiff_const) 2
    fun p hp => by
      rw [FrequencyCutoff.apply_eq_one_of_two_le_norm _ hp.le, sub_self, Complex.ofReal_zero,
        zero_smul]

@[simp]
theorem coefficient_originCutoff (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (originCutoff V : ParameterSymbol n Λ V V m).coefficient ((x, ξ), z) =
      (((1 - (default : FrequencyCutoff (CoordinateSpace n × ℂ)) (ξ, z) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ V) :=
  coefficient_ofBoundedSupport _ _ _ _ x ξ hz

/-- The cutoff at the origin is the identity where `‖ξ‖ ≤ 1` and `‖z‖ ≤ 1`. -/
theorem coefficient_originCutoff_of_norm_le_one (x : CoordinateSpace n) {ξ : CoordinateSpace n}
    {z : ℂ} (hξ : ‖ξ‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hzΛ : z ∈ Λ) :
    (originCutoff V : ParameterSymbol n Λ V V m).coefficient ((x, ξ), z) =
      ContinuousLinearMap.id ℂ V := by
  rw [coefficient_originCutoff x ξ hzΛ, FrequencyCutoff.apply_eq_zero_of_norm_le_one _
    (by rw [Prod.norm_def]; exact max_le hξ hz), sub_zero, Complex.ofReal_one, one_smul]

/-- The cutoff at the origin vanishes where `‖ξ‖ ≥ 2` or `‖z‖ ≥ 2`. -/
theorem coefficient_originCutoff_of_two_le_norm (x : CoordinateSpace n) {ξ : CoordinateSpace n}
    {z : ℂ} (h : 2 ≤ ‖ξ‖ ∨ 2 ≤ ‖z‖) :
    (originCutoff V : ParameterSymbol n Λ V V m).coefficient ((x, ξ), z) = 0 := by
  by_cases hz : z ∈ Λ
  · rw [coefficient_originCutoff x ξ hz, FrequencyCutoff.apply_eq_one_of_two_le_norm _
      (by rw [Prod.norm_def]; exact le_max_iff.2 h), sub_self, Complex.ofReal_zero, zero_smul]
  · exact (originCutoff V).coefficient_of_notMem _ hz

/-- The value of the cutoff at the origin is a multiple `s • id` with `0 ≤ s ≤ 1`, and `s = 1` where
`‖ξ‖ ≤ 1` and `‖z‖ ≤ 1`. -/
theorem exists_coefficient_originCutoff_eq_smul (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (‖ξ‖ ≤ 1 → ‖z‖ ≤ 1 → s = 1) ∧
      (originCutoff V : ParameterSymbol n Λ V V m).coefficient ((x, ξ), z) =
        (s : ℂ) • ContinuousLinearMap.id ℂ V := by
  set χ := (default : FrequencyCutoff (CoordinateSpace n × ℂ))
  refine ⟨1 - χ (ξ, z), sub_nonneg.2 (χ.le_one _), sub_le_self _ (χ.nonneg _),
    fun hξ hz' => ?_, coefficient_originCutoff x ξ hz⟩
  rw [χ.apply_eq_zero_of_norm_le_one (by rw [Prod.norm_def]; exact max_le hξ hz'), sub_zero]

theorem isSmoothing_originCutoff : (originCutoff V : ParameterSymbol n Λ V V m).IsSmoothing :=
  isSmoothing_ofBoundedSupport _ _ _ _

/-- The cutoff at the origin vanishes at frequencies of norm at least `2`, so it is
quasi-homogeneous of every degree above the radius `2`. -/
theorem isQuasiHomogeneousAbove_originCutoff (μ : ℝ) :
    (originCutoff V : ParameterSymbol n Λ V V m).IsQuasiHomogeneousAbove μ 2 := by
  refine isQuasiHomogeneousAbove_iff.2 fun x ξ hξ z _ t ht _ => ?_
  have htξ : 2 ≤ ‖t • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg ξ]
  rw [coefficient_originCutoff_of_two_le_norm x (.inl htξ),
    coefficient_originCutoff_of_two_le_norm x (.inl hξ), smul_zero]

/-! ### Parameter-ellipticity of the corrected leading symbol -/

/-- The pointwise estimate behind
`TauCeti.ParameterSymbol.isElliptic_sub_spectralParameter_add_originCutoff`: for
`q ≥ μ ‖ξ‖²`, a cutoff value `0 ≤ s` equal to `1` where `‖ξ‖ ≤ 1` and `‖z‖ ≤ 1`, and `z` in the
half plane `Re z ≤ r₀` with `8 r₀ ≤ 1` and `4 r₀ ≤ μ`, the modulus of `q + s - z` is at
least `κ w²` for `w = 1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)` and `κ = (12 (1 + μ⁻¹ + (min 1 μ)⁻¹))⁻¹`. -/
private theorem mul_parameterWeight_sq_le_norm_ofReal_add_sub {q s μ r₀ : ℝ} (hμ : 0 < μ)
    {ξ : CoordinateSpace n} {z : ℂ} (hq : μ * ‖ξ‖ ^ 2 ≤ q) (hs : 0 ≤ s)
    (hs1 : ‖ξ‖ ≤ 1 → ‖z‖ ≤ 1 → s = 1) (h₁ : 8 * r₀ ≤ 1) (h₂ : 4 * r₀ ≤ μ)
    (hz : z.re ≤ r₀) :
    (12 * (1 + μ⁻¹ + (min 1 μ)⁻¹))⁻¹ * parameterWeight ξ z ^ 2 ≤ ‖((q + s : ℝ) : ℂ) - z‖ := by
  set δ := min 1 μ
  have hδ : 0 < δ := lt_min one_pos hμ
  have hq₀ : 0 ≤ q := (mul_nonneg hμ.le (sq_nonneg _)).trans hq
  -- Near the origin the cutoff is `1`; away from it, `q ≥ μ` or `‖z‖ ≥ 1`.
  have hcase : (δ ≤ q + s ∧ 4 * r₀ ≤ q + s) ∨ (1 ≤ ‖z‖) := by
    by_cases hξ : ‖ξ‖ ≤ 1
    · by_cases hz1 : ‖z‖ ≤ 1
      · rw [hs1 hξ hz1]
        exact .inl ⟨by linarith [min_le_left 1 μ], by linarith⟩
      · exact .inr (not_le.1 hz1).le
    · have : μ ≤ q := by
        have h1 : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ (not_le.1 hξ).le
        nlinarith
      exact .inl ⟨by linarith [min_le_right 1 μ], by linarith⟩
  have hδQ : δ ≤ q + s + ‖z‖ := by
    rcases hcase with h | h
    · linarith [norm_nonneg z]
    · linarith [min_le_left 1 μ]
  have hlow := Complex.add_norm_div_four_le_norm_ofReal_sub (Q := q + s) (by linarith) hz
    (hcase.imp (fun h => h.2) fun h => by linarith)
  have hw := parameterWeight_sq_le_mul_add_norm hμ hδ (q := q + s) (by linarith) hδQ
  calc (12 * (1 + μ⁻¹ + δ⁻¹))⁻¹ * parameterWeight ξ z ^ 2
      ≤ (12 * (1 + μ⁻¹ + δ⁻¹))⁻¹ * (3 * (1 + μ⁻¹ + δ⁻¹) * (q + s + ‖z‖)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (q + s + ‖z‖) / 4 := by field_simp; ring
    _ ≤ _ := hlow

/-- **Parameter-ellipticity of the corrected leading symbol.** Let `a` be a symbol of order `2`
whose value is `q(x, ξ) • id` with `q` real and `q(x, ξ) ≥ μ ‖ξ‖²`, `μ > 0`, as the principal
symbol of an operator of Laplace type. Then `a - z + ψ`, corrected by the cutoff at the origin
`ψ` (`TauCeti.ParameterSymbol.originCutoff`), is elliptic with parameter on every open set `Λ` of
spectral parameters in a half plane `Re z ≤ r₀` with `8 r₀ ≤ 1` and `4 r₀ ≤ μ`. For
`r₀ > 0` such a half plane contains a neighbourhood of the closed negative real axis, `0`
included, unlike the sectors of
`TauCeti.ParameterSymbol.exists_isElliptic_ofDifferentialSymbol_sub_spectralParameter`. -/
theorem isElliptic_sub_spectralParameter_add_originCutoff {a : ParameterSymbol n Λ V V 2}
    {q : CoordinateSpace n × CoordinateSpace n → ℝ} {μ r₀ : ℝ} (hμ : 0 < μ)
    (hq : ∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ q (x, ξ))
    (ha : ∀ x ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V)
    (h₁ : 8 * r₀ ≤ 1) (h₂ : 4 * r₀ ≤ μ) (hΛ : ∀ z ∈ Λ, z.re ≤ r₀) :
    (a - spectralParameter V + originCutoff V).IsElliptic := by
  set κ := (12 * (1 + μ⁻¹ + (min 1 μ)⁻¹))⁻¹
  have hκ : 0 < κ := inv_pos.2 (by have := lt_min one_pos hμ; positivity)
  have key (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
      ((a - spectralParameter V + originCutoff V).coefficient ((x, ξ), z)).IsInvertible ∧
        ‖((a - spectralParameter V + originCutoff V).coefficient ((x, ξ), z)).inverse‖ ≤
          κ⁻¹ * parameterWeight ξ z ^ (-2 : ℝ) := by
    obtain ⟨s, hs, -, hs1, hψ⟩ := exists_coefficient_originCutoff_eq_smul (V := V) (m := 2) x ξ hz
    have hval : (a - spectralParameter V + originCutoff V).coefficient ((x, ξ), z) =
        (((q (x, ξ) + s : ℝ) : ℂ) - z) • ContinuousLinearMap.id ℂ V := by
      rw [coefficient_add, coefficient_sub, Pi.add_apply, Pi.sub_apply, ha x ξ z hz,
        coefficient_spectralParameter x ξ hz, hψ, ← sub_smul, ← add_smul]
      push_cast
      ring_nf
    rw [hval]
    exact isInvertible_smul_id_and_norm_inverse_le V hκ
      (mul_parameterWeight_sq_le_norm_ofReal_add_sub hμ (hq x ξ) hs hs1 h₁ h₂ (hΛ z hz))
  exact ⟨fun x ξ z hz => (key x ξ hz).1, fun K _ => ⟨κ⁻¹, fun x _ ξ z hz => (key x ξ hz).2⟩⟩

/-- **Parameter-ellipticity of Seeley's corrected leading symbol of an operator of Laplace
type.** Let `P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}` be a differential operator of order `2` with smooth
coefficients whose principal symbol is `q(x, ξ) • id` with `q` real and `q(x, ξ) ≥ μ ‖ξ‖²`,
`μ > 0`. Then the principal symbol minus `z`, corrected by the cutoff at the origin, is elliptic
with parameter on every open set `Λ` of spectral parameters in a half plane `Re z ≤ r₀` with
`8 r₀ ≤ 1` and `4 r₀ ≤ μ`. -/
theorem isElliptic_ofDifferentialSymbol_sub_spectralParameter_add_originCutoff {ι : Type*}
    {k : ι → ℕ} (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n)
    (b : ι → CoordinateSpace n → V →L[ℂ] V) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
    (hk : ∀ i ∈ s, k i ≤ 2) {q : CoordinateSpace n × CoordinateSpace n → ℝ} {μ r₀ : ℝ}
    (hμ : 0 < μ) (hq : ∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ q (x, ξ))
    (hprin : ∀ x ξ, differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V)
    (h₁ : 8 * r₀ ≤ 1) (h₂ : 4 * r₀ ≤ μ) (hΛ : ∀ z ∈ Λ, z.re ≤ r₀) :
    (ofDifferentialSymbol 2 {i ∈ s | k i = 2} v b (fun i hi => hb i (Finset.mem_filter.1 hi).1)
        (fun i hi => hk i (Finset.mem_filter.1 hi).1) - spectralParameter V + originCutoff V :
      ParameterSymbol n Λ V V 2).IsElliptic :=
  isElliptic_sub_spectralParameter_add_originCutoff hμ hq
    (fun x ξ z hz => by rw [coefficient_ofDifferentialSymbol _ _ _ _ _ _ x ξ hz, hprin])
    h₁ h₂ hΛ

/-! ### Quasi-homogeneity and the cut-off expansion -/

/-- If `a` is quasi-homogeneous of degree `2`, the corrected leading symbol `a - z + ψ` is
quasi-homogeneous of degree `2` above the radius `2`, where the cutoff `ψ` at the origin
vanishes. -/
theorem IsQuasiHomogeneous.isQuasiHomogeneousAbove_sub_spectralParameter_add_originCutoff
    {a : ParameterSymbol n Λ V V 2} (ha : a.IsQuasiHomogeneous 2) :
    (a - spectralParameter V + originCutoff V).IsQuasiHomogeneousAbove 2 2 :=
  ((ha.sub isQuasiHomogeneous_spectralParameter).isQuasiHomogeneousAbove 2).add
    (isQuasiHomogeneousAbove_originCutoff 2)

/-- At frequencies of norm at least `2` the cutoff at the origin vanishes, so the corrected leading
symbol is `a - z` there. -/
theorem coefficient_sub_spectralParameter_add_originCutoff_of_two_le_norm
    {a : ParameterSymbol n Λ V V 2} (x : CoordinateSpace n) {ξ : CoordinateSpace n}
    (hξ : 2 ≤ ‖ξ‖) {z : ℂ} (hz : z ∈ Λ) :
    (a - spectralParameter V + originCutoff V).coefficient ((x, ξ), z) =
      a.coefficient ((x, ξ), z) - z • ContinuousLinearMap.id ℂ V := by
  rw [coefficient_add, coefficient_sub, Pi.add_apply, Pi.sub_apply,
    coefficient_spectralParameter x ξ hz, coefficient_originCutoff_of_two_le_norm x (.inl hξ),
    add_zero]

/-- **The cut-off expansion of `P - z`.** For a differential operator `P` of order `2` with smooth
coefficients, the symbol of `P - z` is `a₀ + a₁ + a₂ - ψ`, where `a₀` is the principal symbol
minus `z` corrected by the cutoff `ψ` at the origin, and `a₁`, `a₂` are the symbols of the
summands of orders `1` and `0`. The leading term `a₀` is elliptic with parameter near the
negative real axis for an operator of Laplace type
(`TauCeti.ParameterSymbol.isElliptic_ofDifferentialSymbol_sub_spectralParameter_add_originCutoff`)
and quasi-homogeneous of degree `2` above the radius `2`, `a₁` and `a₂` are quasi-homogeneous of
degrees `1` and `0` (`TauCeti.ParameterSymbol.isQuasiHomogeneous_ofDifferentialSymbol`), and `ψ`
is smoothing (`TauCeti.ParameterSymbol.isSmoothing_originCutoff`). -/
theorem ofDifferentialSymbol_sub_spectralParameter_eq {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2) :
    (ofDifferentialSymbol 2 s v b hb hk - spectralParameter V : ParameterSymbol n Λ V V 2) =
      (ofDifferentialSymbol 2 {i ∈ s | k i = 2} v b
          (fun i hi => hb i (Finset.mem_filter.1 hi).1)
          (fun i hi => hk i (Finset.mem_filter.1 hi).1) - spectralParameter V + originCutoff V) +
        inclusion (by norm_num) (ofDifferentialSymbol 1 {i ∈ s | k i = 1} v b
          (fun i hi => hb i (Finset.mem_filter.1 hi).1)
          (fun i hi => (Finset.mem_filter.1 hi).2.le)) +
        inclusion (by norm_num) (ofDifferentialSymbol 0 {i ∈ s | k i = 0} v b
          (fun i hi => hb i (Finset.mem_filter.1 hi).1)
          (fun i hi => (Finset.mem_filter.1 hi).2.le)) -
        originCutoff V :=
  ext_of_mem fun x ξ z hz => by
    simp only [coefficient_sub, coefficient_add, coefficient_inclusion, Pi.sub_apply,
      Pi.add_apply, coefficient_ofDifferentialSymbol _ _ _ _ _ _ x ξ hz,
      differentialSymbol_eq_sum_range_filter 2 s v b hk (x, ξ), Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    abel

end ParameterSymbol

/-! ### The Balakrishnan integral of the corrected resolvent symbol -/

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {σ : ℝ}

/-- **The principal symbol of a negative power of an operator of Laplace type.** Let `a` be a
symbol of order `2` whose corrected leading symbol `a - z + ψ` is elliptic with parameter on a set
`Λ` of spectral parameters containing the closed negative real axis, as
`TauCeti.ParameterSymbol.isElliptic_sub_spectralParameter_add_originCutoff` provides when the
values of `a` are `q(x, ξ) • id` with `q(x, ξ) ≥ μ ‖ξ‖²`. Let `0 < σ < 1` (the hypothesis
`-2 - 2 σ + 2 < 0`). At a frequency `‖ξ‖ ≥ 2` where `a((x, ξ), z) = q • id` with `q > 0`, the
Balakrishnan integral of the inverse of `a - z + ψ` is the power `q ^ (-σ)`. For the principal
symbol of an operator `P` of Laplace type this is the principal symbol `σ(P)(x, ξ) ^ (-σ)` of
`P ^ (-σ)`, homogeneous of degree `-2 σ`. -/
theorem coefficient_balakrishnanIntegral_inverse_sub_spectralParameter_add_originCutoff
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : -2 - 2 * σ + 2 < 0)
    {a : ParameterSymbol n Λ V V 2} (h : (a - spectralParameter V + originCutoff V).IsElliptic)
    {x ξ : CoordinateSpace n} (hξ : 2 ≤ ‖ξ‖) {q : ℝ} (hq : 0 < q)
    (ha : ∀ z ∈ Λ, a.coefficient ((x, ξ), z) = (q : ℂ) • ContinuousLinearMap.id ℂ V) :
    (((a - spectralParameter V + originCutoff V).inverse h).balakrishnanIntegral hΛ hσ
      hm).coefficient (x, ξ) = (q ^ (-σ) : ℝ) • ContinuousLinearMap.id ℂ V := by
  rw [← ContinuousLinearMap.one_def]
  refine coefficient_balakrishnanIntegral_inverse_of_smul_one hΛ hσ (by linarith) hm h hq
    fun t ht ↦ ?_
  have hmem : -(t : ℂ) ∈ Λ := by simpa using hΛ (-t) (by linarith)
  rw [coefficient_sub_spectralParameter_add_originCutoff_of_two_le_norm x hξ hmem,
    ha _ hmem, ← ContinuousLinearMap.one_def, ← sub_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  ring

end ParameterSymbol

/-! ### Seeley's resolvent parametrix -/

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] {ι : Type*} {k : ι → ℕ} (s : Finset ι)
  (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
  (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2)

/-- **The cut-off expansion of `P - z`.** For a differential operator `P = ∑ i ∈ s, bᵢ(x) ∂^{vᵢ}`
of order at most `2`, the sequence `(a₀, a₁, a₂, 0, 0, …)` of parameter-dependent symbols of
orders `2 - j`. Here `a₀ = p₂ - z + ψ` is the principal symbol minus `z`, corrected by the cutoff
at the origin `ψ` (`TauCeti.ParameterSymbol.originCutoff`), and `a₁`, `a₂` are the symbols of the
summands of orders `1` and `0`. Its terms add up to the symbol of `P - z` plus `ψ`
(`TauCeti.ParameterSymbol.sum_coefficient_cutoffExpansion`). For an operator of Laplace type its
leading term is elliptic with parameter on a neighbourhood of the closed negative real axis
(`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`), and every term is quasi-homogeneous
above the radius `2` (`TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_cutoffExpansion`). -/
def cutoffExpansion : (j : ℕ) → ParameterSymbol n Λ V V (2 - j)
  | 0 => inclusion (by simp) (ofDifferentialSymbol 2 {i ∈ s | k i = 2} v b
      (fun i hi => hb i (Finset.mem_filter.1 hi).1) (fun i hi => hk i (Finset.mem_filter.1 hi).1) -
        spectralParameter V + originCutoff V)
  | 1 => inclusion (by norm_num) (ofDifferentialSymbol 1 {i ∈ s | k i = 1} v b
      (fun i hi => hb i (Finset.mem_filter.1 hi).1) (fun i hi => (Finset.mem_filter.1 hi).2.le))
  | 2 => inclusion (by norm_num) (ofDifferentialSymbol 0 {i ∈ s | k i = 0} v b
      (fun i hi => hb i (Finset.mem_filter.1 hi).1) (fun i hi => (Finset.mem_filter.1 hi).2.le))
  | _ + 3 => 0

@[simp]
theorem coefficient_cutoffExpansion_zero :
    (cutoffExpansion (Λ := Λ) s v b hb hk 0).coefficient =
      (ofDifferentialSymbol 2 {i ∈ s | k i = 2} v b (fun i hi => hb i (Finset.mem_filter.1 hi).1)
        (fun i hi => hk i (Finset.mem_filter.1 hi).1) - spectralParameter V + originCutoff V :
          ParameterSymbol n Λ V V 2).coefficient := by
  simp [cutoffExpansion]

@[simp]
theorem coefficient_cutoffExpansion_one :
    (cutoffExpansion (Λ := Λ) s v b hb hk 1).coefficient =
      (ofDifferentialSymbol 1 {i ∈ s | k i = 1} v b (fun i hi => hb i (Finset.mem_filter.1 hi).1)
        (fun i hi => (Finset.mem_filter.1 hi).2.le) :
          ParameterSymbol n Λ V V (1 : ℕ)).coefficient := by
  simp [cutoffExpansion]

@[simp]
theorem coefficient_cutoffExpansion_two :
    (cutoffExpansion (Λ := Λ) s v b hb hk 2).coefficient =
      (ofDifferentialSymbol 0 {i ∈ s | k i = 0} v b (fun i hi => hb i (Finset.mem_filter.1 hi).1)
        (fun i hi => (Finset.mem_filter.1 hi).2.le) :
          ParameterSymbol n Λ V V (0 : ℕ)).coefficient := by
  simp [cutoffExpansion]

@[simp]
theorem cutoffExpansion_add_three (j : ℕ) : cutoffExpansion (Λ := Λ) s v b hb hk (j + 3) = 0 := by
  simp [cutoffExpansion]

/-- The terms `a_j` of the cut-off expansion with `j ≥ 3` vanish. -/
theorem coefficient_cutoffExpansion_of_three_le {j : ℕ} (hj : 3 ≤ j) :
    (cutoffExpansion (Λ := Λ) s v b hb hk j).coefficient = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
  simp

/-- **The cut-off expansion adds up to `P - z` plus the cutoff.** For `N ≥ 3`, the first `N` terms
of the cut-off expansion of `P - z` add up to the symbol of `P - z` plus the cutoff at the origin,
taken at any order `m'`. -/
theorem sum_coefficient_cutoffExpansion {m' : ℝ} {N : ℕ} (hN : 3 ≤ N) :
    ∑ j ∈ Finset.range N, (cutoffExpansion (Λ := Λ) s v b hb hk j).coefficient =
      (ofDifferentialSymbol 2 s v b hb hk - spectralParameter V :
        ParameterSymbol n Λ V V 2).coefficient +
          (originCutoff V : ParameterSymbol n Λ V V m').coefficient := by
  rw [← Finset.sum_subset (Finset.range_mono hN) fun j _ hj =>
    coefficient_cutoffExpansion_of_three_le s v b hb hk (by simpa using hj)]
  funext ⟨⟨x, ξ⟩, z⟩
  by_cases hz : z ∈ Λ
  · have h := congrArg (fun a : ParameterSymbol n Λ V V 2 => a.coefficient ((x, ξ), z))
      (ofDifferentialSymbol_sub_spectralParameter_eq (Λ := Λ) s v b hb hk)
    simp only [coefficient_sub, coefficient_add, coefficient_inclusion, Pi.sub_apply,
      Pi.add_apply] at h
    simp only [Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      coefficient_cutoffExpansion_zero, coefficient_cutoffExpansion_one,
      coefficient_cutoffExpansion_two, coefficient_add, coefficient_sub, Pi.add_apply,
      Pi.sub_apply, h, coefficient_originCutoff x ξ hz]
    abel
  · have hz' : ((x, ξ), z).2 ∉ Λ := hz
    simp [Finset.sum_apply, coefficient_of_notMem _ _ hz']

/-- **Parameter-ellipticity of the leading term of the cut-off expansion.** For an operator of
Laplace type, whose principal symbol is `q(x, ξ) • id` with `q` real and `q(x, ξ) ≥ μ ‖ξ‖²`,
`μ > 0`, the leading term of the cut-off expansion of `P - z` is elliptic with parameter on every
open set `Λ` of spectral parameters in a half plane `Re z ≤ r₀` with `8 r₀ ≤ 1` and `4 r₀ ≤ μ`. -/
theorem isElliptic_cutoffExpansion_zero {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    {μ r₀ : ℝ} (hμ : 0 < μ) (hq : ∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ q (x, ξ))
    (hprin : ∀ x ξ, differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V)
    (h₁ : 8 * r₀ ≤ 1) (h₂ : 4 * r₀ ≤ μ) (hΛ : ∀ z ∈ Λ, z.re ≤ r₀) :
    (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic := by
  have h := isElliptic_ofDifferentialSymbol_sub_spectralParameter_add_originCutoff s v b hb hk hμ
    hq hprin h₁ h₂ hΛ
  exact ⟨fun x ξ z hz => by simpa using h.isInvertible x ξ z hz,
    fun K hK => (h.exists_bound K hK).imp fun C hC x hx ξ z hz => by simpa using hC x hx ξ z hz⟩

/-- **Quasi-homogeneity of the cut-off expansion.** The term `a_j` of the cut-off expansion of
`P - z` is quasi-homogeneous of degree `2 - j` above the radius `2`, where the cutoff at the
origin vanishes. -/
theorem isQuasiHomogeneousAbove_cutoffExpansion (j : ℕ) :
    (cutoffExpansion (Λ := Λ) s v b hb hk j).IsQuasiHomogeneousAbove (2 - j) 2 := by
  match j with
  | 0 =>
    rw [cutoffExpansion]
    exact ((((isQuasiHomogeneous_ofDifferentialSymbol 2 _ v b _ _ (d := 2)
      fun i hi => (Finset.mem_filter.1 hi).2).congr_degree (by norm_num)
      ).isQuasiHomogeneousAbove_sub_spectralParameter_add_originCutoff).inclusion _).congr_degree
      (by simp)
  | 1 =>
    rw [cutoffExpansion]
    exact (((isQuasiHomogeneous_ofDifferentialSymbol 1 _ v b _ _ (d := 1)
      fun i hi => (Finset.mem_filter.1 hi).2).isQuasiHomogeneousAbove 2).inclusion _).congr_degree
      (by norm_num)
  | 2 =>
    rw [cutoffExpansion]
    exact (((isQuasiHomogeneous_ofDifferentialSymbol 0 _ v b _ _ (d := 0)
      fun i hi => (Finset.mem_filter.1 hi).2).isQuasiHomogeneousAbove 2).inclusion _).congr_degree
      (by norm_num)
  | j + 3 =>
    rw [cutoffExpansion_add_three]
    exact isQuasiHomogeneousAbove_zero

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- The composition terms of the symbol of `P - z` with a symbol `B` are those of the first
`M ≥ 3` terms of the cut-off expansion, minus those of the cutoff at the origin. -/
private theorem coefficient_sharpTerm_sub_spectralParameter_eq_sum_sub {M : ℕ} (hM : 3 ≤ M)
    {m' μ : ℝ} (B : ParameterSymbol n Λ V V μ) (j : ℕ) :
    ((ofDifferentialSymbol 2 s v b hb hk - spectralParameter V :
      ParameterSymbol n Λ V V 2).sharpTerm B j).coefficient =
        ∑ i ∈ Finset.range M, ((cutoffExpansion s v b hb hk i).sharpTerm B j).coefficient -
          ((originCutoff V : ParameterSymbol n Λ V V m').sharpTerm B j).coefficient := by
  -- The sum `E` of the first `M` terms of the expansion is the symbol of `P - z` plus the cutoff.
  set E : ParameterSymbol n Λ V V 2 := ∑ i ∈ Finset.range M,
    inclusion (sub_le_self _ (Nat.cast_nonneg i)) (cutoffExpansion s v b hb hk i)
  have hE : E.coefficient = (ofDifferentialSymbol 2 s v b hb hk - spectralParameter V :
      ParameterSymbol n Λ V V 2).coefficient +
        (originCutoff V : ParameterSymbol n Λ V V m').coefficient := by
    rw [← sum_coefficient_cutoffExpansion s v b hb hk hM]
    simp [E, coefficient_sum]
  rw [eq_sub_iff_add_eq, ← coefficient_sharpTerm_eq_add_left hE B j,
    coefficient_sharpTerm_eq_sum_left (Finset.range M) (fun _ => (1 : ℂ))
      (cutoffExpansion s v b hb hk) (by simp [E, coefficient_sum])]
  simp

/-- **Seeley's resolvent parametrix of `P - z`.** Let `P` be a differential operator of order at
most `2` whose cut-off expansion has a leading term elliptic with parameter, as for an operator
of Laplace type on a neighbourhood of the closed negative real axis
(`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`), and let `N : ℕ`. The sum
`Bₙ = ∑_{j < N} qⱼ` of the first `N` terms of the formal right inverse of the cut-off expansion
inverts the symbol of `P - z` from the right up to order `-N`: the three composition terms of the
symbol of `P - z` with `Bₙ` add up to the identity plus a parameter-dependent symbol `r` of order
`-N`. Since the symbol of `P - z` is polynomial of degree `2` in the frequency, these are all its
composition terms with `Bₙ`. Unlike the truncated parametrix of the symbol of `P - z` itself
(`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightParametrix`), this holds at every
spectral parameter of `Λ`, including `z = 0`, where the symbol of `P - z` is not elliptic with
parameter: the cutoff at the origin only adds smoothing terms. -/
theorem exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic) (N : ℕ) :
    ∃ r : ParameterSymbol n Λ V V (-(N : ℝ)), ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ j ∈ Finset.range 3, ((ofDifferentialSymbol 2 s v b hb hk - spectralParameter V :
          ParameterSymbol n Λ V V 2).sharpTerm
            (expansionRightParametrix (cutoffExpansion s v b hb hk) he N) j).coefficient
              ((x, ξ), z) =
        ContinuousLinearMap.id ℂ V + r.coefficient ((x, ξ), z) := by
  set e := cutoffExpansion (Λ := Λ) s v b hb hk
  set B := expansionRightParametrix e he N
  set M := max N 3
  set ψ : ParameterSymbol n Λ V V (2 - N) := originCutoff V
  obtain ⟨r₀, hr₀⟩ :=
    exists_sum_sum_coefficient_sharpTerm_expansionRightParametrix_eq_add e he M M N
  have hMN : -((min (min M M) N : ℕ) : ℝ) ≤ -(N : ℝ) := by
    rw [show min (min M M) N = N by omega]
  -- The cutoff terms `sharpTerm ψ B k` have order `-N - k`.
  have hψ (k : ℕ) : (2 - N : ℝ) + -2 - k ≤ -(N : ℝ) := by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨inclusion hMN r₀ - ∑ k ∈ Finset.range M, inclusion (hψ k) (ψ.sharpTerm B k),
    fun x ξ z hz => ?_⟩
  have hPterm (j : ℕ) : ((ofDifferentialSymbol 2 s v b hb hk - spectralParameter V :
      ParameterSymbol n Λ V V 2).sharpTerm B j).coefficient ((x, ξ), z) =
        ∑ i ∈ Finset.range M, ((e i).sharpTerm B j).coefficient ((x, ξ), z) -
          (ψ.sharpTerm B j).coefficient ((x, ξ), z) := by
    rw [coefficient_sharpTerm_sub_spectralParameter_eq_sum_sub s v b hb hk (le_max_right N 3)
      (m' := 2 - N) B j]
    simp [Finset.sum_apply, e, ψ, M]
  -- The symbol of `P - z` is polynomial of degree `2`, so its terms `k ≥ 3` vanish.
  have hsum : ∑ j ∈ Finset.range 3, ((ofDifferentialSymbol 2 s v b hb hk - spectralParameter V :
      ParameterSymbol n Λ V V 2).sharpTerm B j).coefficient ((x, ξ), z) =
        ∑ j ∈ Finset.range M, ((ofDifferentialSymbol 2 s v b hb hk - spectralParameter V :
          ParameterSymbol n Λ V V 2).sharpTerm B j).coefficient ((x, ξ), z) :=
    Finset.sum_subset (Finset.range_mono (le_max_right N 3)) fun j _ hj =>
      coefficient_sharpTerm_eq_zero_of_coordinateDeriv_eq_zero (d := 3)
        (fun y z hz w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero s v
          b hb hk y hz (by omega)) B (by simpa using hj) x ξ hz
  rw [hsum, Finset.sum_congr rfl fun j _ => hPterm j, Finset.sum_sub_distrib, Finset.sum_comm,
    hr₀ x ξ hz]
  simp [coefficient_sum, Finset.sum_apply, add_sub_assoc]

end ParameterSymbol

/-! ### The symbol of the negative powers -/

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {ι : Type*} {k : ι → ℕ} (s : Finset ι)
  (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
  (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2) {σ : ℝ}

/-- **Seeley's symbol of a negative power of an operator of Laplace type is classical.** Let `P`
be a differential operator of order at most `2` whose principal symbol is `q(x, ξ) • id` with `q`
real and positive at nonzero frequencies, and whose cut-off expansion has a leading term elliptic
with parameter on a set `Λ` of spectral parameters containing the closed negative real axis, as
for an operator of Laplace type (`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`). Let
`0 < σ < 1` (the hypothesis `-2 - 2 σ + 2 < 0`). Then there are an asymptotic sum `B` of the
formal right inverse of the cut-off expansion of `P - z` (Seeley's resolvent symbol) and a
classical symbol `c` of order `-2 σ` equal to the Balakrishnan integral
`(sin (π σ) / π) ∫₀^∞ t ^ (-σ) B(-t) dt` of `B`. This `c` is Seeley's candidate symbol for
`P ^ (-σ)`, with principal symbol `q(x, ξ) ^ (-σ) • id` at frequencies `‖ξ‖ > 2`. -/
theorem exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : -2 - 2 * σ + 2 < 0)
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic)
    {q : CoordinateSpace n × CoordinateSpace n → ℝ} (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hprin : ∀ x ξ, differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V) :
    ∃ (B : ParameterSymbol n Λ V V (-2)) (c : ClassicalSymbol n V V (-2 - 2 * σ + 2)),
      IsAsymptoticSum (m := fun j : ℕ ↦ -2 - j) (inclusion (by simp) B)
        (expansionRightInverseTerms (cutoffExpansion s v b hb hk) he) ∧
      c.toSymbol = B.balakrishnanIntegral hΛ hσ hm ∧
      ∀ x ξ, 2 < ‖ξ‖ →
        c.principal.coefficient (x, ξ) = (q (x, ξ) ^ (-σ) : ℝ) • ContinuousLinearMap.id ℂ V := by
  obtain ⟨B, c, hB, hc, hprincipal⟩ :=
    exists_classicalSymbol_principal_eq_balakrishnanIntegral_expansionRightInverseTerms_zero hΛ hσ
      hm (cutoffExpansion s v b hb hk) he (isQuasiHomogeneousAbove_cutoffExpansion s v b hb hk)
  refine ⟨B, c, hB, hc, fun x ξ hξ => ?_⟩
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hξ
    linarith
  rw [hprincipal x ξ hξ hξ0, ← ContinuousLinearMap.one_def]
  refine coefficient_balakrishnanIntegral_eq_rpow_smul_one hΛ hσ (by linarith) _ _ (hq x ξ hξ0)
    fun t ht => ?_
  -- Along the negative real axis, at `‖ξ‖ ≥ 2`, the leading term is `(q(x, ξ) + t) • 1`.
  have hmem : -(t : ℂ) ∈ Λ := by simpa using hΛ (-t) (by linarith)
  have h0 : (cutoffExpansion (Λ := Λ) s v b hb hk 0).coefficient ((x, ξ), -(t : ℂ)) =
      (q (x, ξ) + t) • (1 : V →L[ℂ] V) := by
    simp [coefficient_cutoffExpansion_zero,
      coefficient_sub_spectralParameter_add_originCutoff_of_two_le_norm x hξ.le hmem,
      coefficient_ofDifferentialSymbol _ _ _ _ _ _ x ξ hmem, hprin, add_smul,
      ContinuousLinearMap.one_def, Complex.coe_smul]
  rw [coefficient_expansionRightInverseTerms_zero, ← coefficient_inverse _ he, ← h0]
  exact coefficient_inverse_comp_coefficient he x ξ hmem

omit [CompleteSpace V] in
/-- The principal symbol `q(x, ξ) • id` of an operator of order `2` is homogeneous of degree `2` in
the frequency, so a homogeneous term of degree `-2 σ` equal to `q(x, ξ) ^ (-σ) • id` at the
frequencies `‖ξ‖ > 2` is equal to it at every nonzero frequency. -/
private theorem coefficient_eq_rpow_smul_of_two_lt_norm
    {q : CoordinateSpace n × CoordinateSpace n → ℝ} (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hprin : ∀ x ξ, differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V)
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V (-2 - 2 * σ + 2))
    (ha : ∀ x ξ, 2 < ‖ξ‖ →
      a.coefficient (x, ξ) = (q (x, ξ) ^ (-σ) : ℝ) • ContinuousLinearMap.id ℂ V)
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    a.coefficient (x, ξ) = (q (x, ξ) ^ (-σ) : ℝ) • ContinuousLinearMap.id ℂ V := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim _ _
  -- Rescale `ξ` to the frequency `t ξ` of norm `3`.
  set t : ℝ := 3 / ‖ξ‖
  have ht : 0 < t := div_pos three_pos (norm_pos_iff.2 hξ)
  have htξ : 2 < ‖t • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hξ)]
    norm_num
  -- `q(x, t ξ) = t² q(x, ξ)`, read off the action of the principal symbol on a nonzero vector.
  have hqt : q (x, t • ξ) = t ^ 2 * q (x, ξ) := by
    have h := differentialSymbol_smul_snd {i ∈ s | k i = 2} v b (d := 2)
      (fun i hi ↦ (Finset.mem_filter.1 hi).2) x ξ t
    rw [hprin, hprin] at h
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hw' := congrArg (fun A : V →L[ℂ] V ↦ A w) h
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← Complex.coe_smul] at hw'
    exact_mod_cast smul_left_injective ℂ hw hw'
  have hpow : (t ^ 2 * q (x, ξ)) ^ (-σ) = t ^ (-2 - 2 * σ + 2) * q (x, ξ) ^ (-σ) := by
    rw [Real.mul_rpow (by positivity) (hq x ξ hξ).le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    congr 2
    push_cast
    ring
  have h := a.homogeneous x ξ t ht
  rw [ha x (t • ξ) htξ, hqt, hpow, mul_smul] at h
  have hne : t ^ (-2 - 2 * σ + 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  simpa [inv_smul_smul₀ hne] using (congrArg (fun A ↦ (t ^ (-2 - 2 * σ + 2))⁻¹ • A) h).symm

/-- **The Balakrishnan integrals of Seeley's truncated parametrices are classical up to any
order.** In the setting of
`TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion`, there is a
classical symbol `c` of order `-2 σ`, with principal symbol `q(x, ξ) ^ (-σ) • id` at every nonzero
frequency, such that for every `N` the Balakrishnan integral
`(sin (π σ) / π) ∫₀^∞ t ^ (-σ) Bₙ(-t) dt` of the sum `Bₙ` of the first `N` terms of Seeley's
resolvent parametrix of `P - z` (`TauCeti.ParameterSymbol.expansionRightParametrix` of
`TauCeti.ParameterSymbol.cutoffExpansion`) is `c` up to a symbol of order `-N - 2 σ`, the same `c`
serving every `N`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_expansionRightParametrix_eq_sub
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : -2 - 2 * σ + 2 < 0)
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic)
    {q : CoordinateSpace n × CoordinateSpace n → ℝ} (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hprin : ∀ x ξ, differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V) :
    ∃ c : ClassicalSymbol n V V (-2 - 2 * σ + 2),
      (∀ x ξ, ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = (q (x, ξ) ^ (-σ) : ℝ) • ContinuousLinearMap.id ℂ V) ∧
      ∀ N : ℕ, ∃ d : Symbol n V V (-2 - N - 2 * σ + 2),
        (expansionRightParametrix (cutoffExpansion s v b hb hk) he N).balakrishnanIntegral hΛ hσ
            hm =
          c.toSymbol - Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) d := by
  obtain ⟨B, c, hB, hc, hprincipal⟩ :=
    exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion s v b hb hk hΛ hσ hm he hq hprin
  refine ⟨c, fun x ξ hξ ↦
    coefficient_eq_rpow_smul_of_two_lt_norm s v b hq hprin _ hprincipal hξ, fun N ↦ ?_⟩
  -- `Bₙ` is the partial sum of the asymptotic sum `B` of the terms of the parametrix. This is its
  -- definition, but the body of `expansionRightParametrix` is not exposed outside its module, so
  -- we compare coefficients instead.
  have hBN : expansionRightParametrix (cutoffExpansion s v b hb hk) he N =
      ∑ j ∈ Finset.range N, inclusion (sub_le_self (-2) (Nat.cast_nonneg j))
        (expansionRightInverseTerms (cutoffExpansion s v b hb hk) he j) :=
    coefficient_injective (by simp [coefficient_sum])
  obtain ⟨d, hd⟩ := hB.exists_balakrishnanIntegral_sum_eq_sub hΛ hσ hm N
  exact ⟨d, by rw [hBN, hd, hc]⟩

/-- **Seeley's symbol of a negative power, cut off in the position.** In the setting of
`exists_classicalSymbol_forall_balakrishnanIntegral_expansionRightParametrix_eq_sub` (namespace
`TauCeti.ParameterSymbol`), let `ψ` be a smooth real function of the position, such as a cutoff
function of a chart. There is a classical symbol `c` of order `-2 σ`, with principal symbol
`ψ(x) q(x, ξ) ^ (-σ) • id` at every nonzero frequency and vanishing at the positions where `ψ`
vanishes, such that for every `N` the Balakrishnan integral of `ψ Bₙ`, the product of `ψ` with
the sum `Bₙ` of the first `N` terms of Seeley's resolvent parametrix of `P - z`, is `c` up to a
symbol of order `-N - 2 σ` that also vanishes where `ψ` vanishes. The same `c` serves every
`N`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_expansionRightParametrix
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : (0 + -2) - 2 * σ + 2 < 0)
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic)
    {q : CoordinateSpace n × CoordinateSpace n → ℝ} (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hprin : ∀ x ξ, differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ClassicalSymbol n V V (-2 - 2 * σ + 2),
      (∀ x ξ, ξ ≠ 0 → c.principal.coefficient (x, ξ) =
        (ψ x * q (x, ξ) ^ (-σ)) • ContinuousLinearMap.id ℂ V) ∧
      (∀ x, ψ x = 0 → ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ R : Symbol n V V ((-2 - N) - 2 * σ + 2),
        (∀ x, ψ x = 0 → ∀ ξ, R.coefficient (x, ξ) = 0) ∧
        ∀ p, (((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp (expansionRightParametrix (cutoffExpansion s v b hb hk) he
            N)).balakrishnanIntegral hΛ hσ hm).coefficient p =
          c.toSymbol.coefficient p - R.coefficient p := by
  obtain ⟨c, hprin', hd⟩ :=
    exists_classicalSymbol_forall_balakrishnanIntegral_expansionRightParametrix_eq_sub s v b hb hk
      hΛ hσ (by linarith) he hq hprin
  have hψc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := Complex.ofRealCLM.contDiff.comp hψ
  refine ⟨c.smulLeft hψc, fun x ξ hξ ↦ ?_, fun x hx ξ ↦ by simp [hx], fun N ↦ ?_⟩
  · rw [ClassicalSymbol.coefficient_principal_smulLeft, hprin' x ξ hξ, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.coe_smul, smul_smul]
  -- The first `N` terms give `c` minus a symbol `d` of order `-N - 2 σ`, multiplied by `ψ`.
  obtain ⟨d, hd⟩ := hd N
  refine ⟨Symbol.smulLeft hψc d, fun x hx ξ ↦ by simp [hx], fun p ↦ ?_⟩
  rw [balakrishnanIntegral_ofSpatial_comp, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    Symbol.coefficient_ofSpatial, hd, Symbol.coefficient_sub, Symbol.coefficient_inclusion]
  simp

end ParameterSymbol

end TauCeti

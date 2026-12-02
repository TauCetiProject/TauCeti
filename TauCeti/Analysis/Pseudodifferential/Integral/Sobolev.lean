/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Averaging.Basic
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Distribution

/-!
# Parameter integrals of symbols as Bochner integrals of Sobolev operators

Let `a_y`, `y ∈ Y`, be a family of symbols of order `m` on `ℝⁿ` over a compact parameter space
`Y` with a finite measure `μ`, whose spatial jets are jointly continuous in `y` and `(x, ξ)` and
whose symbol estimates hold with constants independent of `y`. These are the hypotheses under
which the coefficient integral `∫ a_y dμ(y)` is a symbol of order `m` (`TauCeti.Symbol.integral`);
the Haar average of a symbol over a compact group is the main example
(`TauCeti.Symbol.average`). If all `a_y` vanish at positions outside one compact set, their
quantizations are bounded operators `Op(a_y) : H^s → H^{s - m}` for every real `s`
(`TauCeti.Symbol.quantizeSobolev`). This file shows that the operator of the integral is the
integral of the operators, as a Bochner integral in `H^{s - m}`:

`Op(∫ a_y dμ(y)) u = ∫ Op(a_y) u dμ(y)` for every `u ∈ H^s`

(`TauCeti.Symbol.quantizeSobolev_integral_apply`). Consequently a bound `‖Op(a_y)‖ ≤ C` on the
operator norms, uniform in `y`, gives `‖Op(∫ a_y dμ(y))‖ ≤ μ(Y) C`
(`TauCeti.Symbol.norm_quantizeSobolev_integral_le`). For the Haar average of a symbol over a
compact group acting on `ℝⁿ` and on the coefficient spaces, the averaged operator is the average
of the operators of the transported symbols `g • a`
(`TauCeti.Symbol.quantizeSobolev_average_apply`), and a probability average has operator norm at
most `sup_g ‖Op(g • a)‖` (`TauCeti.Symbol.norm_quantizeSobolev_average_le_of_probability`).

## The integrand

The integrand `y ↦ Op(a_y) u` is continuous into `H^{s - m}`
(`TauCeti.Symbol.continuous_quantizeSobolev_apply_of_continuous_jets`), hence Bochner integrable
over the compact space `Y`. This is not a consequence of continuity of `y ↦ a_y` in the symbol
class of order `m`, which fails in general. For a smooth compactly supported `χ` and a smooth
compactly supported `ψ` equal to `1` near `0`, the family `a_t(x, ξ) = χ(x) ψ(t ξ)`, `t ∈ [0, 1]`,
has jointly continuous jets and estimates of order `0` uniform in `t`, but for `t > 0` the
difference `a_t - a_0 = χ(x) (ψ(t ξ) - 1)` equals `-χ(x)` at large frequencies, so `t ↦ a_t` is
not continuous at `0` in the symbols of order `0`. The proof uses two weaker facts.

* **Continuity in larger orders.** Jointly continuous jets and uniform estimates of order `m`
  make `y ↦ a_y` continuous into the symbols of every order `m' > m`
  (`TauCeti.Symbol.continuous_inclusion_of_continuous_jets`): on bounded frequencies the jets are
  uniformly continuous on compact sets, and at large frequencies `⟨ξ⟩ ^ (m - m')` is small. So
  `y ↦ Op(a_y) : H^{s + 1} → H^{s - m}`, read in order `m + 1`, is continuous in operator norm
  (`TauCeti.Symbol.continuous_quantizeSobolev`).
* **Uniform bounds.** The operator norms `‖Op(a_y)‖_{H^s → H^{s - m}}` are bounded uniformly in
  `y`, since they are controlled by finitely many symbol seminorms
  (`TauCeti.Symbol.exists_forall_norm_quantizeSobolev_le`). So the family is equicontinuous, and
  the set of `u ∈ H^s` at which `y ↦ Op(a_y) u` is continuous is closed. It contains the dense
  subspace of Schwartz functions, which lie in `H^{s + 1}`, hence it is all of `H^s`.

The identity of the integrals then holds on Schwartz functions, where both sides are the
tempered distributions `φ ↦ ∫∫ φ(x) Op(a_y) u (x) dμ(y) dx`, by
`TauCeti.Symbol.quantizeSchwartzValue_integral` and Fubini's theorem; both sides are continuous
in `u`, and Schwartz functions are dense in `H^s`.

## Main results

* `TauCeti.Symbol.continuous_inclusion_of_continuous_jets`: a family with jointly continuous
  jets and uniform estimates of order `m` is continuous into the symbols of order `m' > m`.
* `TauCeti.Symbol.hasCompactSpatialSupport_integral`: the integral of a family vanishing at
  positions outside a fixed compact set has compact spatial support.
* `TauCeti.Symbol.exists_forall_norm_quantizeSobolev_le`: uniform operator norm bounds.
* `TauCeti.Symbol.continuous_quantizeSobolev_apply_of_continuous_jets`: continuity of the
  integrand.
* `TauCeti.Symbol.quantizeSobolev_integral_apply`,
  `TauCeti.Symbol.norm_quantizeSobolev_integral_le`: the operator of the integral is the Bochner
  integral of the operators, with operator norm at most `μ(Y) sup_y ‖Op(a_y)‖`.
* `TauCeti.Symbol.quantizeSobolev_average_apply`,
  `TauCeti.Symbol.norm_quantizeSobolev_average_le`,
  `TauCeti.Symbol.norm_quantizeSobolev_average_le_of_probability`: the same for Haar averages.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Chapter III, proof of Theorem 9.7,
  p. 214: compact-group averaging of operators.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open TopologicalSpace (Compacts)
open scoped ContDiff BesselPotentialSpace SchwartzMap FourierTransform RealInnerProductSpace

namespace TauCeti.Symbol

section Continuity

variable {Y : Type*} [TopologicalSpace Y]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ}
  (a : Y → Symbol n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a y).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))

include hjets in
/-- The mixed derivatives of a family of symbols with jointly continuous jets are jointly
continuous in the parameter, the position and the frequency. -/
private theorem continuous_mixedDeriv_of_continuous_jets (α β : List (Fin n)) :
    Continuous (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      mixedDeriv α β (a p.1).coefficient p.2.1 p.2.2) := by
  refine ((hjets (mixedDirections α β).length).eval
    (continuous_const (y := fun i ↦ (mixedDirections α β).get i))).congr fun p ↦ ?_
  exact (mixedDeriv_eq_iteratedFDeriv α β ((a p.1).contDiff_coefficient.of_le (by simp))
    p.2.1 p.2.2).symm

omit [TopologicalSpace Y] in
include hbound in
/-- At large frequencies, the difference of two members of a family with uniform estimates of
order `m` is small compared with the weight of any order `m' > m`. -/
private theorem exists_norm_mixedDeriv_sub_le_of_le_norm (h : m < m')
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ y y', ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ →
      ‖mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y').coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  obtain ⟨C, hC0, hC⟩ := hbound K K.isCompact α β
  -- Past a radius `R`, the factor `R ^ (m - m')` bounding `⟨ξ⟩ ^ (m - m')` is small.
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ 2 * C * R ^ (m - m') ≤ ε := by
    have ht : Tendsto (fun R : ℝ ↦ 2 * C * R ^ (m - m')) atTop (𝓝 0) := by
      simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.2 h)).const_mul (2 * C)
    exact ((ht.eventually (ge_mem_nhds hε)).and (eventually_gt_atTop 0)).exists.imp
      fun R hR ↦ ⟨hR.2, hR.1⟩
  refine ⟨R, hR0, fun y y' x hx ξ hξ ↦ ?_⟩
  have hweight := rpow_weight_le_rpow_mul_rpow_weight (s := m - β.length)
    (s' := m' - β.length) hR0 hξ (by linarith)
  rw [show m - β.length - (m' - β.length) = m - m' by ring] at hweight
  calc ‖mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y').coefficient x ξ‖
      ≤ ‖mixedDeriv α β (a y).coefficient x ξ‖ + ‖mixedDeriv α β (a y').coefficient x ξ‖ :=
        norm_sub_le _ _
    _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) + C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
        add_le_add (hC y x hx ξ) (hC y' x hx ξ)
    _ ≤ 2 * C * (R ^ (m - m') * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2)) := by
        rw [← two_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hweight (by linarith)
    _ = (2 * C * R ^ (m - m')) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by ring
    _ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) :=
        mul_le_mul_of_nonneg_right hR (rpow_weight_pos ξ _).le

include hjets in
/-- On bounded frequencies, the mixed derivatives of a family with jointly continuous jets are
uniformly close to those at `y₀` for `y` near `y₀`, relative to the weight of any order `m'`. -/
private theorem eventually_norm_mixedDeriv_sub_le (y₀ : Y) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ x ∈ K, ∀ ξ, ‖ξ‖ ≤ R →
      ‖mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y₀).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  -- Divide the jets by the positive continuous weight, and use the tube lemma on the compact set
  -- `K × closedBall 0 R`.
  obtain ⟨w, hw⟩ : ∃ w : CoordinateSpace n → ℝ,
      w = fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := ⟨_, rfl⟩
  have hwpos (ξ : CoordinateSpace n) : 0 < w ξ := hw ▸ rpow_weight_pos ξ _
  have hwc : Continuous w := hw ▸ (continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun ξ ↦ Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2))
  obtain ⟨g, hg⟩ : ∃ g : Y × (CoordinateSpace n × CoordinateSpace n) → V →L[ℂ] W,
      g = fun p ↦ (w p.2.2)⁻¹ • mixedDeriv α β (a p.1).coefficient p.2.1 p.2.2 := ⟨_, rfl⟩
  have hgc : Continuous g := hg ▸ ((hwc.comp (continuous_snd.comp continuous_snd)).inv₀
    fun p ↦ (hwpos p.2.2).ne').smul (continuous_mixedDeriv_of_continuous_jets a hjets α β)
  have hQ : IsCompact
      ((K : Set (CoordinateSpace n)) ×ˢ Metric.closedBall (0 : CoordinateSpace n) R) :=
    K.isCompact.prod (isCompact_closedBall 0 R)
  have hev := hQ.eventually_forall_of_forall_eventually (x₀ := y₀)
    (P := fun y q ↦ dist (g (y, q)) (g (y₀, q)) < ε) fun q _ ↦ by
      have h1 : Tendsto (fun z : Y × (CoordinateSpace n × CoordinateSpace n) ↦
          dist (g (z.1, z.2)) (g (y₀, z.2))) (𝓝 (y₀, q)) (𝓝 0) := by
        simpa using (hgc.tendsto (y₀, q)).dist
          ((hgc.comp ((continuous_const (y := y₀)).prodMk continuous_snd)).tendsto (y₀, q))
      exact h1.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with y hy x hx ξ hξ
  have hd := hy (x, ξ) ⟨hx, by simpa using hξ⟩
  rw [dist_eq_norm] at hd
  have heq : mixedDeriv α β (a y).coefficient x ξ - mixedDeriv α β (a y₀).coefficient x ξ =
      w ξ • (g (y, (x, ξ)) - g (y₀, (x, ξ))) := by
    simp only [hg, ← smul_sub, smul_smul, mul_inv_cancel₀ (hwpos ξ).ne', one_smul]
  have hwξ : w ξ = (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by rw [hw]
  rw [heq, norm_smul, Real.norm_of_nonneg (hwpos ξ).le, mul_comm, hwξ]
  exact mul_le_mul_of_nonneg_right hd.le (hwξ ▸ hwpos ξ).le

include hjets hbound in
/-- **Continuity in larger orders.** A family of symbols of order `m` whose jets are jointly
continuous in the parameter and in `(x, ξ)`, and whose estimates on each compact set of positions
hold with constants independent of the parameter, is continuous into the symbols of every order
`m' > m`. It need not be continuous into the symbols of order `m`. -/
theorem continuous_inclusion_of_continuous_jets (h : m < m') :
    Continuous fun y ↦ inclusion h.le (a y) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  obtain ⟨R, -, hR⟩ := exists_norm_mixedDeriv_sub_le_of_le_norm a hbound h K α β (half_pos hε)
  filter_upwards [eventually_norm_mixedDeriv_sub_le a hjets (m' := m') y₀ K α β R
    (half_pos hε)] with y hy
  rw [seminormFamily_apply]
  refine lt_of_le_of_lt (seminorm_le_bound K α β _ (half_pos hε).le fun x hx ξ ↦ ?_)
    (half_lt_self hε)
  rw [coefficient_sub, coefficient_inclusion, coefficient_inclusion, sub_eq_add_neg,
    mixedDeriv_add (a y).contDiff_coefficient (b := -(a y₀).coefficient)
      (a y₀).contDiff_coefficient.neg, mixedDeriv_neg, ← sub_eq_add_neg]
  rcases le_or_gt R ‖ξ‖ with hξ | hξ
  exacts [hR y y₀ x hx ξ hξ, hy x hx ξ hξ.le]

variable [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  (μ : Measure Y) [IsFiniteMeasure μ]

/-- The integral of a compact family of symbols that all vanish at positions outside one compact
set has compact spatial support. -/
theorem hasCompactSpatialSupport_integral {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0) :
    (integral μ a hjets hbound).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by simp [haK _ x hx ξ]⟩

end Continuity

section Sobolev

variable {Y : Type*} [TopologicalSpace Y]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}
  (a : Y → Symbol n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a y).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
  {K : Compacts (CoordinateSpace n)} (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0)

omit [TopologicalSpace Y] [CompleteSpace V] [CompleteSpace W] in
include hbound in
/-- Estimates uniform in the parameter bound the seminorms of the family. -/
private theorem bddAbove_seminorm (K : Compacts (CoordinateSpace n)) (α : List (Fin n)) :
    BddAbove (range fun y ↦ Symbol.seminorm K α [] (a y)) := by
  obtain ⟨C, hC0, hC⟩ := hbound K K.isCompact α []
  exact ⟨C, forall_mem_range.2 fun y ↦ seminorm_le_bound K α [] (a y) hC0 (hC y)⟩

omit [TopologicalSpace Y] in
/-- **Uniform operator bounds.** If the symbols `a_y` of order `m` all vanish at positions
outside a fixed compact set `K` and their seminorms `p_{K,α,[]}(a_y)` are bounded uniformly in
`y`, the operators `Op(a_y) : H^s → H^{s - m}` are bounded uniformly in `y`. -/
theorem exists_forall_norm_quantizeSobolev_le
    (ha : ∀ α, BddAbove (range fun y ↦ Symbol.seminorm K α [] (a y))) (s : ℝ) :
    ∃ M, ∀ y, ‖(a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s‖ ≤ M := by
  obtain ⟨t, C, hC0, hop⟩ := exists_norm_quantizeSobolev_le_sum_seminorm (V := V) (W := W)
    (m := m) K s
  choose B hB using ha
  refine ⟨C * ∑ α ∈ t, B α, fun y ↦ (hop _ _ (haK y)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hB α ⟨y, rfl⟩) hC0

include hjets hbound in
/-- **Continuity of the integrand.** For a family of symbols of order `m` with jointly continuous
jets, uniform estimates and a common compact spatial support, `y ↦ Op(a_y) u` is continuous into
`H^{s - m}` for every `u ∈ H^s`. -/
theorem continuous_quantizeSobolev_apply_of_continuous_jets (s : ℝ)
    (u : H^{s}(CoordinateSpace n, V)) :
    Continuous fun y ↦ (a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u := by
  set T : Y → H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, W) :=
    fun y ↦ (a y).quantizeSobolev (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s
  -- The family is uniformly bounded, hence equicontinuous.
  have hequi : Equicontinuous ((↑) ∘ T) :=
    ((NormedSpace.equicontinuous_tfae T).out 6 2).1
      (exists_forall_norm_quantizeSobolev_le a haK (bddAbove_seminorm a hbound K) s)
  -- On the symbols of order `m + 1` the family is continuous.
  have hcont : Continuous fun y ↦ inclusion (lt_add_one m).le (a y) :=
    continuous_inclusion_of_continuous_jets a hjets hbound (lt_add_one m)
  have haK' (y : Y) : ∀ x ∉ K, ∀ ξ, (inclusion (lt_add_one m).le (a y)).coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ by simpa only [coefficient_inclusion] using haK y x hx ξ
  have hop := continuous_quantizeSobolev hcont (K := K) haK' (s + 1)
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  -- The points `u` at which `y ↦ T y u` is continuous at `y₀` form a closed set.
  have hclosed : IsClosed {u | Tendsto (fun y ↦ T y u) (𝓝 y₀) (𝓝 (T y₀ u))} :=
    hequi.isClosed_setOfPred_tendsto (T y₀).continuous
  -- It contains the Schwartz functions.
  have hschwartz : range (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n)
      (F := V) s 2) ⊆ {u | Tendsto (fun y ↦ T y u) (𝓝 y₀) (𝓝 (T y₀ u))} := by
    rintro _ ⟨v, rfl⟩
    have hle : s - m ≤ s + 1 - (m + 1) := by linarith
    have heq (y : Y) : T y (SchwartzMap.toBesselPotentialSpaceCLM s 2 v) =
        BesselPotentialSpace.inclusion hle ((inclusion (lt_add_one m).le (a y)).quantizeSobolev
          (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK' y⟩) (s + 1)
          (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 v)) := by
      refine BesselPotentialSpace.ext ?_
      ext φ
      simp [T, coefficient_inclusion]
    simp only [mem_ofPred_eq, heq]
    exact ((BesselPotentialSpace.inclusion hle).continuous.comp
      ((hop.clm_apply continuous_const))).continuousAt
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n)
    (F := V) (p := 2) s ENNReal.ofNat_ne_top
  have hall := hclosed.closure_subset_iff.2 hschwartz
  rw [hdense.closure_range] at hall
  exact hall (mem_univ u)

variable [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  (μ : Measure Y) [IsFiniteMeasure μ]

include hjets hbound in
/-- The integrand `y ↦ Op(a_y) u` is Bochner integrable in `H^{s - m}`. -/
theorem integrable_quantizeSobolev_apply (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    Integrable (fun y ↦ (a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u) μ :=
  (continuous_quantizeSobolev_apply_of_continuous_jets a hjets hbound haK s u
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hjets hbound haK in
/-- On a Schwartz function `v`, the operator of the integral is the integral of the operators,
tested against a Schwartz function `φ`: both are `∫∫ φ(x) Op(a_y) v (x) dμ(y) dx`. -/
private theorem toDistr_quantizeSobolev_integral_toBesselPotentialSpaceCLM_apply
    (hI : (integral μ a hjets hbound).HasCompactSpatialSupport) (s : ℝ)
    (v : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    ((integral μ a hjets hbound).quantizeSobolev hI s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toDistr φ =
      ∫ y, ((a y).quantizeSobolev (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)).toDistr φ ∂μ := by
  simp only [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    quantizeSchwartzValue_integral]
  have hc : Continuous (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      (a p.1).coefficient p.2) := by
    simpa only [iteratedFDeriv_zero_apply] using (hjets 0).eval
      (continuous_const (y := (0 : Fin 0 → CoordinateSpace n × CoordinateSpace n)))
  obtain ⟨C, hC0, hC⟩ := hbound K K.isCompact [] []
  have hCb (y : Y) (x ξ : CoordinateSpace n) :
      ‖(a y).coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    by_cases hx : x ∈ K
    · simpa using hC y x hx ξ
    · rw [haK y x hx ξ, norm_zero]
      exact mul_nonneg hC0 (rpow_weight_pos ξ m).le
  -- The quantized values `Op(a_y) v (x)` are strongly measurable in `(y, x)`, as parameter
  -- integrals of a continuous function on the σ-compact space `(Y × ℝⁿ) × ℝⁿ`.
  have hH : StronglyMeasurable (Function.uncurry fun (p : Y × CoordinateSpace n)
      (ζ : CoordinateSpace n) ↦ 𝐞 ⟪ζ, p.2⟫ • (a p.1).coefficient (p.2, (2 * π) • ζ) (𝓕 v ζ)) := by
    have hcont : Continuous (Function.uncurry fun (p : Y × CoordinateSpace n)
        (ζ : CoordinateSpace n) ↦ 𝐞 ⟪ζ, p.2⟫ • (a p.1).coefficient (p.2, (2 * π) • ζ) (𝓕 v ζ)) :=
      (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst.snd)).smul
        ((hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
          (continuous_snd.const_smul (2 * π))))).clm_apply ((𝓕 v).continuous.comp continuous_snd))
    borelize W
    obtain ⟨S, hS, hcover⟩ := isSigmaCompact_range hcont
    refine stronglyMeasurable_iff_measurable_separable.2 ⟨hcont.measurable, ?_⟩
    rw [← hcover]
    exact TopologicalSpace.IsSeparable.iUnion fun k ↦ (hS k).isSeparable
  have hq : StronglyMeasurable (fun p : Y × CoordinateSpace n ↦
      quantizeSchwartzValue (a p.1).coefficient v p.2) := by
    simpa only [quantizeSchwartzValue_def] using hH.integral_prod_right
  -- They are bounded, so the integrand `(y, x) ↦ φ(x) Op(a_y) v (x)` is integrable.
  have hint : Integrable (fun p : Y × CoordinateSpace n ↦
      φ p.2 • quantizeSchwartzValue (a p.1).coefficient v p.2) (μ.prod volume) := by
    refine ((integrable_const (C * ∫ ζ, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 v ζ‖)).mul_prod
      φ.integrable.norm).mono' (φ.continuous.aestronglyMeasurable.comp_snd.smul
        hq.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_quantizeSchwartzValue_le (hCb p.1 p.2) v)
      (norm_nonneg _)
  calc _ = ∫ x, ∫ y, φ x • quantizeSchwartzValue (a y).coefficient v x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ (MeasureTheory.integral_smul (φ x) _).symm)
    _ = _ := (integral_integral_swap hint).symm

include hjets hbound haK in
/-- **The operator of an integral of symbols is the integral of the operators.** For a compact
family of symbols `a_y` of order `m` with jointly continuous jets, uniform estimates and a common
compact spatial support, `Op(∫ a_y dμ(y)) u = ∫ Op(a_y) u dμ(y)` for every `u ∈ H^s`, the right
side being a Bochner integral in `H^{s - m}`. -/
theorem quantizeSobolev_integral_apply
    (hI : (integral μ a hjets hbound).HasCompactSpatialSupport) (s : ℝ)
    (u : H^{s}(CoordinateSpace n, V)) :
    (integral μ a hjets hbound).quantizeSobolev hI s u =
      ∫ y, (a y).quantizeSobolev (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u
        ∂μ := by
  obtain ⟨M, hM⟩ := exists_forall_norm_quantizeSobolev_le a haK (bddAbove_seminorm a hbound K) s
  -- The right side is continuous in `u`, by dominated convergence.
  have hR : Continuous fun u : H^{s}(CoordinateSpace n, V) ↦ ∫ y, (a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s u ∂μ := by
    refine continuous_iff_continuousAt.2 fun u₀ ↦ continuousAt_of_dominated
      (bound := fun _ ↦ M * (‖u₀‖ + 1)) (Eventually.of_forall fun u ↦
        (integrable_quantizeSobolev_apply a hjets hbound haK μ s u).aestronglyMeasurable) ?_
      (integrable_const _)
      (Eventually.of_forall fun y ↦ (ContinuousLinearMap.continuous _).continuousAt)
    filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with u hu
    refine Eventually.of_forall fun y ↦ ((ContinuousLinearMap.le_opNorm _ u).trans ?_)
    have hu' : ‖u‖ ≤ ‖u₀‖ + 1 := by
      linarith [norm_sub_norm_le u u₀, (mem_ball_iff_norm.1 hu).le]
    exact mul_le_mul (hM y) hu' (norm_nonneg _) ((norm_nonneg _).trans (hM y))
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n)
    (F := V) (p := 2) s ENNReal.ofNat_ne_top
  refine congr_fun (hdense.equalizer ((integral μ a hjets hbound).quantizeSobolev hI s).continuous
    hR (funext fun v ↦ BesselPotentialSpace.ext ?_)) u
  ext φ
  have hL := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) W φ ∘L
    BesselPotentialSpace.toDistrCLM (CoordinateSpace n) W (s - m) 2).integral_comp_comm
      (integrable_quantizeSobolev_apply a hjets hbound haK μ s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 v))
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistrCLM_apply,
    PointwiseConvergenceCLM.evalCLM_apply] at hL
  simp only [Function.comp_apply]
  rw [toDistr_quantizeSobolev_integral_toBesselPotentialSpaceCLM_apply a hjets hbound haK μ hI s v
    φ]
  exact hL

include hjets hbound haK in
/-- **Operator-norm control.** If the operators `Op(a_y) : H^s → H^{s - m}` have norm at most `C`
for every `y`, the operator of `∫ a_y dμ(y)` has norm at most `μ(Y) C`. -/
theorem norm_quantizeSobolev_integral_le
    (hI : (integral μ a hjets hbound).HasCompactSpatialSupport) (s : ℝ) {C : ℝ}
    (hC : ∀ y, ‖(a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s‖ ≤ C) :
    ‖(integral μ a hjets hbound).quantizeSobolev hI s‖ ≤ μ.real univ * C := by
  have hC0 : 0 ≤ μ.real univ * C := by
    rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
    · simp [univ_eq_empty_iff.2 hY]
    · exact mul_nonneg measureReal_nonneg ((norm_nonneg _).trans (hC y))
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u ↦ ?_
  rw [quantizeSobolev_integral_apply a hjets hbound haK μ hI s u]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y ↦
    ((ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg u))))).trans_eq ?_
  ring

end Sobolev

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}
  {ρ : G →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n)} {σ : G →* (V ≃L[ℂ] V)}
  {τ : G →* (W ≃L[ℂ] W)}
  (hρ : Continuous fun g ↦ (ρ g : CoordinateSpace n →L[ℝ] CoordinateSpace n))
  (hσ : Continuous fun g ↦ (σ g : V →L[ℂ] V)) (hτ : Continuous fun g ↦ (τ g : W →L[ℂ] W))
  {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)

omit [ContinuousInv G] [MeasurableSpace G] [OpensMeasurableSpace G] [CompleteSpace V]
  [CompleteSpace W] in
include hρ ha in
/-- The transported symbols `g • a` all vanish at positions outside the compact set `ρ(G) K`. -/
private theorem exists_compacts_coefficient_transport_eq_zero :
    ∃ L : Compacts (CoordinateSpace n),
      ∀ g, ∀ x ∉ L, ∀ ξ, (transport (ρ g) (σ g) (τ g) a).coefficient (x, ξ) = 0 := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  refine ⟨⟨(fun q : G × CoordinateSpace n ↦ ρ q.1 q.2) '' (univ ×ˢ K),
    (isCompact_univ.prod hK).image ((hρ.comp continuous_fst).clm_apply continuous_snd)⟩,
    fun g x hx ξ ↦ ?_⟩
  have hg : (ρ g).symm x ∉ K := fun hgx ↦ hx ⟨(g, (ρ g).symm x), ⟨mem_univ _, hgx⟩, by simp⟩
  simp [hKa _ hg]

omit [CompleteSpace V] [CompleteSpace W] in
/-- The average is the integral of the transported symbols. -/
private theorem average_eq_integral :
    average μ hρ hσ hτ a = integral μ (fun g ↦ transport (ρ g) (σ g) (τ g) a)
      (continuous_iteratedFDeriv_transport hρ hσ hτ a) (exists_bound_transport hρ hσ hτ a) :=
  Symbol.ext (funext fun p ↦ by rw [coefficient_average, coefficient_integral]; simp)

include ha in
/-- **The averaged operator is the average of the conjugated operators.** For the average of a
symbol `a` with compact spatial support over a compact group,
`Op(avg a) u = ∫ Op(g • a) u dμ(g)` for every `u ∈ H^s`, as a Bochner integral in
`H^{s - m}`. -/
theorem quantizeSobolev_average_apply (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s u =
      ∫ g, (transport (ρ g) (σ g) (τ g) a).quantizeSobolev (ha.transport (ρ g) (σ g) (τ g)) s u
        ∂μ := by
  obtain ⟨L, hL⟩ := exists_compacts_coefficient_transport_eq_zero hρ ha
  simp only [average_eq_integral]
  exact quantizeSobolev_integral_apply _ (continuous_iteratedFDeriv_transport hρ hσ hτ a)
    (exists_bound_transport hρ hσ hτ a) hL μ _ s u

include ha in
/-- **Operator-norm control of averages.** If the operators `Op(g • a) : H^s → H^{s - m}` of the
transported symbols have norm at most `C` for every `g`, the averaged operator has norm at most
`μ(G) C`. -/
theorem norm_quantizeSobolev_average_le (s : ℝ) {C : ℝ}
    (hC : ∀ g, ‖(transport (ρ g) (σ g) (τ g) a).quantizeSobolev
      (ha.transport (ρ g) (σ g) (τ g)) s‖ ≤ C) :
    ‖(average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s‖ ≤ μ.real univ * C := by
  obtain ⟨L, hL⟩ := exists_compacts_coefficient_transport_eq_zero hρ ha
  simp only [average_eq_integral]
  exact norm_quantizeSobolev_integral_le _ (continuous_iteratedFDeriv_transport hρ hσ hτ a)
    (exists_bound_transport hρ hσ hτ a) hL μ _ s hC

include ha in
/-- **Operator-norm control of averages.** A probability average of a symbol has operator norm
`H^s → H^{s - m}` at most `sup_g ‖Op(g • a)‖`. -/
theorem norm_quantizeSobolev_average_le_of_probability [IsProbabilityMeasure μ] (s : ℝ) {C : ℝ}
    (hC : ∀ g, ‖(transport (ρ g) (σ g) (τ g) a).quantizeSobolev
      (ha.transport (ρ g) (σ g) (τ g)) s‖ ≤ C) :
    ‖(average μ hρ hσ hτ a).quantizeSobolev (ha.average μ hρ hσ hτ) s‖ ≤ C := by
  simpa using norm_quantizeSobolev_average_le μ hρ hσ hτ ha s hC

end Average

end TauCeti.Symbol

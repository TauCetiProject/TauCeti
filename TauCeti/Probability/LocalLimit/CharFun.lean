/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.MaximalSpan.One
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Topology.Algebra.IsUniformGroup.Order
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Int
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Topology.MetricSpace.Annulus

/-!
# The characteristic function of an integer law of given maximal span

Let `μ` be a probability measure on `ℤ` and `φ = charFun (μ.map Int.cast)` the characteristic
function of its image on the line, which has period `2π`. Then `μ` has maximal span one exactly
when `|φ(t)| < 1` for every real `t` that is not an integer multiple of `2π`.

If `μ` is carried by a coset `b + hℤ` with `h ≥ 2`, then `φ(2π/h) = exp(2πi b/h)` has modulus one.
Conversely, `|φ(t)| = 1` forces the phases `t k` of the atoms `k` of `μ` into a single coset
`c + 2πℤ`, so that `t (k - l) ∈ 2πℤ` for any two atoms `k`, `l`; when these differences generate
`ℤ`, `t` itself lies in `2πℤ`. A law of maximal span `d` on `c + dℤ` is the law of `c + d Y`, where
the law of `Y` has maximal span one, so its characteristic function has modulus less than one at
every `t` that is not an integer multiple of `2π / d`, in particular for `0 < |t| < 2π / d`.

By continuity and compactness, the characteristic function of a law of maximal span one is then
bounded away from modulus one on every compact set of frequencies avoiding `2πℤ`, in particular on
`δ ≤ |t| ≤ π` for `δ > 0`. This is the bound that controls the contribution of the frequencies
away from `0` in the Fourier-analytic proof of the local limit theorem for lattice laws. If `μ` has
maximal span `d` on `c + dℤ`, then `|φ(t)|` is the modulus at `d t` of the characteristic function
of the image of `μ` under `k ↦ (k - c) / d`, which has maximal span one; so `|φ|` is bounded away
from one on `δ ≤ |t| ≤ π / d`.

## Main results

Throughout, `μ` is a probability measure on `ℤ`.

* `MeasureTheory.Measure.HasMaximalSpanOne.norm_charFun_lt_one`: a law of maximal span one has
  `|φ(t)| < 1` for `t ∉ 2πℤ`.
* `MeasureTheory.Measure.hasMaximalSpanOne_iff_norm_charFun_lt_one`: maximal span one is
  equivalent to `|φ(t)| < 1` for all `t ∉ 2πℤ`.
* `MeasureTheory.Measure.HasMaximalSpan.norm_charFun_lt_one`: a law of maximal span `d` has
  `|φ(t)| < 1` for `t ∉ (2π / d)ℤ`;
  `MeasureTheory.Measure.HasMaximalSpan.norm_charFun_lt_one_of_abs_lt`: in particular, for
  `0 < |t| < 2π / d`.
* `MeasureTheory.Measure.HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le`: on a compact
  set of frequencies avoiding `2πℤ`, `|φ|` is at most some `η < 1`;
  `MeasureTheory.Measure.HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le_of_le_abs`: in
  particular, for `δ > 0` there is `η < 1` with `|φ(t)| ≤ η` whenever `δ ≤ |t| ≤ π`.
* `MeasureTheory.Measure.HasMaximalSpan.exists_lt_one_forall_norm_charFun_le_of_le_abs`: for a law
  of maximal span `d`, the same on `δ ≤ |t| ≤ π / d`.
* `HasMaximalSpanOne.exists_lt_one_eventually_forall_norm_charFun_le_of_tendsto`:
  on a compact set of frequencies avoiding `2πℤ`, one `η < 1` bounds `|φ|` eventually for all laws
  of a family converging weakly to `μ`;
  `HasMaximalSpanOne.exists_lt_one_eventually_forall_norm_charFun_le_of_tendsto_of_le_abs`: in
  particular, this holds on `δ ≤ |t| ≤ π` for `δ > 0`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, §3.5, Theorem 3.5.2 and the
  proof of Theorem 3.5.3.
-/

public section

open Complex Filter Real

open scoped Pointwise Topology

namespace MeasureTheory.Measure

variable {μ : Measure ℤ} [IsProbabilityMeasure μ]

/-- The characteristic function of a law of maximal span one on `ℤ` has modulus less than one at
every frequency that is not an integer multiple of `2π`. -/
theorem HasMaximalSpanOne.norm_charFun_lt_one (hμ : μ.HasMaximalSpanOne) {t : ℝ}
    (ht : ∀ j : ℤ, t ≠ j * (2 * π)) : ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  refine (norm_charFun_le_one t).lt_of_ne fun h1 ↦ ?_
  obtain ⟨c, hc⟩ := (norm_charFun_eq_one_iff t).1 h1
  have hatom : ∀ k : ℤ, μ {k} ≠ 0 → ∃ n : ℤ, k * t = c + n * (2 * π) := by
    refine ae_iff_of_countable.1 ((ae_of_ae_map (measurable_of_countable _).aemeasurable hc).mono
      fun k hk ↦ ?_)
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm t] using hk
  -- The integers `d` with `d t ∈ 2πℤ` form a subgroup containing the differences of atoms.
  let G : AddSubgroup ℤ := (AddSubgroup.zmultiples (2 * π)).comap
    ((AddMonoidHom.mulRight t).comp (Int.castAddHom ℝ))
  have hG : ∀ d : ℤ, d ∈ G ↔ ∃ j : ℤ, j * (2 * π) = d * t := by
    simp [G, AddSubgroup.mem_zmultiples_iff]
  have hle : AddSubgroup.closure ({k : ℤ | μ {k} ≠ 0} - {k : ℤ | μ {k} ≠ 0}) ≤ G := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, hk, l, hl, rfl⟩
    obtain ⟨n, hn⟩ := hatom k hk
    obtain ⟨m, hm⟩ := hatom l hl
    exact (hG _).2 ⟨n - m, by push_cast; linarith⟩
  rw [hasMaximalSpanOne_iff_closure_sub_eq_top.1 hμ, top_le_iff] at hle
  obtain ⟨j, hj⟩ := (hG 1).1 (hle ▸ AddSubgroup.mem_top 1)
  exact ht j (by simpa using hj.symm)

/-- A probability measure on `ℤ` has maximal span one if and only if the characteristic function
of its image on the line has modulus less than one at every frequency that is not an integer
multiple of `2π`. -/
theorem hasMaximalSpanOne_iff_norm_charFun_lt_one :
    μ.HasMaximalSpanOne ↔
      ∀ t : ℝ, (∀ j : ℤ, t ≠ j * (2 * π)) → ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  refine ⟨fun hμ _ ↦ hμ.norm_charFun_lt_one, fun h ↦ hasMaximalSpanOne_iff.2 fun b n hn hnull ↦ ?_⟩
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- A law carried by `b + nℤ` has phases `2π k/n` in the coset `2π b/n + 2πℤ`.
  have hae : ∀ᵐ k ∂μ, (n : ℤ) ∣ k - b := ae_iff.2 hnull
  have hone : ‖charFun (μ.map (Int.cast : ℤ → ℝ)) (2 * π / n)‖ = 1 := by
    refine (norm_charFun_eq_one_iff _).2 ⟨2 * π / n * b, ?_⟩
    rw [ae_map_iff (measurable_of_countable _).aemeasurable ?_]
    · refine hae.mono fun k ⟨m, hm⟩ ↦ ⟨m, ?_⟩
      have hk : (k : ℝ) = b + n * m := by exact_mod_cast (by omega : k = b + n * m)
      simp only [RCLike.inner_apply, conj_trivial, hk]
      field_simp
    · simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun _ ↦ measurableSet_eq_fun (by fun_prop) (by fun_prop)
  refine (h (2 * π / n) fun j hj ↦ ?_).ne hone
  -- `2π/n` is not a multiple of `2π`, since `0 < 1/n < 1`.
  rw [div_eq_iff hn₀] at hj
  have hjn : (j * n : ℝ) * (2 * π) = 1 * (2 * π) := by linear_combination -hj
  have hjn' : j * (n : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' hjn
  rcases le_or_gt j 0 with hj₀ | hj₀ <;>
    nlinarith [show (2 : ℤ) ≤ n by exact_mod_cast hn]

/-- The characteristic function of a law of maximal span one on `ℤ` is bounded away from modulus
one on every compact set of frequencies containing no integer multiple of `2π`. -/
theorem HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le (hμ : μ.HasMaximalSpanOne)
    {K : Set ℝ} (hK : IsCompact K) (hK₀ : ∀ t ∈ K, ∀ j : ℤ, t ≠ j * (2 * π)) :
    ∃ η < 1, ∀ t ∈ K, ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ ≤ η := by
  exact hK.exists_forall_le' (α := ℝᵒᵈ) (by fun_prop)
    fun t ht ↦ hμ.norm_charFun_lt_one (hK₀ t ht)

/-- The frequencies `δ ≤ |t| ≤ π` form a compact set. -/
private theorem isCompact_setOf_le_abs_le_pi (δ : ℝ) : IsCompact {t : ℝ | δ ≤ |t| ∧ |t| ≤ π} := by
  simpa only [sub_zero, Real.norm_eq_abs] using TauCeti.isCompact_setOf_le_norm_sub_le (0 : ℝ) δ π

/-- A real number `t` with `0 < |t| < p` is not an integer multiple of `p`. -/
private theorem ne_intCast_mul_of_abs_lt {p t : ℝ} (ht : 0 < |t|) (htp : |t| < p) (j : ℤ) :
    t ≠ j * p := by
  -- A nonzero multiple of `p` has modulus at least `p`.
  rintro rfl
  have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by
    exact_mod_cast Int.one_le_abs fun hj ↦ by simp [hj] at ht
  rw [abs_mul] at htp
  nlinarith [le_abs_self p, abs_nonneg p]

/-- The characteristic function of a law of maximal span `d` on `ℤ` has modulus less than one at
every frequency that is not an integer multiple of `2π / d`. -/
theorem HasMaximalSpan.norm_charFun_lt_one {c : ℤ} {d : ℕ} (hμ : μ.HasMaximalSpan c d) {t : ℝ}
    (ht : ∀ j : ℤ, t ≠ j * (2 * π / d)) : ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hμ.pos.ne'
  have := (isProbabilityMeasure_map_iff (μ := μ)
    (measurable_of_countable fun k : ℤ ↦ (k - c) / (d : ℤ)).aemeasurable).2 inferInstance
  rw [norm_charFun_map_intCast_eq_of_ae_dvd hμ.ae_dvd_sub]
  refine hμ.hasMaximalSpanOne_map_sub_ediv.norm_charFun_lt_one fun j hj ↦ ht j ?_
  rw [← mul_div_assoc, eq_div_iff hd, mul_comm t, hj]

/-- The characteristic function of a law of maximal span `d` on `ℤ` has modulus less than one at
every frequency `t` with `0 < |t| < 2π / d`. -/
theorem HasMaximalSpan.norm_charFun_lt_one_of_abs_lt {c : ℤ} {d : ℕ} (hμ : μ.HasMaximalSpan c d)
    {t : ℝ} (ht : t ≠ 0) (htd : |t| < 2 * π / d) :
    ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ < 1 :=
  hμ.norm_charFun_lt_one (ne_intCast_mul_of_abs_lt (abs_pos.2 ht) htd)

/-- The characteristic function of a law of maximal span one on `ℤ` is bounded away from modulus
one on `δ ≤ |t| ≤ π`, for every `δ > 0`. -/
theorem HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le_of_le_abs
    (hμ : μ.HasMaximalSpanOne) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η < 1, ∀ t : ℝ, δ ≤ |t| → |t| ≤ π → ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ ≤ η := by
  obtain ⟨η, hη, hle⟩ := hμ.exists_lt_one_forall_norm_charFun_le (isCompact_setOf_le_abs_le_pi δ)
    fun t ht ↦ ne_intCast_mul_of_abs_lt (hδ.trans_le ht.1) (by linarith [ht.2, pi_pos])
  exact ⟨η, hη, fun t h₁ h₂ ↦ hle t ⟨h₁, h₂⟩⟩

/-- The characteristic function of a law on `ℤ` of maximal span `d` is bounded away from modulus one
on `δ ≤ |t| ≤ π / d`, for every `δ > 0`. -/
theorem HasMaximalSpan.exists_lt_one_forall_norm_charFun_le_of_le_abs {c : ℤ} {d : ℕ}
    (hμ : μ.HasMaximalSpan c d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η < 1, ∀ t : ℝ, δ ≤ |t| → |t| ≤ π / d → ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ ≤ η := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.2 hμ.pos
  have := (isProbabilityMeasure_map_iff (μ := μ)
    (measurable_of_countable fun k : ℤ ↦ (k - c) / (d : ℤ)).aemeasurable).2 inferInstance
  obtain ⟨η, hη, h⟩ :=
    hμ.hasMaximalSpanOne_map_sub_ediv.exists_lt_one_forall_norm_charFun_le_of_le_abs
      (mul_pos hd hδ)
  refine ⟨η, hη, fun t h₁ h₂ ↦ ?_⟩
  rw [norm_charFun_map_intCast_eq_of_ae_dvd hμ.ae_dvd_sub]
  refine h _ ?_ ?_
  · rw [abs_mul, abs_of_pos hd]
    gcongr
  · rwa [abs_mul, abs_of_pos hd, ← le_div_iff₀' hd]

section Tendsto

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℤ} {ν : ProbabilityMeasure ℤ}

/-- Let laws `μ i` on `ℤ` converge weakly to a law `ν` of maximal span one. On a compact set of
frequencies containing no integer multiple of `2π`, the characteristic functions of the `μ i` are
eventually bounded by one constant `η < 1`. The `μ i` themselves need not have maximal span one. -/
theorem HasMaximalSpanOne.exists_lt_one_eventually_forall_norm_charFun_le_of_tendsto
    (hν : (ν : Measure ℤ).HasMaximalSpanOne) (h : Tendsto μ l (𝓝 ν)) {K : Set ℝ}
    (hK : IsCompact K) (hK₀ : ∀ t ∈ K, ∀ j : ℤ, t ≠ j * (2 * π)) :
    ∃ η < 1, ∀ᶠ i in l, ∀ t ∈ K, ‖charFun ((μ i : Measure ℤ).map (Int.cast : ℤ → ℝ)) t‖ ≤ η := by
  obtain ⟨η, hη, hle⟩ := hν.exists_lt_one_forall_norm_charFun_le hK hK₀
  have hcont : Continuous (Int.cast : ℤ → ℝ) := continuous_of_discreteTopology
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (TauCeti.tendstoLocallyUniformly_charFun
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
        hcont)).tendstoLocallyUniformlyOn
  simp only [ProbabilityMeasure.toMeasure_map] at hunif
  obtain ⟨η', hη', hη'₁⟩ := exists_between hη
  exact ⟨η', hη'₁,
    (uniformContinuous_norm.comp_tendstoUniformlyOn hunif).eventually_forall_le hη' hle⟩

/-- Let laws `μ i` on `ℤ` converge weakly to a law `ν` of maximal span one. For every `δ > 0`, the
characteristic functions of the `μ i` are eventually bounded on `δ ≤ |t| ≤ π` by one constant
`η < 1`. -/
theorem HasMaximalSpanOne.exists_lt_one_eventually_forall_norm_charFun_le_of_tendsto_of_le_abs
    (hν : (ν : Measure ℤ).HasMaximalSpanOne) (h : Tendsto μ l (𝓝 ν)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η < 1, ∀ᶠ i in l, ∀ t : ℝ, δ ≤ |t| → |t| ≤ π →
      ‖charFun ((μ i : Measure ℤ).map (Int.cast : ℤ → ℝ)) t‖ ≤ η := by
  obtain ⟨η, hη, hle⟩ := hν.exists_lt_one_eventually_forall_norm_charFun_le_of_tendsto h
    (isCompact_setOf_le_abs_le_pi δ) fun t ht ↦ ne_intCast_mul_of_abs_lt (hδ.trans_le ht.1)
      (by linarith [ht.2, pi_pos])
  exact ⟨η, hη, hle.mono fun i hi t h₁ h₂ ↦ hi t ⟨h₁, h₂⟩⟩

end Tendsto

end MeasureTheory.Measure

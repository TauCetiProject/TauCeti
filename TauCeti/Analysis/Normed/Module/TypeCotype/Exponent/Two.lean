/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Type and cotype at exponent two: Hilbert spaces and repetition

Let `ν` be a centered coefficient law with finite second moment, with `L²` norm
`‖ξ‖₂ = eLpNorm id 2 ν`. Independent coefficients of law `ν` are orthogonal, so random sums have
`L²` norm `‖ξ‖₂` times the Euclidean norm of their coefficients in inner product spaces
(`MeasureTheory.Measure.lawNorm_two_eq`), and for repeated vectors in every normed space
(`MeasureTheory.Measure.lawNorm_two_const`). This file draws the two consequences for the
optimal constants of `TauCeti.TypeCotype.typeAt` and `TauCeti.TypeCotype.cotypeAt`.

* **Hilbert constants.** On a nonzero inner product space, the type constant at sequence
  exponent and moment two is `‖ξ‖₂` and the cotype constant is `‖ξ‖₂⁻¹`, at every positive length
  and uniformly (`TauCeti.TypeCotype.tau_two_two`, `TauCeti.TypeCotype.cot_two_two`). For a law of
  unit second moment, such as uniform signs or phases or a standard Gaussian, both are one.
* **Repetition.** On every nonzero normed space, repeating one vector `n ≠ 0` times gives
  `‖ξ‖₂ n ^ (1/2 - 1/p) ≤ typeAt E ν p s n` for `1 ≤ p` and moments `s ≥ 2`, and
  `n ^ (1/q - 1/2) ‖ξ‖₂⁻¹ ≤ cotypeAt E ν q s n` for `1 ≤ q` and moments `s ≤ 2`. Hence the
  optimal type constant at moments `s ≥ 2` is infinite for `p > 2` when the law is nonzero, and
  the optimal cotype constant at moments `s ≤ 2` is infinite for `0 < q < 2`
  (`TauCeti.TypeCotype.tau_eq_top_of_two_lt`, `TauCeti.TypeCotype.cot_eq_top_of_lt_two`). The
  case `p = ∞` is included, with `1 / ∞ = 0`.

A finite moment multiplier extends these obstructions to any random moment `s`: type above
two is impossible under `TauCeti.MomentBound ν E 2 s K`, and cotype at `0 < q < 2` is
impossible under `TauCeti.MomentBound ν E s 2 K`. Both results hold over either scalar field.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–55.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {p q s : ℝ≥0∞} {n : ℕ}

section Repeated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The random norm at moment two of a repeated vector, written through its `ℓᵖ` norm. -/
private theorem lawNorm_two_const_eq (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hp : 1 ≤ p)
    (hn : n ≠ 0) (v : E) :
    lawNorm ν 2 (fun _ : Fin n ↦ v) = eLpNorm id 2 ν * (n : ℝ≥0∞) ^ ((2 : ℝ)⁻¹ - p.toReal⁻¹) *
      ENNReal.ofReal ‖WithLp.toLp p (fun _ : Fin n ↦ v)‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have := Fact.mk hp
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h2 := PiLp.norm_toLp_const' (p := 2) (ι := Fin n) v
  have hp' := PiLp.norm_toLp_const' (p := p) (ι := Fin n) v
  simp only [Fintype.card_fin, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    NNReal.coe_natCast] at h2 hp'
  rw [← Function.const_def] at h2 hp'
  rw [lawNorm_two_const hν h0, mul_assoc]
  congr 1
  rw [h2, hp',
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul
    (Real.rpow_nonneg hpos.le _), ← mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]

/-- **Repetition bound for type.** On a nonzero normed space, for a sequence exponent `1 ≤ p`,
a repeated vector forces the type constant at every positive length `n` and every moment `s ≥ 2`
to be at least `‖ξ‖₂ n ^ (1/2 - 1/p)`. -/
theorem eLpNorm_mul_rpow_le_typeAt [Nontrivial E] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (hp : 1 ≤ p) (hs : 2 ≤ s) (hn : n ≠ 0) :
    eLpNorm id 2 ν * (n : ℝ≥0∞) ^ ((2 : ℝ)⁻¹ - p.toReal⁻¹) ≤ typeAt E ν p s n := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have := Fact.mk hp
  have hA : ENNReal.ofReal ‖WithLp.toLp p (fun _ : Fin n ↦ v)‖ ≠ 0 := by
    simpa [funext_iff] using hv
  refine le_trans ?_ ((ENNReal.div_le_div_right (lawNorm_mono_exponent hs _) _).trans
    (div_le_typeAt (fun _ : Fin n ↦ v)))
  rw [lawNorm_two_const_eq hν h0 hp hn, ENNReal.mul_div_cancel_right hA ENNReal.ofReal_ne_top]

/-- **Repetition bound for cotype.** On a nonzero normed space, for a sequence exponent `1 ≤ q`,
a repeated vector forces the cotype constant at every positive length `n` and every moment
`s ≤ 2` to be at least `n ^ (1/q - 1/2) ‖ξ‖₂⁻¹`. -/
theorem rpow_mul_inv_eLpNorm_le_cotypeAt [Nontrivial E] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hq : 1 ≤ q) (hs : s ≤ 2) (hn : n ≠ 0) :
    (n : ℝ≥0∞) ^ (q.toReal⁻¹ - (2 : ℝ)⁻¹) * (eLpNorm id 2 ν)⁻¹ ≤ cotypeAt E ν q s n := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have := Fact.mk hq
  have hA : ENNReal.ofReal ‖WithLp.toLp q (fun _ : Fin n ↦ v)‖ ≠ 0 := by
    simpa [funext_iff] using hv
  refine le_trans ?_ ((ENNReal.div_le_div_left (lawNorm_mono_exponent hs _) _).trans
    (div_le_cotypeAt (fun _ : Fin n ↦ v)))
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [lawNorm_two_const_eq hν h0 hq hn]
  nth_rw 1 [← one_mul (ENNReal.ofReal _)]
  rw [ENNReal.mul_div_mul_right _ _ hA ENNReal.ofReal_ne_top, one_div,
    ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_ne_zero hn' (ENNReal.natCast_ne_top n)))
      (Or.inl hν.eLpNorm_ne_top), ← ENNReal.rpow_neg, neg_sub, mul_comm]

/-- **Repetition rules out type above two.** On a nonzero normed space, for a nonzero centered
law with finite second moment, the optimal type constant is infinite for every sequence exponent
`p > 2` at every moment `s ≥ 2`. -/
theorem tau_eq_top_of_two_lt [Nontrivial E] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (hν₀ : eLpNorm id 2 ν ≠ 0) (hp : 2 < p) (hs : 2 ≤ s) : tau E ν p s = ∞ := by
  have hc : 0 < (2 : ℝ)⁻¹ - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · simp
    · have h2 : (2 : ℝ) < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
      exact sub_pos.2 (inv_strictAnti₀ two_pos h2)
  exact ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc hν₀ fun n hn ↦
    (eLpNorm_mul_rpow_le_typeAt hν h0 (one_le_two.trans hp.le) hs hn).trans (typeAt_le_tau n)

/-- **Repetition rules out cotype below two.** On a nonzero normed space, for a centered law
with finite second moment, the optimal cotype constant is infinite for every sequence exponent
`0 < q < 2` at every moment `s ≤ 2`. -/
theorem cot_eq_top_of_lt_two [Nontrivial E] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (hq : q ≠ 0) (hq₂ : q < 2) (hs : s ≤ 2) : cot E ν q s = ∞ := by
  have hr : max q 1 < 2 := max_lt hq₂ (by norm_num)
  have hc : 0 < (max q 1).toReal⁻¹ - (2 : ℝ)⁻¹ := by
    have h1 : 1 ≤ (max q 1).toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top (hr.trans_le le_top).ne).2
        (le_max_right q 1)
    have h2 : (max q 1).toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal (hr.trans_le le_top).ne ENNReal.ofNat_ne_top).2 hr
    exact sub_pos.2 (inv_strictAnti₀ (zero_lt_one.trans_le h1) h2)
  apply top_unique (le_trans ?_ (cot_anti_sequence_exponent hq (le_max_left q 1)))
  exact (ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc
    (ENNReal.inv_ne_zero.2 hν.eLpNorm_ne_top) fun n hn ↦
    ((mul_comm _ _).trans_le
      (rpow_mul_inv_eLpNorm_le_cotypeAt hν h0 (le_max_right q 1) hs hn)).trans
      (cotypeAt_le_cot n)).ge

/-- A finite multiplier from moment `s` to two rules out type above two on a nonzero normed
space for every nonzero centered coefficient law with finite second moment. -/
theorem tau_eq_top_of_two_lt_of_momentBound [Nontrivial E] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hν₀ : eLpNorm id 2 ν ≠ 0) (hp : 2 < p) {K : ℝ≥0}
    (hK : MomentBound ν E 2 s K) : tau E ν p s = ∞ := by
  by_contra ht
  have h := (tau_le_mul_of_momentBound (p := p) hK).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr ht))
  rw [tau_eq_top_of_two_lt hν h0 hν₀ hp le_rfl] at h
  exact lt_irrefl _ h

/-- A finite multiplier from moment two to `s` rules out cotype at every sequence exponent
`0 < q < 2` on a nonzero normed space for every centered law with finite second moment. -/
theorem cot_eq_top_of_lt_two_of_momentBound [Nontrivial E] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hq : q ≠ 0) (hq₂ : q < 2) {K : ℝ≥0}
    (hK : MomentBound ν E s 2 K) : cot E ν q s = ∞ := by
  by_contra ht
  have h := (cot_le_mul_of_momentBound (q := q) (K := K + 1) (by positivity)
    (hK.mono (le_add_of_nonneg_right zero_le_one))).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr ht))
  rw [cot_eq_top_of_lt_two hν h0 hq hq₂ le_rfl] at h
  exact lt_irrefl _ h

end Repeated

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- At exponent and moment two, an inner product space has fixed-length type constant at most
the `L²` norm `eLpNorm id 2 ν` of a centered law. -/
theorem typeAt_two_two_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    typeAt H ν 2 2 n ≤ eLpNorm id 2 ν :=
  typeAt_le_iff.2 fun x ↦ (lawNorm_two_eq hν h0 x).le

/-- At exponent and moment two, an inner product space has fixed-length cotype constant at most
the reciprocal of the `L²` norm `eLpNorm id 2 ν` of a centered law. -/
theorem cotypeAt_two_two_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    cotypeAt H ν 2 2 n ≤ (eLpNorm id 2 ν)⁻¹ := by
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  rw [lawNorm_two_eq hν h0]
  by_cases hx : ENNReal.ofReal ‖WithLp.toLp 2 x‖ = 0
  · simp [hx]
  · simpa using (ENNReal.mul_div_mul_right 1 _ hx ENNReal.ofReal_ne_top).le

/-- At exponent and moment two, an inner product space has uniform type constant at most
the scalar `L²` norm of a centered law. The zero space is allowed. -/
theorem tau_two_two_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    tau H ν 2 2 ≤ eLpNorm id 2 ν := by
  rw [tau_def]
  exact iSup_le fun _ ↦ typeAt_two_two_le hν h0

/-- At exponent and moment two, an inner product space has uniform cotype constant at most
the reciprocal scalar `L²` norm of a centered law. The zero space is allowed. -/
theorem cot_two_two_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    cot H ν 2 2 ≤ (eLpNorm id 2 ν)⁻¹ := by
  rw [cot_def]
  exact iSup_le fun _ ↦ cotypeAt_two_two_le hν h0

/-- On a nonzero inner product space, the fixed-length type constant at exponent and moment two
is the `L²` norm `eLpNorm id 2 ν` of a centered law, at every positive length. -/
theorem typeAt_two_two [Nontrivial H] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hn : n ≠ 0) :
    typeAt H ν 2 2 n = eLpNorm id 2 ν := by
  refine (typeAt_two_two_le hν h0).antisymm ?_
  simpa using eLpNorm_mul_rpow_le_typeAt (E := H) hν h0 one_le_two le_rfl hn

/-- On a nonzero inner product space, the fixed-length cotype constant at exponent and moment two
is the reciprocal of the `L²` norm `eLpNorm id 2 ν` of a centered law, at every positive length.
-/
theorem cotypeAt_two_two [Nontrivial H] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hn : n ≠ 0) :
    cotypeAt H ν 2 2 n = (eLpNorm id 2 ν)⁻¹ := by
  refine (cotypeAt_two_two_le hν h0).antisymm ?_
  simpa using rpow_mul_inv_eLpNorm_le_cotypeAt (E := H) hν h0 one_le_two le_rfl hn

/-- **Hilbert type constant.** On a nonzero inner product space, the optimal type constant at
exponent and moment two is the `L²` norm `eLpNorm id 2 ν` of a centered law. -/
theorem tau_two_two [Nontrivial H] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    tau H ν 2 2 = eLpNorm id 2 ν := by
  exact le_antisymm (tau_two_two_le hν h0) (eLpNorm_le_tau two_ne_zero)

/-- **Hilbert cotype constant.** On a nonzero inner product space, the optimal cotype constant at
exponent and moment two is the reciprocal of the `L²` norm `eLpNorm id 2 ν` of a centered law. -/
theorem cot_two_two [Nontrivial H] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    cot H ν 2 2 = (eLpNorm id 2 ν)⁻¹ := by
  exact le_antisymm (cot_two_two_le hν h0) (inv_eLpNorm_le_cot two_ne_zero)

end Hilbert

end TauCeti.TypeCotype

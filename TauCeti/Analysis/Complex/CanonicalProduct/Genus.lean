/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.Analysis.Complex.CanonicalProduct.PrimaryProduct
import TauCeti.Topology.Algebra.InfiniteSum.UniformOn

/-!
# The genus of a family of zeros

Let `a : ι → ℂ` list the zeros of a canonical product, repeated according to multiplicity. Its
*genus* `Complex.canonicalProductGenus a : ℕ∞` is the least `p : ℕ` for which
`∑ i, ‖a i‖ ^ -(p + 1)` converges, and `⊤` if there is none. Entries equal to zero contribute the
summand `0⁻¹ = 0`, matching the convention `z / 0 = 0` under which they give the factor
`E_p (z / 0) = 1`; finite (in particular empty) families have genus zero.

For a fixed exponent `p` the convergence of this series is equivalent to the absolute locally
uniform convergence of the genus-`p` primary product `∏' i, E_p (z / a i)`: the deviations
`‖E_p (z / a i) - 1‖` are summable locally uniformly on `ℂ` exactly when the series converges
(`Complex.summable_inv_norm_pow_iff_summableLocallyUniformly`). One direction is the sharp bound
`‖E_p w - 1‖ ≤ ‖w‖ ^ (p + 1)` on the unit disk; the other is the reverse estimate
`‖w‖ ^ (p + 1) ≤ 3 * (p + 1) * ‖E_p w - 1‖` near the origin, which needs uniform convergence on
a single neighbourhood of the origin only. So the genus is the least constant genus whose
primary product converges absolutely, and it does not change under reindexing or under the
insertion of finitely many zeros. The criterion is about the unordered family: the zeros `±n`
have genus one, although the paired genus-zero factors `(1 - z / n) * (1 + z / n)` multiply to
a convergent product.

Without a constant genus, the escape of the zeros to infinity alone makes the variable genera
`p n = n` admissible for a sequence (`Complex.summable_div_norm_pow_succ_of_tendsto`).

## Main results

* `Complex.canonicalProductGenus_le_iff`: the genus is at most `p` exactly when
  `∑ i, ‖a i‖ ^ -(p + 1)` converges.
* `Complex.canonicalProductGenus_comp_equiv`, `Complex.canonicalProductGenus_sumElim`: invariance
  under reindexing and under adjoining finitely many zeros.
* `Complex.summable_inv_norm_pow_iff_summableLocallyUniformly`,
  `Complex.canonicalProductGenus_le_iff_summableLocallyUniformly`: equivalence with absolute
  locally uniform convergence of the primary-factor deviations.
* `Complex.summable_div_norm_pow_succ_of_tendsto`: the variable genera `p n = n` are admissible
  for every sequence tending to infinity.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Theorem 15.9 and the
  remark following it.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford, 1939, §8.22.
-/

public section

open Filter Function Metric Set Topology

namespace Complex

variable {ι κ : Type*} {a : ι → ℂ} {p q : ℕ}

/-! ### Summability of inverse powers -/

/-- Summability of `‖a i‖ ^ -(p + 1)` passes to every larger exponent. -/
theorem summable_inv_norm_pow_of_le (h : Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) (hpq : p ≤ q) :
    Summable fun i ↦ (‖a i‖ ^ (q + 1))⁻¹ := by
  refine .of_norm_bounded_eventually h ?_
  filter_upwards [h.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)] with i hi
  rw [Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne (a i) 0 with h0 | h0
  · simp [h0]
  have h0 : 0 < ‖a i‖ := norm_pos_iff.mpr h0
  have h1 : 1 ≤ ‖a i‖ := by
    by_contra! hlt
    have hpow : ‖a i‖ ^ (p + 1) < 1 := pow_lt_one₀ h0.le hlt (by omega)
    exact (one_lt_inv₀ (by positivity)).mpr hpow |>.not_gt hi
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))

/-- Summability of `‖a i‖ ^ -(p + 1)` gives summability of `(R / ‖a i‖) ^ (p + 1)` for every
real `R`, the convergence hypothesis of the primary products of constant genus `p`. -/
theorem summable_div_norm_pow (h : Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) (R : ℝ) :
    Summable fun i ↦ (R / ‖a i‖) ^ (p + 1) :=
  (h.mul_left (R ^ (p + 1))).congr fun i ↦ by rw [div_pow, div_eq_mul_inv]

/-! ### The genus -/

/-- The genus of a family `a : ι → ℂ` of zeros listed with multiplicity: the least `p : ℕ` for
which `∑ i, ‖a i‖ ^ -(p + 1)` converges, and `⊤` if there is none. Entries equal to zero
contribute the summand `0⁻¹ = 0` and do not affect the genus. -/
noncomputable def canonicalProductGenus (a : ι → ℂ) : ℕ∞ :=
  ⨅ (p : ℕ) (_ : Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹), (p : ℕ∞)

/-- The genus is at most `p` exactly when `∑ i, ‖a i‖ ^ -(p + 1)` converges. -/
theorem canonicalProductGenus_le_iff :
    canonicalProductGenus a ≤ p ↔ Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le p h⟩
  by_contra hs
  -- Every admissible exponent exceeds `p`, so the infimum is at least `p + 1`.
  have hle : ((p + 1 : ℕ) : ℕ∞) ≤ canonicalProductGenus a := le_iInf₂ fun q hq ↦ by
    by_contra! hlt
    have hqp : q < p + 1 := by exact_mod_cast hlt
    exact hs (summable_inv_norm_pow_of_le hq (by omega))
  have hp : p + 1 ≤ p := by exact_mod_cast hle.trans h
  omega

/-- The genus exceeds `p` exactly when `∑ i, ‖a i‖ ^ -(p + 1)` diverges. -/
theorem lt_canonicalProductGenus_iff :
    (p : ℕ∞) < canonicalProductGenus a ↔ ¬Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹ := by
  rw [← not_le, canonicalProductGenus_le_iff]

/-- The genus equals `p` exactly when `∑ i, ‖a i‖ ^ -(p + 1)` converges and the series for every
smaller exponent diverges. -/
theorem canonicalProductGenus_eq_iff :
    canonicalProductGenus a = p ↔ (Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) ∧
      ∀ q < p, ¬Summable fun i ↦ (‖a i‖ ^ (q + 1))⁻¹ := by
  refine ⟨fun h ↦ ⟨canonicalProductGenus_le_iff.mp h.le, fun q hq ↦
    lt_canonicalProductGenus_iff.mp (h ▸ by exact_mod_cast hq)⟩, fun ⟨hs, hlt⟩ ↦ ?_⟩
  refine le_antisymm (canonicalProductGenus_le_iff.mpr hs) (not_lt.mp fun hgp ↦ ?_)
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp (hgp.trans (ENat.natCast_lt_top p)).ne
  rw [← hq] at hgp
  exact hlt q (by exact_mod_cast hgp) (canonicalProductGenus_le_iff.mp hq.ge)

/-- The genus vanishes exactly when `∑ i, ‖a i‖⁻¹` converges. -/
theorem canonicalProductGenus_eq_zero_iff :
    canonicalProductGenus a = 0 ↔ Summable fun i ↦ ‖a i‖⁻¹ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, canonicalProductGenus_le_iff]
  simp

/-- The genus is infinite exactly when `∑ i, ‖a i‖ ^ -(p + 1)` diverges for every `p`. -/
theorem canonicalProductGenus_eq_top_iff :
    canonicalProductGenus a = ⊤ ↔ ∀ p : ℕ, ¬Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹ := by
  simp_rw [← lt_canonicalProductGenus_iff, ENat.eq_top_iff_forall_gt]

/-- The genus depends only on the exponents for which the inverse powers are summable. -/
theorem canonicalProductGenus_congr {b : κ → ℂ}
    (h : ∀ p : ℕ, (Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) ↔
      Summable fun j ↦ (‖b j‖ ^ (p + 1))⁻¹) :
    canonicalProductGenus a = canonicalProductGenus b := by
  simp only [canonicalProductGenus, h]

/-- A finite family of zeros, in particular the empty one, has genus zero. -/
@[simp]
theorem canonicalProductGenus_of_finite [Finite ι] (a : ι → ℂ) : canonicalProductGenus a = 0 :=
  canonicalProductGenus_eq_zero_iff.mpr .of_finite

/-- Reindexing does not change the genus. -/
@[simp]
theorem canonicalProductGenus_comp_equiv (e : κ ≃ ι) :
    canonicalProductGenus (a ∘ e) = canonicalProductGenus a :=
  canonicalProductGenus_congr fun p ↦ e.summable_iff (f := fun i ↦ (‖a i‖ ^ (p + 1))⁻¹)

/-- Passing to a subfamily does not increase the genus. -/
theorem canonicalProductGenus_comp_le {f : κ → ι} (hf : Injective f) :
    canonicalProductGenus (a ∘ f) ≤ canonicalProductGenus a := by
  rcases eq_or_ne (canonicalProductGenus a) ⊤ with h | h
  · exact h ▸ le_top
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hp, canonicalProductGenus_le_iff]
  exact (canonicalProductGenus_le_iff.mp hp.ge).comp_injective hf

/-- Adjoining finitely many zeros does not change the genus. -/
@[simp]
theorem canonicalProductGenus_sumElim [Finite κ] (b : κ → ℂ) :
    canonicalProductGenus (Sum.elim a b) = canonicalProductGenus a := by
  refine canonicalProductGenus_congr fun p ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using h.comp_injective Sum.inl_injective
  · exact Summable.sum _ (by simpa [Function.comp_def] using h) .of_finite

/-! ### Absolute convergence of the primary product -/

/-- If `∑ i, ‖a i‖ ^ -(p + 1)` converges, then on every compact set the deviations
`‖E_p (z / a i) - 1‖` of the genus-`p` primary factors from one are uniformly summable. -/
theorem summableUniformlyOn_norm_weierstrassFactor_div_sub_one_of_summable
    (h : Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) {K : Set ℂ} (hK : IsCompact K) :
    SummableUniformlyOn (fun i z ↦ ‖weierstrassFactor p (z / a i) - 1‖) K :=
  summableUniformlyOn_norm_weierstrassFactor_div_sub_one (p := fun _ ↦ p)
    (fun R _ ↦ summable_div_norm_pow h R) hK

/-- If the deviations `‖E_p (z / a i) - 1‖` are uniformly summable on some neighbourhood of the
origin, then `∑ i, ‖a i‖ ^ -(p + 1)` converges. -/
theorem summable_inv_norm_pow_of_summableUniformlyOn {K : Set ℂ} (hK : K ∈ 𝓝 0)
    (h : SummableUniformlyOn (fun i z ↦ ‖weierstrassFactor p (z / a i) - 1‖) K) :
    Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹ := by
  obtain ⟨R, hR, hRK⟩ := Metric.mem_nhds_iff.mp hK
  -- Off a finite set of indices, no nonzero entry lies in the ball of radius `R`.
  obtain ⟨t, ht⟩ := h.vanishing (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  have hesc (i : ι) (hi : i ∉ t) (h0 : a i ≠ 0) : R ≤ ‖a i‖ := by
    by_contra! hlt
    have := ht {i} (Finset.disjoint_singleton_left.mpr hi) (a i)
      (hRK (mem_ball_zero_iff.mpr hlt))
    simp [div_self h0] at this
  -- Compare with the deviations at the point `z₀ = R / 4`.
  set z₀ : ℂ := ((R / 4 : ℝ) : ℂ)
  have hz₀ : ‖z₀‖ = R / 4 := by simp [z₀, abs_of_pos hR]
  have hsum := (h.summable (hRK (mem_ball_zero_iff.mpr (by rw [hz₀]; linarith)))).mul_left
    ((4 / R) ^ (p + 1) * (3 * (p + 1)))
  refine .of_norm_bounded_eventually hsum ?_
  filter_upwards [t.finite_toSet.compl_mem_cofinite] with i hi
  rw [Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne (a i) 0 with h0 | h0
  · simp [h0]
  have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr h0
  have hw : ‖z₀ / a i‖ = R / 4 / ‖a i‖ := by rw [norm_div, hz₀]
  have hw4 : ‖z₀ / a i‖ ≤ 1 / 4 := by
    rw [hw, div_le_iff₀ hpos]
    linarith [hesc i hi h0]
  have hlow := pow_le_mul_norm_weierstrassFactor_sub_one p hw4
  calc (‖a i‖ ^ (p + 1))⁻¹ = (4 / R) ^ (p + 1) * ‖z₀ / a i‖ ^ (p + 1) := by
        rw [hw, ← mul_pow, ← inv_pow]
        congr 1
        field_simp
    _ ≤ (4 / R) ^ (p + 1) * (3 * (p + 1) * ‖weierstrassFactor p (z₀ / a i) - 1‖) := by gcongr
    _ = _ := by ring

/-- **Absolute convergence criterion for primary products.** For a fixed genus `p`, the series
`∑ i, ‖a i‖ ^ -(p + 1)` converges exactly when the deviations `‖E_p (z / a i) - 1‖` of the
primary factors from one are summable locally uniformly on `ℂ`. -/
theorem summable_inv_norm_pow_iff_summableLocallyUniformly :
    (Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹) ↔
      SummableLocallyUniformly fun i z ↦ ‖weierstrassFactor p (z / a i) - 1‖ := by
  refine ⟨fun h ↦ ⟨_, hasSumLocallyUniformly_of_forall_compact fun K hK ↦
    (summableUniformlyOn_norm_weierstrassFactor_div_sub_one_of_summable h hK).hasSumUniformlyOn⟩,
    fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := h
  rw [hasSumLocallyUniformly_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformly_iff_forall_isCompact] at hg
  exact summable_inv_norm_pow_of_summableUniformlyOn (closedBall_mem_nhds 0 one_pos)
    (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
      (hg _ (isCompact_closedBall 0 1))).summableUniformlyOn

/-- The genus is the least constant genus `p` whose primary factors converge absolutely and
locally uniformly. -/
theorem canonicalProductGenus_le_iff_summableLocallyUniformly :
    canonicalProductGenus a ≤ p ↔
      SummableLocallyUniformly fun i z ↦ ‖weierstrassFactor p (z / a i) - 1‖ := by
  rw [canonicalProductGenus_le_iff, summable_inv_norm_pow_iff_summableLocallyUniformly]

/-! ### Variable genera -/

/-- For a sequence of zeros tending to infinity, the genera `p n = n` are admissible:
`∑ n, (R / ‖a n‖) ^ (n + 1)` converges for every real `R`. -/
theorem summable_div_norm_pow_succ_of_tendsto {a : ℕ → ℂ}
    (ha : Tendsto (fun n ↦ ‖a n‖) atTop atTop) (R : ℝ) :
    Summable fun n ↦ (R / ‖a n‖) ^ (n + 1) := by
  -- Eventually `|R| / ‖a n‖ ≤ 1 / 2`, so the terms are eventually at most `2 ^ -(n + 1)`.
  refine .of_norm_bounded_eventually
    ((summable_nat_add_iff 1).mpr summable_geometric_two) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ ha.eventually_gt_atTop (2 * |R|)] with n hn
  have hpos : 0 < ‖a n‖ := lt_of_le_of_lt (by positivity) hn
  rw [norm_pow, Real.norm_eq_abs, abs_div, abs_norm]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_iff₀ hpos]
  linarith

end Complex

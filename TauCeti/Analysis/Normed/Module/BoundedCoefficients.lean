/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.Normed.Module.RCLike.Basic

/-!
# Finite sums with bounded coefficients

Let `v` be a family of vectors in a real or complex normed space such that every subsum
`∑ i ∈ u, v i` over a subset `u` of a finite set `s` has norm at most `S`. Then bounded
coefficients change the norm of `∑ i ∈ s, a i • v i` by a bounded factor:

* `TauCeti.norm_sum_ofReal_smul_le_of_nonneg`: real coefficients in `[0, t]` give `t * S`;
* `TauCeti.norm_sum_ofReal_smul_le_two_mul`: real coefficients of absolute value at most `t`
  give `2 * t * S`;
* `TauCeti.norm_sum_smul_le_four_mul`: scalar coefficients of norm at most `t` give `4 * t * S`.

Conversely, if every `±1`-signed combination `∑ i ∈ s, ε i • v i` has norm at most `S`, then any
subsum over `u ⊆ s` has norm at most `(‖∑ i ∈ s, v i‖ + S) / 2`
(`TauCeti.norm_sum_subset_le_of_forall_abs_eq_one`), real coefficients of absolute value at most
`t` give `t * S` without losing a factor of `2`
(`TauCeti.norm_sum_ofReal_smul_le_of_forall_abs_eq_one`), and scalar coefficients of norm at most
`t` give `2 * t * S` (`TauCeti.norm_sum_smul_le_two_mul_of_forall_abs_eq_one`). For a sequence
indexed by `ℕ`, a uniform bound `S` on `±1`-signed combinations along initial segments
`Finset.range N` gives the same bounds `t * S` and `2 * t * S` over arbitrary finite sets
(`TauCeti.norm_sum_ofReal_smul_le_of_forall_range_abs_eq_one` and
`TauCeti.norm_sum_smul_le_two_mul_of_forall_range_abs_eq_one`). If partial sums along initial
segments are dominated by later ones, `‖∑ i ∈ range m, a i • v i‖ ≤ B * ‖∑ i ∈ range n, a i • v i‖`
for `m ≤ n` (as in a basic sequence with basis constant at most `B`), then each term is controlled
by every later partial sum: `‖a m • v m‖ ≤ 2 * B * ‖∑ i ∈ range n, a i • v i‖` for `m < n`
(`TauCeti.norm_smul_le_two_mul_mul_norm_sum_range`).

For a family `x` all of whose finite subsums have norm at most `C`, these estimates hold over
every finite set, with the following consequences:

* `TauCeti.sum_norm_apply_le_of_forall_norm_sum_le` and
  `TauCeti.summable_norm_apply_of_forall_norm_sum_le`: every continuous linear functional `f` is
  absolutely summable along `x`, with absolute sums at most `4 * C * ‖f‖`; over a single finite
  set `s`, only the subsums over subsets of `s` need to be bounded. The phase rotation behind
  this is `TauCeti.sum_norm_apply_le_of_forall_norm_sum_smul_le`, which bounds
  `∑ i ∈ s, ‖f (x i)‖` by `‖f‖` times any bound on the combinations of `x` over `s` with
  coefficients of norm at most one;
* `TauCeti.cauchySeq_finset_smul_of_forall_norm_sum_le` and
  `TauCeti.summable_smul_of_forall_norm_sum_le`: for coefficients `a` tending to zero along the
  cofinite filter, the series `∑ i, a i • x i` is unconditionally Cauchy, and so converges
  unconditionally in a complete space;
* `TauCeti.norm_tsum_smul_le_of_forall_norm_sum_le`: for coefficients of norm at most `M`, the
  sum `∑' i, a i • x i` has norm at most `4 * C * M`, also without completeness.

The first estimate peels off the smallest coefficient, which multiplies the full sum; the others
split coefficients into positive and negative parts, into signs and magnitudes, and into real and
imaginary parts (`TauCeti.norm_sum_smul_le_norm_sum_re_add_norm_sum_im`). These are the
estimates by which the coordinate projections and signed multipliers of an unconditional basis
control its bounded coordinate multipliers.

Bounded termwise scalar multiplication preserves Cauchy finite partial sums without completeness
(`CauchySeq.finset_sum_smul_of_norm_bounded`). In complete real or complex seminormed spaces,
unconditionally summable families stay summable under bounded termwise scalar multiplication
(`Summable.smul_of_norm_bounded`). A family is unconditionally summable exactly when its termwise
products are summable for every family of scalars whose norms are at most one
(`TauCeti.summable_iff_forall_summable_smul_of_norm_le_one`). These results allow arbitrary
index sets.

If the bound `S` holds for all scalar phases, coefficients of norm at most `t` give `t * S`
over either field (`TauCeti.norm_sum_smul_le_of_forall_norm_eq_one`). Thus passing from scalar
phases to the closed scalar unit ball preserves the constant.

`TauCeti.IsOneUnconditional` expresses coefficient contraction on every finite subset of a
vector family, without requiring a basis or a finite index type. Over real or complex scalars,
`TauCeti.isOneUnconditional_iff_phase_invariant` characterizes it by invariance under scalar
phases. These properties support norm constructions from unconditional coordinate families.

The reflection estimate
`TauCeti.two_mul_sub_mul_norm_le_norm_sum_smul` turns an upper bound in the coefficient sup
norm and lower bounds on vector lengths into a lower bound in the same norm.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Section 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 269–272.
-/

public section

namespace TauCeti

section NormedField

variable {ι 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- A vector family is 1-unconditional if decreasing coefficient moduli on any finite subset
cannot increase the norm. No normalization or basis structure is required. -/
def IsOneUnconditional (x : ι → E) : Prop :=
  ∀ (s : Finset ι) (a c : ι → 𝕜), (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) →
    ‖∑ i ∈ s, a i • x i‖ ≤ ‖∑ i ∈ s, c i • x i‖

/-- The defining coefficient contraction property of a 1-unconditional vector family. -/
theorem isOneUnconditional_iff (x : ι → E) :
    IsOneUnconditional 𝕜 x ↔
      ∀ (s : Finset ι) (a c : ι → 𝕜), (∀ i ∈ s, ‖a i‖ ≤ ‖c i‖) →
        ‖∑ i ∈ s, a i • x i‖ ≤ ‖∑ i ∈ s, c i • x i‖ :=
  Iff.rfl

/-- For a finite index type, it suffices to check contraction of sums over all indices. -/
theorem isOneUnconditional_iff_norm_sum_le [Fintype ι] {x : ι → E} :
    IsOneUnconditional 𝕜 x ↔
      ∀ a c : ι → 𝕜, (∀ i, ‖a i‖ ≤ ‖c i‖) → ‖∑ i, a i • x i‖ ≤ ‖∑ i, c i • x i‖ := by
  classical
  refine ⟨fun hx a c h ↦ hx Finset.univ a c (fun i _ ↦ h i), ?_⟩
  intro h s a c hac
  have h' := h (fun i ↦ if i ∈ s then a i else 0) (fun i ↦ if i ∈ s then c i else 0)
    (fun i ↦ by
      by_cases hi : i ∈ s
      · simpa only [ite_eq_left hi] using hac i hi
      · simp only [ite_eq_right hi, le_refl])
  simpa only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using h'

/-- Changing coefficient phases on a finite subset preserves the norm of an unconditional sum. -/
theorem IsOneUnconditional.norm_sum_smul_eq {x : ι → E} (hx : IsOneUnconditional 𝕜 x)
    (s : Finset ι) {a c : ι → 𝕜} (h : ∀ i ∈ s, ‖a i‖ = ‖c i‖) :
    ‖∑ i ∈ s, a i • x i‖ = ‖∑ i ∈ s, c i • x i‖ :=
  le_antisymm (hx s a c fun i hi ↦ (h i hi).le) (hx s c a fun i hi ↦ (h i hi).ge)

end NormedField

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {v : ι → E} {s : Finset ι} {S t : ℝ}

/-- If every subsum of `v` over a subset of `s` has norm at most `S`, then a combination of the
`v i` with real coefficients in `[0, t]` has norm at most `t * S`. -/
theorem norm_sum_ofReal_smul_le_of_nonneg (hS : ∀ u ⊆ s, ‖∑ i ∈ u, v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → ℝ} (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha : ∀ i ∈ s, a i ≤ t) :
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ t * S := by
  classical
  induction s using Finset.strongInduction generalizing a t with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using mul_nonneg ht (by simpa using hS ∅ (Finset.empty_subset _))
  -- Peel off the smallest coefficient `a j`, which multiplies the full sum; the remaining
  -- coefficients lie in `[0, t - a j]` and are supported on `s.erase j`.
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image a hs
  have hsplit : ∑ i ∈ s, (a i : 𝕜) • v i =
      (a j : 𝕜) • ∑ i ∈ s, v i + ∑ i ∈ s.erase j, ((a i - a j : ℝ) : 𝕜) • v i := by
    rw [Finset.sum_erase _ (by simp), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_sub, sub_smul, add_sub_cancel]
  have hrest := ih (s.erase j) (Finset.erase_ssubset hj)
    (fun u hu ↦ hS u (hu.trans (Finset.erase_subset _ _))) (sub_nonneg.2 (ha j hj))
    (fun i hi ↦ sub_nonneg.2 (hmin i (Finset.mem_of_mem_erase hi)))
    (fun i hi ↦ sub_le_sub_right (ha i (Finset.mem_of_mem_erase hi)) _)
  calc
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ a j * S + (t - a j) * S := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ hrest)
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ha₀ j hj)]
      exact mul_le_mul_of_nonneg_left (hS s subset_rfl) (ha₀ j hj)
    _ = t * S := by ring

/-- If every subsum of `v` over a subset of `s` has norm at most `S`, then a combination of the
`v i` with real coefficients of absolute value at most `t` has norm at most `2 * t * S`. -/
theorem norm_sum_ofReal_smul_le_two_mul (hS : ∀ u ⊆ s, ‖∑ i ∈ u, v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, |a i| ≤ t) :
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ 2 * t * S := by
  -- Split each coefficient into its positive and negative parts, both in `[0, t]`.
  have hpos (i : ι) (hi : i ∈ s) : (a i)⁺ ≤ t :=
    (le_add_of_nonneg_right (negPart_nonneg (a i))).trans ((posPart_add_negPart _).trans_le
      (ha i hi))
  have hneg (i : ι) (hi : i ∈ s) : (a i)⁻ ≤ t :=
    (le_add_of_nonneg_left (posPart_nonneg (a i))).trans ((posPart_add_negPart _).trans_le
      (ha i hi))
  have hsplit : ∑ i ∈ s, (a i : 𝕜) • v i =
      ∑ i ∈ s, (((a i)⁺ : ℝ) : 𝕜) • v i - ∑ i ∈ s, (((a i)⁻ : ℝ) : 𝕜) • v i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, ← RCLike.ofReal_sub, posPart_sub_negPart]
  calc
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ t * S + t * S := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_sum_ofReal_smul_le_of_nonneg hS ht (fun i _ ↦ posPart_nonneg _) hpos)
        (norm_sum_ofReal_smul_le_of_nonneg hS ht (fun i _ ↦ negPart_nonneg _) hneg))
    _ = 2 * t * S := by ring

/-- If every subsum of `v` over a subset of `s` has norm at most `S`, then a combination of the
`v i` with scalar coefficients of norm at most `t` has norm at most `4 * t * S`. -/
theorem norm_sum_smul_le_four_mul (hS : ∀ u ⊆ s, ‖∑ i ∈ u, v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ t) :
    ‖∑ i ∈ s, a i • v i‖ ≤ 4 * t * S :=
  calc
    ‖∑ i ∈ s, a i • v i‖ ≤ 2 * t * S + 2 * t * S :=
      norm_sum_smul_le_norm_sum_re_add_norm_sum_im.trans (add_le_add
        (norm_sum_ofReal_smul_le_two_mul hS ht fun i hi ↦
          (RCLike.abs_re_le_norm _).trans (ha i hi))
        (norm_sum_ofReal_smul_le_two_mul hS ht fun i hi ↦
          (RCLike.abs_im_le_norm _).trans (ha i hi)))
    _ = 4 * t * S := by ring

/-- If every signed combination `∑ i ∈ s, ε i • v i` with `|ε i| = 1` has norm at most `S`, then
every combination of the `v i` over `s` with real coefficients of absolute value at most `t` has
norm at most `t * S`. -/
theorem norm_sum_ofReal_smul_le_of_forall_abs_eq_one
    (hS : ∀ ε : ι → ℝ, (∀ i, |ε i| = 1) → ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, |a i| ≤ t) :
    ‖∑ i ∈ s, (a i : 𝕜) • v i‖ ≤ t * S := by
  classical
  -- Factor `a i = |a i| * σ i` with `σ i = ±1`; every subsum of `σ i • v i` over `u ⊆ s` is the
  -- midpoint of two full `±1`-combinations over `s`.
  let σ : ι → ℝ := fun i ↦ if 0 ≤ a i then 1 else -1
  have hσ (i : ι) : |σ i| = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have haσ (i : ι) : a i = |a i| * σ i := by
    dsimp only [σ]
    rcases le_or_gt 0 (a i) with h | h
    · simp [h, abs_of_nonneg h]
    · simp [h.not_ge, abs_of_neg h]
  have hw : ∀ u ⊆ s, ‖∑ i ∈ u, (σ i : 𝕜) • v i‖ ≤ S := fun u hu ↦ by
    let ε₁ : ι → ℝ := fun i ↦ if i ∈ u then σ i else 1
    let ε₂ : ι → ℝ := fun i ↦ if i ∈ u then σ i else -1
    have hε₁ (i : ι) : |ε₁ i| = 1 := by dsimp only [ε₁]; split_ifs <;> simp [hσ]
    have hε₂ (i : ι) : |ε₂ i| = 1 := by dsimp only [ε₂]; split_ifs <;> simp [hσ]
    have hmid : ∑ i ∈ u, (σ i : 𝕜) • v i =
        (2 : 𝕜)⁻¹ • (∑ i ∈ s, (ε₁ i : 𝕜) • v i + ∑ i ∈ s, (ε₂ i : 𝕜) • v i) := by
      rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_subset hu]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [ε₁, ε₂, hi, ↓reduceIte]
        rw [smul_add, ← add_smul]
        norm_num
      · intro i _ hiu
        simp [ε₁, ε₂, hiu]
    rw [hmid]
    exact norm_two_inv_smul_add_le (hS ε₁ hε₁) (hS ε₂ hε₂)
  have heq : ∑ i ∈ s, (a i : 𝕜) • v i = ∑ i ∈ s, ((|a i| : ℝ) : 𝕜) • (σ i : 𝕜) • v i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← RCLike.ofReal_mul, ← haσ]
  rw [heq]
  exact norm_sum_ofReal_smul_le_of_nonneg hw ht (fun i _ ↦ abs_nonneg _) ha

/-- If every signed combination `∑ i ∈ s, ε i • v i` with `|ε i| = 1` has norm at most `S`, then
every combination of the `v i` over `s` with scalar coefficients of norm at most `t` has norm at
most `2 * t * S`. -/
theorem norm_sum_smul_le_two_mul_of_forall_abs_eq_one
    (hS : ∀ ε : ι → ℝ, (∀ i, |ε i| = 1) → ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ t) :
    ‖∑ i ∈ s, a i • v i‖ ≤ 2 * t * S :=
  calc
    ‖∑ i ∈ s, a i • v i‖ ≤ t * S + t * S :=
      norm_sum_smul_le_norm_sum_re_add_norm_sum_im.trans (add_le_add
        (norm_sum_ofReal_smul_le_of_forall_abs_eq_one hS ht fun i hi ↦
          (RCLike.abs_re_le_norm _).trans (ha i hi))
        (norm_sum_ofReal_smul_le_of_forall_abs_eq_one hS ht fun i hi ↦
          (RCLike.abs_im_le_norm _).trans (ha i hi)))
    _ = 2 * t * S := by ring

/-- A bound for all scalar phases bounds every combination with coefficients of norm at most
`t` by `t` times the same constant, over both real and complex scalars. -/
theorem norm_sum_smul_le_of_forall_norm_eq_one
    (hS : ∀ ε : ι → 𝕜, (∀ i, ‖ε i‖ = 1) → ‖∑ i ∈ s, ε i • v i‖ ≤ S) (ht : 0 ≤ t)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ t) :
    ‖∑ i ∈ s, a i • v i‖ ≤ t * S := by
  choose c hc hca using fun i ↦ RCLike.exists_norm_mul_eq_self (a i)
  have h := norm_sum_ofReal_smul_le_of_forall_abs_eq_one
    (v := fun i ↦ c i • v i) (s := s) (S := S) (a := fun i ↦ ‖a i‖)
    (fun ε hε ↦ by
      simpa only [mul_smul] using hS (fun i ↦ (ε i : 𝕜) * c i)
        (fun i ↦ by simp [norm_mul, hε i, hc i])) ht
    (fun i hi ↦ by simpa only [abs_norm] using ha i hi)
  simpa only [← mul_smul, mul_comm _ (c _), hca] using h

/-- Coefficient monotonicity on all finite subsets is equivalent to invariance under arbitrary
scalar phases, also over the complex field. -/
theorem isOneUnconditional_iff_phase_invariant (x : ι → E) :
    IsOneUnconditional 𝕜 x ↔ ∀ (s : Finset ι) (a ε : ι → 𝕜), (∀ i ∈ s, ‖ε i‖ = 1) →
      ‖∑ i ∈ s, (ε i * a i) • x i‖ = ‖∑ i ∈ s, a i • x i‖ := by
  classical
  refine ⟨fun hx s a ε hε ↦ hx.norm_sum_smul_eq s (fun i hi ↦ by
    simp [norm_mul, hε i hi]), ?_⟩
  intro h s a c hac
  have ha0 (i : ι) (hi : i ∈ s) (hc : c i = 0) : a i = 0 := by
    simpa only [hc, norm_zero, norm_le_zero_iff] using hac i hi
  have hdiv (i : ι) (hi : i ∈ s) : ‖a i / c i‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (hac i hi) (norm_nonneg _)
  have heq : ∑ i ∈ s, (a i / c i) • (c i • x i) = ∑ i ∈ s, a i • x i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul, div_mul_cancel_of_imp (ha0 i hi)]
  have hh := norm_sum_smul_le_of_forall_norm_eq_one
    (v := fun i ↦ c i • x i) (s := s)
    (fun ε hε ↦ by simpa only [smul_smul] using (h s c ε (fun i _ ↦ hε i)).le)
    zero_le_one hdiv
  simpa only [heq, one_mul] using hh

/-- If `‖∑ aᵢ xᵢ‖ ≤ U ‖a‖` for all coefficients, where `‖a‖` is the supremum norm, and every
vector has length at least `ℓ`, then `(2 ℓ - U) ‖a‖ ≤ ‖∑ aᵢ xᵢ‖`. -/
theorem two_mul_sub_mul_norm_le_norm_sum_smul [Fintype ι] {x : ι → E} {ℓ U : ℝ}
    (hℓ : ∀ i, ℓ ≤ ‖x i‖) (hU : ∀ a : ι → 𝕜, ‖∑ i, a i • x i‖ ≤ U * ‖a‖) (a : ι → 𝕜) :
    (2 * ℓ - U) * ‖a‖ ≤ ‖∑ i, a i • x i‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim a 0]
  -- Reflect a coordinate `k` of maximal modulus.
  obtain ⟨k, hak⟩ := (IsGreatest.pi_norm a).1
  dsimp only at hak
  set a' : ι → 𝕜 := (fun i ↦ if i = k then -1 else 1) * a
  have ha' : ‖a'‖ = ‖a‖ :=
    Pi.norm_mul_of_forall_norm_eq_one (fun i ↦ by split_ifs <;> simp) a
  have hdiff : ∑ i, a i • x i - ∑ i, a' i • x i = (2 * a k) • x k := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [a', hi]) (by simp)]
    simp only [a', Pi.mul_apply, ite_eq_left, neg_one_mul]
    ring_nf
  have h1 : 2 * ‖a‖ * ‖x k‖ ≤ ‖∑ i, a i • x i‖ + U * ‖a‖ := by
    have := norm_sub_le (∑ i, a i • x i) (∑ i, a' i • x i)
    rw [hdiff, norm_smul, norm_mul, hak, RCLike.norm_ofNat] at this
    have h2 := hU a'
    rw [ha'] at h2
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (hℓ k) (norm_nonneg a)]

/-- If every `±1`-signed combination `∑ i ∈ s, ε i • v i` with `|ε i| = 1` has norm at most `S`,
then any subsum over `u ⊆ s` has norm at most `(‖∑ i ∈ s, v i‖ + S) / 2`. -/
theorem norm_sum_subset_le_of_forall_abs_eq_one {u : Finset ι} (hu : u ⊆ s)
    (hS : ∀ ε : ι → ℝ, (∀ i, |ε i| = 1) → ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ ≤ S) :
    ‖∑ i ∈ u, v i‖ ≤ (‖∑ i ∈ s, v i‖ + S) / 2 := by
  classical
  -- Averaging the full sum and the signed combination `+1` on `u`, `-1` on `s \ u` isolates `u`.
  let ε : ι → ℝ := fun i ↦ if i ∈ u then 1 else -1
  have hε (i : ι) : |ε i| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have h2 : ∑ i ∈ s, v i + ∑ i ∈ s, (ε i : 𝕜) • v i = (2 : 𝕜) • ∑ i ∈ u, v i := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_subset hu fun i _ hi ↦ by simp [ε, hi]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [ε, hi, ← one_add_one_eq_two, add_smul]
  have hnorm2 : ‖(2 : 𝕜) • ∑ i ∈ u, v i‖ = 2 * ‖∑ i ∈ u, v i‖ := by
    rw [norm_smul, RCLike.norm_ofNat]
  have hle : 2 * ‖∑ i ∈ u, v i‖ ≤ ‖∑ i ∈ s, v i‖ + S := by
    calc 2 * ‖∑ i ∈ u, v i‖ = ‖∑ i ∈ s, v i + ∑ i ∈ s, (ε i : 𝕜) • v i‖ := by
          rw [h2, hnorm2]
      _ ≤ ‖∑ i ∈ s, v i‖ + ‖∑ i ∈ s, (ε i : 𝕜) • v i‖ := norm_add_le _ _
      _ ≤ ‖∑ i ∈ s, v i‖ + S := add_le_add_right (hS ε hε) _
  linarith

section InitialSegments

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {v : ℕ → E} {S t : ℝ}

/-- If every `±1`-signed combination of `v` along an initial segment `Finset.range N` has norm at
most `S`, then every combination of `v` over an arbitrary finite set `A` with real coefficients of
absolute value at most `t` has norm at most `t * S`. -/
theorem norm_sum_ofReal_smul_le_of_forall_range_abs_eq_one
    (hS : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, |ε n| = 1) →
      ‖∑ n ∈ Finset.range N, (ε n : 𝕜) • v n‖ ≤ S)
    (A : Finset ℕ) (ht : 0 ≤ t) {a : ℕ → ℝ} (ha : ∀ n ∈ A, |a n| ≤ t) :
    ‖∑ n ∈ A, (a n : 𝕜) • v n‖ ≤ t * S := by
  classical
  -- Embed `A` in `Finset.range (A.sup id).succ` and extend `a` by `0` outside `A`.
  let N := (A.sup id).succ
  let a' : ℕ → ℝ := fun n ↦ if n ∈ A then a n else 0
  have heq : ∑ n ∈ A, (a n : 𝕜) • v n = ∑ n ∈ Finset.range N, (a' n : 𝕜) • v n := by
    rw [← Finset.sum_subset (Finset.subset_range_sup_succ A)]
    · exact Finset.sum_congr rfl fun n hn ↦ by simp [a', hn]
    · intro n _ hn
      simp [a', hn]
  rw [heq]
  refine norm_sum_ofReal_smul_le_of_forall_abs_eq_one (hS N) ht fun n _ ↦ ?_
  dsimp only [a']
  split_ifs with hn
  · exact ha n hn
  · simpa using ht

/-- If every `±1`-signed combination of `v` along an initial segment `Finset.range N` has norm at
most `S`, then every combination of `v` over an arbitrary finite set `A` with scalar coefficients
of norm at most `t` has norm at most `2 * t * S`. -/
theorem norm_sum_smul_le_two_mul_of_forall_range_abs_eq_one
    (hS : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, |ε n| = 1) →
      ‖∑ n ∈ Finset.range N, (ε n : 𝕜) • v n‖ ≤ S)
    (A : Finset ℕ) (ht : 0 ≤ t) {a : ℕ → 𝕜} (ha : ∀ n ∈ A, ‖a n‖ ≤ t) :
    ‖∑ n ∈ A, a n • v n‖ ≤ 2 * t * S :=
  norm_sum_smul_le_two_mul_of_forall_abs_eq_one
    (fun ε hε ↦ by
      simpa using norm_sum_ofReal_smul_le_of_forall_range_abs_eq_one hS A zero_le_one
        fun n _ ↦ (hε n).le)
    ht ha

end InitialSegments

section PartialSums

open Finset

/-- In a basic sequence with basis constant at most `B`, each term of a combination is controlled
by every later partial sum: if `‖∑ i ∈ range m, a i • v i‖ ≤ B * ‖∑ i ∈ range n, a i • v i‖`
whenever `m ≤ n`, then `‖a m • v m‖ ≤ 2 * B * ‖∑ i ∈ range n, a i • v i‖` whenever `m < n`. -/
theorem norm_smul_le_two_mul_mul_norm_sum_range {R V : Type*} [Semiring R]
    [SeminormedAddCommGroup V] [Module R V] {v : ℕ → V} {a : ℕ → R} {B : ℝ}
    (hbasic : ∀ {m n : ℕ}, m ≤ n → ‖∑ i ∈ range m, a i • v i‖ ≤ B * ‖∑ i ∈ range n, a i • v i‖)
    {m n : ℕ} (hmn : m < n) : ‖a m • v m‖ ≤ 2 * B * ‖∑ i ∈ range n, a i • v i‖ :=
  calc ‖a m • v m‖ = ‖∑ i ∈ range (m + 1), a i • v i - ∑ i ∈ range m, a i • v i‖ := by
        rw [sum_range_succ_sub_sum]
    _ ≤ ‖∑ i ∈ range (m + 1), a i • v i‖ + ‖∑ i ∈ range m, a i • v i‖ := norm_sub_le _ _
    _ ≤ B * ‖∑ i ∈ range n, a i • v i‖ + B * ‖∑ i ∈ range n, a i • v i‖ :=
        add_le_add (hbasic hmn) (hbasic hmn.le)
    _ = 2 * B * ‖∑ i ∈ range n, a i • v i‖ := by ring

end PartialSums

section FiniteSubsums

open Filter Topology

/-- If every combination `∑ i ∈ s, c i • x i` with coefficients of norm at most one has norm at most
`C`, then the values of a continuous linear functional `f` along `x` satisfy
`∑ i ∈ s, ‖f (x i)‖ ≤ ‖f‖ * C`. -/
theorem sum_norm_apply_le_of_forall_norm_sum_smul_le {x : ι → E} {s : Finset ι} {C : ℝ}
    (hx : ∀ c : ι → 𝕜, (∀ i, ‖c i‖ ≤ 1) → ‖∑ i ∈ s, c i • x i‖ ≤ C) (f : StrongDual 𝕜 E) :
    ∑ i ∈ s, ‖f (x i)‖ ≤ ‖f‖ * C := by
  -- Rotate each value `f (x i)` onto the nonnegative real axis.
  choose c hc hfc using fun i ↦ RCLike.exists_norm_eq_mul_self (f (x i))
  calc ∑ i ∈ s, ‖f (x i)‖ = RCLike.re (f (∑ i ∈ s, c i • x i)) := by
        simp only [map_sum, map_smul, smul_eq_mul, ← hfc, RCLike.ofReal_re]
    _ ≤ ‖f (∑ i ∈ s, c i • x i)‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖∑ i ∈ s, c i • x i‖ := f.le_opNorm _
    _ ≤ ‖f‖ * C := by gcongr; exact hx c fun i ↦ (hc i).le

/-- If every subsum of `x` over a subset of `s` has norm at most `C`, then the values of a
continuous linear functional `f` along `x` satisfy `∑ i ∈ s, ‖f (x i)‖ ≤ 4 * C * ‖f‖`. -/
theorem sum_norm_apply_le_of_forall_norm_sum_le {x : ι → E} {s : Finset ι} {C : ℝ}
    (hx : ∀ u ⊆ s, ‖∑ i ∈ u, x i‖ ≤ C) (f : StrongDual 𝕜 E) :
    ∑ i ∈ s, ‖f (x i)‖ ≤ 4 * C * ‖f‖ :=
  (sum_norm_apply_le_of_forall_norm_sum_smul_le (fun _ hc ↦
    norm_sum_smul_le_four_mul hx zero_le_one fun i _ ↦ hc i) f).trans_eq (by ring)

/-- A family with uniformly bounded finite subsums is absolutely summable against every continuous
linear functional. -/
theorem summable_norm_apply_of_forall_norm_sum_le {x : ι → E} {C : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) (f : StrongDual 𝕜 E) :
    Summable fun i ↦ ‖f (x i)‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) fun _ ↦
    sum_norm_apply_le_of_forall_norm_sum_le (fun u _ ↦ hx u) f

/-- If the finite subsums of `x` are bounded, then the series `∑ i, a i • x i` with coefficients
tending to zero along the cofinite filter is unconditionally Cauchy: its finite partial sums form a
Cauchy net. No completeness is needed. -/
theorem cauchySeq_finset_smul_of_forall_norm_sum_le {x : ι → E} {C : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) {a : ι → 𝕜} (ha : Tendsto a cofinite (𝓝 0)) :
    CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, a i • x i := by
  classical
  have hC : 0 ≤ C := by simpa using hx ∅
  refine cauchySeq_finset_iff_vanishing_norm.2 fun δ hδ ↦ ?_
  -- Only finitely many coefficients exceed `η`; the remaining terms have small sums.
  set η := δ / (4 * C + 1) with hη
  have hη0 : 0 < η := by positivity
  have hfin : {i | ¬‖a i‖ ≤ η}.Finite := eventually_cofinite.1 <|
    (tendsto_zero_iff_norm_tendsto_zero.1 ha).eventually (eventually_le_nhds hη0)
  refine ⟨hfin.toFinset, fun t ht ↦ ?_⟩
  have hat (i : ι) (hi : i ∈ t) : ‖a i‖ ≤ η :=
    not_not.1 fun h ↦ Finset.disjoint_left.1 ht hi (hfin.mem_toFinset.2 h)
  calc ‖∑ i ∈ t, a i • x i‖ ≤ 4 * η * C := norm_sum_smul_le_four_mul (fun u _ ↦ hx u) hη0.le hat
    _ = δ * (4 * C / (4 * C + 1)) := by rw [hη]; field_simp
    _ < δ * 1 := by gcongr; exact (div_lt_one (by positivity)).2 (lt_add_one _)
    _ = δ := mul_one δ

/-- If the finite subsums of `x` are bounded, then the series `∑ i, a i • x i` with coefficients
tending to zero along the cofinite filter converges unconditionally in a complete space. -/
theorem summable_smul_of_forall_norm_sum_le [CompleteSpace E] {x : ι → E} {C : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) {a : ι → 𝕜} (ha : Tendsto a cofinite (𝓝 0)) :
    Summable fun i ↦ a i • x i :=
  summable_iff_cauchySeq_finset.2 (cauchySeq_finset_smul_of_forall_norm_sum_le hx ha)

/-- If the finite subsums of `x` have norm at most `C` and the coefficients `a i` have norm at most
`M`, then `‖∑' i, a i • x i‖ ≤ 4 * C * M`. No completeness is needed, since a series that does not
converge has sum zero. -/
theorem norm_tsum_smul_le_of_forall_norm_sum_le {x : ι → E} {C M : ℝ}
    (hx : ∀ s : Finset ι, ‖∑ i ∈ s, x i‖ ≤ C) {a : ι → 𝕜} (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    ‖∑' i, a i • x i‖ ≤ 4 * C * M := by
  by_cases hs : Summable fun i ↦ a i • x i
  · exact le_of_tendsto' hs.hasSum.norm fun s ↦
      (norm_sum_smul_le_four_mul (fun u _ ↦ hx u) hM fun i _ ↦ ha i).trans_eq (by ring)
  · have hC : 0 ≤ C := by simpa using hx ∅
    rw [tsum_eq_zero_of_not_summable hs, norm_zero]
    positivity

end FiniteSubsums

end TauCeti

/-- Bounded termwise scalar multiplication preserves Cauchy finite partial sums in a real or
complex seminormed space. No completeness is needed. -/
theorem CauchySeq.finset_sum_smul_of_norm_bounded {ι 𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {v : ι → E}
    (hv : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, v i) {a : ι → 𝕜} {M : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ M) : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, a i • v i := by
  refine cauchySeq_finset_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.1 hv
    (ε / (4 * (|M| + 1))) (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  calc
    ‖∑ i ∈ t, a i • v i‖ ≤ 4 * |M| * (ε / (4 * (|M| + 1))) :=
      TauCeti.norm_sum_smul_le_four_mul (fun u hu ↦ (hs u (ht.mono_left hu)).le)
        (abs_nonneg M) fun i _ ↦ (ha i).trans (le_abs_self M)
    _ = ε * (|M| / (|M| + 1)) := by field_simp
    _ < ε * 1 := by
      gcongr
      exact (div_lt_one (by positivity)).2 (lt_add_one _)
    _ = ε := mul_one ε

/-- Bounded termwise scalar multiplication preserves unconditional summability in a complete
real or complex seminormed space. -/
theorem Summable.smul_of_norm_bounded {ι 𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {v : ι → E} (hv : Summable v) {a : ι → 𝕜} {M : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ M) : Summable fun i ↦ a i • v i :=
  summable_iff_cauchySeq_finset.2
    ((summable_iff_cauchySeq_finset.1 hv).finset_sum_smul_of_norm_bounded ha)

namespace TauCeti

/-- A family in a complete real or complex seminormed space is unconditionally summable
exactly when its termwise products are summable for every family of scalars whose norms
are at most one. -/
theorem summable_iff_forall_summable_smul_of_norm_le_one {ι 𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {v : ι → E} :
    Summable v ↔ ∀ a : ι → 𝕜, (∀ i, ‖a i‖ ≤ 1) → Summable (fun i ↦ a i • v i) := by
  refine ⟨fun hv _ ha ↦ hv.smul_of_norm_bounded ha, fun h ↦ ?_⟩
  simpa only [one_smul] using h (fun _ ↦ 1) (fun _ ↦ norm_one.le)

end TauCeti

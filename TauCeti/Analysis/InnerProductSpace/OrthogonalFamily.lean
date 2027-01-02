/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import TauCeti.Order.LeftStep
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings

/-!
# Orthogonal families from orthogonal vectors

The squared norm of a finite sum of pairwise orthogonal vectors is the sum of their squared
norms, `‖∑ i ∈ s, v i‖² = ∑ i ∈ s, ‖v i‖²`, and passing to the limit gives the same identity for a
convergent series of pairwise orthogonal vectors. Both hold in a seminormed inner product space.
Without orthogonality, `‖∑ i ∈ s, v i‖²` is the real part of `∑ i ∈ s, ∑ j ∈ s, ⟪v i, v j⟫`
(`TauCeti.norm_sum_sq_eq_re_sum_inner`); the Hadamard-pairing Gram bounds use this identity.
Splitting off the diagonal, it is `∑ i ∈ s, ‖v i‖²` plus the real parts of `⟪v i, v j⟫` over
ordered pairs of distinct indices (`TauCeti.norm_sum_sq_eq_sum_norm_sq_add_sum_offDiag`), from
which the orthogonal case follows. For the successive differences of a sequence `f`, the sum of the
squared norms is `‖f n‖² - ‖f 0‖²` minus twice the sum of the real parts of
`⟪f i, f (i + 1) - f i⟫` (`TauCeti.sum_range_norm_sub_sq_eq`). The same holds for the increments
of a function along the partition of `[⊥, t]` cut out by a finite set
(`Finset.sum_norm_sub_leftStep_sq`).

Vectors are pairwise orthogonal exactly when their spans form an `OrthogonalFamily`
(`orthogonalFamily_span_singleton_iff`); this equivalence also holds in a seminormed inner product
space. When the space is normed, it allows orthogonal-series results for subspaces to apply
directly to a vector family, including one with zero terms: the span of a zero vector is the zero
subspace. The normed hypothesis is needed there because Mathlib's `OrthogonalFamily` lemmas ask
each subspace to be a `NormedAddCommGroup`, which a cyclic span is only when the space is normed.

For the vectors themselves, completeness is enough: finite Pythagoras gives
`summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero`, the summability criterion in terms of
squared norms, without requiring the seminorm to separate points; rescaling the vectors keeps
them pairwise orthogonal (`TauCeti.pairwise_inner_smul_eq_zero`). Dominated convergence of the
coefficients then gives convergence of the sums `∑ᵢ a t i • v i`
(`TauCeti.tendsto_tsum_smul_of_pairwise_inner_eq_zero`).

Normalizing the nonzero vectors of a pairwise orthogonal family gives an orthonormal family.
Bessel's inequality for that family reads `∑ i ∈ s, ‖⟪v i, x⟫‖² / ‖v i‖² ≤ ‖x‖²`
(`TauCeti.sum_sq_norm_inner_div_le_of_pairwise_inner_eq_zero`), where zero vectors are allowed.

The residue classes modulo `L` give the almost-orthogonal version: if `⟪v i, v j⟫ = 0` whenever
`i + L ≤ j`, then `‖∑ i ∈ s, v i‖² ≤ L ∑ i ∈ s, ‖v i‖²`
(`TauCeti.norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero`). For a family with summable
squared norms the series `∑ v i` then converges in a complete space
(`TauCeti.summable_of_inner_eq_zero`), with `‖∑' i, v i‖² ≤ L ∑' i, ‖v i‖²`
(`TauCeti.norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero`). These are stated for families
indexed by `ℤ`; the `_nat` versions treat families indexed by `ℕ`. This is the form in which a
decomposition into pieces with almost disjoint frequency supports, such as Littlewood–Paley
blocks, is controlled in `L²`.

For a sequence `X : ℤ → E` whose increments `X j - X (j - 1)` are orthogonal to the preceding
terms `X (j - 1)`, finite Pythagoras telescopes to
`‖X b‖² = ‖X a‖² + ∑_{a < j ≤ b} ‖X j - X (j - 1)‖²`
(`TauCeti.norm_sq_eq_norm_sq_add_sum_Ioc_of_inner_sub_eq_zero`). If `X` has limits `l` at `-∞` and
`u` at `+∞`, the squared norms of all increments sum to `‖u‖² - ‖l‖²`
(`TauCeti.hasSum_norm_sub_sq_of_inner_sub_eq_zero`); applied in `L²`, this is the norm identity
for the differences of a square-integrable Hilbert-valued martingale.
-/

public section

namespace TauCeti

open Filter
open scoped InnerProductSpace Topology

variable {𝕜 E ι : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The squared norm of a finite sum is the real part of the sum of all pairwise inner products. -/
theorem norm_sum_sq_eq_re_sum_inner (v : ι → E) (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = RCLike.re (∑ i ∈ s, ∑ j ∈ s, ⟪v i, v j⟫_𝕜) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
  simp_rw [inner_sum]

/-- The squared norm of a finite sum is the sum of the squared norms plus the real parts of the
inner products over ordered pairs of distinct indices. Adapted from
https://github.com/TauCetiProject/TauCeti/pull/50830 (sqrt-of-2). -/
theorem norm_sum_sq_eq_sum_norm_sq_add_sum_offDiag (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 = (∑ i ∈ s, ‖v i‖ ^ 2) +
      ∑ p ∈ s.offDiag, RCLike.re ⟪v p.1, v p.2⟫_𝕜 := by
  classical
  rw [norm_sum_sq_eq_re_sum_inner (𝕜 := 𝕜), ← Finset.sum_product', map_sum,
    ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag s),
    Finset.sum_diag]
  simp only [inner_self_eq_norm_sq]

/-- The sum of the squared norms of successive differences is the difference of the squared norms of
the endpoints minus twice the sum of the real parts of the inner products of the differences with
their left endpoints. -/
theorem sum_range_norm_sub_sq_eq (f : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖f (i + 1) - f i‖ ^ 2 =
      ‖f n‖ ^ 2 - ‖f 0‖ ^ 2 -
        2 * ∑ i ∈ Finset.range n, RCLike.re ⟪f i, f (i + 1) - f i⟫_𝕜 := by
  rw [← Finset.sum_range_sub (fun i ↦ ‖f i‖ ^ 2) n, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sub_sq (𝕜 := 𝕜), inner_sub_right, map_sub, inner_self_eq_norm_sq, inner_re_symm]
  ring

/-- **Squared increments along a finite set stopped at `t`.** The sum of the squared norms of the
increments of `f` along the partition of `[⊥, t]` cut out by `s` is `‖f t‖² - ‖f ⊥‖²` minus twice
the sum of the real parts of the inner products of the increments with the left values. -/
theorem _root_.Finset.sum_norm_sub_leftStep_sq {κ : Type*} [LinearOrder κ] [OrderBot κ]
    (s : Finset κ) (f : κ → E) (t : κ) :
    ∑ d ∈ insert t (s.filter (· < t)), ‖f d - f (s.leftStep d)‖ ^ 2 =
      ‖f t‖ ^ 2 - ‖f ⊥‖ ^ 2 - 2 * ∑ d ∈ insert t (s.filter (· < t)),
        RCLike.re ⟪f (s.leftStep d), f d - f (s.leftStep d)⟫_𝕜 := by
  let : InnerProductSpace ℝ E := .rclikeToReal 𝕜 E
  have h := s.sum_map_sub_leftStep_sub_leftStep (innerSL ℝ).toLinearMap₁₂ f f t
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, innerSL_apply_apply ℝ,
    real_inner_comm (f (s.leftStep _)), real_inner_eq_re_inner 𝕜, inner_self_eq_norm_sq, sub_sub,
    two_mul, add_assoc] using h

/-- **Pythagoras for pairwise orthogonal vectors.** The squared norm of a finite sum of pairwise
orthogonal vectors is the sum of their squared norms. Only the vectors indexed by the finite set
need to be pairwise orthogonal. -/
theorem norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero {v : ι → E} {s : Finset ι}
    (hv : (s : Set ι).Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [norm_sum_sq_eq_sum_norm_sq_add_sum_offDiag (𝕜 := 𝕜), add_eq_left]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hp
  rw [hv h₁ h₂ hne, map_zero]

/-- **Pythagoras for an orthogonal series.** If pairwise orthogonal vectors sum to `y`, then
their squared norms sum to `‖y‖²`. -/
theorem hasSum_norm_sq_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) {y : E} (hy : HasSum v y) :
    HasSum (fun i ↦ ‖v i‖ ^ 2) (‖y‖ ^ 2) :=
  ((Filter.Tendsto.norm hy).pow 2).congr fun _ ↦
    norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hv.set_pairwise _)

/-- In a complete seminormed inner product space, a pairwise orthogonal family `v` is summable
if and only if its squared norms `‖v i‖ ^ 2` are summable. -/
theorem summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero [CompleteSpace E] {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) :
    Summable v ↔ Summable (fun i ↦ ‖v i‖ ^ 2) := by
  refine ⟨fun h ↦ (hasSum_norm_sq_of_pairwise_inner_eq_zero hv h.hasSum).summable, ?_⟩
  intro h
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 h (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hnonneg : 0 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖v i‖
  have hsq : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by
    rw [norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hv.set_pairwise t)]
    simpa only [Real.norm_of_nonneg hnonneg] using hs t ht
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hsq

/-- **Almost orthogonal vectors.** If `⟪v i, v j⟫ = 0` for `i, j ∈ s` with `i + L ≤ j`, then
`‖∑ i ∈ s, v i‖² ≤ L ∑ i ∈ s, ‖v i‖²`: the vectors whose indices have a fixed residue modulo `L`
are pairwise orthogonal, and there are `L` residues. -/
theorem norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero {v : ℤ → E} {L : ℕ} {s : Finset ℤ}
    (hv : ∀ i ∈ s, ∀ j ∈ s, i + L ≤ j → ⟪v i, v j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ L * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · -- For `L = 0` every `v i` is orthogonal to itself, so has norm `0`.
    have h0 : ∀ i ∈ s, ‖v i‖ = 0 := fun i hi ↦ (pow_eq_zero_iff two_ne_zero).1 <| by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), hv i hi i hi (by simp), map_zero]
    have : ‖∑ i ∈ s, v i‖ = 0 :=
      le_antisymm ((norm_sum_le _ _).trans_eq (Finset.sum_eq_zero h0)) (norm_nonneg _)
    simp [this]
  -- Distinct indices with the same residue modulo `L` are at least `L` apart.
  have hgap : ∀ i j : ℤ, i % L = j % L → i < j → i + L ≤ j := fun i j hij h ↦ by
    have := Int.le_of_dvd (sub_pos.2 h) (Int.ModEq.dvd hij)
    omega
  -- Split the family by residues modulo `L`: each class is pairwise orthogonal.
  set w : ℤ → ℤ → E := fun r i ↦ if i % L = r then v i else 0
  have hw : ∀ r, (s : Set ℤ).Pairwise fun i j ↦ ⟪w r i, w r j⟫_𝕜 = 0 := by
    intro r i hi j hj hij
    simp only [w]
    split_ifs with hir hjr
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hv i hi j hj (hgap i j (hir.trans hjr.symm) h)
      · rw [← inner_conj_symm, hv j hj i hi (hgap j i (hjr.trans hir.symm) h), map_zero]
    all_goals simp
  have hsum : ∀ r, ∑ i ∈ s, w r i = ∑ i ∈ s with i % L = r, v i := fun r ↦
    (Finset.sum_filter _ _).symm
  have hsq : ∀ r, ∑ i ∈ s, ‖w r i‖ ^ 2 = ∑ i ∈ s with i % L = r, ‖v i‖ ^ 2 := fun r ↦ by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [w]; split_ifs <;> simp
  have hmaps : ∀ i ∈ s, i % L ∈ Finset.Ico (0 : ℤ) L := fun i _ ↦
    Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  calc ‖∑ i ∈ s, v i‖ ^ 2
      = ‖∑ r ∈ Finset.Ico (0 : ℤ) L, ∑ i ∈ s, w r i‖ ^ 2 := by
        simp_rw [hsum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ (∑ r ∈ Finset.Ico (0 : ℤ) L, ‖∑ i ∈ s, w r i‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ L * ∑ r ∈ Finset.Ico (0 : ℤ) L, ‖∑ i ∈ s, w r i‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.Ico (0 : ℤ) L)
          (f := fun r ↦ ‖∑ i ∈ s, w r i‖)
    _ = L * ∑ i ∈ s, ‖v i‖ ^ 2 := by
        simp_rw [norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hw _), hsq,
          Finset.sum_fiberwise_of_maps_to hmaps]

/-- The `ℕ`-indexed case of `norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero`: if
`⟪v i, v j⟫ = 0` for `i, j ∈ s` with `i + L ≤ j`, then `‖∑ i ∈ s, v i‖² ≤ L ∑ i ∈ s, ‖v i‖²`. -/
theorem norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero_nat {v : ℕ → E} {L : ℕ} {s : Finset ℕ}
    (hv : ∀ i ∈ s, ∀ j ∈ s, i + L ≤ j → ⟪v i, v j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ L * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h := norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (L := L)
    (v := fun i : ℤ ↦ v i.toNat) (s := s.map Nat.castEmbedding) <| by
      simp only [Finset.mem_map, Nat.castEmbedding_apply]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
      exact hv i hi j hj (by omega)
  simpa using h

/-- **Almost orthogonal series converge.** In a complete space, if `⟪v i, v j⟫ = 0` whenever
`i + L ≤ j` and the squared norms `‖v i‖²` are summable, then so are the `v i`. -/
theorem summable_of_inner_eq_zero [CompleteSpace E] {v : ℤ → E} {L : ℕ}
    (hv : ∀ i j : ℤ, i + L ≤ j → ⟪v i, v j⟫_𝕜 = 0) (hsq : Summable fun i ↦ ‖v i‖ ^ 2) :
    Summable v := by
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsq (ε ^ 2 / (L + 1)) (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  have h := hs t ht
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity)] at h
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1
    ((norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero fun i _ j _ ↦ hv i j).trans_lt ?_)
  calc (L : ℝ) * ∑ i ∈ t, ‖v i‖ ^ 2 ≤ (L + 1) * ∑ i ∈ t, ‖v i‖ ^ 2 := by
        gcongr
        linarith
    _ < (L + 1) * (ε ^ 2 / (L + 1)) := by gcongr
    _ = ε ^ 2 := by field_simp

/-- **Almost orthogonal series.** If `⟪v i, v j⟫ = 0` whenever `i + L ≤ j` and the squared norms
`‖v i‖²` are summable, then `‖∑' i, v i‖² ≤ L ∑' i, ‖v i‖²`. -/
theorem norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero {v : ℤ → E} {L : ℕ}
    (hv : ∀ i j : ℤ, i + L ≤ j → ⟪v i, v j⟫_𝕜 = 0) (hsq : Summable fun i ↦ ‖v i‖ ^ 2) :
    ‖∑' i, v i‖ ^ 2 ≤ L * ∑' i, ‖v i‖ ^ 2 := by
  by_cases h : Summable v
  · refine le_of_tendsto' (h.hasSum.norm.pow 2) fun t ↦
      (norm_sum_sq_le_mul_sum_norm_sq_of_inner_eq_zero fun i _ j _ ↦ hv i j).trans ?_
    gcongr
    exact hsq.sum_le_tsum _ fun i _ ↦ by positivity
  · rw [tsum_eq_zero_of_not_summable h, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (Nat.cast_nonneg L) (tsum_nonneg fun i ↦ by positivity)

/-- Extending an almost orthogonal `ℕ`-indexed family by zero to `ℤ` keeps it almost orthogonal. -/
private theorem inner_extend_natCast_eq_zero {v : ℕ → E} {L : ℕ}
    (hv : ∀ i j, i + L ≤ j → ⟪v i, v j⟫_𝕜 = 0) (i j : ℤ) (hij : i + L ≤ j) :
    ⟪Function.extend Nat.cast v 0 i, Function.extend Nat.cast v 0 j⟫_𝕜 = 0 := by
  by_cases hi : ∃ a : ℕ, (a : ℤ) = i
  · by_cases hj : ∃ b : ℕ, (b : ℤ) = j
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [Nat.cast_injective.extend_apply, Nat.cast_injective.extend_apply]
      exact hv a b (by omega)
    · simp [Function.extend_apply' _ _ _ hj]
  · simp [Function.extend_apply' _ _ _ hi]

/-- Extending a family by zero to `ℤ` extends its squared norms by zero. -/
private theorem norm_sq_extend_natCast (v : ℕ → E) :
    (fun i ↦ ‖Function.extend ((↑) : ℕ → ℤ) v 0 i‖ ^ 2) =
      Function.extend ((↑) : ℕ → ℤ) (fun i ↦ ‖v i‖ ^ 2) 0 := by
  funext i
  by_cases hi : ∃ a : ℕ, (a : ℤ) = i
  · obtain ⟨a, rfl⟩ := hi
    rw [Nat.cast_injective.extend_apply, Nat.cast_injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ hi]

/-- The `ℕ`-indexed case of `summable_of_inner_eq_zero`. -/
theorem summable_of_inner_eq_zero_nat [CompleteSpace E] {v : ℕ → E} {L : ℕ}
    (hv : ∀ i j, i + L ≤ j → ⟪v i, v j⟫_𝕜 = 0) (hsq : Summable fun i ↦ ‖v i‖ ^ 2) :
    Summable v :=
  (summable_extend_zero Nat.cast_injective).1 <|
    summable_of_inner_eq_zero (inner_extend_natCast_eq_zero hv) <| by
      rw [norm_sq_extend_natCast]
      exact (summable_extend_zero Nat.cast_injective).2 hsq

/-- The `ℕ`-indexed case of `norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero`. -/
theorem norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero_nat {v : ℕ → E} {L : ℕ}
    (hv : ∀ i j, i + L ≤ j → ⟪v i, v j⟫_𝕜 = 0) (hsq : Summable fun i ↦ ‖v i‖ ^ 2) :
    ‖∑' i, v i‖ ^ 2 ≤ L * ∑' i, ‖v i‖ ^ 2 := by
  have h := norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero
    (inner_extend_natCast_eq_zero hv) <| by
      rw [norm_sq_extend_natCast]
      exact (summable_extend_zero Nat.cast_injective).2 hsq
  rwa [norm_sq_extend_natCast, tsum_extend_zero Nat.cast_injective,
    tsum_extend_zero Nat.cast_injective] at h

/-- **Pythagoras along increments orthogonal to the past.** If each increment
`X j - X (j - 1)` with `a < j ≤ b` is orthogonal to the preceding term `X (j - 1)`, then the
squared norm of `X b` is that of `X a` plus the squared norms of these increments. -/
theorem norm_sq_eq_norm_sq_add_sum_Ioc_of_inner_sub_eq_zero {X : ℤ → E} {a b : ℤ} (hab : a ≤ b)
    (hX : ∀ j ∈ Finset.Ioc a b, ⟪X (j - 1), X j - X (j - 1)⟫_𝕜 = 0) :
    ‖X b‖ ^ 2 = ‖X a‖ ^ 2 + ∑ j ∈ Finset.Ioc a b, ‖X j - X (j - 1)‖ ^ 2 := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have hsub : Finset.Ioc a b ⊆ Finset.Ioc a (b + 1) := Finset.Ioc_subset_Ioc_right (by omega)
    have hmem : b + 1 ∈ Finset.Ioc a (b + 1) := Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩
    have hstep : ‖X (b + 1)‖ ^ 2 = ‖X b‖ ^ 2 + ‖X (b + 1) - X b‖ ^ 2 := by
      simpa only [add_sub_cancel_right, add_sub_cancel, sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hX (b + 1) hmem)
    rw [hstep, ih fun j hj ↦ hX j (hsub hj), ← Finset.insert_Ioc_right_eq_Ioc_add_one hab,
      Finset.sum_insert (by simp), add_sub_cancel_right]
    ring

/-- **Pythagoras along increments orthogonal to the past, two-sided form.** If each increment
`X j - X (j - 1)` of `X : ℤ → E` is orthogonal to the preceding term `X (j - 1)`, and `X` tends to
`l` at `-∞` and to `u` at `+∞`, then the squared norms of the increments sum to
`‖u‖ ^ 2 - ‖l‖ ^ 2`. -/
theorem hasSum_norm_sub_sq_of_inner_sub_eq_zero {X : ℤ → E} {l u : E}
    (hX : ∀ j, ⟪X (j - 1), X j - X (j - 1)⟫_𝕜 = 0) (hl : Tendsto X atBot (𝓝 l))
    (hu : Tendsto X atTop (𝓝 u)) :
    HasSum (fun j ↦ ‖X j - X (j - 1)‖ ^ 2) (‖u‖ ^ 2 - ‖l‖ ^ 2) := by
  have hpyth {a b : ℤ} (hab : a ≤ b) := norm_sq_eq_norm_sq_add_sum_Ioc_of_inner_sub_eq_zero
    hab fun j _ ↦ hX j
  -- The squared norms increase, from `‖l‖ ^ 2` at `-∞` to `‖u‖ ^ 2` at `+∞`.
  have hmono : Monotone fun j ↦ ‖X j‖ ^ 2 := fun a b hab ↦ by
    dsimp only
    rw [hpyth hab]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hbot : Tendsto (fun j ↦ ‖X j‖ ^ 2) atBot (𝓝 (‖l‖ ^ 2)) := hl.norm.pow 2
  have htop : Tendsto (fun j ↦ ‖X j‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := hu.norm.pow 2
  -- Over the intervals `Ioc a b` the sums telescope to `‖X b‖ ^ 2 - ‖X a‖ ^ 2`.
  have hIoc : ∀ᶠ p : ℤ × ℤ in atBot ×ˢ atTop,
      ∑ j ∈ Finset.Ioc p.1 p.2, ‖X j - X (j - 1)‖ ^ 2 = ‖X p.2‖ ^ 2 - ‖X p.1‖ ^ 2 := by
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot 0),
      tendsto_snd.eventually (eventually_ge_atTop 0)] with p h₁ h₂
    rw [hpyth (h₁.trans h₂), add_sub_cancel_left]
  -- Every finite sum lies under one over an interval, so the family is summable.
  have hsum : Summable fun j ↦ ‖X j - X (j - 1)‖ ^ 2 := by
    refine summable_of_sum_le (c := ‖u‖ ^ 2 - ‖l‖ ^ 2) (fun j ↦ sq_nonneg _) fun s ↦ ?_
    obtain ⟨p, hsp, hp⟩ := ((Finset.tendsto_Ioc_atBot_prod_atTop.eventually
      (eventually_ge_atTop s)).and hIoc).exists
    calc ∑ j ∈ s, ‖X j - X (j - 1)‖ ^ 2
        ≤ ∑ j ∈ Finset.Ioc p.1 p.2, ‖X j - X (j - 1)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsp fun j _ _ ↦ sq_nonneg _
      _ = ‖X p.2‖ ^ 2 - ‖X p.1‖ ^ 2 := hp
      _ ≤ ‖u‖ ^ 2 - ‖l‖ ^ 2 := sub_le_sub (hmono.ge_of_tendsto htop _) (hmono.le_of_tendsto hbot _)
  refine hsum.hasSum_iff.2 <|
    tendsto_nhds_unique (hsum.hasSum.comp Finset.tendsto_Ioc_atBot_prod_atTop) ?_
  exact ((htop.comp tendsto_snd).sub (hbot.comp tendsto_fst)).congr' (hIoc.mono fun p hp ↦ hp.symm)

/-- Vectors are pairwise orthogonal exactly when their cyclic spans form an orthogonal family.
Zero vectors contribute the zero subspace, so no nonzero hypothesis is needed. -/
@[simp]
theorem orthogonalFamily_span_singleton_iff {v : ι → E} :
    OrthogonalFamily 𝕜 (fun i ↦ 𝕜 ∙ v i) (fun i ↦ (𝕜 ∙ v i).subtypeₗᵢ) ↔
      Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0 := by
  refine forall₃_congr fun i j _ ↦
    ⟨fun h ↦ h ⟨v i, Submodule.mem_span_singleton_self _⟩
      ⟨v j, Submodule.mem_span_singleton_self _⟩, ?_⟩
  -- Elements of the two spans are scalar multiples `a • v i` and `b • v j`.
  rintro h ⟨_, hx⟩ ⟨_, hy⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
  simp [inner_smul_left, inner_smul_right, h]

/-- Rescaling the members of a pairwise orthogonal family keeps it pairwise orthogonal. -/
theorem pairwise_inner_smul_eq_zero {v : ι → E} (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0)
    (c : ι → 𝕜) : Pairwise fun i j ↦ ⟪c i • v i, c j • v j⟫_𝕜 = 0 := fun i j hij ↦ by
  simp [inner_smul_left, inner_smul_right, hv hij]

/-- **Dominated convergence for orthogonal series.** Let `v` be a pairwise orthogonal family in a
complete space. If the coefficients `a t i` are bounded in norm by `B i` for all `t` near the
filter, with `∑ᵢ B i² ‖v i‖² < ∞`, and converge to `b i` for each `i`, then the sums
`∑ᵢ a t i • v i` converge to `∑ᵢ b i • v i`. -/
theorem tendsto_tsum_smul_of_pairwise_inner_eq_zero [CompleteSpace E] {α : Type*} {l : Filter α}
    {v : ι → E} (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) {a : α → ι → 𝕜} {b : ι → 𝕜}
    {B : ι → ℝ} (hB : Summable fun i ↦ B i ^ 2 * ‖v i‖ ^ 2) (ha : ∀ᶠ t in l, ∀ i, ‖a t i‖ ≤ B i)
    (hab : ∀ i, Tendsto (a · i) l (𝓝 (b i))) :
    Tendsto (fun t ↦ ∑' i, a t i • v i) l (𝓝 (∑' i, b i • v i)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hsum {c : ι → 𝕜} (hc : ∀ i, ‖c i‖ ≤ B i) : Summable fun i ↦ c i • v i := by
    refine (summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero
      (pairwise_inner_smul_eq_zero hv c)).2
      (hB.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ ?_)
    rw [norm_smul, mul_pow]
    gcongr
    exact hc i
  have hb (i : ι) : ‖b i‖ ≤ B i := le_of_tendsto (hab i).norm (ha.mono fun t ht ↦ ht i)
  -- The squared distance is a series of real numbers, dominated by `∑ᵢ (2 B i)² ‖v i‖²`.
  have hsq : Tendsto (fun t ↦ ∑' i, ‖a t i - b i‖ ^ 2 * ‖v i‖ ^ 2) l (𝓝 0) := by
    rw [← tsum_zero (α := ℝ) (β := ι)]
    refine tendsto_tsum_of_dominated_convergence (hB.mul_left 4) (fun i ↦ ?_)
      (ha.mono fun t ht i ↦ ?_)
    · simpa using (((hab i).sub_const (b i)).norm.pow 2).mul_const (‖v i‖ ^ 2)
    · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      have h : ‖a t i - b i‖ ≤ 2 * B i := by linarith [norm_sub_le (a t i) (b i), ht i, hb i]
      gcongr
      nlinarith [norm_nonneg (a t i - b i)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (Real.sqrt_zero ▸ hsq.sqrt).congr' (ha.mono fun t ht ↦ ?_)
  have hsub := (hsum ht).hasSum.sub (hsum hb).hasSum
  simp only [← sub_smul] at hsub
  rw [Real.sqrt_eq_iff_mul_self_eq (tsum_nonneg fun i ↦ by positivity) (norm_nonneg _), ← sq,
    ← (hasSum_norm_sq_of_pairwise_inner_eq_zero
      (pairwise_inner_smul_eq_zero hv fun i ↦ a t i - b i) hsub).tsum_eq]
  simp only [norm_smul, mul_pow]

end Seminormed

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Normalizing an orthogonal family.** If the vectors `vᵢ` are pairwise orthogonal, then the
normalized nonzero vectors `‖vᵢ‖⁻¹ vᵢ` are orthonormal. -/
theorem orthonormal_inv_norm_smul_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) :
    Orthonormal 𝕜 fun i : {i // v i ≠ 0} ↦ ((‖v i‖⁻¹ : ℝ) : 𝕜) • v i := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp [norm_smul, i.property]
  · simp [inner_smul_left, inner_smul_right, hv (Subtype.coe_ne_coe.mpr hij)]

/-- **Bessel's inequality for an orthogonal family.** If the vectors `vᵢ` are pairwise orthogonal,
then `∑ i ∈ s, ‖⟪vᵢ, x⟫‖² / ‖vᵢ‖² ≤ ‖x‖²`. Indices with `vᵢ = 0` contribute `0`. -/
theorem sum_sq_norm_inner_div_le_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) (s : Finset ι) (x : E) :
    ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 / ‖v i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have h := (orthonormal_inv_norm_smul_of_pairwise_inner_eq_zero hv).sum_inner_products_le
    (s := s.subtype (v · ≠ 0)) x
  refine le_of_eq_of_le ?_ h
  rw [← Finset.sum_filter_of_ne (p := (v · ≠ 0)) fun i _ hi h0 ↦ hi (by simp [h0]),
    ← Finset.sum_subtype_eq_sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [inner_smul_left, mul_pow, div_eq_inv_mul]

end TauCeti

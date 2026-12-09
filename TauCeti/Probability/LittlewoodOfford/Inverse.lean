/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Probability.LittlewoodOfford.GeneratorSelection
public import TauCeti.Probability.LittlewoodOfford.Rounding
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Combinatorics.Additive.WeakElement
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Nets of weight vectors with a large concentration probability

Tao and Vu's inverse Littlewood–Offord theorem (Theorem 3.2 of *Random matrices: the circular
law*) counts the weight vectors `v` whose random walk `W_x(v) = ∑ᵢ vᵢ xᵢ`, with independent steps
`xᵢ` of law `ν`, is concentrated: the set of such vectors has a small net. Their proof (§10) first
truncates the steps to `|x| ≤ T` and rounds the weights to a lattice
(`TauCeti.Probability.HasControlledSecondMoment.exists_div_le_concentrationProb_cond`), which turns
a large small ball probability into a large concentration probability
`P_1(V) = E exp(-π |W_{x(1)}(V)|²)`. Here `W_{x(1)}(V)` is the walk with weights `V` whose steps
are the lazy symmetrization `x(1)` of the conditioned steps, the difference of two independent
copies kept with probability `1 / 2` and replaced by `0` otherwise
(`TauCeti.Probability.concentrationProb`). The proof then describes the structure of the lattice
vectors `V` with `P_1(V) ≥ q`.

This file carries out both steps for a fixed number `n` of weights, under the hypotheses of the
theorems listed below. Let the steps have a probability law with `κ`-controlled second moment, and
fix the rank cap `d`, an exponent `0 < ε ≤ 1`, a dimension `k`, a multiplicity `m > 0` with
`k² ≤ m`, a threshold `l > 0` for weak elements and a dispersion bound `D > 0`, and let
`q > C (l ^ d) ^ (ε - 1)` and `q > C D ^ (ε - 1)`, where `C ≥ 0` depends only on `d`, `κ` and `ε`.
For each weight vector `V` with `P_1(V) ≥ q`, the generator selection
(`TauCeti.Probability.exists_concentrationProb_le_mul_rpow_and_forall_notMem_lt`) finds `r < d`
generators among the coordinates of `V`, whose symmetric progression `Q` of dimensions `k` has
dispersion `D(Q) = #Q / #(Q ∩ B(0, 1))` at most `D` by the forward Littlewood–Offord theorem, and
fewer than `d m` exceptional coordinates; every other coordinate is weak for `Q`. When
`8 · 24 ^ d · 17² · l ≤ 2 k + 1`, Tao and Vu's Lemma 9.1
(`TauCeti.exists_finset_isCover_setOf_symmetricGAP_card_div_le`) gives the weak elements of `Q` a
`24`-net with at most `⌊1 + O_d(l⁴ D / (2 k + 1))⌋` points. A coordinate-wise count
(`TauCeti.exists_finset_isCover_pi_card_le_sum_choose`) then gives a `24`-net of all such `V`.

Finally, for `T > 0`, `h > 0` and `β > 0` with `T n h ≤ 1 / 2` and `T` large enough, rounding at
the radius `β / 50` places `25 v / β` within `h ≤ 1` of a lattice vector `V` with a large `P_1(V)`,
so rescaling a `24`-net of these lattice vectors by `β / 25` gives a `β`-net, with at most as many
points, of the weight vectors `v` with `‖vᵢ‖ ≤ 1` and `p_{β,x}(v) ≥ p`. These statements hold for
fixed `n` and arbitrary parameters.

Choosing the parameters as powers of `n` gives Theorem 3.2 itself: for `0 < ε ≤ 1`, `δ > 0`,
`β ≥ exp (-n ^ (ε / 2))` and `p ≥ n ^ (-A)`, the weight vectors `v` with `‖vᵢ‖ ≤ 1` and
`p_{β,x}(v) ≥ p` have a `β`-net of at most `n ^ ((ε - 1 / 2) n) / p ^ n + exp (δ n)` points for
all large `n`. Here the truncation level is `T = 2 · 101² κ n ^ (A' + 1)` with `A' = max A 0`, the
rank cap is `d = ⌈48 (A' + 1) / ε⌉`, the progressions have dimensions `k = ⌊n ^ (1 / 2 - ε / 3)⌋₊`
and the threshold for weak elements is `l = n ^ (ε / 24)`. The generators and the at most `d k²`
exceptional coordinates then contribute a factor `exp (O(n ^ (1 - ε / 6)))`, and the Lemma 9.1
bound is `1 + O(n ^ (13 ε / 24 - 1 / 2) / p)` per weak coordinate.

## Main results

* `TauCeti.Probability.exists_finset_isCover_setOf_le_concentrationProb`: for each rank cap `d`,
  law constant `κ` and exponent `0 < ε ≤ 1` there is a constant `C ≥ 0` such that, for every
  probability law `ν` with `κ`-controlled second moment and every finite set `G` of possible
  weights, the weight vectors `V ∈ Gⁿ` with `P_1(V) ≥ q` have a `24`-net of at most
  `(∑_{r < d} #G ^ r) ∑_{i ≤ d m} (n choose i) #G ^ i a ^ (n - i)` points, provided `m > 0`,
  `k² ≤ m`, `l > 0`, `D > 0`, `C (l ^ d) ^ (ε - 1) < q`, `C D ^ (ε - 1) < q`,
  `8 · 24 ^ d · 17² · l ≤ 2 k + 1` and
  `⌊1 + 2 · 4³ · 21² · 11 ^ d · (2 · 24 ^ d · 17² · l)⁴ D / (2 k + 1)⌋ ≤ a`.
* `TauCeti.Probability.HasControlledSecondMoment.exists_finset_isCover_setOf_le_smallBallProb`:
  for steps with `κ`-controlled second moment, `T > 0`, `h > 0`, `β > 0`, `T n h ≤ 1 / 2` and
  `2 · 101² n κ ≤ p T²`, every `24`-net `T'` of the lattice vectors with coordinates in
  `G ⊇ h (ℤ + ℤ i) ∩ B(0, 25 / β + h)` and `P_1(V) ≥ p / (2 · 101² exp π)`, for the steps
  conditioned on `|x| ≤ T`, yields a `β`-net of at most `#T'` points of the weight vectors `v`
  with `‖vᵢ‖ ≤ 1` and `p_{β,x}(v) ≥ p`.
* `TauCeti.Probability.eventually_exists_finset_isCover_setOf_le_smallBallProb`: the inverse
  Littlewood–Offord theorem. For a law constant `κ`, `0 < ε ≤ 1`, `δ > 0` and `A ∈ ℝ`, for all
  large `n`, every probability law with `κ`-controlled second moment, every
  `β ≥ exp (-n ^ (ε / 2))` and every `p ≥ n ^ (-A)`, the weight vectors `v` with `‖vᵢ‖ ≤ 1` and
  `p_{β,x}(v) ≥ p` have a `β`-net of at most `n ^ ((ε - 1 / 2) n) / p ^ n + exp (δ n)` points.

## Implementation notes

Tao and Vu take progressions of dimensions about `n ^ (1 / 2 - ε)`. The lattice weights here
range over a set of `exp (O(n ^ (ε / 2)))` points when `β` is as small as `exp (-n ^ (ε / 2))`, so
the dimensions `⌊n ^ (1 / 2 - ε / 3)⌋₊` and the threshold `n ^ (ε / 24)` are chosen to keep the
exceptional coordinates at `exp (o(n))` while the Lemma 9.1 bound stays below
`n ^ (ε - 1 / 2) / p`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Theorem 3.2 and its proof in §10, https://arxiv.org/abs/0708.2895.
-/

public section

open Finset Metric ProbabilityTheory Real
open scoped ENNReal NNReal Pointwise

universe u

namespace TauCeti.Probability

/-- Lemma 9.1 of Tao and Vu in the plane, for `r ≤ d` generators `w` whose symmetric progression
`Q` of dimensions `k` has dispersion `D(Q) ≤ D`: if `8 · 24 ^ d · 17² · l ≤ 2 k + 1` and
`⌊1 + 2 · 4³ · 21² · 11 ^ d · (2 · 24 ^ d · 17² · l)⁴ D / (2 k + 1)⌋ ≤ a`, then the weak elements
`z`, those with `D(Q + {-k z, …, k z}) ≤ l D(Q)`, have a `24`-net of at most `a` points. -/
private theorem exists_finset_isCover_weak_card_le {d r : ℕ} (hrd : r ≤ d) (w : Fin r → ℂ)
    (k : ℕ) {l D : ℝ} {a : ℕ} (hl : 0 < l) (hwD : symmetricGAPDispersion w k ≤ D)
    (hlk : 8 * 24 ^ d * 17 ^ 2 * l ≤ 2 * k + 1)
    (ha : ⌊1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * l) ^ 4 * D / (2 * k + 1)⌋₊ ≤
      a) :
    ∃ Y : Finset ℂ, IsCover 24 {z : ℂ |
        (#(symmetricGAP w (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) : ℝ) /
          #{x ∈ symmetricGAP w (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) |
            ‖x‖ ≤ 1} ≤ l * symmetricGAPDispersion w k} (Y : Set ℂ) ∧ #Y ≤ a := by
  have h24 : (24 : ℝ) ^ r ≤ 24 ^ d := pow_le_pow_right₀ (by norm_num) hrd
  obtain ⟨Y, hYcov, hYcard⟩ := exists_finset_isCover_setOf_symmetricGAP_card_div_le w
    (fun _ ↦ k) k hl.le (by
      rw [Fintype.card_fin, Complex.finrank_real_complex]
      exact le_trans (by gcongr) hlk)
  rw [Fintype.card_fin, Complex.finrank_real_complex] at hYcard
  refine ⟨Y, by simpa only [symmetricGAPDispersion_def] using hYcov, ?_⟩
  have hYa : (#Y : ℝ) ≤
      1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * l) ^ 4 * D / (2 * k + 1) := by
    calc (#Y : ℝ)
        ≤ 1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ r * (2 * 24 ^ r * 17 ^ 2 * l) ^ 4 *
            #(symmetricGAP w fun _ ↦ k) /
            ((2 * k + 1) * #{x ∈ symmetricGAP w (fun _ ↦ k) | ‖x‖ ≤ 1}) := hYcard
      _ = 1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ r * (2 * 24 ^ r * 17 ^ 2 * l) ^ 4 *
            (symmetricGAPDispersion w k / (2 * k + 1)) := by
          rw [mul_div_assoc, mul_comm (2 * (k : ℝ) + 1), ← div_div,
            ← symmetricGAPDispersion_def]
      _ ≤ 1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * l) ^ 4 *
            (D / (2 * k + 1)) := by
          gcongr
          · exact div_nonneg (zero_le_one.trans (one_le_symmetricGAPDispersion w k))
              (by positivity)
          · norm_num
      _ = _ := by rw [← mul_div_assoc]
  exact (Nat.le_floor hYa).trans ha

/-- **Nets of lattice weight vectors with a large concentration probability** (Tao–Vu, the
counting in the proof of Theorem 3.2, §10). Fix a rank cap `d`, a law constant `κ` and an exponent
`0 < ε ≤ 1`. There is a constant `C ≥ 0` with the following property. Let `ν` be a probability law
with `κ`-controlled second moment, `G` a finite set of complex numbers, `k` a natural number,
`m > 0` with `k² ≤ m`, and `l > 0`, `q`, `D > 0` and `a ∈ ℕ` with
* `C (l ^ d) ^ (ε - 1) < q` and `C D ^ (ε - 1) < q`,
* `8 · 24 ^ d · 17² · l ≤ 2 k + 1`, and
* `⌊1 + 2 · 4³ · 21² · 11 ^ d · (2 · 24 ^ d · 17² · l)⁴ D / (2 k + 1)⌋ ≤ a`.

Then the weight vectors `V ∈ Gⁿ` with concentration probability `P_1(V) ≥ q` have a `24`-net of
at most `(∑_{r < d} #G ^ r) ∑_{i ≤ d m} (n choose i) #G ^ i a ^ (n - i)` points, where `n` is the
number of weights. In this count, `∑_{r < d} #G ^ r` counts lists of fewer than `d` generators
from `G`, `i ≤ d m` counts the exceptional coordinates, which lie in `G`, and `a` bounds the
Lemma 9.1 net of the weak elements of the progression spanned by the generators. The floor matters
when the Lemma 9.1 bound is below `2`: then `a = 1` is allowed, so the factor `a ^ (n - i)` of the
weak coordinates is `1`. -/
theorem exists_finset_isCover_setOf_le_concentrationProb (d : ℕ) (κ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] {ν : MeasureTheory.Measure ℂ}
      [MeasureTheory.IsProbabilityMeasure ν], HasControlledSecondMoment ν κ →
      ∀ (G : Finset ℂ) (k : ℕ) {m : ℕ}, 0 < m → k ^ 2 ≤ m → ∀ {l q D : ℝ} {a : ℕ}, 0 < l →
      0 < D → 8 * 24 ^ d * 17 ^ 2 * l ≤ 2 * k + 1 → C * (l ^ d) ^ (ε - 1) < q →
      C * D ^ (ε - 1) < q →
      ⌊1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * l) ^ 4 * D / (2 * k + 1)⌋₊ ≤ a →
      ∃ T : Finset (ι → ℂ),
        IsCover 24 {V : ι → ℂ | (∀ i, V i ∈ G) ∧ q ≤ concentrationProb ν 1 V} (T : Set (ι → ℂ)) ∧
        #T ≤ (∑ r ∈ range d, #G ^ r) * ∑ i ∈ range (d * m + 1),
          (Fintype.card ι).choose i * #G ^ i * a ^ (Fintype.card ι - i) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_concentrationProb_le_mul_rpow_and_forall_notMem_lt d κ hε hε₁
  refine ⟨C, hC0, fun {ι} _ ν _ hν G k m hm hkm l q D a hl hD hlk hql hqD ha ↦ ?_⟩
  -- For every list of at most `d` generators of dispersion at most `D`, the weak elements of their
  -- progression have a `24`-net of at most `a` points (Lemma 9.1).
  have hnet (θ : Σ r : ℕ, Fin r → ℂ) : ∃ Y : Finset ℂ,
      (θ.1 ≤ d → symmetricGAPDispersion θ.2 k ≤ D → IsCover 24 {z : ℂ |
        (#(symmetricGAP θ.2 (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) : ℝ) /
          #{x ∈ symmetricGAP θ.2 (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) |
            ‖x‖ ≤ 1} ≤ l * symmetricGAPDispersion θ.2 k} (Y : Set ℂ)) ∧ #Y ≤ a := by
    by_cases hθ : θ.1 ≤ d ∧ symmetricGAPDispersion θ.2 k ≤ D
    · obtain ⟨Y, hY, hYa⟩ := exists_finset_isCover_weak_card_le hθ.1 θ.2 k hl hθ.2 hlk ha
      exact ⟨Y, fun _ _ ↦ hY, hYa⟩
    · exact ⟨∅, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hθ, by simp⟩
  choose A hAcov hAcard using hnet
  -- The parameters: `r < d` generators taken from `G`.
  set Θ : Finset (Σ r : ℕ, Fin r → ℂ) := (range d).sigma fun r ↦ Fintype.piFinset fun _ ↦ G
  have hΘ : #Θ = ∑ r ∈ range d, #G ^ r := by simp [Θ, card_sigma, Fintype.card_piFinset]
  -- Every vector of the set is described by such generators, at most `d m` exceptional
  -- coordinates in `G`, and weak coordinates.
  have hS : ∀ V ∈ {V : ι → ℂ | (∀ i, V i ∈ G) ∧ q ≤ concentrationProb ν 1 V}, ∃ θ ∈ Θ,
      ∃ J : Finset ι, #J ≤ d * m ∧ (∀ i ∈ J, ∃ x ∈ G, edist (V i) x ≤ ((24 : ℝ≥0) : ℝ≥0∞)) ∧
        ∀ i ∉ J, ∃ x ∈ A θ, edist (V i) x ≤ ((24 : ℝ≥0) : ℝ≥0∞) := by
    rintro V ⟨hVG, hqV⟩
    obtain ⟨r, j, J, hrd, hPD, hJ, hweak⟩ := hC hν (show (1 : ℝ≥0) ≤ 2 by norm_num) V k hm
      (by rw [NNReal.coe_one, one_mul]; exact_mod_cast hkm) hl (hql.trans_le hqV)
    -- The forward bound `q ≤ P_1(V) ≤ C D(Q)^(ε - 1)` forces `D(Q) ≤ D`.
    have hDj : symmetricGAPDispersion (V ∘ j) k ≤ D := by
      by_contra! hlt
      have : C * symmetricGAPDispersion (V ∘ j) k ^ (ε - 1) ≤ C * D ^ (ε - 1) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hD hlt.le (by linarith)) hC0
      linarith
    refine ⟨⟨r, V ∘ j⟩, mem_sigma.2 ⟨mem_range.2 hrd, Fintype.mem_piFinset.2 fun _ ↦ hVG _⟩, J,
      hJ.le.trans (Nat.mul_le_mul_right _ hrd), fun i _ ↦ ⟨V i, hVG i, by simp⟩,
      fun i hi ↦ hAcov ⟨r, V ∘ j⟩ hrd.le hDj (hweak i hi).le⟩
  obtain ⟨T, hT, hTcard⟩ := exists_finset_isCover_pi_card_le_sum_choose le_rfl
    (fun θ _ ↦ hAcard θ) hS
  exact ⟨T, hT, hΘ ▸ hTcard⟩

/-- **From lattice nets to nets of weight vectors** (Tao–Vu, the end of the proof of Theorem 3.2).
Let the steps have a law `ν` with `κ`-controlled second moment, let `n` be the number of weights,
and let `T > 0`, `h > 0`, `β > 0` and `p` satisfy `T n h ≤ 1 / 2` and
`2 · 101² n κ ≤ p T²`. Let `G` contain every point `h g` of the Gaussian lattice `h (ℤ + ℤ i)` with
`‖h g‖ ≤ 25 / β + h`. If `T'` is a `24`-net of the vectors `V ∈ Gⁿ` whose concentration
probability for the steps conditioned on `|x| ≤ T` is `P_1(V) ≥ p / (2 · 101² exp π)`, then the
weight vectors `v` with `‖vᵢ‖ ≤ 1` for every `i` and small ball probability `p_{β,x}(v) ≥ p` have
a `β`-net of at most `#T'` points, namely the vectors `(β / 25) V'` for `V' ∈ T'`. -/
theorem HasControlledSecondMoment.exists_finset_isCover_setOf_le_smallBallProb {ι : Type*}
    [Fintype ι] {ν : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure ν] {κ : ℝ}
    (hν : HasControlledSecondMoment ν κ) {T h p : ℝ} {β : ℝ≥0} (hT : 0 < T) (hh : 0 < h)
    (hTh : T * Fintype.card ι * h ≤ 1 / 2) (hβ : 0 < β)
    (hκ : 2 * 101 ^ 2 * Fintype.card ι * κ ≤ p * T ^ 2) {G : Finset ℂ}
    (hG : ∀ g : GaussianInt, ‖h * (g : ℂ)‖ ≤ 25 / β + h → h * (g : ℂ) ∈ G)
    {T' : Finset (ι → ℂ)} (hT' : IsCover 24 {V : ι → ℂ | (∀ i, V i ∈ G) ∧
      p / (2 * 101 ^ 2 * rexp π) ≤ concentrationProb (ν[|closedBall 0 T]) 1 V} (T' : Set (ι → ℂ))) :
    ∃ S : Finset (ι → ℂ), IsCover β {v : ι → ℂ | (∀ i, ‖v i‖ ≤ 1) ∧
      ENNReal.ofReal p ≤ smallBallProb ν v β} (S : Set (ι → ℂ)) ∧ #S ≤ #T' := by
  classical
  have hedist (x y : ℂ) (c : ℝ≥0) : edist x y ≤ c ↔ ‖x - y‖ ≤ c := by
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist, dist_eq_norm]
  refine ⟨T'.image fun V ↦ ((β : ℂ) / 25) • V, fun v ⟨hv1, hpv⟩ ↦ ?_, card_image_le⟩
  -- Round the rescaled weights `25 v / β` to a lattice vector `V` with a large `P_1(V)`.
  obtain ⟨g, hg, hPg⟩ := hν.exists_div_le_concentrationProb_cond hT hh hTh (s := 50)
    (by norm_num) (by norm_num; linarith) hpv
  have h101 : (1 : ℝ) + 2 * 50 = 101 := by norm_num
  rw [h101] at hPg
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.2 hβ
  have hgv (i : ι) : ‖25 * v i / β - h * (g i : ℂ)‖ ≤ h := by
    have h50 : (50 : ℂ) * v i / (2 * β) = 25 * v i / β := by ring
    rw [← h50]
    exact_mod_cast hg i
  -- The lattice vector has coordinates in `G`, so it lies within `24` of some `V' ∈ T'`.
  obtain ⟨V', hV'T, hVV'⟩ := hT' (x := fun i ↦ h * (g i : ℂ)) ⟨fun i ↦ hG (g i) (by
    calc ‖h * (g i : ℂ)‖ = ‖25 * v i / β - (25 * v i / β - h * (g i : ℂ))‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖25 * v i / β‖ + ‖25 * v i / β - h * (g i : ℂ)‖ := norm_sub_le _ _
      _ ≤ 25 / β + h := by
          gcongr
          · rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg hβ'.le]
            exact div_le_div_of_nonneg_right (by linarith [hv1 i]) hβ'.le
          · exact hgv i), hPg⟩
  refine ⟨((β : ℂ) / 25) • V', mem_coe.2 (mem_image_of_mem _ hV'T), edist_pi_le_iff.2 fun i ↦ ?_⟩
  have hi : ‖h * (g i : ℂ) - V' i‖ ≤ 24 := by
    simpa using (hedist _ _ 24).1 (edist_pi_le_iff.1 hVV' i)
  -- `h ≤ 1`, since `p ≤ 1`, `n ≥ 1` and `κ ≥ 1` give `T ≥ 1` and then `h ≤ T n h ≤ 1 / 2`.
  have hh₁ : h ≤ 1 := by
    have hp1 : p ≤ 1 := ENNReal.ofReal_le_one.1 (hpv.trans (smallBallProb_le_one ν v β))
    have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have hT1 : 1 ≤ T := by
      nlinarith [mul_le_mul hn hν.one_le zero_le_one (by positivity),
        mul_le_mul_of_nonneg_right hp1 (sq_nonneg T)]
    nlinarith [one_le_mul_of_one_le_of_one_le hT1 hn]
  -- `‖vᵢ - (β / 25) V'ᵢ‖ = (β / 25) ‖(25 vᵢ / β - Vᵢ) + (Vᵢ - V'ᵢ)‖ ≤ (β / 25) (h + 24) ≤ β`.
  have hsplit : v i - (β : ℂ) / 25 * V' i =
      (β : ℂ) / 25 * ((25 * v i / β - h * (g i : ℂ)) + (h * (g i : ℂ) - V' i)) := by
    field_simp
    ring
  rw [hedist, Pi.smul_apply, smul_eq_mul, hsplit, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_of_nonneg hβ'.le]
  calc (β : ℝ) / 25 * ‖25 * v i / β - h * (g i : ℂ) + (h * (g i : ℂ) - V' i)‖ ≤ β / 25 * 25 := by
        gcongr
        linarith [norm_add_le (25 * v i / β - h * (g i : ℂ)) (h * (g i : ℂ) - V' i), hgv i, hi]
    _ = β := by ring

/-! ### The asymptotic count -/

section Asymptotic

open Filter

/-- For exponents `a < b` and any constant `c`, eventually `c n ^ a ≤ n ^ b`. -/
private theorem eventually_mul_rpow_le_rpow (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop c, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  calc c * (n : ℝ) ^ a ≤ (n : ℝ) ^ (b - a) * n ^ a := by
        gcongr
        exact hn
    _ = (n : ℝ) ^ b := by rw [← rpow_add hn', sub_add_cancel]

/-- The points `h g` of the Gaussian lattice of mesh `h > 0` in the closed disc of radius `R ≥ 0`
lie in a set of at most `(2 R / h + 3)²` points. -/
private theorem exists_finset_gaussianInt_card_le {h : ℝ} (hh : 0 < h) {R : ℝ} (hR : 0 ≤ R) :
    ∃ G : Finset ℂ, (∀ g : GaussianInt, ‖h * (g : ℂ)‖ ≤ R → h * (g : ℂ) ∈ G) ∧
      (#G : ℝ) ≤ (2 * (R / h) + 3) ^ 2 := by
  classical
  set M : ℕ := ⌈R / h⌉₊
  refine ⟨((Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)).image
    fun z ↦ h * ((z.1 : ℂ) + z.2 * Complex.I), fun g hg ↦ ?_, ?_⟩
  · have hgR : ‖(g : ℂ)‖ ≤ R / h := by
      rw [le_div_iff₀ hh, mul_comm]
      simpa [norm_mul, abs_of_pos hh] using hg
    have hb (x : ℤ) (hx : |(x : ℝ)| ≤ ‖(g : ℂ)‖) : x ∈ Icc (-(M : ℤ)) M := by
      have : |(x : ℝ)| ≤ M := hx.trans (hgR.trans (Nat.le_ceil _))
      rw [mem_Icc, ← abs_le]
      exact_mod_cast this
    refine mem_image.2 ⟨(g.re, g.im), mem_product.2 ⟨hb _ ?_, hb _ ?_⟩, by
      rw [GaussianInt.toComplex_def]⟩
    · simpa using Complex.abs_re_le_norm (g : ℂ)
    · simpa using Complex.abs_im_le_norm (g : ℂ)
  · have hM : (M : ℝ) ≤ R / h + 1 := (Nat.ceil_lt_add_one (div_nonneg hR hh.le)).le
    calc (#_ : ℝ) ≤ #((Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)) := by
          exact_mod_cast card_image_le
      _ = (2 * M + 1) ^ 2 := by
          rw [card_product, Int.card_Icc, sub_neg_eq_add]
          push_cast
          rw [show (M : ℤ) + 1 + M = ((2 * M + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          push_cast
          ring
      _ ≤ (2 * (R / h) + 3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2


/-- The count of `exists_finset_isCover_setOf_le_concentrationProb` for `n ≥ 1` weights, a weight
set of `g ≥ 1` points and a Lemma 9.1 bound `a ≥ 1`: lists of fewer than `d` generators number at
most `d g ^ d`, and the exceptional coordinates contribute at most `(M + 1) (n g) ^ M`. -/
private theorem sum_pow_mul_sum_choose_le {n g a d M : ℕ} (hn : 1 ≤ n) (hg : 1 ≤ g) (ha : 1 ≤ a) :
    (∑ r ∈ range d, g ^ r) * ∑ i ∈ range (M + 1), n.choose i * g ^ i * a ^ (n - i) ≤
      d * (M + 1) * (n * g) ^ M * g ^ d * a ^ n := by
  have h1 : ∑ r ∈ range d, g ^ r ≤ d * g ^ d := by
    calc _ ≤ ∑ _r ∈ range d, g ^ d :=
          sum_le_sum fun r hr ↦ Nat.pow_le_pow_right hg (mem_range.1 hr).le
      _ = d * g ^ d := by simp
  have h2 : ∑ i ∈ range (M + 1), n.choose i * g ^ i * a ^ (n - i) ≤
      (M + 1) * ((n * g) ^ M * a ^ n) := by
    calc _ ≤ ∑ _i ∈ range (M + 1), (n * g) ^ M * a ^ n := sum_le_sum fun i hi ↦ by
          have hi : i ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hi)
          rw [mul_pow]
          exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.choose_le_pow n i).trans
            (Nat.pow_le_pow_right hn hi)) (Nat.pow_le_pow_right hg hi))
            (Nat.pow_le_pow_right ha (Nat.sub_le n i))
      _ = _ := by simp
  calc _ ≤ (d * g ^ d) * ((M + 1) * ((n * g) ^ M * a ^ n)) := Nat.mul_le_mul h1 h2
    _ = _ := by ring

/-- For `x ≥ 1`, `c, b ≥ 0` and `ε > 0`, write `E = x ^ (ε / 2)` and `c₅ = c + 2 b / ε + 1`.
A weight count `0 ≤ g ≤ (c x ^ b exp E)²` satisfies `g ≤ exp (2 c₅ E)` and
`x g ≤ exp ((2 / ε + 2 c₅) E)`, since `log x ≤ 2 E / ε`. -/
private theorem le_exp_and_mul_le_exp {ε c b x g : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hx1 : 1 ≤ x) (hg0 : 0 ≤ g) (hg : g ≤ (c * x ^ b * rexp (x ^ (ε / 2))) ^ 2) :
    g ≤ rexp (2 * (c + 2 * b / ε + 1) * x ^ (ε / 2)) ∧
      x * g ≤ rexp ((2 / ε + 2 * (c + 2 * b / ε + 1)) * x ^ (ε / 2)) := by
  have hx0 : 0 < x := by linarith
  set E := x ^ (ε / 2)
  set c₅ := c + 2 * b / ε + 1 with hc₅def
  have hE1 : 1 ≤ E := one_le_rpow hx1 (by positivity)
  have hlog : log x ≤ 2 / ε * E := by
    calc log x ≤ E / (ε / 2) := log_le_rpow_div hx0.le (half_pos hε)
      _ = 2 / ε * E := by field_simp
  have hbase : c * x ^ b * rexp E ≤ rexp (c₅ * E) := by
    have hxb : x ^ b ≤ rexp (2 * b / ε * E) := by
      rw [rpow_def_of_pos hx0]
      exact exp_le_exp.2 (by
        calc log x * b ≤ 2 / ε * E * b := mul_le_mul_of_nonneg_right hlog hb
          _ = _ := by ring)
    calc c * x ^ b * rexp E ≤ rexp (c * E) * rexp (2 * b / ε * E) * rexp E := by
          gcongr
          linarith [add_one_le_exp (c * E), le_mul_of_one_le_right hc hE1]
      _ = rexp (c₅ * E) := by rw [← exp_add, ← exp_add, hc₅def]; ring_nf
  have hg' : g ≤ rexp (2 * c₅ * E) := by
    calc g ≤ (c * x ^ b * rexp E) ^ 2 := hg
      _ ≤ rexp (c₅ * E) ^ 2 := by gcongr
      _ = _ := by rw [← exp_natCast_mul]; ring_nf
  refine ⟨hg', ?_⟩
  calc x * g ≤ rexp (2 / ε * E) * rexp (2 * c₅ * E) := by
        gcongr
        calc x = rexp (log x) := (exp_log hx0).symm
          _ ≤ _ := exp_le_exp.2 hlog
    _ = _ := by rw [← exp_add]; ring_nf

/-- The generators and exceptional coordinates in Tao and Vu's count number
`exp (O(n ^ (1 - ε / 6)))`: with `k ≤ n ^ (1 / 2 - ε / 3)` and
`0 ≤ g ≤ (c n ^ b exp (n ^ (ε / 2)))²` weights,
`d (d k² + 1) (n g) ^ (d k²) g ^ d ≤ exp (c' n ^ (1 - ε / 6))` for a constant `c'` independent of
`n`, `k` and `g`. -/
private theorem exists_mul_pow_le_exp {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {c b : ℝ} (hc : 0 ≤ c)
    (hb : 0 ≤ b) (d : ℕ) :
    ∃ c' : ℝ, ∀ {n k : ℕ} {g : ℝ}, 1 ≤ n → (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - ε / 3) → 0 ≤ g →
      g ≤ (c * (n : ℝ) ^ b * rexp ((n : ℝ) ^ (ε / 2))) ^ 2 →
      d * (d * k ^ 2 + 1) * (n * g) ^ (d * k ^ 2) * g ^ d ≤
        rexp (c' * (n : ℝ) ^ (1 - ε / 6)) := by
  set c₅ := c + 2 * b / ε + 1
  refine ⟨d * (2 + 2 / ε + 4 * c₅), fun {n k g} hn hk hg0 hg ↦ ?_⟩
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  obtain ⟨hg', hxg⟩ := le_exp_and_mul_le_exp hε hc hb hx1 hg0 hg
  set x : ℝ := (n : ℝ)
  set E := x ^ (ε / 2)
  set F := x ^ (1 - ε / 6) with hFdef
  have hE1 : 1 ≤ E := one_le_rpow hx1 (by positivity)
  have hEF : E ≤ F := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hk2 : (k : ℝ) ^ 2 ≤ x ^ (1 - 2 * ε / 3) := by
    calc (k : ℝ) ^ 2 ≤ (x ^ (1 / 2 - ε / 3)) ^ 2 := by gcongr
      _ = x ^ (1 - 2 * ε / 3) := by rw [← rpow_natCast, ← rpow_mul hx0.le]; ring_nf
  have hEk : E * x ^ (1 - 2 * ε / 3) = F := by rw [← rpow_add hx0, hFdef]; congr 1; ring
  have hdkF : (d : ℝ) * k ^ 2 ≤ d * F := by
    gcongr
    exact hk2.trans (rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hdkE : (d : ℝ) * k ^ 2 * E ≤ d * F := by
    calc (d : ℝ) * k ^ 2 * E ≤ d * x ^ (1 - 2 * ε / 3) * E := by gcongr
      _ = d * F := by rw [← hEk]; ring
  have hdE : (d : ℝ) * E ≤ d * F := by gcongr
  have hdF : (d : ℝ) ≤ d * F := le_mul_of_one_le_right (by positivity) (hE1.trans hEF)
  calc (d : ℝ) * (d * k ^ 2 + 1) * (x * g) ^ (d * k ^ 2) * g ^ d
      ≤ rexp (d * F) * rexp (d * F) * rexp ((2 / ε + 2 * c₅) * E) ^ (d * k ^ 2) *
          rexp (2 * c₅ * E) ^ d := by
        gcongr
        · linarith [add_one_le_exp ((d : ℝ) * F)]
        · linarith [add_one_le_exp ((d : ℝ) * F), add_one_le_exp ((d : ℝ) * k ^ 2),
            exp_le_exp.2 hdkF]
    _ = rexp (d * F + d * F + (2 / ε + 2 * c₅) * ((d * k ^ 2) * E) + 2 * c₅ * (d * E)) := by
        rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add]
        push_cast
        ring_nf
    _ ≤ rexp (d * (2 + 2 / ε + 4 * c₅) * F) := by
        refine exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left hdkE (by positivity : (0 : ℝ) ≤ 2 / ε + 2 * c₅)
        have h2 := mul_le_mul_of_nonneg_left hdE (by positivity : (0 : ℝ) ≤ 2 * c₅)
        nlinarith

/-- The final case split of Tao and Vu's count: if `J ≤ exp (δ n / 2)`, `0 ≤ X ≤ c n ^ e / p` and
`exp (δ / 2) (2 / δ + 1) c n ^ e ≤ n ^ s`, then `J (1 + X) ^ n ≤ n ^ (s n) / p ^ n + exp (δ n)`.
For `X ≤ δ / 2` the factor `(1 + X) ^ n` is at most `exp (δ n / 2)`; otherwise
`1 + X ≤ (2 / δ + 1) X`. -/
private theorem mul_pow_le_rpow_mul_div_pow_add_exp {n : ℕ} {δ J X p c e s : ℝ} (hδ : 0 < δ)
    (hp : 0 < p) (hJ : J ≤ rexp (δ / 2 * n)) (hX0 : 0 ≤ X)
    (hX : X ≤ c * (n : ℝ) ^ e / p)
    (hc : rexp (δ / 2) * (2 / δ + 1) * c * (n : ℝ) ^ e ≤ (n : ℝ) ^ s) :
    J * (1 + X) ^ n ≤ (n : ℝ) ^ (s * n) / p ^ n + rexp (δ * n) := by
  rcases le_or_gt X (δ / 2) with hXδ | hXδ
  · have h1 : J * (1 + X) ^ n ≤ rexp (δ * n) := by
      calc J * (1 + X) ^ n ≤ rexp (δ / 2 * n) * rexp (δ / 2 * n) := by
            gcongr
            calc (1 + X) ^ n ≤ rexp X ^ n := by gcongr; linarith [add_one_le_exp X]
              _ = rexp (X * n) := by rw [← exp_natCast_mul, mul_comm]
              _ ≤ rexp (δ / 2 * n) := by gcongr
        _ = rexp (δ * n) := by rw [← exp_add]; ring_nf
    have h2 : 0 ≤ (n : ℝ) ^ (s * n) / p ^ n := by positivity
    linarith
  · have hY : 0 < c * (n : ℝ) ^ e / p := by linarith
    have h1X : 1 + X ≤ (2 / δ + 1) * (c * (n : ℝ) ^ e / p) := by
      have : 1 ≤ 2 / δ * X := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      nlinarith
    have hJ' : J ≤ rexp (δ / 2) ^ n := by rwa [← exp_natCast_mul, mul_comm]
    have hbase : rexp (δ / 2) * ((2 / δ + 1) * (c * (n : ℝ) ^ e / p)) ≤ (n : ℝ) ^ s / p := by
      rw [show rexp (δ / 2) * ((2 / δ + 1) * (c * (n : ℝ) ^ e / p)) =
        rexp (δ / 2) * (2 / δ + 1) * c * (n : ℝ) ^ e / p by ring]
      exact div_le_div_of_nonneg_right hc hp.le
    calc J * (1 + X) ^ n ≤ rexp (δ / 2) ^ n * ((2 / δ + 1) * (c * (n : ℝ) ^ e / p)) ^ n := by
          gcongr
      _ = (rexp (δ / 2) * ((2 / δ + 1) * (c * (n : ℝ) ^ e / p))) ^ n := (mul_pow _ _ _).symm
      _ ≤ ((n : ℝ) ^ s / p) ^ n := by gcongr
      _ = (n : ℝ) ^ (s * n) / p ^ n := by
          rw [div_pow, rpow_mul (Nat.cast_nonneg n), rpow_natCast]
      _ ≤ _ := le_add_of_nonneg_right (exp_pos _).le


/-- The forward-theorem conditions of `exists_finset_isCover_setOf_le_concentrationProb` for
Tao and Vu's parameters: with `l = x ^ (ε / 24)`, `D = (C N₀ + 1)² x ^ (ε / 24) / p` and
`q = p / N₀`, where `x ≥ C N₀ + 1`, `x ≥ 1`, `p ≥ x ^ (-A')`, the rank cap satisfies
`d ≥ 48 (A' + 1) / ε` and the forward exponent `0 < ε' ≤ min (1 / 2) (ε / (48 (A' + 1)))`, both
`C (l ^ d) ^ (ε' - 1) < q` and `C D ^ (ε' - 1) < q` hold. -/
private theorem mul_rpow_lt_div {ε A' ε' C N₀ p x : ℝ} {d : ℕ} (hε : 0 < ε) (hA' : 0 ≤ A')
    (hε'0 : 0 < ε') (hε'h : ε' ≤ 1 / 2) (hε'A : ε' ≤ ε / (48 * (A' + 1)))
    (hd : 48 * (A' + 1) / ε ≤ d) (hC : 0 ≤ C) (hN₀ : 0 < N₀) (hx : 1 ≤ x)
    (hCx : C * N₀ + 1 ≤ x) (hp : x ^ (-A') ≤ p) :
    C * ((x ^ (ε / 24)) ^ d) ^ (ε' - 1) < p / N₀ ∧
      C * ((C * N₀ + 1) ^ 2 * x ^ (ε / 24) / p) ^ (ε' - 1) < p / N₀ := by
  have hx0 : 0 < x := by linarith
  have hxA : 0 < x ^ (-A') := rpow_pos_of_pos hx0 _
  have hp0 : 0 < p := hxA.trans_le hp
  constructor
  · have hexp : ε / 24 * d * (ε' - 1) ≤ -A' + -1 := by
      have : 2 * (A' + 1) ≤ ε / 24 * d := by
        rw [div_le_iff₀ hε] at hd
        nlinarith
      nlinarith
    have hle : ((x ^ (ε / 24)) ^ d) ^ (ε' - 1) ≤ x ^ (-A') * x⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul hx0.le, ← rpow_mul hx0.le, ← rpow_neg_one,
        ← rpow_add hx0]
      exact rpow_le_rpow_of_exponent_le hx hexp
    have hCx' : C * N₀ * x⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hx0]
      linarith
    calc C * ((x ^ (ε / 24)) ^ d) ^ (ε' - 1) ≤ C * (x ^ (-A') * x⁻¹) := by gcongr
      _ = x ^ (-A') * (C * N₀ * x⁻¹) / N₀ := by field_simp
      _ < x ^ (-A') * 1 / N₀ := by gcongr
      _ ≤ p / N₀ := by rw [mul_one]; gcongr
  · set c₁ := C * N₀ + 1
    have hc₁ : 1 ≤ c₁ := by linarith [mul_nonneg hC hN₀.le]
    have hexp : ε / 24 * (ε' - 1) ≤ -A' * ε' := by
      have h1 := mul_le_mul_of_nonneg_left hε'A (by positivity : (0 : ℝ) ≤ A' + 1)
      have h2 : (A' + 1) * (ε / (48 * (A' + 1))) = ε / 48 := by field_simp
      nlinarith
    have hD : (c₁ ^ 2 * x ^ (ε / 24) / p) ^ (ε' - 1) =
        (c₁ ^ 2) ^ (ε' - 1) * x ^ (ε / 24 * (ε' - 1)) * p ^ (1 - ε') := by
      rw [div_rpow (by positivity) hp0.le, mul_rpow (by positivity) (by positivity),
        ← rpow_mul hx0.le, div_eq_mul_inv, ← rpow_neg hp0.le, neg_sub]
    have hc₁' : (c₁ ^ 2) ^ (ε' - 1) ≤ c₁⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul (by linarith), ← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hc₁ (by push_cast; linarith)
    have hxp : x ^ (ε / 24 * (ε' - 1)) ≤ p ^ ε' :=
      calc _ ≤ x ^ (-A' * ε') := rpow_le_rpow_of_exponent_le hx hexp
        _ = (x ^ (-A')) ^ ε' := rpow_mul hx0.le _ _
        _ ≤ p ^ ε' := rpow_le_rpow hxA.le hp hε'0.le
    have hCc : C * c₁⁻¹ < 1 / N₀ := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) hN₀]
      linarith
    calc C * (c₁ ^ 2 * x ^ (ε / 24) / p) ^ (ε' - 1) =
          C * (c₁ ^ 2) ^ (ε' - 1) * x ^ (ε / 24 * (ε' - 1)) * p ^ (1 - ε') := by
          rw [hD]; ring
      _ ≤ C * c₁⁻¹ * p ^ ε' * p ^ (1 - ε') := by gcongr
      _ = C * c₁⁻¹ * p := by rw [mul_assoc, ← rpow_add hp0]; norm_num
      _ < 1 / N₀ * p := by gcongr
      _ = p / N₀ := by ring

/-- The final count in Tao and Vu's Theorem 3.2 for a fixed number `n ≥ 1` of weights: if `s` is
at most `J ⌊1 + X⌋₊ ^ n`, where `J = d (d k² + 1) (n g) ^ (d k²) g ^ d` counts the generators and
exceptional coordinates and `X` is the Lemma 9.1 bound, then `s ≤ n ^ ((ε - 1 / 2) n) / p ^ n +
exp (δ n)`, given the inequalities between powers of `n` that hold for large `n`. -/
private theorem le_rpow_div_pow_add_exp_of_le_mul_floor_pow {ε δ κ A' c' c₁ p s g : ℝ}
    {d n k : ℕ} (hδ : 0 < δ) (hp : 0 < p) (hn1 : 1 ≤ n) (hc₁ : 0 ≤ c₁)
    (hc' : ∀ {n k : ℕ} {g : ℝ}, 1 ≤ n → (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - ε / 3) → 0 ≤ g →
      g ≤ ((200 * 101 ^ 2 * κ + 5) * (n : ℝ) ^ (A' + 2) * rexp ((n : ℝ) ^ (ε / 2))) ^ 2 →
      d * (d * k ^ 2 + 1) * (n * g) ^ (d * k ^ 2) * g ^ d ≤
        rexp (c' * (n : ℝ) ^ (1 - ε / 6)))
    (hk : (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - ε / 3)) (hk1 : (n : ℝ) ^ (1 / 2 - ε / 3) < k + 1)
    (hg0 : 0 ≤ g)
    (hg : g ≤ ((200 * 101 ^ 2 * κ + 5) * (n : ℝ) ^ (A' + 2) * rexp ((n : ℝ) ^ (ε / 2))) ^ 2)
    (hjunk : 2 * c' / δ * (n : ℝ) ^ (1 - ε / 6) ≤ n)
    (hmain : rexp (δ / 2) * (2 / δ + 1) *
      ((2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2) ^ 4) * c₁) *
        (n : ℝ) ^ (13 * ε / 24 - 1 / 2) ≤ (n : ℝ) ^ (ε - 1 / 2))
    (hs : s ≤ d * (d * k ^ 2 + 1) * (n * g) ^ (d * k ^ 2) * g ^ d *
      ((⌊1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * (n : ℝ) ^ (ε / 24)) ^ 4 *
        (c₁ * (n : ℝ) ^ (ε / 24) / p) / (2 * k + 1)⌋₊ : ℕ) : ℝ) ^ n) :
    s ≤ (n : ℝ) ^ ((ε - 1 / 2) * n) / p ^ n + rexp (δ * n) := by
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx0 : (0 : ℝ) < n := by linarith
  set K : ℝ := 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2) ^ 4 with hKdef
  set l : ℝ := (n : ℝ) ^ (ε / 24)
  set X : ℝ := 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * l) ^ 4 *
    (c₁ * (n : ℝ) ^ (ε / 24) / p) / (2 * k + 1) with hXdef
  have hX0 : 0 ≤ X := by positivity
  -- The generators and exceptional coordinates number at most `exp (δ n / 2)`.
  have hJδ : (d : ℝ) * (d * k ^ 2 + 1) * (n * g) ^ (d * k ^ 2) * g ^ d ≤
      rexp (δ / 2 * n) := by
    refine (hc' hn1 hk hg0 hg).trans (exp_le_exp.2 ?_)
    have key (a b : ℝ) : a * b = δ / 2 * (2 * a / δ * b) := by field_simp
    rw [key c']
    exact mul_le_mul_of_nonneg_left hjunk (half_pos hδ).le
  -- The Lemma 9.1 term: `X ≤ K c₁ n ^ (13 ε / 24 - 1 / 2) / p`.
  have hXle : X ≤ K * c₁ * (n : ℝ) ^ (13 * ε / 24 - 1 / 2) / p := by
    have hl4 : l ^ 4 = (n : ℝ) ^ (ε / 6) := by
      rw [← rpow_natCast, ← rpow_mul hx0.le]
      norm_num
      ring_nf
    calc X = K * c₁ * ((n : ℝ) ^ (ε / 6) * (n : ℝ) ^ (ε / 24)) / p / (2 * k + 1) := by
          rw [hXdef, ← hl4, hKdef]
          ring
      _ ≤ K * c₁ * ((n : ℝ) ^ (ε / 6) * (n : ℝ) ^ (ε / 24)) / p /
          (n : ℝ) ^ (1 / 2 - ε / 3) := by gcongr; linarith
      _ = K * c₁ * (n : ℝ) ^ (13 * ε / 24 - 1 / 2) / p := by
          rw [show 13 * ε / 24 - 1 / 2 = ε / 6 + ε / 24 - (1 / 2 - ε / 3) by ring,
            rpow_sub hx0 (ε / 6 + ε / 24), rpow_add hx0]
          ring
  calc s ≤ (d : ℝ) * (d * k ^ 2 + 1) * (n * g) ^ (d * k ^ 2) *
      g ^ d * ((⌊1 + X⌋₊ : ℕ) : ℝ) ^ n := hs
    _ ≤ (d : ℝ) * (d * k ^ 2 + 1) * (n * g) ^ (d * k ^ 2) * g ^ d * (1 + X) ^ n := by
        gcongr
        exact Nat.floor_le (by positivity)
    _ ≤ _ := mul_pow_le_rpow_mul_div_pow_add_exp hδ hp hJδ hX0 hXle hmain


/-- The truncation and the lattice in the proof of Tao and Vu's Theorem 3.2: for `n ≥ 1`
weights, `κ ≥ 1`, `A' ≥ 0`, `p ≥ n ^ (-A')` and `β ≥ exp (-n ^ (ε / 2))`, the truncation level
`T = 2 · 101² κ n ^ (A' + 1)` and the mesh `h = 1 / (2 T n)` satisfy `κ ≤ T`, `T n h ≤ 1 / 2`
and `2 · 101² n κ ≤ p T²`, and the points `h g` of the Gaussian lattice with
`‖h g‖ ≤ 25 / β + h` lie in a set of at most `((200 · 101² κ + 5) n ^ (A' + 2) exp (n ^ (ε / 2)))²`
points. -/
private theorem exists_truncation_lattice {κ ε A' p : ℝ} {n : ℕ} {β : ℝ≥0} (hκ : 1 ≤ κ)
    (hA' : 0 ≤ A') (hn1 : 1 ≤ n) (hpA : (n : ℝ) ^ (-A') ≤ p)
    (hβ : rexp (-(n : ℝ) ^ (ε / 2)) ≤ β) :
    ∃ T h : ℝ, κ ≤ T ∧ 0 < h ∧ T * n * h ≤ 1 / 2 ∧ 2 * 101 ^ 2 * n * κ ≤ p * T ^ 2 ∧
      ∃ G : Finset ℂ, (∀ g : GaussianInt, ‖h * (g : ℂ)‖ ≤ 25 / β + h → h * (g : ℂ) ∈ G) ∧
        (#G : ℝ) ≤
          ((200 * 101 ^ 2 * κ + 5) * (n : ℝ) ^ (A' + 2) * rexp ((n : ℝ) ^ (ε / 2))) ^ 2 := by
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx0 : (0 : ℝ) < n := by linarith
  have hp0 : 0 < p := (rpow_pos_of_pos hx0 _).trans_le hpA
  -- Truncate the steps at `T = 2 · 101² κ n ^ (A' + 1)` and round on the lattice of mesh
  -- `h = 1 / (2 T n)`.
  set T : ℝ := 2 * 101 ^ 2 * κ * (n : ℝ) ^ (A' + 1) with hTdef
  have hxA1 : 1 ≤ (n : ℝ) ^ (A' + 1) := one_le_rpow hx1 (by positivity)
  have hT1 : 2 * 101 ^ 2 * κ ≤ T := le_mul_of_one_le_right (by positivity) hxA1
  have hκT : κ ≤ T := by linarith
  have hT0 : 0 < T := by positivity
  set h : ℝ := 1 / (2 * T * n) with hhdef
  have hh : 0 < h := by positivity
  have hTh : T * n * h = 1 / 2 := by rw [hhdef]; field_simp
  have hpT : 2 * 101 ^ 2 * (n : ℝ) * κ ≤ p * T ^ 2 := by
    have h1 : (n : ℝ) ≤ p * (n : ℝ) ^ (A' + 1) := by
      calc (n : ℝ) = (n : ℝ) ^ (-A') * (n : ℝ) ^ (A' + 1) := by
            rw [← rpow_add hx0, neg_add_cancel_left, rpow_one]
        _ ≤ p * (n : ℝ) ^ (A' + 1) := by gcongr
    calc 2 * 101 ^ 2 * (n : ℝ) * κ ≤ 2 * 101 ^ 2 * κ * (p * (n : ℝ) ^ (A' + 1)) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 101 ^ 2 * κ)
          linarith
      _ = p * T := by rw [hTdef]; ring
      _ ≤ p * T ^ 2 := by gcongr; exact le_self_pow₀ (by linarith) two_ne_zero
  have hβ0 : 0 < β := by
    have := (exp_pos (-(n : ℝ) ^ (ε / 2))).trans_le hβ
    exact_mod_cast this
  obtain ⟨G, hG, hGcard⟩ := exists_finset_gaussianInt_card_le hh (R := 25 / β + h) (by positivity)
  refine ⟨T, h, hκT, hh, hTh.le, hpT, G, hG, ?_⟩
  refine hGcard.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have hβinv : (β : ℝ)⁻¹ ≤ rexp ((n : ℝ) ^ (ε / 2)) := by
    rw [inv_le_comm₀ (by exact_mod_cast hβ0) (exp_pos _), ← exp_neg]
    exact hβ
  have hTn : T * n = 2 * 101 ^ 2 * κ * (n : ℝ) ^ (A' + 2) := by
    rw [hTdef, mul_assoc, ← rpow_add_one hx0.ne']
    ring_nf
  have hY1 : 1 ≤ (n : ℝ) ^ (A' + 2) * rexp ((n : ℝ) ^ (ε / 2)) :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow hx1 (by positivity)) (one_le_exp (by positivity))
  calc 2 * ((25 / β + h) / h) + 3 = 100 * (T * n) * (β : ℝ)⁻¹ + 5 := by
        rw [hhdef]; field_simp; ring
    _ ≤ 100 * (2 * 101 ^ 2 * κ * (n : ℝ) ^ (A' + 2)) * rexp ((n : ℝ) ^ (ε / 2)) + 5 := by
        rw [hTn]; gcongr
    _ ≤ _ := by linarith

/-- `eventually_exists_finset_isCover_setOf_le_smallBallProb` for a fixed number `n` of weights,
given the inequalities between powers of `n` that hold for large `n`. -/
private theorem exists_finset_isCover_card_le_of_le {ι : Type u} [Fintype ι]
    {ν : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure ν] {κ : ℝ}
    (hν : HasControlledSecondMoment ν κ) {ε δ A' ε' C c' : ℝ} {d n : ℕ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hδ : 0 < δ) (hA' : 0 ≤ A') (hε' : 0 < ε') (hε'h : ε' ≤ 1 / 2)
    (hε'A : ε' ≤ ε / (48 * (A' + 1))) (hd : 48 * (A' + 1) / ε ≤ d) (hC0 : 0 ≤ C)
    (hC : ∀ {ι : Type u} [Fintype ι] {ν : MeasureTheory.Measure ℂ}
      [MeasureTheory.IsProbabilityMeasure ν], HasControlledSecondMoment ν (2 * κ) →
      ∀ (G : Finset ℂ) (k : ℕ) {m : ℕ}, 0 < m → k ^ 2 ≤ m → ∀ {l q D : ℝ} {a : ℕ}, 0 < l →
      0 < D → 8 * 24 ^ d * 17 ^ 2 * l ≤ 2 * k + 1 → C * (l ^ d) ^ (ε' - 1) < q →
      C * D ^ (ε' - 1) < q →
      ⌊1 + 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * l) ^ 4 * D / (2 * k + 1)⌋₊ ≤ a →
      ∃ T : Finset (ι → ℂ),
        IsCover 24 {V : ι → ℂ | (∀ i, V i ∈ G) ∧ q ≤ concentrationProb ν 1 V} (T : Set (ι → ℂ)) ∧
        #T ≤ (∑ r ∈ range d, #G ^ r) * ∑ i ∈ range (d * m + 1),
          (Fintype.card ι).choose i * #G ^ i * a ^ (Fintype.card ι - i))
    (hc' : ∀ {n k : ℕ} {g : ℝ}, 1 ≤ n → (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - ε / 3) → 0 ≤ g →
      g ≤ ((200 * 101 ^ 2 * κ + 5) * (n : ℝ) ^ (A' + 2) * rexp ((n : ℝ) ^ (ε / 2))) ^ 2 →
      d * (d * k ^ 2 + 1) * (n * g) ^ (d * k ^ 2) * g ^ d ≤
        rexp (c' * (n : ℝ) ^ (1 - ε / 6)))
    (hι : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hlk : (8 * 24 ^ d * 17 ^ 2 + 1) * (n : ℝ) ^ (ε / 24) ≤ (n : ℝ) ^ (1 / 2 - ε / 3))
    (hCn : C * (2 * 101 ^ 2 * rexp π) + 1 ≤ n)
    (hjunk : 2 * c' / δ * (n : ℝ) ^ (1 - ε / 6) ≤ n)
    (hmain : rexp (δ / 2) * (2 / δ + 1) *
      ((2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2) ^ 4) *
        (C * (2 * 101 ^ 2 * rexp π) + 1) ^ 2) * (n : ℝ) ^ (13 * ε / 24 - 1 / 2) ≤
        (n : ℝ) ^ (ε - 1 / 2))
    {β : ℝ≥0} (hβ : rexp (-(n : ℝ) ^ (ε / 2)) ≤ β) {p : ℝ} (hpA : (n : ℝ) ^ (-A') ≤ p) :
    ∃ S : Finset (ι → ℂ), IsCover β {v : ι → ℂ | (∀ i, ‖v i‖ ≤ 1) ∧
      ENNReal.ofReal p ≤ smallBallProb ν v β} (S : Set (ι → ℂ)) ∧
      (#S : ℝ) ≤ (n : ℝ) ^ ((ε - 1 / 2) * n) / p ^ n + rexp (δ * n) := by
  classical
  set N₀ : ℝ := 2 * 101 ^ 2 * rexp π
  set c₁ : ℝ := (C * N₀ + 1) ^ 2
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx0 : (0 : ℝ) < n := by linarith
  have hp0 : 0 < p := (rpow_pos_of_pos hx0 _).trans_le hpA
  -- Truncate the steps at `T` and round on the lattice of mesh `h`.
  obtain ⟨T, h, hκT, hh, hTh, hpT, G, hG, hGle⟩ :=
    exists_truncation_lattice hν.one_le hA' hn1 hpA hβ
  have hT0 : 0 < T := hν.pos.trans_le hκT
  have hβ0 : 0 < β := by exact_mod_cast (exp_pos _).trans_le hβ
  rw [← hι] at hTh hpT
  -- The conditioned law.
  have hball : ν (closedBall 0 T) ≠ 0 := fun h0 ↦ by
    have h1 := hν.inv_pow_three_le_measureReal_closedBall
    rw [MeasureTheory.measureReal_def,
      MeasureTheory.measure_mono_null (closedBall_subset_closedBall hκT) h0,
      ENNReal.toReal_zero] at h1
    exact absurd h1 (not_le.2 (inv_pos.2 (pow_pos hν.pos 3)))
  have := cond_isProbabilityMeasure (s := closedBall (0 : ℂ) T) hball
  have hν' := hν.cond_closedBall hκT
  -- The progression parameters `k`, `l`, `D`.
  set k : ℕ := ⌊(n : ℝ) ^ (1 / 2 - ε / 3)⌋₊
  set l : ℝ := (n : ℝ) ^ (ε / 24)
  have hl1 : 1 ≤ l := one_le_rpow hx1 (by positivity)
  have hk : (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - ε / 3) := Nat.floor_le (by positivity)
  have hk1 : (n : ℝ) ^ (1 / 2 - ε / 3) < k + 1 := Nat.lt_floor_add_one _
  have hlk' : 8 * 24 ^ d * 17 ^ 2 * l ≤ 2 * k + 1 := by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hk0 : 0 < k ^ 2 := by
    have : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_rpow hx1 (by linarith))
    positivity
  obtain ⟨hql, hqD⟩ := mul_rpow_lt_div hε hA' hε' hε'h hε'A hd hC0
    (by positivity) hx1 hCn hpA
  obtain ⟨T', hT', hT'card⟩ :=
    hC (ι := ι) hν' G k hk0 le_rfl (by positivity) (by positivity) hlk' hql hqD le_rfl
  obtain ⟨S, hS, hScard⟩ :=
    hν.exists_finset_isCover_setOf_le_smallBallProb hT0 hh hTh hβ0 hpT hG hT'
  refine ⟨S, hS, ?_⟩
  -- Count: `#S ≤ J ⌊1 + X⌋₊ ^ n` with `J` the number of parameter choices.
  set X : ℝ := 2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2 * l) ^ 4 *
    (c₁ * (n : ℝ) ^ (ε / 24) / p) / (2 * k + 1) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hG1 : 1 ≤ #G := card_pos.2
    ⟨0, by simpa using hG 0 (by simp only [map_zero, mul_zero, norm_zero]; positivity)⟩
  have ha1 : 1 ≤ ⌊1 + X⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  rw [hι] at hT'card
  have hSR : (#S : ℝ) ≤ (d : ℝ) * (d * k ^ 2 + 1) * (n * (#G : ℝ)) ^ (d * k ^ 2) *
      (#G : ℝ) ^ d * ((⌊1 + X⌋₊ : ℕ) : ℝ) ^ n := by
    exact_mod_cast (hScard.trans hT'card).trans (sum_pow_mul_sum_choose_le hn1 hG1 ha1)
  exact le_rpow_div_pow_add_exp_of_le_mul_floor_pow hδ hp0 hn1 (by positivity) hc' hk hk1
    (by positivity) hGle hjunk hmain hSR

/-- **The inverse Littlewood–Offord theorem** (Tao–Vu, Theorem 3.2). Fix a law constant `κ`,
exponents `0 < ε ≤ 1` and `δ > 0`, and `A ∈ ℝ`. For all large `n` the following holds for `n`
weights, every probability law `ν` on `ℂ` with `κ`-controlled second moment, every
`β ≥ exp (-n ^ (ε / 2))` and every `p ≥ n ^ (-A)`: the weight vectors `v` with `‖vᵢ‖ ≤ 1` for
every `i` (in particular the unit vectors) and small ball probability `p_{β,x}(v) ≥ p` have a
`β`-net of at most `n ^ ((ε - 1 / 2) n) / p ^ n + exp (δ n)` points. Since `δ > 0` is arbitrary,
the second term is Tao and Vu's `exp (o(n))`. -/
theorem eventually_exists_finset_isCover_setOf_le_smallBallProb (κ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type u} [Fintype ι], Fintype.card ι = n →
      ∀ {ν : MeasureTheory.Measure ℂ} [MeasureTheory.IsProbabilityMeasure ν],
      HasControlledSecondMoment ν κ → ∀ {β : ℝ≥0}, rexp (-(n : ℝ) ^ (ε / 2)) ≤ β →
      ∀ {p : ℝ}, (n : ℝ) ^ (-A) ≤ p →
      ∃ S : Finset (ι → ℂ), IsCover β {v : ι → ℂ | (∀ i, ‖v i‖ ≤ 1) ∧
        ENNReal.ofReal p ≤ smallBallProb ν v β} (S : Set (ι → ℂ)) ∧
        (#S : ℝ) ≤ (n : ℝ) ^ ((ε - 1 / 2) * n) / p ^ n + rexp (δ * n) := by
  classical
  by_cases hκ : 1 ≤ κ
  swap
  · exact Eventually.of_forall fun n ι _ _ ν _ hν ↦ absurd hν.one_le hκ
  -- Tao and Vu's parameters: the rank cap `d`, the forward exponent `ε'` and the constants.
  set A' := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  set d : ℕ := ⌈48 * (A' + 1) / ε⌉₊
  set ε' := min (1 / 2) (ε / (48 * (A' + 1)))
  have hε'h : ε' ≤ 1 / 2 := min_le_left _ _
  have hε' : 0 < ε' := lt_min (by norm_num) (by positivity)
  obtain ⟨C, hC0, hC⟩ :=
    exists_finset_isCover_setOf_le_concentrationProb d (2 * κ) hε' (by linarith)
  obtain ⟨c', hc'⟩ := exists_mul_pow_le_exp hε hε₁ (c := 200 * 101 ^ 2 * κ + 5) (by positivity)
    (b := A' + 2) (by positivity) d
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_rpow_le_rpow (8 * 24 ^ d * 17 ^ 2 + 1) (a := ε / 24) (b := 1 / 2 - ε / 3)
      (by linarith),
    eventually_mul_rpow_le_rpow (C * (2 * 101 ^ 2 * rexp π) + 1) (a := 0) (b := 1) one_pos,
    eventually_mul_rpow_le_rpow (2 * c' / δ) (a := 1 - ε / 6) (b := 1) (by linarith),
    eventually_mul_rpow_le_rpow (rexp (δ / 2) * (2 / δ + 1) *
      ((2 * 4 ^ 3 * 21 ^ 2 * 11 ^ d * (2 * 24 ^ d * 17 ^ 2) ^ 4) *
        (C * (2 * 101 ^ 2 * rexp π) + 1) ^ 2))
      (a := 13 * ε / 24 - 1 / 2) (b := ε - 1 / 2) (by linarith)]
    with n hn1 hlk hCn hjunk hmain ι _ hι ν _ hν β hβ p hp
  rw [rpow_zero, mul_one, rpow_one] at hCn
  rw [rpow_one] at hjunk
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  exact exists_finset_isCover_card_le_of_le hν hε hε₁ hδ hA' hε' hε'h (min_le_right _ _)
    (Nat.le_ceil _) hC0 hC hc' hι hn1 hlk hCn hjunk hmain hβ
    ((rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))).trans hp)

end Asymptotic

end TauCeti.Probability

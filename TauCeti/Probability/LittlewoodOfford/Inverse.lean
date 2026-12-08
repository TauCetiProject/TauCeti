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
fixed `n` and arbitrary parameters; Tao and Vu obtain Theorem 3.2 by choosing the parameters as
powers of `n`.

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

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Theorem 3.2 and its proof in §10, https://arxiv.org/abs/0708.2895.
-/

public section

open Finset Metric ProbabilityTheory Real
open scoped ENNReal NNReal Pointwise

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

end TauCeti.Probability

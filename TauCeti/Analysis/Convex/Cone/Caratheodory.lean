/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Analysis.Normed.Module.LinearIndependent
import TauCeti.Geometry.Convex.Cone.Relations

/-!
# Carathéodory's theorem for cones, bounded coefficients and relative openness

Let `g k`, for `k` in a finite type `κ`, be finitely many vectors. A nonnegative combination
`w = ∑ k, c k • g k` can be rewritten with nonnegative coefficients `c'`, vanishing wherever `c`
does, such that the vectors `g k` carrying nonzero coefficients are linearly independent
(`TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn`). This is Carathéodory's theorem for
cones: if the vectors with nonzero coefficients satisfy a linear relation, subtracting a suitable
multiple of it kills one more coefficient while keeping all of them nonnegative. If `0` is only
trivially a nonnegative combination of the `g k`, that is if the cone is pointed and no `g k` is
zero, the relation can be chosen so that this does not decrease the sum of the coefficients
(`TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn_and_sum_le`).

Over `ℝ`, with the `g k` in a normed space, coordinates with respect to a linearly independent
family are bounded by a multiple of the norm (`LinearIndepOn.exists_norm_le_mul_norm_sum_smul`),
and there are finitely many subfamilies. Hence there is one constant `M` such that every
nonnegative combination `w` of the `g k` is a nonnegative combination with coefficients at most
`M ‖w‖` (`TauCeti.exists_forall_exists_nonneg_sum_smul_eq_and_le`).

This bound makes a linear map `L` on `ℝ^κ` relatively open on the closed nonnegative orthant
`O = Ici 0`: for `s ∈ O`, the image of every neighbourhood of `s` in `O` is a neighbourhood of
`L s` in the cone `L '' O` (`LinearMap.image_inter_Ici_mem_nhdsWithin`). Indeed, every `t ∈ L '' O`
differs from `L s` by the image of a vector `u - s` that is nonnegative in the coordinates where
`s` vanishes, and by the bound it is the image of such a vector of size `O(‖t - L s‖)`; adding it
to `s` stays in `O` once `t` is close to `L s`. The argument uses that the directions from `s`
into the orthant form a finitely generated cone.

## Main results

* `TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn`: Carathéodory's theorem for cones.
* `TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn_and_sum_le`: Carathéodory's theorem for
  cones without decreasing the sum of the coefficients, if `0` is only trivially a nonnegative
  combination of the `g k` (the cone is pointed and no `g k` is zero).
* `TauCeti.exists_forall_exists_nonneg_sum_smul_eq_and_le`: nonnegative combinations with
  coefficients bounded by a multiple of the norm.
* `LinearMap.exists_forall_exists_map_eq_sub_and_norm_le`: every difference `L u - L s`, with `u`
  nonnegative where `s` vanishes, is the image of a vector of size `O(‖L u - L s‖)`, uniformly in
  `s` and `u`, pointing into the orthant at `s`.
* `LinearMap.image_inter_Ici_mem_nhdsWithin`: a linear map on `ℝ^κ` is relatively open from the
  nonnegative orthant onto its image.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley (1986), Section 7.7
  (Carathéodory's theorem for cones).
* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Theorem A.2.1, in the form of the authors'
  errata (the version with the sum of the coefficients, where `0` is only trivially a nonnegative
  combination of the vectors).
-/

public section

open Filter Function Set Topology

namespace TauCeti

variable {κ : Type*} [Fintype κ]

section Field

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- Carathéodory's reduction, keeping track of a linear functional `ℓ` of the coefficients. If
every nontrivial linear relation among the `g k` can be replaced by one, supported in the same
place, with a positive coefficient and a nonpositive value of `ℓ`, then the reduction to linearly
independent vectors can be done without decreasing `ℓ`. -/
private theorem exists_linearIndepOn_and_sum_mul_le (g : κ → E) (ℓ : κ → 𝕜)
    (hrel : ∀ a : κ → 𝕜, a ≠ 0 → ∑ k, a k • g k = 0 → ∃ b : κ → 𝕜, (∀ k, a k = 0 → b k = 0) ∧
      ∑ k, b k • g k = 0 ∧ (∃ k, 0 < b k) ∧ ∑ k, b k * ℓ k ≤ 0)
    {c : κ → 𝕜} (hc : 0 ≤ c) :
    ∃ c' : κ → 𝕜, 0 ≤ c' ∧ (∀ k, c k = 0 → c' k = 0) ∧ ∑ k, c' k • g k = ∑ k, c k • g k ∧
      LinearIndepOn 𝕜 g (support c') ∧ ∑ k, c k * ℓ k ≤ ∑ k, c' k * ℓ k := by
  classical
  induction hn : (support c).ncard using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases hli : LinearIndepOn 𝕜 g (support c)
  · exact ⟨c, hc, fun _ h ↦ h, rfl, hli, le_rfl⟩
  rw [Fintype.linearIndepOn_iff] at hli
  push Not at hli
  obtain ⟨a, has, hsum, k₀, hk₀⟩ := hli
  obtain ⟨b, hba, hbsum, hpos, hbℓ⟩ := hrel a (fun h ↦ hk₀ (congrFun h k₀)) hsum
  have hbc (k) (hk : c k = 0) : b k = 0 := hba k (has k (by simpa using hk))
  obtain ⟨τ, hτ, hc₁, hss⟩ :=
    exists_pos_sub_smul_nonneg_support_ssubset hc (Set.toFinite _) hbc hpos
  have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
  obtain ⟨c', hc', hzero, hsum', hli', hle⟩ := ih _ (hn ▸ hlt) hc₁ rfl
  refine ⟨c', hc', fun k hk ↦ hzero k (by simp [hk, hbc k hk]), hsum'.trans ?_, hli', ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hbsum, smul_zero, sub_zero]
  · refine le_trans ?_ hle
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact (le_sub_self_iff _).2 (mul_nonpos_of_nonneg_of_nonpos hτ.le hbℓ)

/-- **Carathéodory's theorem for cones.** A nonnegative combination `∑ k, c k • g k` of finitely
many vectors is also a nonnegative combination `∑ k, c' k • g k` in which the vectors carrying
nonzero coefficients are linearly independent, with `c' k = 0` wherever `c k = 0`. -/
theorem exists_nonneg_sum_smul_eq_and_linearIndepOn (g : κ → E) {c : κ → 𝕜} (hc : 0 ≤ c) :
    ∃ c' : κ → 𝕜, 0 ≤ c' ∧ (∀ k, c k = 0 → c' k = 0) ∧
      ∑ k, c' k • g k = ∑ k, c k • g k ∧ LinearIndepOn 𝕜 g (support c') := by
  obtain ⟨c', h₀, hzero, hsum, hli, -⟩ := exists_linearIndepOn_and_sum_mul_le g 0 (fun a ha hs ↦ by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 ha
    rcases hk₀.lt_or_gt with h | h
    · exact ⟨-a, by simp, by simp [hs], ⟨k₀, by simpa using h⟩, by simp⟩
    · exact ⟨a, by simp, hs, ⟨k₀, by simpa using h⟩, by simp⟩) hc
  exact ⟨c', h₀, hzero, hsum, hli⟩

/-- **Carathéodory's theorem for cones, with the total weight.** Suppose that `0` is only trivially
a nonnegative combination of the vectors `g k`, that is, the cone they generate is pointed and no
`g k` is zero; for instance, the `g k` may be nonzero vectors with nonnegative coordinates. Then a
nonnegative combination `∑ k, c k • g k` can be rewritten as a nonnegative combination
`∑ k, c' k • g k` in which the vectors carrying nonzero coefficients are linearly independent and
the coefficients have at least the same sum. -/
theorem exists_nonneg_sum_smul_eq_and_linearIndepOn_and_sum_le (g : κ → E)
    (hg : ∀ b : κ → 𝕜, 0 ≤ b → ∑ k, b k • g k = 0 → b = 0) {c : κ → 𝕜} (hc : 0 ≤ c) :
    ∃ c' : κ → 𝕜, 0 ≤ c' ∧ (∀ k, c k = 0 → c' k = 0) ∧
      ∑ k, c' k • g k = ∑ k, c k • g k ∧ LinearIndepOn 𝕜 g (support c') ∧
      ∑ k, c k ≤ ∑ k, c' k := by
  -- A nontrivial relation has a positive coefficient, since its negative is not nonnegative.
  have hpos (b : κ → 𝕜) (hb : b ≠ 0) (hsum : ∑ k, b k • g k = 0) : ∃ k, 0 < b k := by
    by_contra! h
    exact hb (neg_eq_zero.1 (hg (-b) (fun k ↦ by simpa using h k) (by simp [hsum])))
  simpa using exists_linearIndepOn_and_sum_mul_le g 1 (fun a ha hsum ↦ by
    rcases le_total (∑ k, a k) 0 with h | h
    · exact ⟨a, by simp, hsum, hpos a ha hsum, by simpa using h⟩
    · have hsum' : ∑ k, (-a) k • g k = 0 := by simp [hsum]
      exact ⟨-a, by simp, hsum', hpos _ (neg_ne_zero.2 ha) hsum', by simpa using h⟩) hc

end Field

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bounded coefficients in a finitely generated cone.** For finitely many vectors `g k` in a
normed space there is a constant `M ≥ 0` such that every nonnegative combination
`w = ∑ k, c k • g k` is also a nonnegative combination `∑ k, c' k • g k` with every `c' k ≤ M ‖w‖`,
and with `c' k = 0` wherever `c k = 0`. -/
theorem exists_forall_exists_nonneg_sum_smul_eq_and_le (g : κ → E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c : κ → ℝ, 0 ≤ c → ∃ c' : κ → ℝ, 0 ≤ c' ∧
      (∀ k, c k = 0 → c' k = 0) ∧ ∑ k, c' k • g k = ∑ k, c k • g k ∧
      ∀ k, c' k ≤ M * ‖∑ k, c k • g k‖ := by
  classical
  -- A bound for each linearly independent subfamily, and the junk value `0` for the others.
  have hbound (s : Set κ) : ∃ K : ℝ, 0 ≤ K ∧ (LinearIndepOn ℝ g s → ∀ a : κ → ℝ,
      (∀ k ∉ s, a k = 0) → ‖a‖ ≤ K * ‖∑ k, a k • g k‖) := by
    by_cases hs : LinearIndepOn ℝ g s
    · obtain ⟨K, hK0, hK⟩ := hs.exists_norm_le_mul_norm_sum_smul
      exact ⟨K, hK0, fun _ ↦ hK⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hs⟩
  choose K hK0 hK using hbound
  refine ⟨∑ s : Set κ, K s, Finset.sum_nonneg fun s _ ↦ hK0 s, fun c hc ↦ ?_⟩
  obtain ⟨c', hc', hzero, hsum, hli⟩ := exists_nonneg_sum_smul_eq_and_linearIndepOn g hc
  refine ⟨c', hc', hzero, hsum, fun k ↦ ?_⟩
  calc c' k ≤ ‖c'‖ := (Real.le_norm_self _).trans (norm_le_pi_norm c' k)
    _ ≤ K (support c') * ‖∑ k, c' k • g k‖ :=
      hK _ hli c' fun k hk ↦ by simpa using hk
    _ ≤ (∑ s : Set κ, K s) * ‖∑ k, c k • g k‖ := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun s _ ↦ hK0 s) (Finset.mem_univ _)) (norm_nonneg _)

end Normed

end TauCeti

namespace LinearMap

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bounded directions into the orthant.** For a linear map `L` on `ℝ^κ` there is a constant
`M ≥ 0` such that for all `s` and `u` in `ℝ^κ`, with `u` nonnegative in every coordinate where `s`
vanishes, `L u - L s` is the image of a vector `d` with `‖d‖ ≤ M ‖L u - L s‖` that is nonnegative in
every coordinate where `s` vanishes. The constant does not depend on `s` or `u`. -/
theorem exists_forall_exists_map_eq_sub_and_norm_le [Fintype κ] (L : (κ → ℝ) →ₗ[ℝ] E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s u : κ → ℝ, (∀ k, s k = 0 → 0 ≤ u k) → ∃ d : κ → ℝ,
      L d = L u - L s ∧ ‖d‖ ≤ M * ‖L u - L s‖ ∧ ∀ k, s k = 0 → 0 ≤ d k := by
  classical
  -- Generators of the directions from `s` into the orthant: `±` the coordinate vectors.
  let e : κ → E := fun k ↦ L (Pi.single k 1)
  let g : κ ⊕ κ → E := Sum.elim e (-e)
  have hL (x : κ → ℝ) : L x = ∑ k, x k • e k := by
    rw [L.pi_apply_eq_sum_univ x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  -- A combination of the generators is the image of the difference of its two halves.
  have hg (d : κ ⊕ κ → ℝ) : ∑ j, d j • g j = L fun k ↦ d (Sum.inl k) - d (Sum.inr k) := by
    rw [hL, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_smul]
    simp only [g, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, smul_neg, sub_eq_add_neg]
  obtain ⟨M, hM0, hM⟩ := TauCeti.exists_forall_exists_nonneg_sum_smul_eq_and_le g
  refine ⟨M, hM0, fun s u hu ↦ ?_⟩
  -- Write `L u - L s = L (u - s)` as a nonnegative combination of the generators.
  set c : κ ⊕ κ → ℝ := Sum.elim (fun k ↦ max (u k - s k) 0) fun k ↦ max (s k - u k) 0
  have hc : 0 ≤ c := fun j ↦ by cases j <;> simp [c]
  have hcsum : ∑ j, c j • g j = L u - L s := by
    rw [hg, ← map_sub]
    congr 1
    funext k
    simp only [c, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply]
    rw [← neg_sub (u k) (s k), max_zero_sub_max_neg_zero_eq_self]
  -- Bounded coefficients, which keep the negative generator unused where `s` vanishes.
  obtain ⟨c', hc', hzero, hsum, hle⟩ := hM c hc
  rw [hcsum] at hle
  refine ⟨fun k ↦ c' (Sum.inl k) - c' (Sum.inr k), by rw [← hg, hsum, hcsum], ?_,
    fun k hk ↦ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM0 (norm_nonneg _))).2 fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hle (Sum.inl k)
    have h2 := hle (Sum.inr k)
    have h3 : 0 ≤ c' (Sum.inl k) := hc' _
    have h4 : 0 ≤ c' (Sum.inr k) := hc' _
    constructor <;> linarith
  · have hck : c (Sum.inr k) = 0 := by simpa [c, hk] using hu k hk
    simpa [hzero _ hck] using hc' (Sum.inl k)

/-- **A linear map is relatively open on the nonnegative orthant.** For a linear map `L` on `ℝ^κ`
and a point `s` of the closed orthant `Ici 0`, the image of every neighbourhood of `s` in the
orthant is a neighbourhood of `L s` in the image cone `L '' Ici 0`. -/
theorem image_inter_Ici_mem_nhdsWithin [Finite κ] (L : (κ → ℝ) →ₗ[ℝ] E) {s : κ → ℝ}
    (hs : 0 ≤ s) {N : Set (κ → ℝ)} (hN : N ∈ 𝓝 s) : L '' (N ∩ Ici 0) ∈ 𝓝[L '' Ici 0] (L s) := by
  have := Fintype.ofFinite κ
  obtain ⟨M, -, hM⟩ := L.exists_forall_exists_map_eq_sub_and_norm_le
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  -- Close to `L s`, the bound `M ‖t - L s‖` is below `ε` and below every positive `s k`.
  have hsmall : ∀ᶠ t in 𝓝 (L s), M * ‖t - L s‖ < ε ∧ ∀ k, s k ≠ 0 → M * ‖t - L s‖ < s k := by
    have ht : Tendsto (fun t ↦ M * ‖t - L s‖) (𝓝 (L s)) (𝓝 0) := by
      simpa using (tendsto_norm_sub_self (L s)).const_mul M
    refine (ht.eventually (gt_mem_nhds hε)).and (eventually_all.2 fun k ↦ ?_)
    by_cases hk : s k = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hk h
    · exact (ht.eventually (gt_mem_nhds (lt_of_le_of_ne (hs k) (Ne.symm hk)))).mono
        fun _ h _ ↦ h
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [hsmall] with t ⟨htε, hts⟩ ⟨u, hu, hut⟩
  -- Move from `s` by a small vector `d` with `L d = t - L s`.
  obtain ⟨d, hLd, hd, hd0⟩ := hM s u fun k _ ↦ hu k
  rw [hut] at hLd hd
  refine ⟨s + d, ⟨hεN ?_, fun k ↦ ?_⟩, by rw [map_add, hLd, add_sub_cancel]⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hd.trans_lt htε
  · simp only [Pi.zero_apply, Pi.add_apply]
    by_cases hk : s k = 0
    · simpa [hk] using hd0 k hk
    · linarith [neg_abs_le (d k), (norm_le_pi_norm d k).trans hd, hts k hk, Real.norm_eq_abs (d k)]

end LinearMap

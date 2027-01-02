/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactCount
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.Topology.Order.Compact

/-!
# Counting rational points in dyadic dilates of a compact set of adeles

Let `K` be a number field of degree `d = [K : ℚ]`, and let `2_∞` be the idele equal to `2` at the
infinite places and to `1` at the finite places (`TauCeti.GlobalNumberFields.twoInf`). For a
compact set `B ⊆ 𝔸_K ^ n` there is a constant `C` such that for every `x ∈ ℤ ^ n` the number of
`ξ ∈ K ^ n` with `(2_∞ ^ (-x i) * ξ i)_i ∈ B` is at most `C * 2 ^ (d * ∑ i, max (x i) 0)`. If `K`
has `f` infinite places then `d ≤ 2 f`, with equality when `K` is totally complex, so the count is
also at most `C * 4 ^ (f * ∑ i, max (x i) 0)`.

The proof goes through the one-coordinate count
`TauCeti.GlobalNumberFields.exists_encard_le_floor_mul_add_one_pow` of
`TauCeti.NumberTheory.NumberField.Global.Adeles.CompactCount`, which bounds the elements of `K`
with finite part in a compact set and absolute values at most `r` at the infinite places. For the
dyadic dilates, the infinite part of `B` is bounded, so the `i`-th coordinate of a point has
absolute values at most `R * 2 ^ x i`.

Counts of this shape bound the number of rational vectors in the translates of a fixed compact set
of adelic vectors by diagonal dyadic matrices, an input to the reduction theory of adelic groups.

## Main results

* `TauCeti.GlobalNumberFields.exists_encard_setOf_twoInf_zpow_mul_mem_le`: the dyadic count
  `C * 2 ^ (d * ∑ i, max (x i) 0)`.
* `TauCeti.GlobalNumberFields.exists_encard_setOf_twoInf_zpow_mul_mem_le_four_pow`: the bound
  `C * 4 ^ (f * ∑ i, max (x i) 0)`, `f` the number of infinite places; for totally complex `K` it
  is the previous bound.
* `TauCeti.GlobalNumberFields.exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem`: for small `e` no
  nonzero element of `K` lies in `2_∞ ^ e B`.
* `TauCeti.GlobalNumberFields.exists_ne_zero_forall_le_mul_twoInf_zpow_mul_mem`: for some nonzero
  `r ∈ K` and all small `e`, the set `r 2_∞ ^ e B` lies in a given neighbourhood of `0`;
  `TauCeti.GlobalNumberFields.exists_ne_zero_forall_le_mul_twoInf_zpow_mul_mem_pi` is the same for
  vectors.

## References

* The statement is the third clause of the adelic Minkowski theorems in the formal proof of the
  folder `grh` of https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Adelic/Reduction/MinkowskiTheorems.lean` (`New.Core.encard_le_of_dyadic_box`); the
  proof here is written independently, through common denominators and the count of algebraic
  integers with bounded conjugates (`NumberField.RingOfIntegers.ncard_le_floor_add_one_pow`).
* `exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem` follows
  `New.Core.exists_eq_zero_of_zpow_mul_mem` in `src/Lib/Adelic/Reduction/MinkowskiTheorems.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  stated there for CM fields; the proof here goes through the one-coordinate count.
-/

public section

open IsDedekindDomain Module NumberField Topology
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **Rational points in dyadic dilates of a compact set of adeles.** Let `K` be a number field
and `B` a compact set of vectors of adeles of `K`. There is a constant `C` such that for every
`x ∈ ℤ ^ ι` the number of `ξ ∈ K ^ ι` with `(2_∞ ^ (-x i) * ξ i)_i ∈ B` is at most
`C * 2 ^ ([K : ℚ] * ∑ i, max (x i) 0)`. -/
theorem exists_encard_setOf_twoInf_zpow_mul_mem_le {ι : Type*} [Fintype ι]
    {B : Set (ι → 𝔸[K])} (hB : IsCompact B) :
    ∃ C : ℕ, ∀ x : ι → ℤ,
      {ξ : ι → K | (fun i ↦ ((twoInf K ^ (-x i) : 𝔸[K]ˣ) : 𝔸[K]) * algebraMap K 𝔸[K] (ξ i)) ∈
        B}.encard ≤ (C * 2 ^ (finrank ℚ K * ∑ i, (x i).toNat) : ℕ) := by
  -- the finite parts of the coordinates of `B` form compact sets
  choose c _ hc using fun i ↦
    exists_encard_le_floor_mul_add_one_pow (hB.image (f := fun b : ι → 𝔸[K] ↦ (b i).2)
      (by fun_prop))
  -- the infinite parts of the coordinates of `B` are bounded by some `R`
  obtain ⟨R, hR⟩ := hB.exists_forall_le_of_finite_continuousOn
    (f := fun p : ι × InfinitePlace K ↦ fun b ↦ ‖(b p.1).1 p.2‖) (by fun_prop)
  refine ⟨∏ i, (⌊c i * R⌋₊ + 1) ^ finrank ℚ K, fun x ↦ ?_⟩
  -- the `i`-th coordinate of a point has finite part in the `i`-th projection of `B` and
  -- absolute values at most `R * 2 ^ x i`
  have hsub : {ξ : ι → K | (fun i ↦ ((twoInf K ^ (-x i) : 𝔸[K]ˣ) : 𝔸[K]) *
      algebraMap K 𝔸[K] (ξ i)) ∈ B} ⊆ Set.univ.pi fun i ↦
        {y : K | (∀ w : InfinitePlace K, w y ≤ R * 2 ^ x i) ∧
          algebraMap K 𝔸ᶠ[K] y ∈ (fun b : ι → 𝔸[K] ↦ (b i).2) '' B} := by
    intro ξ hξ i _
    refine ⟨fun w ↦ ?_, ⟨_, hξ, ?_⟩⟩
    · have h := hR _ hξ (i, w)
      rw [norm_fst_twoInf_zpow_mul_algebraMap_apply, zpow_neg, inv_mul_le_iff₀ (by positivity),
        mul_comm] at h
      exact h
    · exact (snd_twoInf_zpow_mul _ _).trans (AdeleRing.algebraMap_snd_def _ _ _)
  calc _ ≤ (Set.univ.pi fun i ↦ {y : K | (∀ w : InfinitePlace K, w y ≤ R * 2 ^ x i) ∧
          algebraMap K 𝔸ᶠ[K] y ∈ (fun b : ι → 𝔸[K] ↦ (b i).2) '' B}).encard :=
        Set.encard_le_encard hsub
    _ = ∏ i, {y : K | (∀ w : InfinitePlace K, w y ≤ R * 2 ^ x i) ∧
          algebraMap K 𝔸ᶠ[K] y ∈ (fun b : ι → 𝔸[K] ↦ (b i).2) '' B}.encard :=
        Set.encard_pi_eq_prod_encard
    _ ≤ ∏ i, ((((⌊c i * R⌋₊ + 1) * 2 ^ (x i).toNat) ^ finrank ℚ K : ℕ) : ℕ∞) := by
      refine Finset.prod_le_prod fun i _ ↦ (hc i _).trans ?_
      rw [← mul_assoc]
      exact_mod_cast Nat.pow_le_pow_left (floor_mul_two_zpow_add_one_le (c i * R) (x i)) _
    _ = ((∏ i, (⌊c i * R⌋₊ + 1) ^ finrank ℚ K) * 2 ^ (finrank ℚ K * ∑ i, (x i).toNat) : ℕ) := by
      rw [← Nat.cast_prod]
      congr 1
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum,
        ← pow_mul]
      rw [← Finset.sum_mul, mul_comm (∑ i, (x i).toNat)]

/-- **Rational points in dyadic dilates of a compact set of adeles, with `4` per infinite
place.** Let `K` be a number field with `f` infinite places and `B` a compact set of vectors of
adeles of `K`. There is a constant `C` such that for every `x ∈ ℤ ^ ι` the number of
`ξ ∈ K ^ ι` with `(2_∞ ^ (-x i) * ξ i)_i ∈ B` is at most `C * 4 ^ (f * ∑ i, max (x i) 0)`. This
is the bound of `exists_encard_setOf_twoInf_zpow_mul_mem_le` weakened through `[K : ℚ] ≤ 2 f`;
the two bounds coincide when `K` is totally complex. -/
theorem exists_encard_setOf_twoInf_zpow_mul_mem_le_four_pow {ι : Type*} [Fintype ι]
    {B : Set (ι → 𝔸[K])} (hB : IsCompact B) :
    ∃ C : ℕ, ∀ x : ι → ℤ,
      {ξ : ι → K | (fun i ↦ ((twoInf K ^ (-x i) : 𝔸[K]ˣ) : 𝔸[K]) * algebraMap K 𝔸[K] (ξ i)) ∈
        B}.encard ≤ (C * 4 ^ (Fintype.card (InfinitePlace K) * ∑ i, (x i).toNat) : ℕ) := by
  obtain ⟨C, hC⟩ := exists_encard_setOf_twoInf_zpow_mul_mem_le hB
  refine ⟨C, fun x ↦ (hC x).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left C ?_))⟩
  -- `[K : ℚ] = r₁ + 2 r₂ ≤ 2 (r₁ + r₂)`
  have hd : finrank ℚ K ≤ 2 * Fintype.card (InfinitePlace K) := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
    omega
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← mul_assoc]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hd)

/-- **A nonzero rational point does not lie in small dyadic dilates of a compact set of adeles.**
For a compact set `B` of adeles of `K` there is `c ∈ ℤ` such that for `e < c` the only `a ∈ K` with
`2_∞ ^ (-e) * a ∈ B` is `0`. -/
theorem exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem {B : Set 𝔸[K]} (hB : IsCompact B) :
    ∃ c : ℤ, ∀ e < c, ∀ a : K,
      ((twoInf K ^ (-e) : 𝔸[K]ˣ) : 𝔸[K]) * algebraMap K 𝔸[K] a ∈ B → a = 0 := by
  obtain ⟨k, -, hk⟩ :=
    exists_encard_le_floor_mul_add_one_pow ((hB.image continuous_snd).insert 0)
  obtain ⟨R, hR⟩ := hB.exists_forall_le_of_finite_continuousOn
    (f := fun w : InfinitePlace K ↦ fun b ↦ ‖b.1 w‖) (by fun_prop)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (k * R) one_lt_two
  refine ⟨-n, fun e he a ha ↦ ?_⟩
  -- `a` has absolute values at most `R * 2 ^ e`, and the count of such elements is `1`
  have hsmall : k * (R * 2 ^ e) < 1 := by
    calc k * (R * 2 ^ e) = k * R * 2 ^ e := by ring
      _ < 2 ^ n * 2 ^ e := by gcongr
      _ = 2 ^ ((n : ℤ) + e) := by rw [zpow_add₀ two_ne_zero, zpow_natCast]
      _ ≤ 1 := (zpow_le_one_iff_right₀ one_lt_two).2 (by omega)
  have hcard := hk (R * 2 ^ e)
  rw [Nat.floor_eq_zero.2 hsmall, zero_add, one_pow, Nat.cast_one] at hcard
  have hw (w : InfinitePlace K) : w a ≤ R * 2 ^ e := by
    have h := hR _ ha w
    rwa [norm_fst_twoInf_zpow_mul_algebraMap_apply, zpow_neg, inv_mul_le_iff₀ (by positivity),
      mul_comm] at h
  refine Set.encard_le_one_iff.1 hcard a 0 ⟨hw, Set.mem_insert_of_mem _ ⟨_, ha, ?_⟩⟩
    ⟨fun w ↦ ?_, Set.mem_insert_iff.2 (.inl (map_zero _))⟩
  · exact (snd_twoInf_zpow_mul _ _).trans (AdeleRing.algebraMap_snd_def _ _ _)
  · rw [map_zero]
    exact (apply_nonneg w a).trans (hw w)

/-- **Small multiples of a compact set of adeles.** For a neighbourhood `U` of `0` and a compact set
`B` of adeles of `K` there are a nonzero `r ∈ K` and `c ∈ ℤ` with `r 2_∞ ^ e B ⊆ U` for all `e ≤ c`.
The factor `r` takes care of the finite places, where `2_∞` is `1`. -/
theorem exists_ne_zero_forall_le_mul_twoInf_zpow_mul_mem {U B : Set 𝔸[K]} (hU : U ∈ 𝓝 0)
    (hB : IsCompact B) :
    ∃ r : K, r ≠ 0 ∧ ∃ c : ℤ, ∀ e ≤ c, ∀ b ∈ B,
      algebraMap K 𝔸[K] r * (((twoInf K ^ e : 𝔸[K]ˣ) : 𝔸[K]) * b) ∈ U := by
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
  -- a nonzero `r ∈ K` carries the finite parts of the elements of `B` into `W`
  obtain ⟨m, hm, hmB⟩ := FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles_of_isCompact
    (hB.image continuous_snd)
  obtain ⟨s, hs, hsW⟩ := FiniteAdeleRing.exists_ne_zero_forall_algebraMap_mul_mem (R := 𝓞 K) hW
  set r : K := algebraMap (𝓞 K) K s * m
  have hr : r ≠ 0 := mul_ne_zero (by simpa using hs) (Nat.cast_ne_zero.2 hm)
  -- `V` contains a product of balls of radii `ε w` around `0`
  -- `nhds_pi` does not fire through the type synonym `InfiniteAdeleRing`, so state it explicitly
  rw [show 𝓝 (0 : InfiniteAdeleRing K) = Filter.pi fun w ↦ 𝓝 ((0 : InfiniteAdeleRing K) w) from
    nhds_pi] at hV
  obtain ⟨I, -, t, ht, htV⟩ := Filter.mem_pi.1 hV
  choose ε hε hεt using fun w ↦ Metric.mem_nhds_iff.1 (ht w)
  -- the infinite parts of the elements of `B` are bounded, so a power of `2_∞` carries those of the
  -- elements of `r B` into that product
  obtain ⟨R, hR⟩ := hB.exists_forall_le_of_finite_continuousOn
    (f := fun w : InfinitePlace K ↦ fun b ↦ ‖b.1 w‖) (by fun_prop)
  obtain ⟨M, hM⟩ := Finite.exists_le fun w : InfinitePlace K ↦ w r * R / ε w
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M one_lt_two
  refine ⟨r, hr, -N, fun e he b hb ↦ hVW ⟨htV fun w _ ↦ hεt w ?_, ?_⟩⟩
  · rw [Metric.mem_ball, InfiniteAdeleRing.zero_apply, dist_zero_right,
      Prod.fst_mul, InfiniteAdeleRing.mul_apply, norm_mul, norm_fst_twoInf_zpow_mul_apply,
      AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.norm_algebraMap_apply]
    have h2 : (2 : ℝ) ^ e ≤ (2 ^ N)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two he
    have hlt : w r * R < 2 ^ N * ε w := (div_lt_iff₀ (hε w)).1 ((hM w).trans_lt hN)
    calc w r * (2 ^ e * ‖b.1 w‖) ≤ w r * ((2 ^ N)⁻¹ * R) := by gcongr; exact hR b hb w
      _ = (2 ^ N)⁻¹ * (w r * R) := by ring
      _ < ε w := (inv_mul_lt_iff₀ (by positivity)).2 hlt
  · rw [Prod.snd_mul, snd_twoInf_zpow_mul, AdeleRing.algebraMap_snd_def]
    have h := hsW _ (hmB _ (Set.mem_image_of_mem _ hb))
    rwa [← mul_assoc, ← map_natCast (algebraMap K 𝔸ᶠ[K]), IsScalarTower.algebraMap_apply (𝓞 K) K,
      ← map_mul] at h

/-- **Small multiples of a compact set of adelic vectors.** For a neighbourhood `U` of `0` and a
compact set `B` in `𝔸_K ^ ι` there are a nonzero `r ∈ K` and `c ∈ ℤ` with `r 2_∞ ^ e B ⊆ U` for all
`e ≤ c`. The index type `ι` may be infinite, as `U` constrains only finitely many coordinates. -/
theorem exists_ne_zero_forall_le_mul_twoInf_zpow_mul_mem_pi {ι : Type*}
    {U B : Set (ι → 𝔸[K])} (hU : U ∈ 𝓝 0) (hB : IsCompact B) :
    ∃ r : K, r ≠ 0 ∧ ∃ c : ℤ, ∀ e ≤ c, ∀ b ∈ B,
      (fun i ↦ algebraMap K 𝔸[K] r * (((twoInf K ^ e : 𝔸[K]ˣ) : 𝔸[K]) * b i)) ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, htU⟩ := hU
  obtain ⟨r, hr, c, hc⟩ := exists_ne_zero_forall_le_mul_twoInf_zpow_mul_mem
    ((Filter.biInter_finset_mem I).2 fun i _ ↦ ht i)
    (I.isCompact_biUnion fun i _ ↦ hB.image (continuous_apply i))
  exact ⟨r, hr, c, fun e he b hb ↦ htU fun i hi ↦ Set.mem_iInter₂.1
    (hc e he _ (Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_image_of_mem _ hb⟩)) i hi⟩

end TauCeti.GlobalNumberFields

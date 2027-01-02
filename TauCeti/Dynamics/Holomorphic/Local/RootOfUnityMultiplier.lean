/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Dynamics.Holomorphic.Local.TangentToIdentity

/-!
# Germs whose multiplier is a root of unity

Let `g` be a holomorphic germ at `0` in `ℂ` with `g 0 = 0`, whose multiplier `λ = g'(0)` is a
primitive `q`-th root of unity. Its iterate `g^[q]` is tangent to the identity. Unless it is the
identity, it has an expansion `g^[q] z = z + a z ^ (n + 1) + ⋯` with `a ≠ 0`, to which the
Leau–Fatou flower theorem `TauCeti.exists_isLeauFatouFlower` applies. This file proves that the
number `n` of its attracting petals is a multiple of `q`, and that multiplication by `λ`, the action
of `g` on directions at `0`, permutes the `n` attracting directions of `g^[q]` in cycles of
length `q`, and likewise the repelling ones. The statements about expansions of germs hold over
every nontrivially normed field, and the permutation is a fact about `n`-th roots in any integral
domain.

## Main results

* `TauCeti.pow_eq_one_of_eventually_comp_eq`: the nonzero multiplier `λ` of a germ, strictly
  differentiable at `0` and fixing `0`, that commutes with `z + a z ^ (n + 1) + ⋯`, `a ≠ 0`,
  satisfies `λ ^ n = 1`.
* `AnalyticAt.exists_dvd_isLittleO_iterate_sub`: the expansion of `g^[q]`, in which `q` divides `n`.
* `TauCeti.exists_perm_mul_eq_of_isPrimitiveRoot`: the permutation of the attracting, or of the
  repelling, directions.

## References

* J. Milnor, *Dynamics in One Complex Variable: Introductory Lectures*, Stony Brook IMS preprint
  1990/5, arXiv:math/9201272, §7, on fixed points whose multiplier is a root of unity.
-/

public section

open Asymptotics Filter Function Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

namespace TauCeti

variable {n : ℕ} {a l : 𝕜} {g G : 𝕜 → 𝕜}

/-- If a germ `g`, strictly differentiable at `0`, with `g 0 = 0` and multiplier `l ≠ 0` commutes
with a germ `G z = z + a z ^ (n + 1) + ⋯`, where `a ≠ 0`, then `l ^ n = 1`. -/
theorem pow_eq_one_of_eventually_comp_eq (hg : HasStrictDerivAt g l 0) (hg0 : g 0 = 0)
    (hl : l ≠ 0) (ha : a ≠ 0)
    (hG : (fun z => G z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1))
    (hcomm : ∀ᶠ z in 𝓝 0, G (g z) = g (G z)) : l ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact pow_zero l
  have hle : 𝓝[≠] (0 : 𝕜) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hG0 : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    simpa [map_zero_of_isLittleO_sub_add_mul_pow hG] using
      (hasDerivAt_one_of_isLittleO_sub_add_mul_pow hn hG).continuousAt.tendsto.mono_left hle
  have hquot : Tendsto (fun z => g z / z) (𝓝[≠] 0) (𝓝 l) := by
    simpa [slope_fun_def_field, hg0] using hg.hasDerivAt.tendsto_slope
  have hGquot := tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow hG
  have hg_ne : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa [hg0] using hg.hasDerivAt.tendsto_nhdsNE hl
  -- Compare the coefficients of `z ^ (n + 1)` in `G (g z) - g z` and `g (G z) - g z`.
  have h1 : Tendsto (fun z => (G (g z) - g z) / z ^ (n + 1)) (𝓝[≠] 0) (𝓝 (a * l ^ (n + 1))) := by
    refine ((hGquot.comp hg_ne).mul (hquot.pow (n + 1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hg_ne.eventually self_mem_nhdsWithin] with z (hz : z ≠ 0)
      (hgz : g z ≠ 0)
    simp only [comp_apply]
    rw [div_pow]
    field_simp
  have h2 : Tendsto (fun z => (g (G z) - g z) / z ^ (n + 1)) (𝓝[≠] 0) (𝓝 (l * a)) := by
    have hpair : Tendsto (fun z => (G z, z)) (𝓝[≠] 0) (𝓝 ((0 : 𝕜), (0 : 𝕜))) := by
      rw [nhds_prod_eq]
      exact hG0.prodMk hle
    have hO : (fun z => G z - z) =O[𝓝[≠] 0] fun z => z ^ (n + 1) :=
      isBigO_of_div_tendsto_nhds (eventually_mem_nhdsWithin.mono fun z hz h =>
        absurd h (pow_ne_zero _ hz)) a hGquot
    have h := ((hg.isLittleO.comp_tendsto hpair).trans_isBigO hO).tendsto_div_nhds_zero.add
      (hGquot.const_mul l)
    rw [zero_add] at h
    refine h.congr fun z => ?_
    simp only [comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have h3 := tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [hle hcomm] with z hz
    rw [hz]))
  have h4 : a * l * l ^ n = a * l * 1 := by linear_combination h3
  exact mul_left_cancel₀ (mul_ne_zero ha hl) h4

end TauCeti

/-- Let `g` be an analytic germ with `g 0 = 0` whose multiplier is a primitive `q`-th root of
unity. If `g^[q]` is not the identity near `0`, then `g^[q] z = z + a z ^ (n + 1) + ⋯` with `a ≠ 0`
and with `n ≥ 1` a multiple of `q`. -/
theorem AnalyticAt.exists_dvd_isLittleO_iterate_sub {g : 𝕜 → 𝕜} {q : ℕ} (hg : AnalyticAt 𝕜 g 0)
    (hg0 : g 0 = 0) (hq : IsPrimitiveRoot (deriv g 0) q) (hne : ¬ g^[q] =ᶠ[𝓝 0] id) :
    ∃ (n : ℕ) (a : 𝕜), n ≠ 0 ∧ a ≠ 0 ∧ q ∣ n ∧
      (fun z => g^[q] z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1) := by
  have hq0 : q ≠ 0 := by rintro rfl; exact hne .rfl
  have hiter (k : ℕ) : AnalyticAt 𝕜 g^[k] 0 := by
    induction k with
    | zero => exact analyticAt_id
    | succ k ih =>
      rw [iterate_succ]
      exact AnalyticAt.comp (by rwa [hg0]) hg
  have hd : deriv g^[q] 0 = 1 := by
    rw [(HasDerivAt.iterate 0 hg.differentiableAt.hasDerivAt hg0 q).deriv, hq.pow_eq_one]
  obtain ⟨n, a, hn, ha, hG⟩ :=
    (hiter q).exists_isLittleO_sub_add_mul_pow (iterate_fixed hg0 q) hd hne
  refine ⟨n, a, hn, ha, hq.dvd_of_pow_eq_one n ?_, hG⟩
  exact TauCeti.pow_eq_one_of_eventually_comp_eq hg.hasStrictDerivAt hg0 (hq.ne_zero hq0) ha
    hG (.of_forall fun z => Commute.iterate_self g q z)

namespace TauCeti

/-- In an integral domain, multiplication by a primitive `q`-th root of unity `l`, where `q ∣ n`,
permutes the `n` elements `v j` with `n a (v j) ^ n = b ≠ 0` in cycles of length `q`. For the
germ `z + a z ^ (n + 1) + ⋯` over `ℂ`, these are its attracting vectors for `b = -1` and its
repelling vectors for `b = 1`; so if it is the `q`-th iterate of a germ `g` with multiplier `l`,
then `g` permutes its attracting directions, and its repelling directions, in cycles of
length `q`. -/
theorem exists_perm_mul_eq_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {n q : ℕ}
    {a b l : R} (hb : b ≠ 0) (hl : IsPrimitiveRoot l q) (hqn : q ∣ n) {v : ZMod n → R}
    (hv : Injective v) (hvb : ∀ j, n * a * v j ^ n = b) :
    ∃ σ : Equiv.Perm (ZMod n), (∀ j, l * v j = v (σ j)) ∧ ∀ j, minimalPeriod σ j = q := by
  have : NeZero n := ⟨by rintro rfl; exact hb (by simpa using (hvb 0).symm)⟩
  have hna : (n : R) * a ≠ 0 := by rintro h; exact hb (by rw [← hvb 0, h, zero_mul])
  have hvn (j : ZMod n) : v j ^ n = v 0 ^ n := mul_left_cancel₀ hna (by rw [hvb, hvb])
  have hv0 (j : ZMod n) : v j ≠ 0 := by
    intro h
    exact hb (by rw [← hvb j, h, zero_pow (NeZero.ne n), mul_zero])
  classical
  -- The elements `v j` are all the `n`-th roots of `v 0 ^ n`.
  have hroots : Finset.univ.image v = (Polynomial.nthRoots n (v 0 ^ n)).toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      simpa [Polynomial.mem_nthRoots (NeZero.pos n)] using hvn j
    · rw [Finset.card_image_of_injective _ hv, Finset.card_univ, ZMod.card]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hex (j : ZMod n) : ∃ i, l * v j = v i := by
    have h : l * v j ∈ Finset.univ.image v := by
      rw [hroots, Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos n), mul_pow, hvn,
        (hl.pow_eq_one_iff_dvd n).2 hqn, one_mul]
    simpa [eq_comm] using h
  choose σ hσ using hex
  have hl0 : l ≠ 0 := hl.ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne n) hqn)
  have hσinj : Injective σ := fun i j hij =>
    hv (mul_left_cancel₀ hl0 (by rw [hσ, hσ, hij]))
  have hiter (k : ℕ) (j : ZMod n) : v (σ^[k] j) = l ^ k * v j := by
    simpa using Semiconj.iterate_right (f := v) (gb := (l * ·)) (fun j => (hσ j).symm) k j
  have hper (k : ℕ) (j : ZMod n) : IsPeriodicPt σ k j ↔ q ∣ k := by
    rw [← hl.pow_eq_one_iff_dvd, IsPeriodicPt, IsFixedPt, ← hv.eq_iff, hiter,
      mul_eq_right₀ (hv0 j)]
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj), hσ, fun j => ?_⟩
  rw [Equiv.coe_ofBijective]
  exact Nat.dvd_antisymm (isPeriodicPt_iff_minimalPeriod_dvd.1 ((hper q j).2 dvd_rfl))
    ((hper _ j).1 (isPeriodicPt_minimalPeriod σ j))

end TauCeti

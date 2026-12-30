/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Enlargement
public import TauCeti.Probability.Distributions.CohenLenstra.Moments

import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import TauCeti.Probability.Distributions.CohenLenstra.Uniqueness
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Convergence of moments implies convergence to the Cohen–Lenstra distribution

Fix a prime `p` and `u ≥ 0`, with `(p, u) ≠ (2, 0)`. If the surjection moments of measures `ν_i` on
the isomorphism classes of finite abelian `p`-groups converge to those of the Cohen–Lenstra
distribution, `⟨Sur(-, A)⟩_{ν_i} → |A| ^ (-u)` for every `A`, then `ν_i(A) → μ_{p,u}(A)` for every
`A`. For odd `p` and `u = 0` this is the theorem of Ellenberg, Venkatesh and Westerland that turns
the computation of the average number of surjections from class groups onto each `A` into the
Cohen–Lenstra distribution.

The converse fails, because the function `X ↦ |Sur(X, A)|` is unbounded. Moving a mass `p ^ (-n)`
of `μ_{p,u}` to the elementary abelian group of rank `n`, which has `p ^ n - 1` surjections onto
`ℤ/p`, changes the `ℤ/p`-moment by almost one and the law by almost nothing.

## Proof

The measures form a compact space for pointwise convergence, so it suffices to identify the limit
points. A limit point `ν` has moments at most `|A| ^ (-u)` by Fatou's lemma, and they are equal if
no part of the moments escapes to large groups. This is the content of the tail bound
`TauCeti.Probability.surjectionMoment_le_sum_add`: a group `X` of order at least `p ^ s |A|` has
at least `p ^ s / 2` times as many surjections onto the `s`-enlargements of `A` as onto `A`, so
such `X` contribute at most `2 p ^ (-s) ∑_B ⟨Sur(-, B)⟩` to the `A`-moment, the sum over the
`s`-enlargements `B` of `A`. There are at most as many `B` as partitions of `log_p |A| + s`, and
their moments are close to `|B| ^ (-u) ≤ 1`. Partition numbers grow subexponentially, so the bound
tends to zero as `s → ∞`. Now `ν` has the moments of `μ_{p,u}`, and
`TauCeti.Probability.eq_cohenLenstraWeight_of_surjectionMoment_eq` gives `ν = μ_{p,u}`.

The tail bound holds for all `p` and `u`. The case `(p, u) = (2, 0)` is excluded only because the
uniqueness theorem used in the last step excludes it. The first part of the argument is therefore
stated separately, for general limiting moments, as
`TauCeti.Probability.tendsto_of_tendsto_surjectionMoment`: if the limiting moments do not grow too
fast and determine a measure, then convergence of moments implies convergence to that measure.

## Main results

* `TauCeti.Probability.surjectionMoment_le_sum_add`: the contribution of large groups to a moment
  is bounded by the moments at enlargements.
* `TauCeti.Probability.surjectionMoment_eq_of_tendsto`: a pointwise limit of measures whose
  moments converge has the limiting moments, if these do not grow too fast along enlargements.
* `TauCeti.Probability.tendsto_cohenLenstraWeight_of_tendsto_surjectionMoment`: **convergence of
  moments implies convergence to the Cohen–Lenstra distribution**.
* `TauCeti.Probability.exists_finset_forall_mem_Icc_cohenLenstraWeight`: finitely many moments,
  known approximately, control finitely many masses.
* `TauCeti.Probability.exists_tendsto_cohenLenstraPMF_tendsto_surjectionMoment`: the converse
  fails; there are laws converging to `μ_{p,u}` in total variation whose `ℤ/p`-moments converge
  to `p ^ (-u) + 1` instead of `p ^ (-u)`.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), Proposition 8.3,
  Lemma 8.4 and §8.5.
-/

public section

noncomputable section

open Filter

open scoped ENNReal Topology

open TauCeti.FinAbPGroupClass

namespace TauCeti.Probability

variable {p u : ℕ}

/-! ### The tail of a moment -/

/-- **The tail of a surjection moment.** For every `s`, the classes of order at least `p ^ s |A|`
contribute at most `2 p ^ (-s) ∑_B ⟨Sur(-, B)⟩_ν` to the `A`-moment of `ν`, where `B` runs
over the `s`-enlargements of `A`. The first sum is over the classes of order less than
`p ^ s |A|`. -/
theorem surjectionMoment_le_sum_add (hp : p.Prime) (ν : FinAbPGroupClass → ℝ≥0∞)
    (A : FinAbPGroupClass) (s : ℕ) :
    surjectionMoment p ν A ≤
      ∑ X ∈ (Finset.range (A.1 + s)).sigma fun n ↦ (Finset.univ : Finset n.Partition),
          ν X * surjCard (toGroup p X) (toGroup p A) +
        2 * (((p : ℝ≥0∞) ^ s)⁻¹ * ∑ B ∈ enlargements s A, surjectionMoment p ν B) := by
  classical
  set F : Finset FinAbPGroupClass :=
    (Finset.range (A.1 + s)).sigma fun n ↦ (Finset.univ : Finset n.Partition)
  have hp₀ : (p : ℝ≥0∞) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hp₁ : (p : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hF (X : FinAbPGroupClass) : X ∈ F ↔ X.1 < A.1 + s := by simp [F]
  have htail : (p : ℝ≥0∞) ^ s *
      ∑' X : ↥(F : Set FinAbPGroupClass)ᶜ, ν X * surjCard (toGroup p X) (toGroup p A) ≤
        2 * ∑ B ∈ enlargements s A, surjectionMoment p ν B := by
    simp only [surjectionMoment_def]
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum fun X ↦ ?_).trans (tsum_comp_le_tsum_of_injective
      Subtype.val_injective fun X ↦ 2 * ∑ B ∈ enlargements s A,
        ν X * (surjCard (toGroup p X) (toGroup p B) : ℝ≥0∞))
    have hX : A.1 + s ≤ X.val.1 := not_lt.1 ((hF X).not.1 (Finset.mem_coe.not.1 X.property))
    rw [← Finset.mul_sum, mul_left_comm, mul_left_comm 2]
    gcongr _ * ?_
    exact_mod_cast pow_mul_surjCard_le_two_mul_sum_enlargements hp hX
  rw [surjectionMoment_def, ← sum_add_tsum_compl F]
  gcongr
  rwa [mul_left_comm, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hp₀) (.inl hp₁),
    mul_comm]

/-! ### Limits of measures with convergent moments -/

variable {ι : Type*} {l : Filter ι}

/-- **Moments pass to pointwise limits.** Let the measures `ν_i` converge pointwise to `ν'`, and
their moments to `M(A)` in `[0, ∞]`. If `p ^ (-s) ∑_B M(B) → 0` as `s → ∞`, where `B` runs over
the `s`-enlargements of `A`, then `M(A)` is the `A`-moment of `ν'`. -/
theorem surjectionMoment_eq_of_tendsto [l.NeBot] (hp : p.Prime)
    {ν : ι → FinAbPGroupClass → ℝ≥0∞} {ν' M : FinAbPGroupClass → ℝ≥0∞}
    (hν : ∀ X, Tendsto (fun i ↦ ν i X) l (𝓝 (ν' X)))
    (hM : ∀ A, Tendsto (fun i ↦ surjectionMoment p (ν i) A) l (𝓝 (M A)))
    (A : FinAbPGroupClass)
    (hA : Tendsto (fun s ↦ ((p : ℝ≥0∞) ^ s)⁻¹ * ∑ B ∈ enlargements s A, M B) atTop (𝓝 0)) :
    surjectionMoment p ν' A = M A := by
  have hsum (F : Finset FinAbPGroupClass) :
      Tendsto (fun i ↦ ∑ X ∈ F, ν i X * surjCard (toGroup p X) (toGroup p A)) l
        (𝓝 (∑ X ∈ F, ν' X * surjCard (toGroup p X) (toGroup p A))) :=
    tendsto_finsetSum _ fun X _ ↦
      ENNReal.Tendsto.mul_const (hν X) (.inr (ENNReal.natCast_ne_top _))
  apply le_antisymm
  · -- Each finite partial sum of the moment of `ν'` is the limit of those of the `ν i`.
    rw [surjectionMoment_def]
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦
      le_of_tendsto_of_tendsto' (hsum F) (hM A) fun i ↦ ?_
    rw [surjectionMoment_def]
    exact sum_le_tsum F
  · -- The part of the moments of the `ν i` outside a finite set is uniformly small.
    have h (s : ℕ) : M A ≤ surjectionMoment p ν' A +
        2 * (((p : ℝ≥0∞) ^ s)⁻¹ * ∑ B ∈ enlargements s A, M B) := by
      have hc : ((p : ℝ≥0∞) ^ s)⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))
      refine (le_of_tendsto_of_tendsto' (hM A) ((hsum _).add (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun B _ ↦ hM B) (.inr hc))
          (.inr ENNReal.ofNat_ne_top))) fun i ↦ surjectionMoment_le_sum_add hp (ν i) A s).trans ?_
      gcongr
      rw [surjectionMoment_def]
      exact sum_le_tsum _
    have hlim := (tendsto_const_nhds (x := surjectionMoment p ν' A)).add
      (ENNReal.Tendsto.const_mul (a := 2) hA (.inr ENNReal.ofNat_ne_top))
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim h

/-- **Convergence of moments implies convergence of measures**, when the limiting moments grow
slowly and determine a measure. Let the moments of the measures `ν_i` converge to `M(A)` for
every `A`, with `p ^ (-s) ∑_B M(B) → 0` as `s → ∞`, where `B` runs over the `s`-enlargements of
`A`. If `ν'` is the only measure with the moments `M`, then `ν_i → ν'` pointwise. -/
theorem tendsto_of_tendsto_surjectionMoment (hp : p.Prime) {ν : ι → FinAbPGroupClass → ℝ≥0∞}
    {ν' M : FinAbPGroupClass → ℝ≥0∞}
    (hM : ∀ A, Tendsto (fun i ↦ surjectionMoment p (ν i) A) l (𝓝 (M A)))
    (hgrowth : ∀ A, Tendsto (fun s ↦ ((p : ℝ≥0∞) ^ s)⁻¹ * ∑ B ∈ enlargements s A, M B) atTop
      (𝓝 0))
    (hunique : ∀ ρ : FinAbPGroupClass → ℝ≥0∞, (∀ A, surjectionMoment p ρ A = M A) → ρ = ν')
    (X : FinAbPGroupClass) : Tendsto (fun i ↦ ν i X) l (𝓝 (ν' X)) := by
  -- By compactness, `ν` converges pointwise along every ultrafilter; identify the limit.
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg ↦ ?_
  have hlim : Tendsto ν g (𝓝 (g.map ν).lim) := (g.map ν).le_nhds_lim
  rw [tendsto_pi_nhds] at hlim
  exact hunique _ (fun A ↦ surjectionMoment_eq_of_tendsto hp hlim
    (fun B ↦ (hM B).mono_left hg) A (hgrowth A)) ▸ hlim X

/-- The moments `|B| ^ (-u)` of the Cohen–Lenstra distribution grow slowly enough along
enlargements for `surjectionMoment_eq_of_tendsto`, for all `p` and `u`. -/
theorem tendsto_inv_pow_mul_sum_enlargements_inv_natCard_pow (hp : p.Prime) (u : ℕ)
    (A : FinAbPGroupClass) :
    Tendsto (fun s ↦ ((p : ℝ≥0∞) ^ s)⁻¹ *
      ∑ B ∈ enlargements s A, (Nat.card (toGroup p B) : ℝ≥0∞)⁻¹ ^ u) atTop (𝓝 0) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hx : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.2 hp₀)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := ENNReal.tendsto_ofReal (tendsto_card_partition_add_mul_pow hx A.1)
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun s ↦ ?_
  -- Each of the moments is at most one, so their sum is at most the number of partitions.
  have hB (B) (_ : B ∈ enlargements s A) : (Nat.card (toGroup p B) : ℝ≥0∞)⁻¹ ^ u ≤ 1 :=
    pow_le_one (ENNReal.inv_le_one.2 (by exact_mod_cast Nat.card_pos)) u
  have hsum : ∑ B ∈ enlargements s A, (Nat.card (toGroup p B) : ℝ≥0∞)⁻¹ ^ u ≤
      Fintype.card (s + A.1).Partition := by
    refine (Finset.sum_le_card_nsmul _ _ _ hB).trans ?_
    rw [nsmul_one, Nat.add_comm s]
    exact_mod_cast card_enlargements_le s A
  calc _ ≤ ((p : ℝ≥0∞) ^ s)⁻¹ * Fintype.card (s + A.1).Partition := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (inv_nonneg.2 hp₀.le), ENNReal.ofReal_inv_of_pos hp₀,
        ENNReal.ofReal_natCast, ENNReal.inv_pow, mul_comm]

/-- **Convergence of moments implies convergence to the Cohen–Lenstra distribution.** Let `p` be a
prime and `u ≥ 0` with `(p, u) ≠ (2, 0)`. If the surjection moments of measures `ν_i` on the
isomorphism classes of finite abelian `p`-groups satisfy `⟨Sur(-, A)⟩_{ν_i} → |A| ^ (-u)` for
every `A`, then `ν_i(A) → μ_{p,u}(A)` for every `A`. For odd `p` and `u = 0`: if every moment
tends to one, the measures converge to `μ_{p,0}`. -/
theorem tendsto_cohenLenstraWeight_of_tendsto_surjectionMoment (hp : p.Prime)
    (hpu : p ≠ 2 ∨ u ≠ 0) {ν : ι → FinAbPGroupClass → ℝ≥0∞}
    (hν : ∀ A, Tendsto (fun i ↦ surjectionMoment p (ν i) A) l
      (𝓝 ((Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u))) (A : FinAbPGroupClass) :
    Tendsto (fun i ↦ ν i A) l (𝓝 (cohenLenstraWeight p u A)) :=
  tendsto_of_tendsto_surjectionMoment hp hν
    (tendsto_inv_pow_mul_sum_enlargements_inv_natCard_pow hp u)
    (fun _ ↦ eq_cohenLenstraWeight_of_surjectionMoment_eq hp hpu) A

/-- **Finitely many moments control finitely many masses.** Let `p` be a prime and `u ≥ 0` with
`(p, u) ≠ (2, 0)`. For a finite set `L` of classes and `ε > 0` there are a finite set `L'` of
classes and `δ > 0` such that every measure whose `A`-moment is within `δ` of `|A| ^ (-u)` for all
`A ∈ L'` has mass within `ε` of `μ_{p,u}(A)` at every `A ∈ L`. -/
theorem exists_finset_forall_mem_Icc_cohenLenstraWeight (hp : p.Prime) (hpu : p ≠ 2 ∨ u ≠ 0)
    (L : Finset FinAbPGroupClass) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (L' : Finset FinAbPGroupClass) (δ : ℝ≥0∞), 0 < δ ∧ ∀ ν : FinAbPGroupClass → ℝ≥0∞,
      (∀ A ∈ L', surjectionMoment p ν A ∈ Set.Icc ((Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u - δ)
        ((Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u + δ)) →
      ∀ A ∈ L, ν A ∈ Set.Icc (cohenLenstraWeight p u A - ε) (cohenLenstraWeight p u A + ε) := by
  by_contra! h
  -- Otherwise there is a counterexample `ν (L', δ)` for all `L'` and `δ`. Let `L'` grow and
  -- `δ → 0`.
  choose! ν hν hν' using h
  have hlim (A) : Tendsto (fun i : Finset FinAbPGroupClass × ℝ≥0∞ ↦ ν i.1 i.2 A)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 (cohenLenstraWeight p u A)) := by
    refine tendsto_cohenLenstraWeight_of_tendsto_surjectionMoment hp hpu (fun B ↦ ?_) A
    have hB : (Nat.card (toGroup p B) : ℝ≥0∞)⁻¹ ^ u ≠ ∞ := by
      have : NeZero p := ⟨hp.ne_zero⟩
      exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
    refine (ENNReal.tendsto_nhds hB).2 fun η hη ↦ ?_
    filter_upwards [(eventually_ge_atTop {B}).prod_mk (Ioc_mem_nhdsGT hη)] with i ⟨hi, hi₀, hiη⟩
    have := hν i.1 i.2 hi₀ B (hi (Finset.mem_singleton_self B))
    exact ⟨(tsub_le_tsub_left hiη _).trans this.1, this.2.trans (by gcongr)⟩
  have hev : ∀ᶠ i : Finset FinAbPGroupClass × ℝ≥0∞ in atTop ×ˢ 𝓝[>] 0, ∀ A ∈ L,
      ν i.1 i.2 A ∈ Set.Icc (cohenLenstraWeight p u A - ε) (cohenLenstraWeight p u A + ε) :=
    (Finset.eventually_all L).2 fun A _ ↦
      (ENNReal.tendsto_nhds (by rw [cohenLenstraWeight_def]; exact ENNReal.ofReal_ne_top)).1
        (hlim A) ε hε
  obtain ⟨i, hi, hi₀⟩ := (hev.and (tendsto_snd.eventually self_mem_nhdsWithin)).exists
  obtain ⟨A, hA, hiA⟩ := hν' i.1 i.2 hi₀
  exact hiA (hi A hA)

/-! ### The converse fails -/

/-- Moving a mass `c` from `μ` to `δ` changes `μ` by at most `2 c` in the `ℓ¹` distance. -/
private theorem tsum_abs_toReal_sub_le_of_eq_add {α : Type*} {μ δ ν : PMF α} {c : ℝ≥0∞}
    (hc : c ≤ 1) (hν : ⇑ν = (1 - c) • ⇑μ + c • ⇑δ) :
    ∑' a, |(ν a).toReal - (μ a).toReal| ≤ c.toReal * 2 := by
  rw [← ENNReal.toReal_tsum_sub_add_sub ν.apply_ne_top μ.apply_ne_top, ← ENNReal.toReal_ofNat,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hc)
    ENNReal.ofNat_ne_top) ?_
  calc ∑' a, (ν a - μ a + (μ a - ν a)) ≤ ∑' a, (c * δ a + c * μ a) := by
        refine tsum_le_tsum fun a ↦ add_le_add (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
        · rw [hν]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          gcongr
          exact mul_le_of_le_one_left' tsub_le_self
        · calc μ a = (1 - c) * μ a + c * μ a := by
                rw [← add_mul, tsub_add_cancel_of_le hc, one_mul]
            _ ≤ ν a + c * μ a := by
              rw [hν]
              exact add_le_add_left le_self_add _
    _ = c * 2 := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe, PMF.tsum_coe,
          mul_one, mul_two]

/-- **Convergence in distribution does not imply convergence of moments.** For every prime `p` and
`u ≥ 0` there are laws `ν_n` on the isomorphism classes of finite abelian `p`-groups which
converge to the Cohen–Lenstra distribution `μ_{p,u}` in total variation, hence at every class,
although their `ℤ/p`-moments converge to `p ^ (-u) + 1`, not to the `ℤ/p`-moment `p ^ (-u)` of
`μ_{p,u}`. One can take `ν_n = (1 - p ^ (-n)) μ_{p,u} + p ^ (-n) δ_n`, with `δ_n` the Dirac mass
at `(ℤ/p) ^ n`. -/
theorem exists_tendsto_cohenLenstraPMF_tendsto_surjectionMoment (hp : p.Prime) (u : ℕ) :
    ∃ ν : ℕ → PMF FinAbPGroupClass,
      Tendsto (fun n ↦ ∑' A, |(ν n A).toReal - (cohenLenstraPMF hp u A).toReal|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ surjectionMoment p (ν n) (columnClass 1)) atTop
        (𝓝 ((p : ℝ≥0∞)⁻¹ ^ u + 1)) := by
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  set μ := cohenLenstraPMF hp u
  let δ (n : ℕ) : PMF FinAbPGroupClass := PMF.pure (columnClass n)
  let c (n : ℕ) : ℝ≥0∞ := (p : ℝ≥0∞)⁻¹ ^ n
  have hc (n : ℕ) : c n ≤ 1 := pow_le_one (ENNReal.inv_le_one.2 (by exact_mod_cast hp.one_le)) n
  have hclim : Tendsto c atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 (by exact_mod_cast hp.one_lt))
  have hsum (n : ℕ) : HasSum ((1 - c n) • ⇑μ + c n • ⇑(δ n)) 1 := by
    rw [CompleteLattice.summable.hasSum_iff]
    simp [tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, tsub_add_cancel_of_le (hc n)]
  let ν (n : ℕ) : PMF FinAbPGroupClass := ⟨_, hsum n⟩
  have hν (n : ℕ) : ⇑(ν n) = (1 - c n) • ⇑μ + c n • ⇑(δ n) := rfl
  refine ⟨ν, ?_, ?_⟩
  · refine squeeze_zero (fun n ↦ tsum_nonneg fun A ↦ abs_nonneg _)
      (fun n ↦ tsum_abs_toReal_sub_le_of_eq_add (hc n) (hν n)) ?_
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hclim).mul_const 2
  · -- The moment is `(1 - c n) (p ^ (-u) + 1)`, since `c n (p ^ n - 1) = 1 - c n`.
    have hμ : ⇑μ = cohenLenstraWeight p u := funext (cohenLenstraPMF_apply hp u)
    have h (n : ℕ) : surjectionMoment p (ν n) (columnClass 1) =
        (1 - c n) * ((p : ℝ≥0∞)⁻¹ ^ u + 1) := by
      have hn : c n * (p : ℝ≥0∞) ^ n = 1 := by
        rw [← mul_pow, ENNReal.inv_mul_cancel hp₀ (ENNReal.natCast_ne_top p), one_pow]
      rw [hν, surjectionMoment_add, surjectionMoment_smul, surjectionMoment_smul, hμ,
        surjectionMoment_cohenLenstraWeight hp, surjectionMoment_pure,
        surjCard_toGroup_columnClass hp, card_toGroup, mul_add]
      congr 1
      · simp
      · simp only [Multiset.card_replicate, snd_columnClass, TauCeti.Nat.Partition.ones_parts,
          fst_columnClass, Finset.prod_range_one, pow_zero, ENNReal.natCast_sub, Nat.cast_pow,
          Nat.cast_one]
        rw [ENNReal.mul_sub fun _ _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hc n), hn, mul_one,
          mul_one]
    simp only [h]
    simpa using ENNReal.Tendsto.mul_const (b := (p : ℝ≥0∞)⁻¹ ^ u + 1)
      (ENNReal.Tendsto.sub tendsto_const_nhds hclim (.inl ENNReal.one_ne_top)) (.inl (by simp))

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Gap
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Annulus
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.DyadicPartition
import TauCeti.MeasureTheory.Function.Holder

/-!
# Bony's decomposition of the product, for an arbitrary dyadic partition

Let `α < 0 < α + β`, `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`. Their product
(`TauCeti.BesovSpace.smulL`) is defined with the Littlewood–Paley partition of the bump function `φ`
that defines the Besov spaces. Here we compute it with an arbitrary smooth dyadic partition `ψ`
(`TauCeti.IsDyadicPartition`), such as that of an arbitrary smooth cutoff function. Write
`S_m = ∑_{k < m} ψₖ(D)`.

* `TauCeti.BesovSpace.tendsto_dyadicLowPass_smul_dyadicLowPass`: `S_m u · S_n v → u v` in the
  tempered distributions as `m, n → ∞`. This rests on the convergence of `S_m u` to `u` in every
  space `B^{s'}_{p,∞}` below the regularity of `u`
  (`TauCeti.BesovSpace.exists_toDistr_eq_dyadicLowPass_and_norm_sub_le`).
* `TauCeti.BesovSpace.dyadicLowPass_smul_dyadicLowPass`: the splitting of `S_M u · S_{M+N} v` into
  partial sums of the two paraproducts and of the resonant part with gap `N`.
* `TauCeti.BesovSpace.toDistr_smulL_eq_add_of_hasSum`: `u v = T_u v + T_v u + R(u, v)` if the
  three series converge.
* `TauCeti.BesovSpace.exists_hasSum_and_toDistr_smulL_eq_add`: if `ψ` has dyadic gap `N`, the three
  series do converge, to elements of `B^{α+β}_{r,q₁}`, `B^α_{r,q₁}` and `B^{α+β}_{r,q₁}` of norm
  `O(‖u‖ ‖v‖)`. For the partition of a cutoff function equal to `1` on the unit ball and to `0`
  outside the ball of radius `2`, this applies with the customary gap `N = 1`
  (`TauCeti.isDyadicGap_telescope`).

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Section 2.8.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ : ℕ → E → ℝ}

namespace TauCeti.BesovSpace

/-- **The low-frequency cut-offs of a dyadic partition converge in the Besov scale.** Let `ψ` be a
smooth dyadic partition and `s' < s`. There is `C ≥ 0`, depending only on `ψ`, `φ`, `s` and `s'`,
such that, for `u ∈ B^s_{p,q}`, the cut-off `∑_{k < m} ψₖ(D) u` is an element of `B^{s'}_{p,∞}` at
distance at most `C 2^{-(s - s') m} ‖u‖` from `u`. -/
theorem exists_toDistr_eq_dyadicLowPass_and_norm_sub_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) {s s' : ℝ} (hs : s' < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q)
      (m : ℕ), ∃ y : BesovSpace F φ s' p ∞,
        y.toDistr = (dyadicLowPass hψ.toIsDyadicFamily m u : 𝓢'(E, F)) ∧
        ‖y - inclusionOfLT F φ p q ∞ hs u‖ ≤ C * (2 ^ (s' - s)) ^ m * ‖u‖ := by
  obtain ⟨L, hL⟩ := hψ.toIsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero
    (F := F) φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
  obtain ⟨C, hC, hsum⟩ :=
    exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero (F := F) φ s' L
  obtain ⟨K, _, hKu⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := F) hψ φ s
  refine ⟨C * K, by positivity, fun {p q} _ _ u m ↦ ?_⟩
  set ρ : ℝ := 2 ^ (s' - s)
  have _ : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  -- The blocks of index at least `m` add up to `u - ∑_{k < m} ψₖ(D) u`, and are small in `B^{s'}`.
  let c : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun _ ↦ ρ ^ m * (K * ‖u‖), memℓp_infty
    ⟨‖ρ ^ m * (K * ‖u‖)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  have hc : ‖c‖ ≤ ρ ^ m * (K * ‖u‖) := lp.norm_le_of_forall_le (by positivity) fun _ ↦
    (Real.norm_of_nonneg (by positivity : 0 ≤ ρ ^ m * (K * ‖u‖))).le
  obtain ⟨v, hv, hvn⟩ := hsum (q := ∞)
    (fun j ↦ if j < m then 0 else dyadicBlock hψ.toIsDyadicFamily j u) c (fun j k hjk ↦ by
      split_ifs with hj
      · simp
      · rw [coe_dyadicBlock, littlewoodPaleyBlock_apply]
        exact hL j k hjk _) fun j ↦ by
      change _ ≤ ρ ^ m * (K * ‖u‖)
      split_ifs with hj
      · rw [norm_zero, mul_zero]
        positivity
      · have h1 : 2 ^ (s * j) * ‖dyadicBlock hψ.toIsDyadicFamily j u‖ ≤ K * ‖u‖ := by
          rw [← norm_weightedDyadicBlocks_apply]
          exact (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ j).trans (hKu u).1
        calc 2 ^ (s' * j) * ‖dyadicBlock hψ.toIsDyadicFamily j u‖
            = ρ ^ j * (2 ^ (s * j) * ‖dyadicBlock hψ.toIsDyadicFamily j u‖) := by
              rw [← mul_assoc, ← Real.rpow_natCast ρ, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_add two_pos]
              ring_nf
          _ ≤ ρ ^ m * (K * ‖u‖) := mul_le_mul
              (pow_le_pow_of_le_one (by positivity) hρ1 (not_lt.1 hj)) h1 (by positivity)
              (by positivity)
  refine ⟨inclusionOfLT F φ p q ∞ hs u - v, ?_, ?_⟩
  · have h1 := (hψ.hasSum_fourierMultiplierCLM u.toDistr).sub hv
    rw [toDistr_sub, toDistr_inclusionOfLT, coe_dyadicLowPass]
    rw [h1.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range m) fun j hj ↦ ?_)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Finset.mem_range.1 hj), Lp.toTemperedDistribution_zero, sub_zero]
    · rw [ite_eq_right (fun h ↦ hj (Finset.mem_range.2 h)), coe_dyadicBlock, sub_self]
  · rw [sub_sub_cancel_left, norm_neg]
    calc ‖v‖ ≤ C * ‖c‖ := hvn
      _ ≤ C * (ρ ^ m * (K * ‖u‖)) := by gcongr
      _ = C * K * ρ ^ m * ‖u‖ := by ring

/-- **Convergence of the low-frequency cut-offs of a dyadic partition.** For `s' < s` and
`u ∈ B^s_{p,q}`, the cut-offs `∑_{k < m} ψₖ(D) u` of a smooth dyadic partition `ψ` are elements of
`B^{s'}_{p,∞}` that converge to `u` in norm. -/
private theorem exists_toDistr_eq_dyadicLowPass_and_tendsto (hψ : IsDyadicPartition ψ)
    {φ : ContDiffBump (0 : E)} {s s' : ℝ} (hs : s' < s) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) :
    ∃ y : ℕ → BesovSpace F φ s' p ∞,
      (∀ m, (y m).toDistr = (dyadicLowPass hψ.toIsDyadicFamily m u : 𝓢'(E, F))) ∧
      Tendsto y atTop (𝓝 (inclusionOfLT F φ p q ∞ hs u)) := by
  obtain ⟨C, -, hC⟩ := exists_toDistr_eq_dyadicLowPass_and_norm_sub_le (F := F) hψ φ hs
  choose y hy hyn using hC u
  refine ⟨y, hy, tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hyn ?_⟩
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : s' - s < 0))).const_mul
      C).mul_const ‖u‖

/-- The cut-offs `S_n` of the bump function `φ` fix an element of a Besov space which is a
low-frequency cut-off of a dyadic partition, for `n` large. -/
private theorem eventually_lowPass_eq_dyadicLowPass (hψ : IsDyadicFamily ψ)
    {φ : ContDiffBump (0 : E)} {s s' : ℝ} {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) (m : ℕ) {y : BesovSpace F φ s' p q'}
    (hy : y.toDistr = (dyadicLowPass hψ m u : 𝓢'(E, F))) :
    ∀ᶠ n in atTop, y.lowPass n = dyadicLowPass hψ m u := by
  obtain ⟨L, hL⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
    |>.exists_fourierMultiplierCLM_sum_range_eq (F := F) hψ
  filter_upwards [eventually_ge_atTop (m + L)] with n hn
  refine Lp.toTemperedDistribution_injective <|
    ((y.coe_lowPass n).trans ?_).trans (coe_dyadicLowPass hψ m u).symm
  rw [hy, coe_dyadicLowPass, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simpa only [littlewoodPaleyLowPass_apply, littlewoodPaleyBlock_apply] using
    (hL k n (by omega) u.toDistr).2

variable {φ : ContDiffBump (0 : E)} {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)]
  [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r]

/-- **The product does not depend on the dyadic partition.** Let `α < 0 < α + β`,
`u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`. For every smooth dyadic partition `ψ`, the products
`S_m u · S_n v` of the cut-offs `S_m = ∑_{k < m} ψₖ(D)` converge to `u v` in the tempered
distributions as `m, n → ∞`. -/
theorem tendsto_dyadicLowPass_smul_dyadicLowPass (hψ : IsDyadicPartition ψ) (hα : α < 0)
    (hαβ : 0 < α + β) (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    Tendsto (fun x : ℕ × ℕ ↦ ((dyadicLowPass hψ.toIsDyadicFamily x.1 u •
      dyadicLowPass hψ.toIsDyadicFamily x.2 v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      atTop (𝓝 (smulL r hα hαβ u v).toDistr) := by
  -- Give up a little smoothness, so that the cut-offs converge in norm.
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (α + β) / 4 := ⟨_, rfl⟩
  have hα' : α - δ < 0 := by linarith
  have hαβ' : 0 < α - δ + (β - δ) := by linarith
  have hαδ : α - δ < α := by linarith
  have hβδ : β - δ < β := by linarith
  obtain ⟨y, hy, hyu⟩ := exists_toDistr_eq_dyadicLowPass_and_tendsto hψ hαδ u
  obtain ⟨z, hz, hzv⟩ := exists_toDistr_eq_dyadicLowPass_and_tendsto hψ hβδ v
  have hB := ((toDistrCLM F φ (α - δ) r ∞).continuous.comp
    (smulL (F := F) (φ := φ) (p₁ := p₁) (p₂ := p₂) (q₁ := ∞) (q₂ := ∞) r hα'
      hαβ').continuous₂).tendsto (inclusionOfLT ℂ φ p₁ q₁ ∞ hαδ u, inclusionOfLT F φ p₂ q₂ ∞ hβδ v)
  have h := hB.comp ((hyu.comp tendsto_fst).prodMk_nhds (hzv.comp tendsto_snd))
  rw [prod_atTop_atTop_eq] at h
  have hprod : (smulL r hα' hαβ' (inclusionOfLT ℂ φ p₁ q₁ ∞ hαδ u)
      (inclusionOfLT F φ p₂ q₂ ∞ hβδ v)).toDistr = (smulL r hα hαβ u v).toDistr := by
    refine tendsto_nhds_unique (tendsto_lowPass_smul_lowPass hα' hαβ' _ _)
      ((tendsto_lowPass_smul_lowPass hα hαβ u v).congr fun M ↦ ?_)
    rw [lowPass_eq_of_toDistr_eq (toDistr_inclusionOfLT hαδ u),
      lowPass_eq_of_toDistr_eq (toDistr_inclusionOfLT hβδ v)]
  simp only [Function.comp_def, Function.uncurry_apply_pair, toDistrCLM_apply, hprod] at h
  refine h.congr fun x ↦ tendsto_nhds_unique
    (tendsto_lowPass_smul_lowPass hα' hαβ' (y x.1) (z x.2)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_lowPass_eq_dyadicLowPass _ u x.1 (hy x.1),
    eventually_lowPass_eq_dyadicLowPass _ v x.2 (hz x.2)] with n h₁ h₂
  rw [h₁, h₂]

omit [Fact (1 ≤ r)] in
/-- **Bony's decomposition of a product of cut-offs, for an arbitrary dyadic family.** The product
`S_M u · S_{M+N} v = ∑_{j < M, k < M + N} ψⱼ(D) u · ψₖ(D) v` is the sum of the parts with
`j + N < k`, with `k + N < j` and with `|j - k| ≤ N`, which are partial sums of the paraproducts and
of the resonant part. -/
theorem dyadicLowPass_smul_dyadicLowPass (hψ : IsDyadicFamily ψ) (N M : ℕ)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    (dyadicLowPass hψ M u • dyadicLowPass hψ (M + N) v : Lp F r (volume : Measure E)) =
      ∑ k ∈ Finset.range (M + N), dyadicLowPass hψ (k - N) u • dyadicBlock hψ k v +
        ∑ j ∈ Finset.range M, dyadicBlock hψ j u • dyadicLowPass hψ (j - N) v +
        ∑ j ∈ Finset.range M, dyadicBlock hψ j u •
          ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ k v := by
  have hswap : ∑ k ∈ Finset.range (M + N), ∑ j ∈ Finset.range (k - N),
      (dyadicBlock hψ j u • dyadicBlock hψ k v : Lp F r (volume : Measure E)) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Ico (j + N + 1) (M + N),
        dyadicBlock hψ j u • dyadicBlock hψ k v :=
    Finset.sum_comm' fun k j ↦ by simp only [Finset.mem_range, Finset.mem_Ico]; omega
  have hprod : (dyadicLowPass hψ M u • dyadicLowPass hψ (M + N) v : Lp F r (volume : Measure E)) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (M + N),
        dyadicBlock hψ j u • dyadicBlock hψ k v := by
    simp only [dyadicLowPass_apply, Lp.sum_smul, Lp.smul_sum]
    exact Finset.sum_comm
  rw [hprod]
  simp only [dyadicLowPass_apply, Lp.sum_smul, Lp.smul_sum]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hIcc : Finset.Icc (j - N) (j + N) = Finset.Ico (j - N) (j + N + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (j + N + 1)) (by omega : _ ≤ M + N),
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (j - N)) (by omega : _ ≤ j + N + 1)]
  abel

/-- **Bony's decomposition, for an arbitrary dyadic partition.** Let `α < 0 < α + β`,
`u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, and let `ψ` be a smooth dyadic partition and `N` a natural
number. If the paraproducts `T_u v = ∑ⱼ S_{j-N} u · ψⱼ(D) v` and `T_v u = ∑ⱼ ψⱼ(D) u · S_{j-N} v`
and the resonant part `R(u, v) = ∑ⱼ ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v` converge in the tempered
distributions, then `u v = T_u v + T_v u + R(u, v)`. -/
theorem toDistr_smulL_eq_add_of_hasSum (hψ : IsDyadicPartition ψ) (N : ℕ) (hα : α < 0)
    (hαβ : 0 < α + β) (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂)
    {T₁ T₂ T₃ : 𝓢'(E, F)}
    (h₁ : HasSum (fun j ↦ ((dyadicLowPass hψ.toIsDyadicFamily (j - N) u •
      dyadicBlock hψ.toIsDyadicFamily j v : Lp F r (volume : Measure E)) : 𝓢'(E, F))) T₁)
    (h₂ : HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
      dyadicLowPass hψ.toIsDyadicFamily (j - N) v : Lp F r (volume : Measure E)) : 𝓢'(E, F))) T₂)
    (h₃ : HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
      ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ.toIsDyadicFamily k v :
        Lp F r (volume : Measure E)) : 𝓢'(E, F))) T₃) :
    (smulL r hα hαβ u v).toDistr = T₁ + T₂ + T₃ := by
  have hlim := (tendsto_dyadicLowPass_smul_dyadicLowPass (r := r) hψ hα hαβ u v).comp
    (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_id.prodMk (tendsto_add_atTop_nat N))
  refine tendsto_nhds_unique hlim (((h₁.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)).add
    h₂.tendsto_sum_nat).add h₃.tendsto_sum_nat |>.congr fun M ↦ ?_)
  simp only [Function.comp_apply, id_eq]
  rw [dyadicLowPass_smul_dyadicLowPass hψ.toIsDyadicFamily N M u v]
  simp only [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum]

/-- **Bony's decomposition with estimates, for an arbitrary dyadic partition** (Bahouri–Chemin–
Danchin, Section 2.8.1). Let the smooth dyadic partition `ψ` have dyadic gap `N`, and let
`α < 0 < α + β`. There is `C ≥ 0`, depending only on `ψ`, `N`, `φ`, `α` and `β`, with the following
property. For `1/r = 1/p₁ + 1/p₂`, the product of `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}` is
`u v = T_u v + T_v u + R(u, v)`, where `T_u v` and `R(u, v)` lie in `B^{α+β}_{r,q₁}` and `T_v u` in
`B^α_{r,q₁}`, each with norm at most `C ‖u‖ ‖v‖`. -/
theorem exists_hasSum_and_toDistr_smulL_eq_add {N : ℕ} (hψ : IsDyadicPartition ψ)
    (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (hα : α < 0) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r] (u : BesovSpace ℂ φ α p₁ q₁)
      (v : BesovSpace F φ β p₂ q₂),
      ∃ (T₁ : BesovSpace F φ (α + β) r q₁) (T₂ : BesovSpace F φ α r q₁)
        (R : BesovSpace F φ (α + β) r q₁),
        HasSum (fun j ↦ ((dyadicLowPass hψ.toIsDyadicFamily (j - N) u •
          dyadicBlock hψ.toIsDyadicFamily j v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          T₁.toDistr ∧
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          dyadicLowPass hψ.toIsDyadicFamily (j - N) v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          T₂.toDistr ∧
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ.toIsDyadicFamily k v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) R.toDistr ∧
        (smulL r hα hαβ u v).toDistr = T₁.toDistr + T₂.toDistr + R.toDistr ∧
        ‖T₁‖ ≤ C * ‖u‖ * ‖v‖ ∧ ‖T₂‖ ≤ C * ‖u‖ * ‖v‖ ∧ ‖R‖ ≤ C * ‖u‖ * ‖v‖ := by
  have hβ : 0 < β := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_neg (F := F) hψ hN φ hα β
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_toDistr_eq (F := F) hψ hN φ α
  obtain ⟨C₃, hC₃, h₃⟩ := exists_hasSum_dyadicBlock_smul_sum_dyadicBlock (F := F) hψ N φ hαβ
  set K : ℝ := (1 - 2 ^ (-β))⁻¹
  have hK : 0 ≤ K := inv_nonneg.2 <| sub_nonneg.2 <|
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  refine ⟨C₁ + C₂ * K + C₃, by positivity, fun {p₁ p₂ r q₁ q₂} _ _ _ _ _ _ u v ↦ ?_⟩
  set v' : BesovSpace F φ β p₂ ∞ := inclusion F φ p₂ le_rfl le_top v
  have hv' : ‖v'‖ ≤ ‖v‖ := norm_inclusion_le _ _ v
  have hv'v (j : ℕ) : dyadicBlock hψ.toIsDyadicFamily j v' = dyadicBlock hψ.toIsDyadicFamily j v :=
    dyadicBlock_eq_of_toDistr_eq _ (toDistr_inclusion _ _ v) j
  obtain ⟨T₁, hT₁, hT₁n⟩ := h₁ (r := r) (q := q₁) u v'
  obtain ⟨T₂, hT₂, hT₂n⟩ := h₂ (r := r) u v (coe_toLpCLM hβ v).symm
  obtain ⟨R, hR, hRn⟩ := h₃ (r := r) (q := q₁) u v'
  simp only [hv'v] at hT₁ hR
  refine ⟨T₁, T₂, R, hT₁, hT₂, hR, toDistr_smulL_eq_add_of_hasSum hψ N hα hαβ u v hT₁ hT₂ hR,
    ?_, ?_, ?_⟩
  · refine hT₁n.trans ?_
    gcongr
    linarith [mul_nonneg hC₂ hK]
  · calc ‖T₂‖ ≤ C₂ * ‖u‖ * (K * ‖v‖) := hT₂n.trans (by gcongr; exact norm_toLpCLM_apply_le hβ v)
      _ = C₂ * K * ‖u‖ * ‖v‖ := by ring
      _ ≤ _ := by gcongr; linarith
  · refine hRn.trans ?_
    gcongr
    linarith [mul_nonneg hC₂ hK]

end TauCeti.BesovSpace

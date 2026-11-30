/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.Probability.MarkovChain.GroupWalk.Convergence
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Random walks on the symmetric group `S₃`

This file records two concrete finite-group random walks on `Equiv.Perm (Fin 3)` illustrating the
convergence criterion `MeasureTheory.Measure.tendsto_tvDist_mconvPow_iff`:

* `TauCeti.Probability.transpositionFinThree`: the uniform distribution on the three
  transpositions `{(0 1), (0 2), (1 2)}`. Its support generates `Equiv.Perm (Fin 3)` but lies in
  the odd coset `(0 1) • alternatingGroup (Fin 3)`, so the walk oscillates between even and odd
  permutations at total variation distance `1 / 2` from the uniform law and does not converge.
* `TauCeti.Probability.swapCycleFinThree`: the uniform distribution on `{(0 1), (0 1 2)}`. Its
  support lies in the coset `(0 1) • H` of the non-normal proper subgroup
  `H = Subgroup.closure {(1 2)}` (`not_normal_closure_swap_one_two`), yet its convolution powers
  still converge to the uniform law (`tendsto_tvDist_mconvPow_swapCycleFinThree`), demonstrating
  that normality cannot be omitted from the coset condition.

## References

* L. Saloff-Coste, *Random walks on finite groups*, in *Probability on Discrete Structures*,
  Encyclopaedia of Mathematical Sciences, vol. 110, Springer, 2004, §2, pp. 268–271.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Pointwise

namespace TauCeti.Probability

private abbrev s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private abbrev s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem sign_s01 : Equiv.Perm.sign s01 = -1 := Equiv.Perm.sign_swap (by decide)
private theorem sign_s02 : Equiv.Perm.sign s02 = -1 := Equiv.Perm.sign_swap (by decide)
private theorem sign_s12 : Equiv.Perm.sign s12 = -1 := Equiv.Perm.sign_swap (by decide)

private theorem sign_s01_mul_s12 : Equiv.Perm.sign (s01 * s12) = 1 := by
  simp [map_mul]

private theorem sign_s12_mul_s01 : Equiv.Perm.sign (s12 * s01) = 1 := by
  simp [map_mul]

private theorem perm_fin_three_mem_six (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = s01 ∨ σ = s02 ∨ σ = s12 ∨ σ = s01 * s12 ∨ σ = s12 * s01 := by
  have : ∀ τ : Equiv.Perm (Fin 3),
      τ ∈ ({1, s01, s02, s12, s01 * s12, s12 * s01} : Finset (Equiv.Perm (Fin 3))) := by
    decide
  simpa using this σ

private theorem perm_fin_three_six_nodup :
    ([1, s01, s02, s12, s01 * s12, s12 * s01] : List (Equiv.Perm (Fin 3))).Nodup := by
  decide

private theorem sum_perm_fin_three {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f 1 + f s01 + f s02 + f s12 + f (s01 * s12) + f (s12 * s01) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      ([1, s01, s02, s12, s01 * s12, s12 * s01] : List (Equiv.Perm (Fin 3))).toFinset := by
    ext σ
    simp only [Finset.mem_univ, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      true_iff]
    exact perm_fin_three_mem_six σ
  rw [huniv, List.sum_toFinset _ perm_fin_three_six_nodup]
  simp [add_assoc]

private theorem transpositionFinThree_card :
    ({s01, s02, s12} : Finset (Equiv.Perm (Fin 3))).card = 3 := by
  decide

private theorem swapCycleFinThree_card :
    ({s01, s01 * s12} : Finset (Equiv.Perm (Fin 3))).card = 2 := by
  decide

private theorem mem_transpositions_iff_sign (σ : Equiv.Perm (Fin 3)) :
    σ ∈ ({s01, s02, s12} : Finset (Equiv.Perm (Fin 3))) ↔ Equiv.Perm.sign σ = -1 := by
  rcases perm_fin_three_mem_six σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [show (1 : Equiv.Perm (Fin 3)) ≠ s01 by decide,
      show (1 : Equiv.Perm (Fin 3)) ≠ s02 by decide,
      show (1 : Equiv.Perm (Fin 3)) ≠ s12 by decide]
  · simp
  · simp
  · simp
  · simp [show s01 * s12 ≠ s01 by decide, show s01 * s12 ≠ s02 by decide,
      show s01 * s12 ≠ s12 by decide]
  · simp [show s12 * s01 ≠ s01 by decide, show s12 * s01 ≠ s02 by decide,
      show s12 * s01 ≠ s12 by decide]

section Measures

/-- Discrete measurable space on `Equiv.Perm (Fin 3)` for the `S₃` random-walk examples. -/
scoped instance instMeasurableSpacePermFinThree : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤

/-- Singletons are measurable under the discrete measurable space on `Equiv.Perm (Fin 3)`. -/
scoped instance instMeasurableSingletonClassPermFinThree :
    MeasurableSingletonClass (Equiv.Perm (Fin 3)) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-- The uniform probability measure on the three transpositions of `Equiv.Perm (Fin 3)`. -/
def transpositionFinThree : Measure (Equiv.Perm (Fin 3)) :=
  Measure.uniformOfFinset {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

instance isProbabilityMeasure_transpositionFinThree :
    IsProbabilityMeasure (transpositionFinThree : Measure (Equiv.Perm (Fin 3))) := by
  refine ⟨?_⟩
  rw [transpositionFinThree, Measure.uniformOfFinset_apply]
  simp [transpositionFinThree_card, ENNReal.div_self]

private theorem transpositionFinThree_real_singleton (σ : Equiv.Perm (Fin 3)) :
    transpositionFinThree.real {σ} =
      if Equiv.Perm.sign σ = -1 then (1 / 3 : ℝ) else 0 := by
  rw [transpositionFinThree, measureReal_def, Measure.uniformOfFinset_apply_singleton,
    show ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin 3))).card = 3 from transpositionFinThree_card]
  by_cases h : σ ∈ ({s01, s02, s12} : Finset (Equiv.Perm (Fin 3)))
  · simp [h, (mem_transpositions_iff_sign σ).mp h, one_div]
  · simp [h, mt (mem_transpositions_iff_sign σ).mpr h]

private theorem support_transpositionFinThree_real :
    {σ : Equiv.Perm (Fin 3) | transpositionFinThree.real {σ} ≠ 0} = {s01, s02, s12} := by
  ext σ
  rw [Set.mem_ofPred_eq, transpositionFinThree_real_singleton]
  have hmem := mem_transpositions_iff_sign σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  by_cases h : Equiv.Perm.sign σ = -1 <;> simp [h, hmem]

/-- The support of `transpositionFinThree` generates `Equiv.Perm (Fin 3)` and lies in the odd
coset of the alternating group. -/
theorem closure_support_transpositionFinThree_eq_top_and_subset_coset :
    Subgroup.closure {σ : Equiv.Perm (Fin 3) | transpositionFinThree.real {σ} ≠ 0} = ⊤ ∧
      {σ : Equiv.Perm (Fin 3) | transpositionFinThree.real {σ} ≠ 0} ⊆
        Equiv.swap (0 : Fin 3) 1 • (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
  rw [support_transpositionFinThree_real]
  constructor
  · rw [eq_top_iff]
    intro σ _
    have h01 : s01 ∈ Subgroup.closure {s01, s02, s12} := Subgroup.subset_closure (by simp)
    have h02 : s02 ∈ Subgroup.closure {s01, s02, s12} := Subgroup.subset_closure (by simp)
    have h12 : s12 ∈ Subgroup.closure {s01, s02, s12} := Subgroup.subset_closure (by simp)
    rcases perm_fin_three_mem_six σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h01
    · exact h02
    · exact h12
    · exact Subgroup.mul_mem _ h01 h12
    · exact Subgroup.mul_mem _ h12 h01
  · intro σ hσ
    refine ⟨s01⁻¹ * σ, ?_, mul_inv_cancel_left s01 σ⟩
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv]
    rcases hσ with rfl | rfl | rfl <;> simp

/-- At positive times `t`, the `t`-th convolution power of `transpositionFinThree` is uniform on
the odd permutations for odd `t` and uniform on the even permutations for even `t`. -/
theorem transpositionFinThree_mconvPow_real_singleton {t : ℕ} (ht : 1 ≤ t)
    (σ : Equiv.Perm (Fin 3)) :
    (transpositionFinThree.mconvPow t).real {σ} =
      if Equiv.Perm.sign σ = (-1 : ℤˣ) ^ t then (1 / 3 : ℝ) else 0 := by
  induction t generalizing σ with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simpa [Measure.mconvPow_one] using transpositionFinThree_real_singleton σ
    · rw [Measure.mconvPow_succ', Measure.measureReal_mconv_singleton, sum_perm_fin_three]
      simp_rw [transpositionFinThree_real_singleton, ih htpos]
      have hsign1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := map_one _
      have h1ne : (1 : ℤˣ) ≠ -1 := by decide
      have hflip (τ : Equiv.Perm (Fin 3)) (hτ : Equiv.Perm.sign τ = -1) :
          (Equiv.Perm.sign (τ⁻¹ * σ) = (-1 : ℤˣ) ^ t) ↔
            Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (t + 1) := by
        rw [map_mul, map_inv, hτ, inv_neg, inv_one, ← eq_inv_mul_iff_mul_eq, inv_neg, inv_one,
          pow_succ']
      simp only [hsign1, sign_s01, sign_s02, sign_s12, sign_s01_mul_s12, sign_s12_mul_s01,
        h1ne, ↓reduceIte, hflip s01 sign_s01, hflip s02 sign_s02, hflip s12 sign_s12]
      split_ifs <;> norm_num

/-- At every positive time `t`, the transposition walk on `Equiv.Perm (Fin 3)` stays at normalized
total variation distance `1 / 2` from the uniform law, so it does not converge. -/
theorem tvDist_mconvPow_transpositionFinThree {t : ℕ} (ht : 1 ≤ t) :
    tvDist (transpositionFinThree.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2 =
      1 / 2 := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, sum_perm_fin_three]
  have hU (σ : Equiv.Perm (Fin 3)) :
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin 3)))).real {σ} =
        1 / 6 := by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_perm]
    norm_num
  simp_rw [transpositionFinThree_mconvPow_real_singleton ht, hU,
    map_one, sign_s01, sign_s02, sign_s12, sign_s01_mul_s12, sign_s12_mul_s01]
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : ((-1 : ℤˣ) ^ (k + k)) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    simp [hpow]
    norm_num
  · have hpow : ((-1 : ℤˣ) ^ (2 * k + 1)) = -1 := by
      rw [pow_add, pow_mul]
      simp
    simp [hpow]
    norm_num

/-- The transposition walk on `Equiv.Perm (Fin 3)` does not converge to the uniform law. -/
theorem not_tendsto_tvDist_mconvPow_transpositionFinThree :
    ¬ Tendsto (fun t ↦ tvDist (transpositionFinThree.mconvPow t)
        (Measure.uniformOfFinset Finset.univ) / 2) atTop (𝓝 0) := by
  intro h
  have hlim : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds h (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ by
      dsimp only
      rw [tvDist_mconvPow_transpositionFinThree ht]⟩)
  norm_num at hlim

/-- The uniform probability measure on `{(0 1), (0 1 2)}` in `Equiv.Perm (Fin 3)`. -/
def swapCycleFinThree : Measure (Equiv.Perm (Fin 3)) :=
  Measure.uniformOfFinset {Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2}

instance isProbabilityMeasure_swapCycleFinThree :
    IsProbabilityMeasure (swapCycleFinThree : Measure (Equiv.Perm (Fin 3))) := by
  refine ⟨?_⟩
  rw [swapCycleFinThree, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

private theorem swapCycleFinThree_real_singleton_ne_zero_iff (τ : Equiv.Perm (Fin 3)) :
    swapCycleFinThree.real {τ} ≠ 0 ↔ τ = s01 ∨ τ = s01 * s12 := by
  simp only [swapCycleFinThree, measureReal_def, Measure.uniformOfFinset_apply_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  rw [show ({Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} :
    Finset (Equiv.Perm (Fin 3))).card = 2 from swapCycleFinThree_card]
  split_ifs <;> simp_all

private theorem support_swapCycleFinThree_real :
    {σ : Equiv.Perm (Fin 3) | swapCycleFinThree.real {σ} ≠ 0} = {s01, s01 * s12} := by
  ext τ
  exact swapCycleFinThree_real_singleton_ne_zero_iff τ

private theorem support_swapCycleFinThree :
    {σ : Equiv.Perm (Fin 3) | swapCycleFinThree {σ} ≠ 0} = {s01, s01 * s12} := by
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← swapCycleFinThree_real_singleton_ne_zero_iff τ, measureReal_def, ne_eq,
    ENNReal.toReal_eq_zero_iff, measure_ne_top, or_false]

/-- The support of `swapCycleFinThree` lies in the coset `(0 1) • H` of the subgroup
`H = Subgroup.closure {(1 2)}`; compare `not_normal_closure_swap_one_two` and
`tendsto_tvDist_mconvPow_swapCycleFinThree`. -/
theorem support_swapCycleFinThree_subset_coset :
    {σ : Equiv.Perm (Fin 3) | swapCycleFinThree.real {σ} ≠ 0} ⊆
      Equiv.swap (0 : Fin 3) 1 •
        (Subgroup.closure {Equiv.swap (1 : Fin 3) 2} : Set (Equiv.Perm (Fin 3))) := by
  rw [support_swapCycleFinThree_real]
  rintro σ (rfl | rfl)
  · exact ⟨1, Subgroup.one_mem _, by simp⟩
  · exact ⟨s12, Subgroup.subset_closure rfl, rfl⟩

/-- The random walk on `Equiv.Perm (Fin 3)` driven by `swapCycleFinThree` converges to the
uniform law, showing that normality cannot be omitted from the coset condition. -/
theorem tendsto_tvDist_mconvPow_swapCycleFinThree :
    Tendsto (fun t ↦ tvDist (swapCycleFinThree.mconvPow t)
        (Measure.uniformOfFinset Finset.univ) / 2) atTop (𝓝 0) := by
  refine (Measure.tendsto_tvDist_mconvPow_iff swapCycleFinThree).mpr ?_
  have hgen : Subgroup.closure {σ : Equiv.Perm (Fin 3) | swapCycleFinThree {σ} ≠ 0} = ⊤ := by
    rw [support_swapCycleFinThree, eq_top_iff]
    intro σ _
    have h01 : s01 ∈ Subgroup.closure ({s01, s01 * s12} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inl rfl)
    have h012 : s01 * s12 ∈ Subgroup.closure ({s01, s01 * s12} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inr rfl)
    have h12 : s12 ∈ Subgroup.closure ({s01, s01 * s12} : Set (Equiv.Perm (Fin 3))) := by
      simpa [inv_mul_cancel_left] using Subgroup.mul_mem _ (Subgroup.inv_mem _ h01) h012
    have h02 : s02 ∈ Subgroup.closure ({s01, s01 * s12} : Set (Equiv.Perm (Fin 3))) := by
      rw [show s02 = s01 * s12 * s01 by decide]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h01 h12) h01
    rcases perm_fin_three_mem_six σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h01
    · exact h02
    · exact h12
    · exact h012
    · exact Subgroup.mul_mem _ h12 h01
  refine ⟨hgen, fun N hN hne g hsub ↦ ?_⟩
  rw [support_swapCycleFinThree] at hsub
  obtain ⟨n₁, hn₁, heq₁⟩ := hsub (Or.inl rfl)
  obtain ⟨n₂, hn₂, heq₂⟩ := hsub (Or.inr rfl)
  have hg01 : g⁻¹ * s01 ∈ N := by simpa [← heq₁] using hn₁
  have hg012 : g⁻¹ * (s01 * s12) ∈ N := by simpa [← heq₂] using hn₂
  have h12 : s12 ∈ N := by
    rw [show s12 = (g⁻¹ * s01)⁻¹ * (g⁻¹ * (s01 * s12)) by group]
    exact N.mul_mem (N.inv_mem hg01) hg012
  have h01 : s01 ∈ N := by
    obtain ⟨c, hc⟩ :=
      Equiv.Perm.isConj_swap (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
    rw [show s01 = (c : Equiv.Perm (Fin 3)) * s12 * (c : Equiv.Perm (Fin 3))⁻¹ from
      (mul_inv_eq_of_eq_mul hc.eq).symm]
    exact hN.conj_mem s12 h12 c
  have hle : Subgroup.closure {σ : Equiv.Perm (Fin 3) | swapCycleFinThree {σ} ≠ 0} ≤ N := by
    rw [support_swapCycleFinThree, Subgroup.closure_le N]
    rintro σ (rfl | rfl)
    · exact h01
    · exact N.mul_mem h01 h12
  exact hne (top_le_iff.mp (hgen ▸ hle))

end Measures

private theorem not_mem_closure_s12_s02 :
    s02 ∉ Subgroup.closure ({s12} : Set (Equiv.Perm (Fin 3))) := by
  have hfix : ∀ τ ∈ Subgroup.closure ({s12} : Set (Equiv.Perm (Fin 3))), τ 0 = 0 := by
    intro τ hτ
    exact (Subgroup.closure_le (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))).mpr
      (fun x hx ↦ by rcases hx with rfl; exact MulAction.mem_stabilizer_iff.mpr (by decide)) hτ
  intro hmem
  exact absurd (hfix s02 hmem) (by decide)

/-- The subgroup `H = Subgroup.closure {(1 2)}` of `Equiv.Perm (Fin 3)` is not normal,
confirming that the coset containment `support_swapCycleFinThree_subset_coset` does not
obstruct convergence in `tendsto_tvDist_mconvPow_swapCycleFinThree`. -/
theorem not_normal_closure_swap_one_two :
    ¬ (Subgroup.closure {Equiv.swap (1 : Fin 3) 2}).Normal := by
  intro hN
  have hconj : s01 * s12 * s01⁻¹ ∈ Subgroup.closure ({s12} : Set (Equiv.Perm (Fin 3))) :=
    hN.conj_mem s12 (Subgroup.subset_closure rfl) s01
  exact not_mem_closure_s12_s02 ((show s01 * s12 * s01⁻¹ = s02 by decide) ▸ hconj)

/-- The subgroup `Subgroup.closure {(1 2)}` of `Equiv.Perm (Fin 3)` is proper. -/
theorem closure_swap_one_two_ne_top :
    Subgroup.closure {Equiv.swap (1 : Fin 3) 2} ≠ ⊤ :=
  fun htop ↦ not_mem_closure_s12_s02 (htop ▸ Subgroup.mem_top _)

end TauCeti.Probability

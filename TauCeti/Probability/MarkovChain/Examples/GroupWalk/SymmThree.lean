/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Perm
public import TauCeti.Probability.MarkovChain.GroupWalk.Convergence
import TauCeti.GroupTheory.Perm.FinThree.Subgroup
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Random walks on the symmetric group `S₃`

This file records two concrete finite-group random walks on `Equiv.Perm (Fin 3)` illustrating the
convergence criterion `MeasureTheory.Measure.tendsto_tvDist_mconvPow_iff`:

* `TauCeti.Probability.transpositionFinThree`: the uniform distribution on the three
  transpositions `{(0 1), (0 2), (1 2)}`. Its positive-mass singletons generate `Equiv.Perm (Fin 3)`
  but lie in the odd coset `(0 1) • alternatingGroup (Fin 3)`, so the walk oscillates between even
  and odd permutations at normalized total variation distance `1 / 2` from the uniform law and does
  not converge.
* `TauCeti.Probability.swapCycleFinThree`: the uniform distribution on `{(0 1), (0 1 2)}`. Its
  positive-mass singletons lie in the coset `(0 1) • H` of the subgroup
  `H = Subgroup.closure {(1 2)}`, which equals the non-normal proper point stabilizer
  `MulAction.stabilizer (Equiv.Perm (Fin 3)) 0` (`closure_swap_one_two_eq_stabilizer_zero`), yet its
  convolution powers still converge to the uniform law
  (`tendsto_tvDist_mconvPow_swapCycleFinThree`), demonstrating that normality cannot be omitted
  from the coset condition.

## References

* L. Saloff-Coste, *Random walks on finite groups*, in *Probability on Discrete Structures*,
  Encyclopaedia of Mathematical Sciences, vol. 110, Springer, 2004, §2, pp. 268–271.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Pointwise

namespace TauCeti.Probability

/-- The subgroup `Subgroup.closure {(1 2)}` of `Equiv.Perm (Fin 3)` equals the point stabilizer of
`0`, which is proper and not normal by `TauCeti.not_normal_stabilizer_perm_fin_three`. -/
theorem closure_swap_one_two_eq_stabilizer_zero :
    Subgroup.closure {Equiv.swap (1 : Fin 3) 2} =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
  simpa [Subgroup.zpowers_eq_closure] using
    (TauCeti.stabilizer_perm_fin_three_eq_zpowers 0).symm

section Measures

/-- The uniform probability measure on the three transpositions of `Equiv.Perm (Fin 3)`. -/
def transpositionFinThree : Measure (Equiv.Perm (Fin 3)) :=
  Measure.uniformOfFinset {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

instance isProbabilityMeasure_transpositionFinThree :
    IsProbabilityMeasure (transpositionFinThree : Measure (Equiv.Perm (Fin 3))) := by
  refine ⟨?_⟩
  have hcard : ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin 3))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  rw [transpositionFinThree, Measure.uniformOfFinset_apply]
  simp [hcard, ENNReal.div_self]

/-- The real singleton mass of `transpositionFinThree` is `1 / 3` on `(0 1)`, `(0 2)`, and
`(1 2)`, and `0` elsewhere. -/
theorem transpositionFinThree_real_singleton (σ : Equiv.Perm (Fin 3)) :
    transpositionFinThree.real {σ} =
      if σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 then (1 / 3 : ℝ)
      else 0 := by
  have hcard : ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin 3))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  rw [transpositionFinThree, measureReal_def, Measure.uniformOfFinset_apply_singleton, hcard]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp [ENNReal.toReal_inv, one_div]

/-- The positive-mass singletons of `transpositionFinThree` are `(0 1)`, `(0 2)`, and `(1 2)`. -/
theorem positiveSingletons_transpositionFinThree :
    transpositionFinThree.positiveSingletons =
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  ext σ
  rw [Measure.mem_positiveSingletons_iff, ← measureReal_ne_zero_iff,
    transpositionFinThree_real_singleton]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs with h <;> simp [h]

/-- `transpositionFinThree.positiveSingletons` generates `Equiv.Perm (Fin 3)` and lies in the odd
coset of the alternating group. -/
theorem closure_positiveSingletons_transpositionFinThree_eq_top_and_subset_coset :
    Subgroup.closure transpositionFinThree.positiveSingletons = ⊤ ∧
      transpositionFinThree.positiveSingletons ⊆
        Equiv.swap (0 : Fin 3) 1 •
          (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
  rw [positiveSingletons_transpositionFinThree]
  constructor
  · exact Subgroup.eq_top_of_swap_zero_one_mem_of_swap_one_two_mem
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  · intro σ hσ
    refine ⟨(Equiv.swap (0 : Fin 3) 1)⁻¹ * σ, ?_, mul_inv_cancel_left _ σ⟩
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    rcases hσ with rfl | rfl | rfl <;>
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]

/-- At positive times `t`, the `t`-th convolution power of `transpositionFinThree` is uniform on
the odd permutations for odd `t` and uniform on the even permutations for even `t`. -/
theorem transpositionFinThree_mconvPow_real_singleton {t : ℕ} (ht : 1 ≤ t)
    (σ : Equiv.Perm (Fin 3)) :
    (transpositionFinThree.mconvPow t).real {σ} =
      if Equiv.Perm.sign σ = (-1 : ℤˣ) ^ t then (1 / 3 : ℝ) else 0 := by
  have hreal (τ : Equiv.Perm (Fin 3)) :
      transpositionFinThree.real {τ} = if Equiv.Perm.sign τ = -1 then (1 / 3 : ℝ) else 0 := by
    simp only [transpositionFinThree_real_singleton, Equiv.Perm.sign_eq_neg_one_fin_three_iff]
  induction t generalizing σ with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simpa [Measure.mconvPow_one] using hreal σ
    · rw [Measure.mconvPow_succ', Measure.measureReal_mconv_singleton, Equiv.Perm.sum_fin_three]
      have hodd (h : Equiv.Perm (Fin 3)) (hh : Equiv.Perm.sign h = -1) :
          transpositionFinThree.real {h} * (transpositionFinThree.mconvPow t).real {h⁻¹ * σ} =
            if Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (t + 1) then (1 / 9 : ℝ) else 0 := by
        have hflip : (-Equiv.Perm.sign σ = (-1 : ℤˣ) ^ t) ↔
            Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (t + 1) := by
          rw [neg_eq_iff_eq_neg, pow_succ', neg_one_mul, eq_comm]
        simp only [hreal, ih htpos, map_mul, map_inv, hh, inv_neg, inv_one, neg_one_mul, hflip,
          ↓reduceIte]
        split_ifs <;> ring
      have heven (h : Equiv.Perm (Fin 3)) (hh : Equiv.Perm.sign h = 1) :
          transpositionFinThree.real {h} * (transpositionFinThree.mconvPow t).real {h⁻¹ * σ} =
            0 := by
        rw [hreal, hh]
        split_ifs with h1
        · exact absurd h1 (by decide)
        · exact zero_mul _
      rw [heven 1 (map_one _),
        hodd (Equiv.swap 0 1) (Equiv.Perm.sign_swap (by decide)),
        hodd (Equiv.swap 1 2) (Equiv.Perm.sign_swap (by decide)),
        hodd (Equiv.swap 0 2) (Equiv.Perm.sign_swap (by decide)),
        heven (finRotate 3) (by simp [sign_finRotate]),
        heven (finRotate 3)⁻¹ (by simp [sign_finRotate])]
      split_ifs <;> ring

/-- At every positive time `t`, the transposition walk on `Equiv.Perm (Fin 3)` stays at normalized
total variation distance `1 / 2` from the uniform law, so it does not converge. -/
theorem tvDist_mconvPow_transpositionFinThree_div_two {t : ℕ} (ht : 1 ≤ t) :
    tvDist (transpositionFinThree.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2 =
      1 / 2 := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Equiv.Perm.sum_fin_three]
  have hU (σ : Equiv.Perm (Fin 3)) :
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin 3)))).real {σ} =
        1 / 6 := by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_perm]
    norm_num
  have h1ne : (1 : ℤˣ) ≠ -1 := by decide
  have hs1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := map_one _
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hsrot : Equiv.Perm.sign (finRotate 3) = 1 := by simp [sign_finRotate]
  have hsrot_inv : Equiv.Perm.sign (finRotate 3)⁻¹ = 1 := by simp [sign_finRotate]
  simp only [transpositionFinThree_mconvPow_real_singleton ht, hU, hs1, hs01, hs12, hs02,
    hsrot, hsrot_inv]
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : ((-1 : ℤˣ) ^ (k + k)) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    simp only [hpow, h1ne.symm, ↓reduceIte]
    norm_num
  · have hpow : ((-1 : ℤˣ) ^ (2 * k + 1)) = -1 := by
      rw [pow_add, pow_mul]
      simp
    simp only [hpow, h1ne, ↓reduceIte]
    norm_num

/-- The transposition walk on `Equiv.Perm (Fin 3)` does not converge to the uniform law. -/
theorem not_tendsto_tvDist_mconvPow_transpositionFinThree :
    ¬ Tendsto (fun t ↦ tvDist (transpositionFinThree.mconvPow t)
        (Measure.uniformOfFinset Finset.univ) / 2) atTop (𝓝 0) :=
  fun h ↦ (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0) <| ge_of_tendsto h <|
    Filter.eventually_atTop.mpr ⟨1, fun _ ht ↦
      (tvDist_mconvPow_transpositionFinThree_div_two ht).ge⟩

/-- The uniform probability measure on `{(0 1), (0 1 2)}` in `Equiv.Perm (Fin 3)`. -/
def swapCycleFinThree : Measure (Equiv.Perm (Fin 3)) :=
  Measure.uniformOfFinset {Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2}

instance isProbabilityMeasure_swapCycleFinThree :
    IsProbabilityMeasure (swapCycleFinThree : Measure (Equiv.Perm (Fin 3))) := by
  refine ⟨?_⟩
  rw [swapCycleFinThree, Measure.uniformOfFinset_apply, Finset.card_pair (by decide)]
  simp [ENNReal.div_self]

/-- The real singleton mass of `swapCycleFinThree` is `1 / 2` on `(0 1)` and `(0 1) * (1 2)`,
and `0` elsewhere. -/
theorem swapCycleFinThree_real_singleton (σ : Equiv.Perm (Fin 3)) :
    swapCycleFinThree.real {σ} =
      if σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 then (1 / 2 : ℝ)
      else 0 := by
  rw [swapCycleFinThree, measureReal_def, Measure.uniformOfFinset_apply_singleton,
    Finset.card_pair (by decide)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp [ENNReal.toReal_inv, one_div]

/-- The positive-mass singletons of `swapCycleFinThree` are `(0 1)` and `(0 1) * (1 2)`. -/
theorem positiveSingletons_swapCycleFinThree :
    swapCycleFinThree.positiveSingletons = {Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} := by
  ext σ
  rw [Measure.mem_positiveSingletons_iff, ← measureReal_ne_zero_iff,
    swapCycleFinThree_real_singleton]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs with h <;> simp [h]

/-- `swapCycleFinThree.positiveSingletons` lies in the coset `(0 1) • H` of the subgroup
`H = Subgroup.closure {(1 2)}`; compare `closure_swap_one_two_eq_stabilizer_zero`,
`TauCeti.not_normal_stabilizer_perm_fin_three`, and `tendsto_tvDist_mconvPow_swapCycleFinThree`. -/
theorem positiveSingletons_swapCycleFinThree_subset_coset :
    swapCycleFinThree.positiveSingletons ⊆
      Equiv.swap (0 : Fin 3) 1 •
        (Subgroup.closure {Equiv.swap (1 : Fin 3) 2} : Set (Equiv.Perm (Fin 3))) := by
  rw [positiveSingletons_swapCycleFinThree]
  rintro σ (rfl | rfl)
  · exact ⟨1, Subgroup.one_mem _, by simp⟩
  · exact ⟨Equiv.swap 1 2, Subgroup.subset_closure rfl, rfl⟩

/-- The random walk on `Equiv.Perm (Fin 3)` driven by `swapCycleFinThree` converges to the
uniform law, showing that normality cannot be omitted from the coset condition. -/
theorem tendsto_tvDist_mconvPow_swapCycleFinThree :
    Tendsto (fun t ↦ tvDist (swapCycleFinThree.mconvPow t)
        (Measure.uniformOfFinset Finset.univ) / 2) atTop (𝓝 0) := by
  refine (Measure.tendsto_tvDist_mconvPow_iff swapCycleFinThree).mpr ?_
  have hgen : Subgroup.closure swapCycleFinThree.positiveSingletons = ⊤ := by
    rw [positiveSingletons_swapCycleFinThree]
    have h01 : Equiv.swap (0 : Fin 3) 1 ∈
        Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} :
          Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inl rfl)
    have h012 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈
        Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} :
          Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inr rfl)
    have h12 : Equiv.swap (1 : Fin 3) 2 ∈
        Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} :
          Set (Equiv.Perm (Fin 3))) := by
      simpa [inv_mul_cancel_left] using Subgroup.mul_mem _ (Subgroup.inv_mem _ h01) h012
    exact Subgroup.eq_top_of_swap_zero_one_mem_of_swap_one_two_mem h01 h12
  refine ⟨hgen, fun N hN hne g hsub ↦ ?_⟩
  rw [positiveSingletons_swapCycleFinThree] at hsub
  obtain ⟨n₁, hn₁, heq₁⟩ := hsub (Or.inl rfl)
  obtain ⟨n₂, hn₂, heq₂⟩ := hsub (Or.inr rfl)
  have hg01 : g⁻¹ * Equiv.swap 0 1 ∈ N := by simpa [← heq₁] using hn₁
  have hg012 : g⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) ∈ N := by simpa [← heq₂] using hn₂
  have h12 : Equiv.swap (1 : Fin 3) 2 ∈ N := by
    rw [show Equiv.swap (1 : Fin 3) 2 =
      (g⁻¹ * Equiv.swap 0 1)⁻¹ * (g⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2)) by group]
    exact N.mul_mem (N.inv_mem hg01) hg012
  have h01 : Equiv.swap (0 : Fin 3) 1 ∈ N := by
    obtain ⟨c, hc⟩ :=
      Equiv.Perm.isConj_swap (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
    rw [show Equiv.swap (0 : Fin 3) 1 =
      (c : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 * (c : Equiv.Perm (Fin 3))⁻¹ from
        (mul_inv_eq_of_eq_mul hc.eq).symm]
    exact hN.conj_mem _ h12 c
  exact hne (Subgroup.eq_top_of_swap_zero_one_mem_of_swap_one_two_mem h01 h12)

end Measures

end TauCeti.Probability

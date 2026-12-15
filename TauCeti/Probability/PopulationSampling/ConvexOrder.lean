/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.PopulationSampling.Reindex

/-!
# Hoeffding's comparison of sampling without and with replacement

Let `x : κ → E` be a finite population in a real vector space and let `f : E → ℝ` be convex.
Hoeffding's comparison theorem says that the sample sum of a sample drawn without replacement is
smaller in the convex order than the sample sum of a sample of the same size drawn with
replacement: the mean of `f` of the first is at most the mean of `f` of the second. Applied to
`f = exp (t ·)`, it transfers every bound on the moment generating function of a sum of
independent draws to sampling without replacement, and with it the Chernoff tail bounds that are
derived from such bounds.

The proof is by symmetrization over permutations. For an embedding `e : ι ↪ κ`, reading the
population along `σ ∘ e` for a uniform permutation `σ` of `κ` samples it without replacement. Any
index map `k : ι → κ` factors as `e' ∘ g` with `e'` an embedding and `g : ι → ι`. Averaging the
word `x ∘ σ ∘ e' ∘ π ∘ g` over the permutations `π` of `ι` returns `x ∘ σ ∘ e'` on summing, since
every position is hit equally often; Jensen's inequality then compares `f` of the sample sum along
`σ ∘ e'` with the mean over `π`, and the reindexing `σ ↦ σ ∘ π'`, with `π'` the permutation of `κ`
that `π` induces through `e'`, removes `π`. Averaging the result over all index maps `k`, and
reindexing `k ↦ σ ∘ k`, gives the comparison. This argument is finite, and the finite-average
lemmas are stated for convex `f : E → 𝕜` on a module over any linearly ordered field `𝕜`; only the
statements about measures specialize to `ℝ`.

## Main results

* `ConvexOn.map_sum_le_expect_perm_sum_comp`: `f (∑ yᵢ)` is at most the average over the
  permutations `π` of `f (∑ y (π (g i)))`, for any self-map `g` of the index type;
* `ConvexOn.expect_perm_map_sum_embedding_le`: the average over permutations `σ` of `κ` of
  `f (∑ x (σ (e i)))` is at most that of `f (∑ x (σ (k i)))`, for any index map `k`;
* `ConvexOn.expect_perm_map_sum_embedding_le_expect_pi`: the finite-average form of Hoeffding's
  comparison;
* `TauCeti.Probability.integral_sum_sampleWithoutReplacement_le`: Hoeffding's comparison for the
  laws `sampleWithoutReplacement` and `sampleWithReplacement` of a deterministic population;
* `TauCeti.Probability.mgf_sum_sampleWithoutReplacement_le`: its consequence for the moment
  generating functions of real sample sums.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30, Theorem 4.
* D. Gross and V. Nesme, *Note on sampling without replacing from a finite collection of
  matrices*, arXiv:1001.2738.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace ConvexOn

variable {𝕜 ι κ E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] [Fintype κ]
  [AddCommGroup E] [Module 𝕜 E] {f : E → 𝕜}

/-- **Symmetrization by permutations.** For a convex `f`, a word `y : ι → E` and any self-map
`g : ι → ι`, `f (∑ yᵢ)` is at most the average over the permutations `π` of `ι` of
`f (∑ᵢ y (π (g i)))`. -/
theorem map_sum_le_expect_perm_sum_comp [DecidableEq ι] (hf : ConvexOn 𝕜 Set.univ f)
    (y : ι → E) (g : ι → ι) :
    f (∑ i, y i) ≤ 𝔼 π : Equiv.Perm ι, f (∑ i, y (π (g i))) := by
  set P : 𝕜 := (Fintype.card (Equiv.Perm ι) : 𝕜)
  have hP : P ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Summed over all permutations, every index `a` is hit equally often by `π a`.
  have hpos (a b : ι) : ∑ π : Equiv.Perm ι, y (π a) = ∑ π : Equiv.Perm ι, y (π b) :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun π ↦ by simp [Equiv.Perm.mul_apply]
  have hsum : ∑ π : Equiv.Perm ι, ∑ i, y (π (g i)) = P • ∑ i, y i := by
    calc ∑ π : Equiv.Perm ι, ∑ i, y (π (g i))
        _ = ∑ i, ∑ π : Equiv.Perm ι, y (π i) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ hpos (g i) i
        _ = ∑ π : Equiv.Perm ι, ∑ i, y i := by
          rw [sum_comm]
          exact sum_congr rfl fun π _ ↦ Equiv.sum_comp π y
        _ = P • ∑ i, y i := by rw [sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  have hmean : ∑ π : Equiv.Perm ι, P⁻¹ • ∑ i, y (π (g i)) = ∑ i, y i := by
    rw [← smul_sum, hsum, smul_smul, inv_mul_cancel₀ hP, one_smul]
  calc f (∑ i, y i) = f (∑ π : Equiv.Perm ι, P⁻¹ • ∑ i, y (π (g i))) := by rw [hmean]
    _ ≤ ∑ π : Equiv.Perm ι, P⁻¹ • f (∑ i, y (π (g i))) :=
      hf.map_sum_le (fun _ _ ↦ by positivity) (by simp [P, hP]) fun _ _ ↦ Set.mem_univ _
    _ = 𝔼 π : Equiv.Perm ι, f (∑ i, y (π (g i))) := by
      rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
      simp [P, smul_eq_mul]

/-- **Hoeffding's comparison, one index map at a time.** For a convex `f`, a population
`x : κ → E`, an embedding `e : ι ↪ κ` and any index map `k : ι → κ`, the average over the
permutations `σ` of `κ` of `f (∑ x (σ (e i)))`, the mean of `f` of a sample sum without
replacement, is at most the average of `f (∑ x (σ (k i)))`. -/
theorem expect_perm_map_sum_embedding_le [DecidableEq κ] (hf : ConvexOn 𝕜 Set.univ f)
    (x : κ → E) (e : ι ↪ κ) (k : ι → κ) :
    𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) ≤ 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) := by
  classical
  -- Factor `k` through an embedding `e'` as `k = e' ∘ g`, by choosing a set `T` of `|ι|` indices
  -- containing the range of `k`.
  obtain ⟨T, hkT, -, hT⟩ := exists_subsuperset_card_eq (subset_univ (univ.image k))
    (card_image_le.trans_eq (card_univ (α := ι))) (by simpa using Fintype.card_le_of_embedding e)
  let eT : ι ≃ T := Fintype.equivOfCardEq (by simp [hT])
  let e' : ι ↪ κ := eT.toEmbedding.trans (Function.Embedding.subtype _)
  let g : ι → ι := fun i ↦ eT.symm ⟨k i, hkT (mem_image_of_mem k (mem_univ i))⟩
  have hg (i : ι) : e' (g i) = k i := by simp [e', g]
  -- Replace `e` by `e'`, which differ by a permutation `τ` of `κ`.
  obtain ⟨τ, hτ'⟩ := Equiv.Perm.exists_extending_pair e e' e.injective e'.injective
  have he : 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) = 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' i))) :=
    Fintype.expect_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ by simp [Equiv.Perm.mul_apply, ← hτ']
  -- For each permutation `π` of `ι`, the reindexing `σ ↦ σ ∘ π'` removes `π`.
  have hπ (π : Equiv.Perm ι) : 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' (π (g i))))) =
      𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) :=
    Fintype.expect_equiv (Equiv.mulRight (π.viaFintypeEmbedding e')) _ _ fun σ ↦ by
      simp [Equiv.Perm.mul_apply, ← hg]
  calc 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i)))
      _ = 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' i))) := he
      _ ≤ 𝔼 σ : Equiv.Perm κ, 𝔼 π : Equiv.Perm ι, f (∑ i, x (σ (e' (π (g i))))) :=
        expect_le_expect fun σ _ ↦ hf.map_sum_le_expect_perm_sum_comp (fun i ↦ x (σ (e' i))) g
      _ = 𝔼 π : Equiv.Perm ι, 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' (π (g i))))) := expect_comm ..
      _ = 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) := by simp_rw [hπ, Fintype.expect_const]

/-- **Hoeffding's comparison, finite-average form.** For a convex `f`, a population
`x : κ → E` and an embedding `e : ι ↪ κ`, the average over the permutations `σ` of `κ` of
`f (∑ x (σ (e i)))` is at most the average over all index maps `k : ι → κ` of `f (∑ x (k i))`:
the mean of `f` of a sample sum without replacement is at most its mean with replacement. -/
theorem expect_perm_map_sum_embedding_le_expect_pi [DecidableEq ι] [DecidableEq κ]
    (hf : ConvexOn 𝕜 Set.univ f) (x : κ → E) (e : ι ↪ κ) :
    𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) ≤ 𝔼 k : ι → κ, f (∑ i, x (k i)) := by
  have : Nonempty (ι → κ) := ⟨e⟩
  calc 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i)))
      _ = 𝔼 _k : ι → κ, 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) := (Fintype.expect_const _).symm
      _ ≤ 𝔼 k : ι → κ, 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) :=
        expect_le_expect fun k _ ↦ hf.expect_perm_map_sum_embedding_le x e k
      _ = 𝔼 σ : Equiv.Perm κ, 𝔼 k : ι → κ, f (∑ i, x (σ (k i))) := expect_comm ..
      _ = 𝔼 σ : Equiv.Perm κ, 𝔼 k : ι → κ, f (∑ i, x (k i)) := by
        congr! 1 with σ
        exact Fintype.expect_equiv ((Equiv.refl ι).arrowCongr σ) _ _ fun k ↦ by simp
      _ = 𝔼 k : ι → κ, f (∑ i, x (k i)) := Fintype.expect_const _

end ConvexOn

namespace TauCeti.Probability

/-- **Hoeffding's comparison of sampling without and with replacement.** For a population
`x : κ → E` in a real vector space whose points are measurable, a sample index `ι` that embeds in
`κ`, and a convex `f : E → ℝ`, the mean of `f` of the sample sum under sampling without
replacement is at most its mean under sampling with replacement. No measurability of `f` is
assumed. -/
theorem integral_sum_sampleWithoutReplacement_le {ι κ E : Type*} [Fintype ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x : κ → E) (e : ι ↪ κ) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    ∫ y, f (∑ i, y i) ∂(sampleWithoutReplacement (ι := ι) (Measure.dirac x)) ≤
      ∫ y, f (∑ i, y i) ∂(sampleWithReplacement (ι := ι) (Measure.dirac x)) := by
  classical
  have := Fintype.ofFinite κ
  let _ : MeasurableSpace (Equiv.Perm κ) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm κ) := ⟨fun _ ↦ trivial⟩
  rw [← map_readPopulation_comp_uniformOn_perm x e, sampleWithReplacement_dirac,
    ← coe_univ, integral_map_uniformOn_finset, ← coe_univ, integral_map_uniformOn_finset]
  simpa [expect_eq_sum_div_card, div_eq_inv_mul] using
    hf.expect_perm_map_sum_embedding_le_expect_pi x e

/-- **Moment generating functions without and with replacement.** For a real population
`x : κ → ℝ` and a sample index `ι` that embeds in `κ`, the moment generating function of the
sample sum under sampling without replacement is at most its moment generating function under
sampling with replacement, at every real `t`. -/
theorem mgf_sum_sampleWithoutReplacement_le {ι κ : Type*} [Fintype ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (x : κ → ℝ) (e : ι ↪ κ) (t : ℝ) :
    mgf (fun y : ι → ℝ ↦ ∑ i, y i) (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) t ≤
      mgf (fun y : ι → ℝ ↦ ∑ i, y i) (sampleWithReplacement (ι := ι) (Measure.dirac x)) t := by
  have hconv : ConvexOn ℝ Set.univ fun s : ℝ ↦ Real.exp (t * s) := by
    simpa [Function.comp_def] using convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ t)
  rw [mgf, mgf]
  exact integral_sum_sampleWithoutReplacement_le x e hconv

end TauCeti.Probability

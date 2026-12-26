/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Independence.Maximum
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Realization
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.StronglyMeasurable.PartialSups

/-!
# Supremum tests for universal moment comparisons

A comparison with real signs at a fixed nonzero, possibly infinite, moment exponent, valid in
every finite complex supremum-norm space, bounds the essential supremum of each scalar random
sum by the comparison multiplier times the maximal norm of its signed sums. Put independent
copies of the scalar sum on disjoint coordinates. Their signed sums have the same deterministic
bound, while the moment norms of their random maxima tend to the essential supremum of one copy,
and at every exponent never exceed it. No integrability or boundedness of the scalar law is
required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (rademacherMeasure ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure)
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SecondCountableTopology 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] in
/-- Coordinate `j` of a block sum over `J × ι` of scalar multiples of `Pi.single k.1 (c k.2)` is
the `j`-th copy of the scalar sum. -/
private lemma sum_smul_pi_single_prod {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    (a : J × ι → 𝕜) (c : ι → E) :
    ∑ k, a k • (Pi.single k.1 (c k.2) : J → E) = fun j ↦ ∑ i, a (j, i) • c i := by
  ext j
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
    smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- The moment norms of disjoint independent copies of a finite random sum tend to its
essential supremum. The exponent is any nonzero extended exponent, and the scalar law need
not have finite moments. -/
theorem tendsto_lawNorm_pi_single (ν : Measure 𝕜) [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} (hp : p ≠ 0) {ι : Type*} [Fintype ι] (c : ι → E) :
    Tendsto (fun n ↦ ν.lawNorm p
      (fun k : Fin (n + 1) × ι ↦ (Pi.single k.1 (c k.2) : Fin (n + 1) → E)))
      atTop (𝓝 (ν.lawNorm ∞ c)) := by
  classical
  borelize E
  let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : ι ↦ ν
  let X (j : ℕ) (ω : ℕ → ι → 𝕜) := ∑ i, ω j i • c i
  have hm : StronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) := by fun_prop
  have hiid := (Measure.pi fun _ : ι ↦ ν).isIndependentIdenticallyDistributed_eval_infinitePi
    (ι := ℕ)
  have hiX : iIndepFun X P := (hiid.comp hm.measurable).iIndepFun
  have hdX : ∀ n, IdentDistrib (X n) (X 0) P P :=
    fun n ↦ (hiid.comp hm.measurable).identDistrib n 0
  have hlim := hiX.tendsto_eLpNorm_partialSups_eNorm_of_identDistrib hdX hp
  have htop : eLpNormEssSup (X 0) P = ν.lawNorm ∞ c := by
    rw [← eLpNorm_exponent_top (by fun_prop : StronglyMeasurable (X 0)).aestronglyMeasurable,
      lawNorm_def]
    exact eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
      ((hiid.hasLaw 0).measurePreserving (hiid.measurable 0))
  rw [htop] at hlim
  convert hlim using 1
  ext n
  let x : Fin (n + 1) × ι → Fin (n + 1) → E := fun k ↦ Pi.single k.1 (c k.2)
  have hi : iIndepFun (fun (k : Fin (n + 1) × ι) (ω : ℕ → ι → 𝕜) ↦ ω k.1 k.2) P := by
    have hunc := iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : ι) ↦ ν)
      (X := fun _ _ ↦ id) fun _ _ ↦ measurable_id
    simpa only [P, Measure.infinitePi_eq_pi, Prod.map_fst, Prod.map_snd, id_eq] using
      hunc.precomp ((Fin.val_injective).prodMap Function.injective_id)
  have hlaw (k : Fin (n + 1) × ι) : HasLaw (fun ω : ℕ → ι → 𝕜 ↦ ω k.1 k.2) ν P :=
    (measurePreserving_eval (fun _ : ι ↦ ν) k.2).comp_hasLaw (hiid.hasLaw k.1)
  rw [← hi.eLpNorm_sum_smul_eq_lawNorm hlaw]
  symm
  refine eLpNorm_congr_eNorm_ae
    (TauCeti.aestronglyMeasurable_partialSups fun j _ ↦ by fun_prop)
    (by fun_prop : Continuous (fun ω : ℕ → ι → 𝕜 ↦
      ∑ i, ω i.1 i.2 • x i)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  -- coordinate `j` of the block vector is the `j`-th copy of the scalar sum
  have hblock : (∑ k, ω k.1 k.2 • x k) = fun j : Fin (n + 1) ↦ X j ω :=
    sum_smul_pi_single_prod (J := Fin (n + 1)) (fun k ↦ ω k.1 k.2) c
  -- the sup norm of the block vector is the maximum of the norms of the copies
  have hnorm : ‖fun j : Fin (n + 1) ↦ X j ω‖ₑ = ⨆ j : Fin (n + 1), ‖X j ω‖ₑ := by
    simp only [eNorm_eq_nnNorm, Pi.nnNorm_def, ENNReal.coe_finset_sup, Finset.sup_eq_iSup,
      Finset.mem_univ, iSup_pos]
  -- the partial supremum up to `n` is the same maximum, indexed by `Fin (n + 1)`
  rw [eNorm_eq_self, Pi.partialSups_apply, partialSups_eq_biSup, hblock, hnorm]
  apply le_antisymm
  · exact iSup₂_le fun j hj ↦ le_iSup_of_le (⟨j, by omega⟩ : Fin (n + 1)) le_rfl
  · exact iSup_le fun j ↦ le_iSup₂_of_le j.val (by omega) le_rfl

/-- Each block of disjoint independent copies of a finite random sum has moment norm at most
the essential supremum of one copy, for every exponent and every number of copies. For nonzero
exponents, together with `MeasureTheory.Measure.tendsto_lawNorm_pi_single` this identifies that
essential supremum as the supremum of the block moment norms. -/
theorem lawNorm_pi_single_le_lawNorm_top (ν : Measure 𝕜) [IsProbabilityMeasure ν]
    (p : ℝ≥0∞) {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] (c : ι → E) :
    ν.lawNorm p (fun k : J × ι ↦ (Pi.single k.1 (c k.2) : J → E)) ≤ ν.lawNorm ∞ c := by
  borelize E
  let S (z : ι → 𝕜) : E := ∑ i, z i • c i
  have hS : StronglyMeasurable S := by fun_prop
  -- one copy is below its essential supremum almost surely
  have hone : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν), ‖S z‖ₑ ≤ ν.lawNorm ∞ c := by
    rw [lawNorm_def, eLpNorm_exponent_top hS.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  -- the `j`-th copy has the law of one copy
  have hcopy (j : J) : ∀ᵐ ω ∂(Measure.pi fun _ : J × ι ↦ ν),
      ‖S fun i ↦ ω (j, i)‖ₑ ≤ ν.lawNorm ∞ c :=
    ((measurePreserving_eval (fun _ : J ↦ Measure.pi fun _ : ι ↦ ν) j).comp
      (TauCeti.measurePreserving_curry fun (_ : J) (_ : ι) ↦ ν)).quasiMeasurePreserving.ae hone
  rw [lawNorm_def]
  refine (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans ?_
  rw [eLpNorm_exponent_top (by fun_prop : Continuous fun z : J × ι → 𝕜 ↦
    ∑ k, z k • (Pi.single k.1 (c k.2) : J → E)).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_all_iff.2 hcopy).mono fun ω hω ↦ ?_)
  -- coordinate `j` of the block sum is the `j`-th copy, and the block norm is their maximum
  rw [sum_smul_pi_single_prod ω c]
  simpa only [eNorm_eq_nnNorm, Pi.nnNorm_def, ENNReal.coe_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left] using hω

/-- A universal comparison with real signs on finite complex supremum-norm spaces, with
multiplier `K`, bounds the essential supremum of a scalar sum by `K` times any uniform bound `B`
on the norms of its signed sums. The scalar law may be unbounded, and the nonzero moment
exponent may be below one or infinity. -/
theorem lawNorm_top_le_mul_of_forall_lawNorm_le_mul_rademacherMeasure (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {p : ℝ≥0∞} (hp : p ≠ 0) {K : ℝ≥0}
    (h : ∀ (m n : ℕ) (x : Fin n → Fin m → ℂ),
      ν.lawNorm p x ≤ K * rademacherMeasure.lawNorm p x)
    {ι : Type*} [Fintype ι] (c : ι → ℂ) {B : ℝ≥0}
    (hB : ∀ ε : ι → ℤˣ, ‖∑ i, ε i • c i‖ ≤ B) :
    ν.lawNorm ∞ c ≤ K * B := by
  classical
  refine le_of_tendsto (ν.tendsto_lawNorm_pi_single
    hp c) (.of_forall fun n ↦ ?_)
  let x : Fin (n + 1) × ι → Fin (n + 1) → ℂ := fun k ↦ Pi.single k.1 (c k.2)
  have hsign : rademacherMeasure.lawNorm p x ≤ B := by
    rw [lawNorm_def]
    have hm : Continuous fun z : Fin (n + 1) × ι → ℝ ↦ ∑ i, z i • x i := by fun_prop
    refine (eLpNorm_le_of_ae_bound (C := (B : ℝ)) hm.aestronglyMeasurable ?_).trans_eq
      (by simp)
    have hz := Measure.ae_pi_of_ae (μ := fun _ : Fin (n + 1) × ι ↦ rademacherMeasure)
      (p := fun (_ : Fin (n + 1) × ι) (a : ℝ) ↦ a = 1 ∨ a = -1)
      fun _ : Fin (n + 1) × ι ↦
        ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (by simp)
    filter_upwards [hz] with z hz
    let ε : Fin (n + 1) × ι → ℤˣ := fun k ↦ if z k = 1 then 1 else -1
    have heq (k) : z k • x k = ε k • x k := by
      rcases hz k with hk | hk <;> norm_num [ε, hk]
    simp_rw [heq]
    apply (pi_norm_le_iff_of_nonneg B.coe_nonneg).mpr
    intro j
    simpa [x, Fintype.sum_prod_type, Pi.single_apply, eq_comm] using hB (fun i ↦ ε (j, i))
  let e := Fintype.equivFin (Fin (n + 1) × ι)
  suffices ν.lawNorm p x ≤ K * B from this
  have hh := h (n + 1) _ (x ∘ e.symm)
  rw [lawNorm_comp_equiv, lawNorm_comp_equiv] at hh
  exact hh.trans (by gcongr)

end MeasureTheory.Measure

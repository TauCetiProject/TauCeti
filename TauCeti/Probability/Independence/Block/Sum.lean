/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.ConvolutionPower
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.OfFunOfCountable
import TauCeti.Probability.ProductMeasure

/-!
# Sums of independent variables over blocks of indices

Sums of independent random variables, with values in a commutative additive monoid, over pairwise
disjoint finite blocks of indices are independent
(`ProbabilityTheory.iIndepFun.finsetSum_of_pairwise_disjoint`). If the variables have a common law
`μ`, the sum over a block of `n` indices has law `μ.convolutionPower n`
(`MeasureTheory.Measure.infinitePi_map_finset_sum_of_pairwise_disjoint`).

The main result of this file, `ProbabilityTheory.iIndepFun.hasLaw_prodMk_sum_Ico`, lets the blocks
be random. Let `X 0, X 1, …` be independent with common law `μ`. The blocks are the consecutive
intervals `[S j, S (j + 1))` cut out by random times `S 0 ≤ S 1 ≤ …`, and `U` is a further random
element such that the pair `(U, S)` is independent of the whole sequence `X`. If the block lengths
`S (j + 1) - S j` are independent of `U` and of each other, with laws `ρ j`, then the sums over the
blocks are independent of `U` and of each other, and the sum over the block `j` has law the mixture
`(ρ j).bind μ.convolutionPower` of convolution powers. It is not enough that `U` and `S` are each
independent of `X`: a sum could then still depend on `U`. For a single block starting at `0` this is
the law of a random sum, `ProbabilityTheory.iIndepFun.hasLaw_sum_range_bind`.

A process observed at two nested sequences of random times leads to this situation. If `X i` is
the time between the observations `i` and `i + 1` of the finer sequence, and the coarser sequence
keeps the observations with indices `S 0, S 1, …`, then the sum over the block `j` is the time
between the observations `j` and `j + 1` of the coarser sequence.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory

/-- Sums of an independent family over pairwise disjoint finite sets `B j` of indices are
independent. There may be infinitely many blocks. -/
theorem iIndepFun.finsetSum_of_pairwise_disjoint {Ω ι κ α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α] {P : Measure Ω} {X : ι → Ω → α}
    (hX : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P) {B : κ → Finset ι}
    (hB : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun j ω ↦ ∑ i ∈ B j, X i ω) P := by
  obtain ⟨Y, hYm, hXY, -, hY⟩ := hX.exists_measurable_ae_eq (s := Set.univ) (fun i _ ↦ hm i) 0
  have hYB : iIndepFun (fun j ω ↦ ∑ i ∈ B j, Y i ω) P := by
    rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le (hY.iIndep_blockSigma (B := fun j ↦ (B j : Set ι))
      (fun _ i _ ↦ hYm i) fun i j hij ↦ Finset.disjoint_coe.2 (hB hij))
      fun j ↦ Measurable.comap_le ?_
    exact Finset.measurable_sum _ fun i hi ↦ measurable_blockSigma_of_mem (Finset.mem_coe.2 hi)
  refine hYB.congr fun j ↦ ?_
  simpa only [← Finset.sum_apply] using
    (eventuallyEq_sum (s := B j) fun i _ ↦ (hXY i trivial).symm)

end ProbabilityTheory

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]

/-- **Sums over disjoint blocks.** Under an infinite product of copies of `μ`, the sums of the
coordinates over pairwise disjoint finite sets `B j` are independent, and the sum over `B j` has
law the convolution power of `μ` of exponent `#(B j)`. -/
theorem infinitePi_map_finset_sum_of_pairwise_disjoint {ι κ : Type*} (μ : Measure α)
    [IsProbabilityMeasure μ] {B : κ → Finset ι} (hB : Pairwise (Function.onFun Disjoint B)) :
    (infinitePi fun _ : ι ↦ μ).map (fun x j ↦ ∑ i ∈ B j, x i) =
      infinitePi fun j ↦ μ.convolutionPower (B j).card := by
  have hind := (iIndepFun_eval_infinitePi fun _ : ι ↦ μ).finsetSum_of_pairwise_disjoint
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hB
  exact (hind.hasLaw_infinitePi (fun j ↦ hasLaw_finset_sum_infinitePi_convolutionPower μ (B j))
    (Measurable.of_eval fun j ↦ by fun_prop).aemeasurable).map_eq

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {Ω E α : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace α]
  [AddCommMonoid α] [MeasurableAdd₂ α] {P : Measure Ω} {μ : Measure α} {η : Measure E}
  {ρ : ℕ → Measure ℕ} {X : ℕ → Ω → α} {U : Ω → E} {S : Ω → ℕ → ℕ}

/-- The sums over the blocks `[s j, s (j + 1))` are measurable, jointly in `s` and the summands. -/
private theorem measurable_prodMk_sum_Ico :
    Measurable fun z : (E × (ℕ → ℕ)) × (ℕ → α) ↦
      (z.1.1, fun j ↦ ∑ i ∈ Finset.Ico (z.1.2 j) (z.1.2 (j + 1)), z.2 i) := by
  have hblock : Measurable fun q : (ℕ × ℕ) × (ℕ → α) ↦ ∑ i ∈ Finset.Ico q.1.1 q.1.2, q.2 i :=
    measurable_from_prod_countable_right fun p ↦
      Finset.measurable_sum (Finset.Ico p.1 p.2) fun i _ ↦ measurable_pi_apply i
  exact measurable_fst.fst.prodMk <| .of_eval fun j ↦
    hblock.comp (f := fun z : (E × (ℕ → ℕ)) × (ℕ → α) ↦ ((z.1.2 j, z.1.2 (j + 1)), z.2))
      (by fun_prop)

/-- The block sums of an i.i.d. sequence, on a product space: `Q` is the joint law of the random
element and of the times that cut out the blocks. -/
private theorem prod_infinitePi_map_prodMk_sum_Ico {Q : Measure (E × (ℕ → ℕ))}
    [IsProbabilityMeasure μ] (hmono : ∀ᵐ p ∂Q, Monotone p.2)
    (hQ : Q.map (fun p ↦ (p.1, fun j ↦ p.2 (j + 1) - p.2 j)) =
      η.prod (Measure.infinitePi ρ)) :
    (Q.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map
        (fun z ↦ (z.1.1, fun j ↦ ∑ i ∈ Finset.Ico (z.1.2 j) (z.1.2 (j + 1)), z.2 i)) =
      η.prod (Measure.infinitePi fun j ↦ (ρ j).bind μ.convolutionPower) := by
  -- `K c` is the law of the block sums when the block lengths are `c 0, c 1, …`.
  let κ : Kernel ℕ α := .ofFunOfCountable μ.convolutionPower
  have hκ : ⇑κ = μ.convolutionPower := funext (Kernel.ofFunOfCountable_apply _)
  have : IsMarkovKernel κ :=
    Kernel.isMarkovKernel_ofFunOfCountable (Measure.isProbabilityMeasure_convolutionPower μ)
  let K : Kernel (ℕ → ℕ) (ℕ → α) :=
    ⟨fun c ↦ Measure.infinitePi fun j ↦ κ (c j),
      Measure.measurable_infinitePi_kernel_apply fun _ ↦ κ⟩
  have hKcoe : ⇑K = fun c ↦ Measure.infinitePi fun j ↦ κ (c j) := Kernel.coe_mk _ _
  have : IsMarkovKernel K := ⟨fun c ↦ by rw [hKcoe]; infer_instance⟩
  have hK : (Measure.infinitePi ρ).bind K =
      Measure.infinitePi fun j ↦ (ρ j).bind μ.convolutionPower := by
    rw [hKcoe, Measure.infinitePi_bind_infinitePi ρ fun _ ↦ κ, hκ]
  have hgap : Measurable fun p : E × (ℕ → ℕ) ↦ (p.1, fun j ↦ p.2 (j + 1) - p.2 j) := by fun_prop
  rw [← hK, Measure.prod_comp_right, ← hQ,
    Measure.bind_map hgap.aemeasurable (Kernel.aemeasurable _)]
  refine (Measure.map_uncurry_prod_eq_bind_map Q _ (f := fun p (x : ℕ → α) ↦
    (p.1, fun j ↦ ∑ i ∈ Finset.Ico (p.2 j) (p.2 (j + 1)), x i))
    measurable_prodMk_sum_Ico.aemeasurable).trans
    (Measure.bind_congr_right (hmono.mono fun p hp ↦ ?_))
  have hdisj : Pairwise (Function.onFun Disjoint fun j ↦ Finset.Ico (p.2 j) (p.2 (j + 1))) :=
    fun i j hij ↦ by
      simpa [← Finset.disjoint_coe] using hp.pairwise_disjoint_on_Ico_succ hij
  have hKp : K (fun j ↦ p.2 (j + 1) - p.2 j) = (Measure.infinitePi fun _ : ℕ ↦ μ).map
      fun x j ↦ ∑ i ∈ Finset.Ico (p.2 j) (p.2 (j + 1)), x i := by
    simp only [Measure.infinitePi_map_finset_sum_of_pairwise_disjoint μ hdisj, Nat.card_Ico,
      hKcoe, hκ]
  dsimp only
  rw [Kernel.parallelComp_apply, Kernel.id_apply, hKp, Measure.dirac_prod,
    Measure.map_map measurable_prodMk_left (by fun_prop), Function.comp_def]

/-- **Sums over consecutive random blocks.** Let `X 0, X 1, …` be independent with common law `μ`,
and let `S 0 ≤ S 1 ≤ …` be random indices and `U` a random element such that `(U, S)` is
independent of the sequence `X`. If the block lengths `S (j + 1) - S j` are independent of `U` and
of each other with laws `ρ j`, then the sums of the `X i` over the blocks `[S j, S (j + 1))` are
independent of `U` and of each other, and the sum over the block `j` has law the mixture
`(ρ j).bind μ.convolutionPower` of the convolution powers of `μ`. The first index `S 0` may have any
law. -/
theorem iIndepFun.hasLaw_prodMk_sum_Ico (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hSm : AEMeasurable S P) (hS : ∀ᵐ ω ∂P, Monotone (S ω))
    (hgap : HasLaw (fun ω ↦ (U ω, fun j ↦ S ω (j + 1) - S ω j))
      (η.prod (Measure.infinitePi ρ)) P)
    (hUX : IndepFun (fun ω ↦ (U ω, S ω)) (fun ω i ↦ X i ω) P) :
    HasLaw (fun ω ↦ (U ω, fun j ↦ ∑ i ∈ Finset.Ico (S ω j) (S ω (j + 1)), X i ω))
      (η.prod (Measure.infinitePi fun j ↦ (ρ j).bind μ.convolutionPower)) P := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp ‹_›
  have hUS : AEMeasurable (fun ω ↦ (U ω, S ω)) P :=
    (measurable_fst.comp_aemeasurable hgap.aemeasurable).prodMk hSm
  have hpair := hUX.hasLaw_prod ⟨hUS, rfl⟩
    (hindep.hasLaw_infinitePi hX (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable))
  have hmono : MeasurableSet {p : E × (ℕ → ℕ) | Monotone p.2} := by
    simp only [monotone_nat_iff, Set.ofPred_forall]
    exact .iInter fun n ↦ measurableSet_le (by fun_prop) (by fun_prop)
  refine (HasLaw.mk measurable_prodMk_sum_Ico.aemeasurable
    (prod_infinitePi_map_prodMk_sum_Ico ((ae_map_iff hUS hmono).2 hS) ?_)).comp hpair
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hUS, ← hgap.map_eq, Function.comp_def]

end ProbabilityTheory

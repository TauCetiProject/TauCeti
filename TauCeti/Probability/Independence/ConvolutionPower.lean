/-
Copyright (c) 2026 Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Data.List.OfFn
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.ProductMeasure

/-!
# Laws of finite sums of independent random variables

This file identifies the law of a finite sum of independent random variables with common law
`μ` as the corresponding convolution power of `μ`. In a monoid that need not be commutative, the
ordered product `X 0 * ⋯ * X (n - 1)` of a finite independent family with common law `μ` likewise
has law `μ.mconvolutionPower n` (`ProbabilityTheory.iIndepFun.hasLaw_prod_ofFn_mconvolutionPower`,
additive form `ProbabilityTheory.iIndepFun.hasLaw_sum_ofFn_convolutionPower`).

An independent natural-valued count gives the mixture of these convolution powers. This is
the random-sum construction underlying compound Poisson laws; the count may have any law,
and zero counts select the empty sum.

On the event that every summand lies in a set `B`, the law of a sum of `n` independent variables
with common law `μ` is the `n`-th convolution power of the restriction of `μ` to `B`
(`ProbabilityTheory.iIndepFun.measure_sum_mem_and_forall_mem`). For real summands and
`B = (-∞, u]`, this is the probability that the sum lies in a given set while the largest summand is
at most `u`.

For independent variables of common law `μ`, realized as the coordinates of an infinite product, the
file also computes the probability of prescribing some of them together with the sum of a finite
number of them (`MeasureTheory.Measure.infinitePi_setOf_sum_mem_inter_setOf_forall_eq`). This is the
starting point for the law of independent variables conditioned on the value of their sum.

In a monoid that need not be commutative, the ordered product `g₀ * ⋯ * g_{n-1}` of the first `n`
coordinates of an infinite product of copies of `μ` has law the `n`-th multiplicative convolution
power of `μ` (`MeasureTheory.Measure.hasLaw_prod_ofFn_infinitePi_mconvolutionPower`): this is the
position at time `n` of the random walk with steps of law `μ`, multiplying on the right. The product
`g_{n-1} * ⋯ * g₀` in decreasing order has the same law
(`MeasureTheory.Measure.infinitePi_map_prod_reverse_ofFn`, additive form
`MeasureTheory.Measure.infinitePi_map_sum_reverse_ofFn`).
-/

public section

noncomputable section

open MeasureTheory
open scoped MeasureTheory NNReal ENNReal

namespace ProbabilityTheory

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [AddCommMonoid α]
  [MeasurableAdd₂ α] {P : Measure Ω}
  {μ : Measure α} {X : ι → Ω → α}

/-- A finite sum of independent random variables with common law `μ` has law the corresponding
convolution power of `μ`. -/
theorem iIndepFun.hasLaw_finset_sum_convolutionPower (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (s : Finset ι) :
    HasLaw (∑ i ∈ s, X i) (μ.convolutionPower s.card) P := by
  classical
  have := hindep.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, Measure.convolutionPower_zero]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ => by simp)
  | @insert i s hi ih =>
      have hindep' : IndepFun (∑ j ∈ s, X j) (X i) P :=
        hindep.indepFun_finsetSum_of_notMem₀ (fun j => (hX j).aemeasurable) hi
      have : IsProbabilityMeasure μ := (hX i).isProbabilityMeasure_iff.mp ‹_›
      have hsum := IndepFun.hasLaw_add ih (hX i) hindep'
      simpa [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Measure.convolutionPower_succ, add_comm] using hsum

/-- The sum of a finite independent family with common law `μ` has law the convolution power
indexed by the cardinality of the family. -/
theorem iIndepFun.hasLaw_sum_convolutionPower [Fintype ι] (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) :
    HasLaw (∑ i, X i) (μ.convolutionPower (Fintype.card ι)) P := by
  simpa using hindep.hasLaw_finset_sum_convolutionPower hX Finset.univ

end ProbabilityTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Monoid α] [MeasurableMul₂ α]
  {P : Measure Ω} {μ : Measure α}

/-- **The law of an ordered product of independent variables.** The ordered product
`X 0 * ⋯ * X (n - 1)` of a finite independent family with common law `μ` has law the `n`-th
convolution power of `μ`, also when the monoid is not commutative. -/
@[to_additive iIndepFun.hasLaw_sum_ofFn_convolutionPower
  /-- The ordered sum `X 0 + ⋯ + X (n - 1)` of a finite independent family with common law `μ` has
  law the `n`-th convolution power of `μ`, also when the addition is not commutative. -/]
theorem iIndepFun.hasLaw_prod_ofFn_mconvolutionPower {n : ℕ} {X : Fin n → Ω → α}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    HasLaw (fun ω => (List.ofFn fun i => X i ω).prod) (μ.mconvolutionPower n) P := by
  have := hindep.isProbabilityMeasure
  induction n with
  | zero =>
      rw [Measure.mconvolutionPower_zero]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ => by simp)
  | succ n ih =>
      have : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
      -- The first `n` factors are independent of the last one.
      let S : Finset (Fin (n + 1)) := Finset.univ.map Fin.castSuccEmb
      have hS : Disjoint S {Fin.last n} := by simp [S]
      have hmem (i : Fin n) : i.castSucc ∈ S := by simp [S]
      have hφ : Measurable fun v : S → α => (List.ofFn fun i : Fin n => v ⟨_, hmem i⟩).prod :=
        List.measurable_prod_ofFn.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
      have hind := (hindep.indepFun_finset₀ S {Fin.last n} hS fun i => (hlaw i).aemeasurable).comp
        hφ (measurable_pi_apply ⟨Fin.last n, Finset.mem_singleton_self _⟩)
      have hmul := IndepFun.hasLaw_fun_mul
        (ih (hindep.precomp (Fin.castSucc_injective n)) fun i => hlaw i.castSucc)
        (hlaw (Fin.last n)) hind
      simpa only [List.ofFn_succ', List.prod_concat, Measure.mconvolutionPower_succ] using hmul

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The sum of the coordinates of a finite product law has the corresponding convolution law. -/
theorem hasLaw_sum_pi_convolutionPower {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityTheory.HasLaw (fun x : Fin n → α ↦ ∑ i, x i) (μ.convolutionPower n)
      (Measure.pi fun _ ↦ μ) := by
  simpa only [Finset.sum_fn, id_eq, Fintype.card_fin] using
    (ProbabilityTheory.iIndepFun_pi
      (fun _ : Fin n ↦ measurable_id.aemeasurable)).hasLaw_sum_convolutionPower
        (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw)

/-- Under an infinite product of copies of a probability measure `μ` on a monoid, the ordered
product `g₀ * ⋯ * g_{n-1}` of the first `n` coordinates has law the `n`-th multiplicative
convolution power of `μ`. The monoid need not be commutative. -/
theorem hasLaw_prod_ofFn_infinitePi_mconvolutionPower {α : Type*} [MeasurableSpace α] [Monoid α]
    [MeasurableMul₂ α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityTheory.HasLaw (fun ω : ℕ → α ↦ (List.ofFn fun i : Fin n ↦ ω i).prod)
      (μ.mconvolutionPower n) (infinitePi fun _ ↦ μ) := by
  induction n with
  | zero =>
    rw [mconvolutionPower_zero]
    exact ProbabilityTheory.hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ by simp)
  | succ n ih =>
    have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
    -- The product of the first `n` coordinates is independent of the coordinate `n`.
    have hφ : Measurable fun x : Finset.range n → α ↦
        (List.ofFn fun i : Fin n ↦ x ⟨i, Finset.mem_range.2 i.isLt⟩).prod := by
      simpa only [List.map_ofFn, Function.comp_def] using List.measurable_fun_prod
        (List.ofFn fun i : Fin n ↦ fun x : Finset.range n → α ↦ x ⟨i, Finset.mem_range.2 i.isLt⟩)
        (List.forall_mem_ofFn_iff.2 fun _ ↦ measurable_pi_apply _)
    have hind := (hiid.iIndepFun.indepFun_finset (Finset.range n) {n} (by simp)
      fun i ↦ measurable_pi_apply i).comp hφ
        (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
    simpa only [List.ofFn_succ', List.prod_concat, Fin.val_castSucc, Fin.val_last,
      mconvolutionPower_succ] using
        ProbabilityTheory.IndepFun.hasLaw_fun_mul ih (hiid.hasLaw n) hind

/-- **The order of the factors does not affect the law of the product.** Under an infinite product
of copies of a probability measure `μ` on a monoid, the product `g_{n-1} * ⋯ * g₀` of the first `n`
coordinates in decreasing order has law `μ.mconvolutionPower n`, like the product
`g₀ * ⋯ * g_{n-1}` in increasing order (`hasLaw_prod_ofFn_infinitePi_mconvolutionPower`). The monoid
need not be commutative. -/
@[to_additive
  /-- Under an infinite product of copies of a probability measure `μ` on an additive monoid, the
  sum `g_{n-1} + ⋯ + g₀` of the first `n` coordinates in decreasing order has law
  `μ.convolutionPower n`, like the sum `g₀ + ⋯ + g_{n-1}` in increasing order
  (`ProbabilityTheory.iIndepFun.hasLaw_sum_ofFn_convolutionPower`). The addition need not be
  commutative. -/]
theorem infinitePi_map_prod_reverse_ofFn {α : Type*} [MeasurableSpace α] [Monoid α]
    [MeasurableMul₂ α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    (infinitePi fun _ : ℕ ↦ μ).map (fun u ↦ (List.ofFn fun i : Fin n ↦ u i).reverse.prod) =
      μ.mconvolutionPower n := by
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  simp only [List.reverse_ofFn]
  exact ((hiid.iIndepFun.precomp
    (Fin.val_injective.comp Fin.rev_injective)).hasLaw_prod_ofFn_mconvolutionPower
      fun i ↦ hiid.hasLaw _).map_eq

variable {α : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]

/-- Under an infinite product of copies of `μ`, the sum of the coordinates in a finite set `s` has
law the convolution power of `μ` of exponent `s.card`. -/
theorem hasLaw_finset_sum_infinitePi_convolutionPower {ι : Type*} (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Finset ι) :
    ProbabilityTheory.HasLaw (fun x : ι → α ↦ ∑ i ∈ s, x i) (μ.convolutionPower s.card)
      (Measure.infinitePi fun _ ↦ μ) := by
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ι)
  simpa only [Finset.sum_fn] using
    hiid.iIndepFun.hasLaw_finset_sum_convolutionPower hiid.hasLaw s

/-- Under an infinite product of copies of `μ`, the sum of the coordinates in a finite set `s` lies
in a set `T` with probability the mass of `T` under the convolution power of `μ` of exponent `#s`,
for a set `T` that is null-measurable for this convolution power. -/
theorem infinitePi_setOf_sum_mem {ι : Type*} (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset ι) {T : Set α} (hT : NullMeasurableSet T (μ.convolutionPower s.card)) :
    infinitePi (fun _ : ι ↦ μ) {x | ∑ i ∈ s, x i ∈ T} = μ.convolutionPower s.card T := by
  have hlaw := hasLaw_finset_sum_infinitePi_convolutionPower μ s
  rw [← hlaw.map_eq] at hT ⊢
  exact (map_apply₀ hlaw.aemeasurable hT).symm

/-- Under an infinite product of copies of a law `μ` on `[0, ∞)`, the sum of the coordinates in a
finite set `s`, as a real number, lies in a set `T ⊆ ℝ` with probability the mass of `T` under the
convolution power of `μ` of exponent `#s`. The part of `T` in `[0, ∞)` has to be null-measurable for
this convolution power, which holds when `T` is measurable. -/
theorem infinitePi_real_setOf_sum_coe_mem {ι : Type*} (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (s : Finset ι) {T : Set ℝ}
    (hT : NullMeasurableSet ((↑) ⁻¹' T : Set ℝ≥0) (μ.convolutionPower s.card)) :
    (infinitePi fun _ : ι ↦ μ).real {x | ∑ i ∈ s, (x i : ℝ) ∈ T} =
      (μ.convolutionPower s.card).real ((↑) ⁻¹' T) := by
  simp only [measureReal_def, ← infinitePi_setOf_sum_mem μ s hT, Set.mem_preimage, NNReal.coe_sum]

/-- **Prescribed coordinates and a sum.** Under an infinite product of copies of `μ`, consider the
event that the coordinates at the distinct places `e a` in a finite set `s` take the values `y a`,
and that the sum of the coordinates in `s` lies in a set `T`. Its probability is the product of the
masses of the `y a` and of the probability that the sum of the other `#s - card κ` coordinates
completes `∑ a, y a` to an element of `T`. It does not depend on the places. The set of these
completing values has to be null-measurable for the law of the sum of the other coordinates, which
holds when `T` is measurable. -/
theorem infinitePi_setOf_sum_mem_inter_setOf_forall_eq {ι κ : Type*} [Fintype κ] (μ : Measure α)
    [IsProbabilityMeasure μ] {e : κ → ι} (he : Function.Injective e) {s : Finset ι}
    (hes : ∀ a, e a ∈ s) (y : κ → α) {T : Set α}
    (hT : NullMeasurableSet {r | r + ∑ a, y a ∈ T}
      (μ.convolutionPower (s.card - Fintype.card κ))) :
    infinitePi (fun _ : ι ↦ μ) ({x | ∑ i ∈ s, x i ∈ T} ∩ {x | ∀ a, x (e a) = y a}) =
      (∏ a, μ {y a}) *
        μ.convolutionPower (s.card - Fintype.card κ) {r | r + ∑ a, y a ∈ T} := by
  classical
  let S : Finset ι := Finset.univ.map ⟨e, he⟩
  have hmem (a : κ) : e a ∈ S := Finset.mem_map_of_mem _ (Finset.mem_univ a)
  have hS : S ⊆ s := fun i hi ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hi
    exact hes a
  let R : Finset {i // i ∉ S} := (s \ S).subtype (· ∉ S)
  have hR : R.card = s.card - Fintype.card κ := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_sdiff.1 hi).2,
      Finset.card_sdiff_of_subset hS, Finset.card_map, Finset.card_univ]
  -- The prescribed coordinates are the block over `S`, the other ones the complementary block.
  have hmp := (TauCeti.measurePreserving_piEquivPiSubtypeProd_infinitePi (fun _ : ι ↦ μ)
    (· ∈ S)).symm
  have hset : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) (· ∈ S)).symm ⁻¹'
      ({x | ∑ i ∈ s, x i ∈ T} ∩ {x | ∀ a, x (e a) = y a}) =
        {z | ∀ a, z ⟨e a, hmem a⟩ = y a} ×ˢ {w | ∑ i ∈ R, w i ∈ {r | r + ∑ a, y a ∈ T}} := by
    ext ⟨z, w⟩
    let x := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) (· ∈ S)).symm (z, w)
    have hx (a : κ) : x (e a) = z ⟨e a, hmem a⟩ := by
      simp [x, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hmem a]
    have hw : ∑ i ∈ s \ S, x i = ∑ i ∈ R, w i := by
      rw [← Finset.sum_subtype_of_mem _ fun i hi ↦ (Finset.mem_sdiff.1 hi).2]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [x, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, i.property]
    have hiff : (∑ i ∈ s, x i ∈ T ∧ ∀ a, x (e a) = y a) ↔
        (∀ a, z ⟨e a, hmem a⟩ = y a) ∧ ∑ i ∈ R, w i + ∑ a, y a ∈ T := by
      simp only [← hx, and_comm (b := ∀ a, x (e a) = y a)]
      refine and_congr_right fun hy ↦ ?_
      rw [← Finset.sum_sdiff hS, hw, Finset.sum_map]
      simp [hy]
    exact hiff
  rw [← hR] at hT ⊢
  rw [← hmp.measure_preimage_equiv, hset, prod_prod,
    TauCeti.infinitePi_setOf_forall_eq _ (fun a b h ↦ he (congrArg Subtype.val h)),
    infinitePi_setOf_sum_mem μ R hT]

/-- Summing the coordinates of a finite product of a finite measure gives its convolution
power indexed by the cardinality of the product. This includes the empty product. -/
theorem map_sum_pi_eq_convolutionPower {ι : Type*} [Fintype ι] (μ : Measure α)
    [IsFiniteMeasure μ] :
    (Measure.pi fun _ : ι ↦ μ).map (fun x ↦ ∑ i, x i) =
      μ.convolutionPower (Fintype.card ι) := by
  -- Write `μ = c • ν` with `ν` a probability law (`ν = δ₀` when `μ = 0`); both sides scale by
  -- `c ^ Fintype.card ι`.
  obtain ⟨c, ν, hν, rfl⟩ : ∃ (c : ℝ≥0) (ν : Measure α), IsProbabilityMeasure ν ∧ μ = c • ν := by
    rcases eq_zero_or_neZero μ with rfl | hμ
    · exact ⟨0, Measure.dirac 0, inferInstance, by simp⟩
    refine ⟨(μ Set.univ).toNNReal, (μ Set.univ)⁻¹ • μ, inferInstance, ?_⟩
    rw [ENNReal.smul_def, ENNReal.coe_toNNReal (measure_ne_top μ _), smul_smul,
      ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top μ _), one_smul]
  have hprob : (Measure.pi fun _ : ι ↦ ν).map (fun x ↦ ∑ i, x i) =
      ν.convolutionPower (Fintype.card ι) := by
    have hindep := ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ ν)
      (X := fun _ ↦ (id : α → α)) (fun _ ↦ aemeasurable_id)
    simpa only [Finset.sum_fn, id_eq] using
      (hindep.hasLaw_sum_convolutionPower fun i ↦
        (measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw).map_eq
  rw [Measure.pi_smul, Measure.map_smul, hprob]
  · simp only [ENNReal.smul_def, Measure.convolutionPower_smul,
      Finset.prod_const, Finset.card_univ, ENNReal.coe_pow]
  · exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable

/-- Summing an independent sequence up to a separately drawn natural-valued count gives the
mixture of convolution powers against the count law. No finiteness assumption on that law
or moment assumption on the jumps is required. -/
theorem map_sum_range_prod_infinitePi (ρ : Measure ℕ) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map
        (fun z => ∑ i ∈ Finset.range z.1, z.2 i) = ρ.bind μ.convolutionPower := by
  classical
  have hsum : Measurable (fun z : ℕ × (ℕ → α) => ∑ i ∈ Finset.range z.1, z.2 i) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_sum (Finset.range n) fun i _ => measurable_pi_apply i
  rw [prod_eq_of_sfinite, map_bind Measurable.map_prodMk_left.aemeasurable
    hsum.aemeasurable]
  congr 1
  funext n
  rw [map_map hsum measurable_prodMk_left]
  simpa only [Finset.card_range, Function.comp_def] using
    (hasLaw_finset_sum_infinitePi_convolutionPower μ (Finset.range n)).map_eq

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [AddCommMonoid α]
  [MeasurableAdd₂ α] {P : Measure Ω} {μ : Measure α} {X : ι → Ω → α}

/-- **The law of a sum with every summand in `B`.** If the `X i`, `i ∈ s`, are independent with
common law `μ`, the probability that the sum of `X i` over `s` lies in `A` while `X i ∈ B` for every
`i ∈ s` is the mass of `A` under the convolution power, with `#s` factors, of the restriction of `μ`
to `B`. -/
theorem iIndepFun.measure_sum_mem_and_forall_mem {s : Finset ι}
    (hindep : iIndepFun (s.restrict X) P) (hX : ∀ i ∈ s, HasLaw (X i) μ P) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {ω | ∑ i ∈ s, X i ω ∈ A ∧ ∀ i ∈ s, X i ω ∈ B} =
      (μ.restrict B).convolutionPower s.card A := by
  have := hindep.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · by_cases h0 : (0 : α) ∈ A <;> simp [h0, Measure.dirac_apply' _ hA]
  have : IsProbabilityMeasure μ := (hX i₀ hi₀).isProbabilityMeasure_iff.1 ‹_›
  -- The summands with index in `s` have joint law the product of copies of `μ`.
  have hlaw : HasLaw (fun ω (i : s) ↦ X i ω) (Measure.pi fun _ ↦ μ) P :=
    hindep.hasLaw_pi fun i : s ↦ hX i i.property
  have hsum : Measurable fun x : s → α ↦ ∑ i, x i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hset : {ω | ∑ i ∈ s, X i ω ∈ A ∧ ∀ i ∈ s, X i ω ∈ B} =
      (fun ω (i : s) ↦ X i ω) ⁻¹' ((fun x ↦ ∑ i, x i) ⁻¹' A ∩ Set.univ.pi fun _ ↦ B) := by
    ext ω
    simp [Finset.sum_attach s fun i ↦ X i ω]
  calc P {ω | ∑ i ∈ s, X i ω ∈ A ∧ ∀ i ∈ s, X i ω ∈ B}
      = (Measure.pi fun _ : s ↦ μ) ((fun x ↦ ∑ i, x i) ⁻¹' A ∩ Set.univ.pi fun _ ↦ B) := by
        rw [hset, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          ((hsum hA).inter (.univ_pi fun _ ↦ hB))]
    _ = (Measure.pi fun _ : s ↦ μ.restrict B) ((fun x ↦ ∑ i, x i) ⁻¹' A) := by
        rw [← Measure.restrict_apply (hsum hA), Measure.restrict_pi_pi]
    _ = (μ.restrict B).convolutionPower s.card A := by
        rw [← Measure.map_apply hsum hA, Measure.map_sum_pi_eq_convolutionPower, Fintype.card_coe]

end ProbabilityTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [AddCommMonoid α]
  [MeasurableAdd₂ α] {P : Measure Ω} {μ : Measure α} {ρ : Measure ℕ}
  {X : ℕ → Ω → α} {N : Ω → ℕ}

/-- A random prefix sum of iid jumps has the mixture of convolution powers as its law when
the count is independent of the entire jump sequence. Almost-everywhere measurability of
the jumps suffices. -/
theorem iIndepFun.hasLaw_sum_range_bind (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (hN : HasLaw N ρ P)
    (hNX : IndepFun N (fun ω i => X i ω) P) :
    HasLaw (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) (ρ.bind μ.convolutionPower) P := by
  classical
  have := hindep.isProbabilityMeasure
  have := (hX 0).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  have hseq : AEMeasurable (fun ω i => X i ω) P :=
    aemeasurable_pi_iff.2 fun i => (hX i).aemeasurable
  have hpair := hNX.hasLaw_prod hN (hindep.hasLaw_infinitePi hX hseq)
  have hsum : Measurable (fun z : ℕ × (ℕ → α) => ∑ i ∈ Finset.range z.1, z.2 i) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_sum (Finset.range n) fun i _ => measurable_pi_apply i
  have hlaw : HasLaw (fun z : ℕ × (ℕ → α) => ∑ i ∈ Finset.range z.1, z.2 i)
      (ρ.bind μ.convolutionPower) (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)) :=
    ⟨hsum.aemeasurable, Measure.map_sum_range_prod_infinitePi ρ μ⟩
  exact hlaw.fun_comp hpair

end ProbabilityTheory

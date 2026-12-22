/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Data.Fin.StrictAnti
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Joint laws of order statistics

Sorting an iid sample from an atomless law restricts its product law to the strictly
increasing chamber and multiplies it by the factorial of the sample size. For unit
uniform samples this gives density `n!` on the ordered open unit cube, relative to
product Lebesgue measure. The joint density, unlike the individual beta marginals,
retains the dependence needed to compute the law of the spacings.

The chamber decomposition uses Mathlib's `Tuple.sort` and measure-preserving
coordinate permutations: a measure under which almost every tuple has distinct entries is the sum
of its restrictions to the strictly increasing chambers
(`TauCeti.Probability.eq_sum_restrict_setOf_strictMono_comp`). Ties form a null set by
`TauCeti.Probability.ae_injective_infinitePi`. If such a measure is moreover invariant under
permutations of the coordinates, a permutation-invariant set, statistic or nonnegative function has
`n!` times its mass, law or integral on any one chamber
(`TauCeti.Probability.measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp`,
`TauCeti.Probability.map_eq_nsmul_map_restrict_setOf_strictMono_comp`,
`TauCeti.Probability.lintegral_eq_factorial_mul_setLIntegral_setOf_strictMono_comp`). For a power
of an atomless measure, such as Lebesgue measure on `ℝⁿ`, and the strictly decreasing chamber this
is `TauCeti.Probability.lintegral_pi_eq_factorial_mul_setLIntegral_setOf_strictAnti`.

## References

* H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley, 2003, §2.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α]
  {n : ℕ} {μ : Measure α}

/-- On one strictly increasing chamber of a product measure, sorting transports the restricted
measure to the restriction to the increasing tuples in their original coordinate order. -/
theorem map_orderStatistics_pi_restrict_strictMono_comp [OpensMeasurableSpace α] [SigmaFinite μ]
    (σ : Equiv.Perm (Fin n)) :
    ((Measure.pi fun _ : Fin n ↦ μ).restrict {x | StrictMono (x ∘ σ)}).map
        (fun x i ↦ orderStatistic i x) =
      (Measure.pi fun _ : Fin n ↦ μ).restrict {x | StrictMono x} := by
  have hperm : MeasurePreserving (fun x : Fin n → α ↦ x ∘ σ)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
    MeasurableEquiv.coe_arrowCongr'_symm_refl (β := α) σ ▸
      measurePreserving_arrowCongr' (fun _ ↦ μ) (fun _ ↦ μ) σ.symm (.refl α) fun _ ↦ .id μ
  have hmono : MeasurableSet {x : Fin n → α | StrictMono x} := measurableSet_setOf_strictMono
  conv_rhs => rw [← hperm.map_eq, Measure.restrict_map hperm.measurable hmono]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (hmono.preimage hperm.measurable)] with x hx
  funext i
  rw [orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hx.monotone) i

/-- The strictly increasing chamber of a coordinate permutation `σ`, the set of tuples `x` with
`x ∘ σ` strictly increasing, is measurable. -/
theorem measurableSet_setOf_strictMono_comp [OpensMeasurableSpace α] (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → α | StrictMono (x ∘ σ)} :=
  measurableSet_setOf_strictMono.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))

/-- A measure on tuples under which almost every tuple has distinct entries is the sum of its
restrictions to the strictly increasing chambers `{x | StrictMono (x ∘ σ)}`, one for each
permutation `σ`: the chambers are disjoint and cover every tuple with distinct entries. -/
theorem eq_sum_restrict_setOf_strictMono_comp [OpensMeasurableSpace α]
    {ρ : Measure (Fin n → α)} (hinj : ∀ᵐ x ∂ρ, Injective x) :
    ρ = Measure.sum fun σ : Equiv.Perm (Fin n) ↦ ρ.restrict {x | StrictMono (x ∘ σ)} := by
  have hdis : Pairwise (Disjoint on fun σ : Equiv.Perm (Fin n) ↦ {x : Fin n → α |
      StrictMono (x ∘ σ)}) := fun σ τ hστ ↦ disjoint_left.2 fun x hxσ hxτ ↦ hστ <|
    have hinj : Injective x := hxσ.injective.of_comp_right σ.surjective
    ((Tuple.strictMono_comp_perm_iff_sort_eq hinj σ).1 hxσ).symm.trans
      ((Tuple.strictMono_comp_perm_iff_sort_eq hinj τ).1 hxτ)
  have hcover : ∀ᵐ x ∂ρ, x ∈ ⋃ σ : Equiv.Perm (Fin n), {x : Fin n → α | StrictMono (x ∘ σ)} := by
    filter_upwards [hinj] with x hx
    exact mem_iUnion.2 ⟨Tuple.sort x, Tuple.strictMono_comp_sort hx⟩
  rw [← Measure.restrict_iUnion hdis measurableSet_setOf_strictMono_comp,
    Measure.restrict_eq_self_of_ae_mem hcover]

section Exchangeable

variable [OpensMeasurableSpace α] {ρ : Measure (Fin n → α)}

omit [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [OpensMeasurableSpace α] in
/-- A measure invariant under all permutations of the coordinates gives the same mass to the
intersections of a permutation-invariant set with any two strictly increasing chambers. -/
theorem measure_inter_setOf_strictMono_comp_eq
    (hρ : ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → α ↦ x ∘ σ) ρ ρ)
    {S : Set (Fin n → α)} (hSσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → α), x ∘ σ ∈ S ↔ x ∈ S)
    (σ τ : Equiv.Perm (Fin n)) :
    ρ (S ∩ {x | StrictMono (x ∘ σ)}) = ρ (S ∩ {x | StrictMono (x ∘ τ)}) := by
  have hpre : (fun x : Fin n → α ↦ x ∘ ⇑(σ * τ⁻¹)) ⁻¹' (S ∩ {x | StrictMono (x ∘ τ)}) =
      S ∩ {x | StrictMono (x ∘ σ)} := by
    ext x
    have hcomp : x ∘ ⇑(σ * τ⁻¹) ∘ τ = x ∘ σ := by
      rw [← Equiv.Perm.coe_mul, inv_mul_cancel_right]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hSσ, Function.comp_assoc,
      hcomp]
  -- Permuting the coordinates is a measurable equivalence, so no measurability of `S` is needed.
  have hemb (π : Equiv.Perm (Fin n)) : MeasurableEmbedding fun x : Fin n → α ↦ x ∘ π :=
    MeasurableEquiv.coe_arrowCongr'_symm_refl (β := α) π ▸
      (MeasurableEquiv.arrowCongr' π.symm (.refl α)).measurableEmbedding
  rw [← hpre, (hρ _).measure_preimage_emb (hemb _)]

/-- A measure invariant under all permutations of the coordinates, under which almost every
tuple has distinct entries, gives a permutation-invariant set `n!` times the mass of its
intersection with any one strictly increasing chamber. -/
theorem measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp
    (hρ : ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → α ↦ x ∘ σ) ρ ρ)
    (hinj : ∀ᵐ x ∂ρ, Injective x) {S : Set (Fin n → α)}
    (hSσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → α), x ∘ σ ∈ S ↔ x ∈ S)
    (τ : Equiv.Perm (Fin n)) :
    ρ S = n.factorial * ρ (S ∩ {x | StrictMono (x ∘ τ)}) := by
  conv_lhs => rw [eq_sum_restrict_setOf_strictMono_comp hinj]
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  simp_rw [Measure.restrict_apply' (measurableSet_setOf_strictMono_comp _),
    measure_inter_setOf_strictMono_comp_eq hρ hSσ _ τ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Laws of symmetric statistics of an exchangeable measure.** For a measure invariant under all
permutations of the coordinates, under which almost every tuple has distinct entries, the law of
a permutation-invariant statistic is `n!` times its law on any one strictly increasing chamber. -/
theorem map_eq_nsmul_map_restrict_setOf_strictMono_comp {β : Type*} [MeasurableSpace β]
    (hρ : ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → α ↦ x ∘ σ) ρ ρ)
    (hinj : ∀ᵐ x ∂ρ, Injective x) {F : (Fin n → α) → β} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → α), F (x ∘ σ) = F x)
    (τ : Equiv.Perm (Fin n)) :
    ρ.map F = n.factorial • (ρ.restrict {x | StrictMono (x ∘ τ)}).map F := by
  ext T hT
  rw [Measure.map_apply hF hT, smul_apply, Measure.map_apply hF hT,
    Measure.restrict_apply (hF hT), nsmul_eq_mul]
  exact measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp hρ hinj
    (fun σ x ↦ by simp only [Set.mem_preimage, hFσ]) τ

/-- **Integrals of symmetric functions against an exchangeable measure.** For a measure invariant
under all permutations of the coordinates, under which almost every tuple has distinct entries, the
integral of a permutation-invariant function is `n!` times its integral over any one strictly
increasing chamber. The function need not be measurable. -/
theorem lintegral_eq_factorial_mul_setLIntegral_setOf_strictMono_comp
    (hρ : ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → α ↦ x ∘ σ) ρ ρ)
    (hinj : ∀ᵐ x ∂ρ, Injective x) {F : (Fin n → α) → ℝ≥0∞}
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → α), F (x ∘ σ) = F x)
    (τ : Equiv.Perm (Fin n)) :
    ∫⁻ x, F x ∂ρ = n.factorial * ∫⁻ x in {x | StrictMono (x ∘ τ)}, F x ∂ρ := by
  have hσ (σ : Equiv.Perm (Fin n)) : ∫⁻ x in {x | StrictMono (x ∘ σ)}, F x ∂ρ =
      ∫⁻ x in {x | StrictMono (x ∘ τ)}, F x ∂ρ := by
    have hemb : MeasurableEmbedding fun x : Fin n → α ↦ x ∘ ⇑(σ * τ⁻¹) :=
      MeasurableEquiv.coe_arrowCongr'_symm_refl (β := α) (σ * τ⁻¹) ▸
        (MeasurableEquiv.arrowCongr' (σ * τ⁻¹).symm (.refl α)).measurableEmbedding
    conv_rhs => rw [← (hρ (σ * τ⁻¹)).setLIntegral_comp_preimage_emb hemb]
    simp only [hFσ, preimage_ofPred_eq, Function.comp_assoc, ← Equiv.Perm.coe_mul,
      inv_mul_cancel_right]
  conv_lhs => rw [eq_sum_restrict_setOf_strictMono_comp hinj]
  rw [lintegral_sum_measure, tsum_fintype]
  simp_rw [hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

omit [OpensMeasurableSpace α] in
/-- **Folding a symmetric integral onto the strictly decreasing chamber.** For a power of an
atomless σ-finite measure, for instance Lebesgue measure on `ℝⁿ`, the integral of a
permutation-invariant function is `n!` times its integral over the strictly decreasing tuples. The
function need not be measurable. -/
theorem lintegral_pi_eq_factorial_mul_setLIntegral_setOf_strictAnti [BorelSpace α] [SigmaFinite μ]
    [NullSingletonClass μ] {F : (Fin n → α) → ℝ≥0∞}
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → α), F (x ∘ σ) = F x) :
    ∫⁻ x, F x ∂Measure.pi (fun _ ↦ μ) =
      n.factorial * ∫⁻ x in {x | StrictAnti x}, F x ∂Measure.pi (fun _ ↦ μ) := by
  rw [lintegral_eq_factorial_mul_setLIntegral_setOf_strictMono_comp
    (fun σ ↦ measurePreserving_pi_comp_equiv (fun _ ↦ μ) σ) (ae_injective_pi fun _ ↦ μ) hFσ
    Fin.revPerm, setOf_strictMono_comp_revPerm]

end Exchangeable

section Atomless

variable [BorelSpace α] [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- Sorting an atomless iid sample multiplies the product law restricted to the strictly
increasing chamber by `n!`. This includes the empty sample. -/
theorem map_orderStatistics_pi :
    (Measure.pi fun _ : Fin n => μ).map (fun x i => orderStatistic i x) =
      n.factorial • (Measure.pi fun _ : Fin n => μ).restrict {x | StrictMono x} := by
  let ρ := Measure.pi fun _ : Fin n => μ
  let S : (Fin n → α) → (Fin n → α) := fun x i => orderStatistic i x
  let C : Equiv.Perm (Fin n) → Set (Fin n → α) := fun σ => {x | StrictMono (x ∘ σ)}
  have hS : Measurable S := measurable_orderStatistics
  have hpart : ρ = Measure.sum fun σ => ρ.restrict (C σ) :=
    eq_sum_restrict_setOf_strictMono_comp (Probability.ae_injective_pi fun _ ↦ μ)
  -- Every chamber has the same sorted image, so summing contributes the factorial.
  calc
    ρ.map S = (Measure.sum fun σ => ρ.restrict (C σ)).map S := congrArg (Measure.map S) hpart
    _ = Measure.sum fun _ : Equiv.Perm (Fin n) => ρ.restrict {x | StrictMono x} := by
      rw [Measure.map_sum hS.aemeasurable]
      simp_rw [ρ, C, S, map_orderStatistics_pi_restrict_strictMono_comp]
    _ = n.factorial • ρ.restrict {x | StrictMono x} := by
      rw [Measure.sum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]

end Atomless

/-- The joint density of the increasingly sorted unit-uniform sample is `n!` on the
strictly increasing open unit cube and zero elsewhere, relative to product volume.
The formula also holds for the empty tuple. -/
theorem map_orderStatistics_pi_uniformMeasure (n : ℕ) :
    (Measure.pi fun _ : Fin n => uniformMeasure 0 1).map (fun x i => orderStatistic i x) =
      volume.withDensity
        ({y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}.indicator
          fun _ => (n.factorial : ℝ≥0∞)) := by
  classical
  let _ := isProbabilityMeasure_uniformMeasure (a := 0) (b := 1) zero_lt_one
  let _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]
    infer_instance
  have hunit : uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]
    norm_num
    exact restrict_Ioo_eq_restrict_Ioc.symm
  have hprod : (Measure.pi fun _ : Fin n => uniformMeasure 0 1) =
      volume.restrict (univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1) := by
    simp_rw [hunit]
    exact (Measure.restrict_pi_pi _ _).symm
  rw [map_orderStatistics_pi, hprod,
    withDensity_indicator (measurableSet_setOf_strictMono_and_forall_mem measurableSet_Ioo),
    withDensity_const]
  have hsets : {y : Fin n → ℝ | StrictMono y} ∩
      (univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1) =
        {y | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1} := by
    ext y
    simp
  rw [Measure.restrict_restrict' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
    hsets, Nat.cast_smul_eq_nsmul]

/-- The sorted tuple of independent unit-uniform variables has the ordered-cube joint
density. No independence is asserted for the sorted coordinates. -/
theorem hasLaw_orderStatistics_iid_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    HasLaw (fun ω i => orderStatistic i (fun j => X j ω))
      (volume.withDensity
        ({y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}.indicator
          fun _ => (n.factorial : ℝ≥0∞))) P := by
  rw [← map_orderStatistics_pi_uniformMeasure]
  have hs : Measurable (fun x : Fin n → ℝ => fun i => orderStatistic i x) := by fun_prop
  exact (hasLaw_map hs.aemeasurable).comp
    (hindep.hasLaw_pi hlaw)

end TauCeti.Probability

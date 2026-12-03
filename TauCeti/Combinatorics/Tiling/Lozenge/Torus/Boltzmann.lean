/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Leibniz
public import TauCeti.Data.Set.BoolIndicator
public import TauCeti.MeasureTheory.Measure.Dirac
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.UniformSampling

/-!
# Boltzmann measures on torus tilings

For `n₁, n₂ ≥ 1` and an edge weight `w`, the torus Boltzmann measure `μ^w_{n₁,n₂}` is the measure
on configurations `ω : TriEdge → Bool` giving each configuration whose edge set is an `n₁ × n₂`
torus tiling `M` the mass `∏_{e ∈ M, e.v ∈ [0,n₁) × [0,n₂)} w(e) / Z`, where `Z` is the torus
partition function `TauCeti.torusPartitionFunction n₁ n₂ w`: the finite Boltzmann measure
`TauCeti.finiteBoltzmannMeasure` of the torus tiling configurations for these weights. For a
nonnegative weight with positive partition function it is a probability measure.

For type weights `w(e) = t(e.k)` the weight of a torus tiling is the product of `t` over the
directions it picks at the white faces of the fundamental domain
(`TauCeti.torusTilingWeight_eq_prod_torusChoice`); translating the tiling by `v` shifts these
directions by the class of `v` (`TauCeti.IsTorusTiling.torusChoice_vadd`), so the weight and hence
the Boltzmann measure are invariant under all of `ℤ²`.

## Main definitions

* `TauCeti.torusTilingConfigurations n₁ n₂`: the configurations whose edge set is an `n₁ × n₂`
  torus tiling.
* `TauCeti.torusTilingWeight n₁ n₂ w ω`: the product of `w` over the edges of `ω` with initial
  vertex in the fundamental domain, the summand of `TauCeti.torusPartitionFunction`.
* `TauCeti.torusBoltzmannMeasure n₁ n₂ w`: the Boltzmann measure `μ^w_{n₁,n₂}`.

## Main statements

* `TauCeti.torusBoltzmannMeasure_singleton`, `TauCeti.torusBoltzmannMeasure_compl_eq_zero`: the
  mass of a torus tiling, and the measure is carried by torus tilings.
* `TauCeti.ncard_setOf_torusTilingConfigurations`: the torus tiling configurations whose
  directions have a property `P` are counted by the direction choices with `P` that make
  `u ↦ torusColumn u (f u)` bijective.
* `TauCeti.torusBoltzmannMeasure_one`: at unit weights it is the uniform measure on the torus
  tiling configurations.
* `TauCeti.torusBoltzmannMeasure_one_real_setOf_apply`: at unit weights an edge is present with
  probability the proportion of the direction choices picking its direction.
* `TauCeti.isProbabilityMeasure_torusBoltzmannMeasure`: for nonnegative weights with positive
  partition function it is a probability measure.
* `TauCeti.vaddInvariantMeasure_torusBoltzmannMeasure`,
  `TauCeti.instVAddInvariantMeasureTorusBoltzmannMeasure`: for type weights it is invariant under
  all of `ℤ²`.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Section 2.2.2.
-/

public section

open MeasureTheory ProbabilityTheory Pointwise
open scoped ENNReal

namespace TauCeti

variable {n₁ n₂ : ℕ}

/-! ### Torus tiling configurations and their weights -/

/-- The configurations `ω : TriEdge → Bool` whose edge set is a torus tiling of the `n₁ × n₂`
torus. -/
def torusTilingConfigurations (n₁ n₂ : ℕ) : Set (TriEdge → Bool) :=
  {ω | IsTorusTiling n₁ n₂ {e | ω e = true}}

@[simp] theorem mem_torusTilingConfigurations {ω : TriEdge → Bool} :
    ω ∈ torusTilingConfigurations n₁ n₂ ↔ IsTorusTiling n₁ n₂ {e | ω e = true} :=
  Iff.rfl

/-- The torus tiling configurations are invariant under all translations. -/
@[simp high] theorem vadd_mem_torusTilingConfigurations_iff (v : ℤ × ℤ) {ω : TriEdge → Bool} :
    v +ᵥ ω ∈ torusTilingConfigurations n₁ n₂ ↔ ω ∈ torusTilingConfigurations n₁ n₂ := by
  rw [mem_torusTilingConfigurations, mem_torusTilingConfigurations, setOf_vadd_eq_true,
    isTorusTiling_vadd_iff]

/-- **There are finitely many torus tiling configurations** for `n₁, n₂ ≥ 1`. -/
theorem finite_torusTilingConfigurations (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (torusTilingConfigurations n₁ n₂).Finite :=
  finite_setOf_setOf_eq_true (finite_setOf_isTorusTiling hn₁ hn₂)

/-- **Counting torus tiling configurations by their directions.** For `n₁, n₂ ≥ 1` and a property
`P` of direction choices, the torus tiling configurations whose directions satisfy `P` are as many
as the choices `f` satisfying `P` for which `u ↦ torusColumn u (f u)` is bijective. -/
theorem ncard_setOf_torusTilingConfigurations [NeZero n₁] [NeZero n₂]
    (P : (Fin n₁ × Fin n₂ → Fin 3) → Prop) :
    {ω | ω ∈ torusTilingConfigurations n₁ n₂ ∧ P (torusChoice n₁ n₂ {e | ω e = true})}.ncard =
      Nat.card {f : Fin n₁ × Fin n₂ → Fin 3 //
        Function.Bijective (fun u => torusColumn u (f u)) ∧ P f} := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr <|
    (equivSetOfEqTrue fun M => IsTorusTiling n₁ n₂ M ∧ P (torusChoice n₁ n₂ M)).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
        ((torusTilingEquivChoice n₁ n₂).subtypeEquiv fun M => by
          rw [coe_torusTilingEquivChoice_apply]).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ P)

/-- The weight of a configuration on the `n₁ × n₂` torus: the product of `w` over its edges with
initial vertex in the fundamental domain `[0, n₁) × [0, n₂)`. -/
noncomputable def torusTilingWeight (n₁ n₂ : ℕ) (w : TriEdge → ℝ) (ω : TriEdge → Bool) : ℝ :=
  ∏ᶠ e ∈ {e | ω e = true} ∩ {e | e.v ∈ torusDomain n₁ n₂}, w e

theorem torusTilingWeight_def (n₁ n₂ : ℕ) (w : TriEdge → ℝ) (ω : TriEdge → Bool) :
    torusTilingWeight n₁ n₂ w ω = ∏ᶠ e ∈ {e | ω e = true} ∩ {e | e.v ∈ torusDomain n₁ n₂}, w e :=
  (rfl)

/-- The weight of a configuration is nonnegative for a nonnegative weight. -/
theorem torusTilingWeight_nonneg {w : TriEdge → ℝ} (hw : ∀ e, 0 ≤ w e) (ω : TriEdge → Bool) :
    0 ≤ torusTilingWeight n₁ n₂ w ω :=
  finprod_nonneg fun _ => finprod_nonneg fun _ => hw _

/-- The weight of a configuration as a finite product over the edges with initial vertex in the
fundamental domain. -/
theorem torusTilingWeight_eq_prod (n₁ n₂ : ℕ) (w : TriEdge → ℝ) (ω : TriEdge → Bool) :
    torusTilingWeight n₁ n₂ w ω =
      ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ {e | ω e = true}),
        w e := by
  rw [torusTilingWeight_def, finprod_mem_inter_torusDomain_eq_prod]

/-- The torus partition function as a sum of weights over the torus tiling configurations. -/
theorem torusPartitionFunction_eq_sum_torusTilingWeight (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (w : TriEdge → ℝ) :
    torusPartitionFunction n₁ n₂ w =
      ∑ ω ∈ (finite_torusTilingConfigurations hn₁ hn₂).toFinset, torusTilingWeight n₁ n₂ w ω := by
  rw [torusPartitionFunction_def]
  exact finsum_mem_setOf_eq_sum_setOf_eq_true (finite_setOf_isTorusTiling hn₁ hn₂) _

/-! ### Type weights -/

/-- **The weight of a torus tiling for type weights** is the product of the type weights of the
directions it picks at the white faces of the fundamental domain. -/
theorem torusTilingWeight_eq_prod_torusChoice [NeZero n₁] [NeZero n₂] {ω : TriEdge → Bool}
    (hω : ω ∈ torusTilingConfigurations n₁ n₂) (t : Fin 3 → ℝ) :
    torusTilingWeight n₁ n₂ (fun e => t e.k) ω = ∏ u, t (torusChoice n₁ n₂ {e | ω e = true} u) := by
  classical
  rw [torusTilingWeight_eq_prod]
  convert (prod_edge_torusChoice_eq_prod (w := fun e => t e.k) hω fun _ _ _ => rfl).symm using 1
  · congr 1
    ext e
    simp
  · simp

/-- For type weights, translating a torus tiling configuration keeps its weight. -/
theorem torusTilingWeight_vadd [NeZero n₁] [NeZero n₂] {ω : TriEdge → Bool}
    (hω : ω ∈ torusTilingConfigurations n₁ n₂) (t : Fin 3 → ℝ) (v : ℤ × ℤ) :
    torusTilingWeight n₁ n₂ (fun e => t e.k) (v +ᵥ ω) =
      torusTilingWeight n₁ n₂ (fun e => t e.k) ω := by
  rw [torusTilingWeight_eq_prod_torusChoice ((vadd_mem_torusTilingConfigurations_iff v).2 hω),
    torusTilingWeight_eq_prod_torusChoice hω, setOf_vadd_eq_true]
  simp_rw [IsTorusTiling.torusChoice_vadd hω]
  exact Fintype.prod_equiv (Equiv.subRight (torusIndex n₁ n₂ v)) _ _ fun _ => rfl

/-! ### The Boltzmann measure -/

variable [NeZero n₁] [NeZero n₂]

variable (n₁ n₂) in
/-- **The torus Boltzmann measure** `μ^w_{n₁,n₂}`: the measure on configurations giving each
torus tiling configuration `ω` the mass `ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / Z)`, with `Z`
the torus partition function. For a nonnegative weight with `Z > 0` it is a probability measure
(`TauCeti.isProbabilityMeasure_torusBoltzmannMeasure`). -/
noncomputable def torusBoltzmannMeasure (w : TriEdge → ℝ) : Measure (TriEdge → Bool) :=
  finiteBoltzmannMeasure (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂))
    (torusTilingWeight n₁ n₂ w)

theorem torusBoltzmannMeasure_def (w : TriEdge → ℝ) :
    torusBoltzmannMeasure n₁ n₂ w =
      finiteBoltzmannMeasure (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂))
        (torusTilingWeight n₁ n₂ w) :=
  (rfl)

/-- The mass of a set `A` under the torus Boltzmann measure is the sum of the masses of the torus
tiling configurations in `A`. -/
theorem torusBoltzmannMeasure_apply (w : TriEdge → ℝ) (A : Set (TriEdge → Bool)) :
    torusBoltzmannMeasure n₁ n₂ w A =
      ∑ ω ∈ (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        A.indicator (fun ω =>
          ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / torusPartitionFunction n₁ n₂ w)) ω := by
  rw [torusBoltzmannMeasure_def, finiteBoltzmannMeasure_apply,
    torusPartitionFunction_eq_sum_torusTilingWeight (NeZero.pos n₁) (NeZero.pos n₂)]

/-- The torus Boltzmann measure gives a torus tiling configuration `ω` the mass
`ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / Z)`. -/
theorem torusBoltzmannMeasure_singleton (w : TriEdge → ℝ) {ω : TriEdge → Bool}
    (hω : ω ∈ torusTilingConfigurations n₁ n₂) :
    torusBoltzmannMeasure n₁ n₂ w {ω} =
      ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / torusPartitionFunction n₁ n₂ w) := by
  rw [torusBoltzmannMeasure_def, finiteBoltzmannMeasure_singleton _ _ hω,
    torusPartitionFunction_eq_sum_torusTilingWeight (NeZero.pos n₁) (NeZero.pos n₂)]

/-- The torus Boltzmann measure is carried by the torus tiling configurations. -/
theorem torusBoltzmannMeasure_compl_eq_zero (w : TriEdge → ℝ) :
    torusBoltzmannMeasure n₁ n₂ w (torusTilingConfigurations n₁ n₂)ᶜ = 0 :=
  finiteBoltzmannMeasure_compl_eq_zero _ _

/-- **The torus Boltzmann measure is a probability measure** for a nonnegative weight with
positive torus partition function. -/
theorem isProbabilityMeasure_torusBoltzmannMeasure {w : TriEdge → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hZ : 0 < torusPartitionFunction n₁ n₂ w) :
    IsProbabilityMeasure (torusBoltzmannMeasure n₁ n₂ w) := by
  rw [torusPartitionFunction_eq_sum_torusTilingWeight (NeZero.pos n₁) (NeZero.pos n₂)] at hZ
  exact isProbabilityMeasure_finiteBoltzmannMeasure _
    (fun ω _ => torusTilingWeight_nonneg hw ω) hZ

/-- **At unit weights the torus Boltzmann measure is uniform** on the torus tiling
configurations. -/
theorem torusBoltzmannMeasure_one :
    torusBoltzmannMeasure n₁ n₂ (fun _ => 1) = uniformOn (torusTilingConfigurations n₁ n₂) := by
  have hw : torusTilingWeight n₁ n₂ (fun _ => 1) = fun _ => 1 :=
    funext fun ω => by simp [torusTilingWeight_def]
  rw [torusBoltzmannMeasure_def, hw]
  exact finiteBoltzmannMeasure_const_eq_uniformOn _ one_ne_zero

/-- **Edge probabilities at unit weights.** Under the unit-weight torus Boltzmann measure an edge
`e` is present with probability the proportion of the direction choices `f` making
`u ↦ torusColumn u (f u)` bijective that pick the direction of `e` at the class of its white
face. -/
theorem torusBoltzmannMeasure_one_real_setOf_apply (e : TriEdge) :
    (torusBoltzmannMeasure n₁ n₂ fun _ => 1).real {ω | ω e = true} =
      Nat.card {f : Fin n₁ × Fin n₂ → Fin 3 // Function.Bijective (fun u => torusColumn u (f u)) ∧
          e.k = f (torusIndex n₁ n₂ e.whiteFace.v)} /
        Nat.card {f : Fin n₁ × Fin n₂ → Fin 3 //
          Function.Bijective fun u => torusColumn u (f u)} := by
  have hset : torusTilingConfigurations n₁ n₂ ∩ {ω | ω e = true} =
      {ω | ω ∈ torusTilingConfigurations n₁ n₂ ∧
        e.k = torusChoice n₁ n₂ {e | ω e = true} (torusIndex n₁ n₂ e.whiteFace.v)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun hω =>
      (mem_torusTilingConfigurations.1 hω).mem_iff_k_eq_torusChoice (e := e)
  -- the numerator: configurations containing `e`
  have hA : (torusTilingConfigurations n₁ n₂ ∩ {ω | ω e = true}).ncard =
      Nat.card {f : Fin n₁ × Fin n₂ → Fin 3 // Function.Bijective (fun u => torusColumn u (f u)) ∧
          e.k = f (torusIndex n₁ n₂ e.whiteFace.v)} := by
    rw [hset]
    exact ncard_setOf_torusTilingConfigurations fun f => e.k = f (torusIndex n₁ n₂ e.whiteFace.v)
  -- the denominator: all configurations
  have hT : (torusTilingConfigurations n₁ n₂).ncard =
      Nat.card {f : Fin n₁ × Fin n₂ → Fin 3 //
        Function.Bijective fun u => torusColumn u (f u)} := by
    simpa only [and_true, Set.ofPred_mem_eq] using
      ncard_setOf_torusTilingConfigurations (n₁ := n₁) (n₂ := n₂) fun _ => True
  rw [measureReal_def, torusBoltzmannMeasure_one, Probability.uniformOn_toReal]
  simp only [Nat.card_coe_set_eq, hA, hT]

/-- **For type weights the torus Boltzmann measure is invariant under all of `ℤ²`**: this holds
for every weight `w` with `w e = t e.k` for all edges `e`, such as the unit weight `fun _ => 1`. -/
theorem vaddInvariantMeasure_torusBoltzmannMeasure {w : TriEdge → ℝ} (t : Fin 3 → ℝ)
    (hw : ∀ e, w e = t e.k) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (torusBoltzmannMeasure n₁ n₂ w) := by
  obtain rfl : w = fun e => t e.k := funext hw
  refine ⟨fun v A _ => ?_⟩
  rw [torusBoltzmannMeasure_apply, torusBoltzmannMeasure_apply]
  refine Finset.sum_nbij' (v +ᵥ ·) (-v +ᵥ ·) (fun ω hω => ?_) (fun ω hω => ?_)
    (fun ω _ => neg_vadd_vadd v ω) (fun ω _ => vadd_neg_vadd v ω) fun ω hω => ?_
  · simpa using hω
  · simpa using hω
  · have hω' :=
      (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).mem_toFinset.1 hω
    by_cases hA : v +ᵥ ω ∈ A
    · rw [Set.indicator_of_mem (Set.mem_preimage.2 hA), Set.indicator_of_mem hA,
        torusTilingWeight_vadd hω']
    · rw [Set.indicator_of_notMem (mt Set.mem_preimage.1 hA), Set.indicator_of_notMem hA]

/-- The torus Boltzmann measure for a weight written as a type weight `fun e => t e.k` is invariant
under all of `ℤ²`; see `TauCeti.vaddInvariantMeasure_torusBoltzmannMeasure` for other weights. -/
instance instVAddInvariantMeasureTorusBoltzmannMeasure (t : Fin 3 → ℝ) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool)
      (torusBoltzmannMeasure n₁ n₂ fun e => t e.k) :=
  vaddInvariantMeasure_torusBoltzmannMeasure t fun _ => rfl

end TauCeti

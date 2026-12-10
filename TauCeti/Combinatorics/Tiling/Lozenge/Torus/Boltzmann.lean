/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Leibniz
public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Measure
public import TauCeti.Data.Set.BoolIndicator
public import TauCeti.MeasureTheory.Measure.Dirac
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.UniformSampling
import Mathlib.MeasureTheory.Measure.Real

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
the Boltzmann measure are invariant under all of `ℤ²`. Counting the lozenges of each type per
fundamental domain, the weight of a torus tiling with height change `(h₁, h₂)` is
`t₁^{n₂ h₁} t₂^{n₁ h₂} t₃^{n₁ n₂ − n₂ h₁ − n₁ h₂}`, so it depends only on the height change
(`TauCeti.torusTilingWeight_eq_pow_heightChange`). Hence `μ^w_{n₁,n₂}` is a mixture of the uniform
measures `μ^{(a,b)}_{n₁,n₂}` on the torus tilings of a fixed height change
(`TauCeti.torusBoltzmannMeasure_typeWeight_eq_sum`), and so shares their local properties, such as
the cylinder identities of lozenge Gibbs measures on windows that fit in the torus.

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
* `TauCeti.torusTilingWeight_eq_pow_heightChange`: for type weights the weight of a torus tiling is
  determined by its height change.
* `TauCeti.torusBoltzmannMeasure_typeWeight_eq_sum`: for type weights `μ^w_{n₁,n₂}` is a mixture of
  the torus measures `μ^{(a,b)}_{n₁,n₂}`.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Lemma 4 and Section 5.4.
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

/-- The points of the fundamental domain with a property `P` are counted over
`[0, n₁) × [0, n₂)` in `ℕ²`. -/
private theorem card_filter_torusPoint (P : ℤ × ℤ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : Fin n₁ × Fin n₂ => P (torusPoint u)).card =
      ((Finset.range n₁ ×ˢ Finset.range n₂).filter
        fun p : ℕ × ℕ => P ((p.1 : ℤ), (p.2 : ℤ))).card := by
  refine Finset.card_bij (fun u _ => ((u.1 : ℕ), (u.2 : ℕ))) (fun u hu => ?_)
    (fun u _ u' _ h => ?_) fun p hp => ?_
  · simpa [torusPoint_def] using hu
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), by simpa [torusPoint_def] using hp.2, rfl⟩

open Classical in
/-- **The weight of a torus tiling for type weights depends only on its height change.** A torus
tiling with height change `(h₁, h₂)` has `n₂ h₁` lozenges of type 1, `n₁ h₂` of type 2 and
`n₁ n₂ − n₂ h₁ − n₁ h₂` of type 3 per fundamental domain, so its weight is
`t₁^{n₂ h₁} t₂^{n₁ h₂} t₃^{n₁ n₂ − n₂ h₁ − n₁ h₂}`, with `t₁, t₂, t₃` the values of `t` at the
directions `0, 1, 2`. The natural subtraction is exact by
`TauCeti.IsTorusTiling.heightChange_le`. -/
theorem torusTilingWeight_eq_pow_heightChange [NeZero n₁] [NeZero n₂] {ω : TriEdge → Bool}
    (hω : ω ∈ torusTilingConfigurations n₁ n₂) (t : Fin 3 → ℝ) :
    torusTilingWeight n₁ n₂ (fun e => t e.k) ω =
      t 0 ^ (n₂ * (heightChange n₁ n₂ {e | ω e = true}).1) *
        t 1 ^ (n₁ * (heightChange n₁ n₂ {e | ω e = true}).2) *
          t 2 ^ (n₁ * n₂ - n₂ * (heightChange n₁ n₂ {e | ω e = true}).1 -
            n₁ * (heightChange n₁ n₂ {e | ω e = true}).2) := by
  have hM : IsTorusTiling n₁ n₂ {e | ω e = true} := hω
  -- The number of white faces of the fundamental domain picking the direction `k` is the number
  -- of edges of direction `k` of the tiling at the white faces of the fundamental domain.
  have hcard : ∀ k : Fin 3,
      (Finset.univ.filter fun u => torusChoice n₁ n₂ {e | ω e = true} u = k).card =
        ((Finset.range n₁ ×ˢ Finset.range n₂).filter fun p : ℕ × ℕ =>
          (⟨((p.1 : ℤ), (p.2 : ℤ)), true⟩ : TriFace).edge k ∈ {e | ω e = true}).card := fun k => by
    simp_rw [eq_comm (a := torusChoice n₁ n₂ _ _), ← hM.isTiling.edge_mem_iff_eq_torusChoice]
    exact card_filter_torusPoint fun v => (⟨v, true⟩ : TriFace).edge k ∈ {e | ω e = true}
  have h₀ := hcard 0
  have h₁ := hcard 1
  have h₂ := hcard 2
  simp only [TriFace.edge_mk_true, Fin.reduceEq, ite_false, ite_true, Prod.mk_add_mk, add_zero]
    at h₀ h₁ h₂
  have ht₀ := hM.card_filter_type_one 0 0
  have ht₁ := hM.card_filter_type_two 1 0
  have ht₂ := hM.add_card_filter_type_three 0 0
  simp only [zero_add] at ht₀ ht₁ ht₂
  simp only [add_comm (1 : ℤ)] at ht₁
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := torusChoice n₁ n₂ {e | ω e = true}) fun _ _ => Finset.mem_univ _
  rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hsum
  rw [torusTilingWeight_eq_prod_torusChoice hω, ← Finset.prod_fiberwise' Finset.univ _ t]
  simp only [Finset.prod_const, Fin.prod_univ_three]
  congr 3 <;> omega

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

open Classical in
/-- The torus tiling configurations in `A` with height change `(a, b)` carry the mass of `A` under
the `(a, b)` summand of `TauCeti.torusBoltzmannMeasure_typeWeight_eq_sum`. -/
private theorem sum_filter_heightChange_eq (t : Fin 3 → ℝ) (A : Set (TriEdge → Bool))
    (ab : ℕ × ℕ) :
    ∑ ω ∈ (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).toFinset with
        heightChange n₁ n₂ {e | ω e = true} = ab,
      A.indicator (fun ω => ENNReal.ofReal (torusTilingWeight n₁ n₂ (fun e => t e.k) ω /
        torusPartitionFunction n₁ n₂ (fun e => t e.k))) ω =
      (ENNReal.ofReal (t 0 ^ (n₂ * ab.1) * t 1 ^ (n₁ * ab.2) *
          t 2 ^ (n₁ * n₂ - n₂ * ab.1 - n₁ * ab.2) *
          (torusConfigurations n₁ n₂ ab.1 ab.2).ncard /
          torusPartitionFunction n₁ n₂ (fun e => t e.k)) •
        torusHeightMeasure n₁ n₂ ab.1 ab.2) A := by
  set Z := torusPartitionFunction n₁ n₂ (fun e => t e.k)
  set S := (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).toFinset
  set T := torusConfigurations n₁ n₂ ab.1 ab.2
  set φ := t 0 ^ (n₂ * ab.1) * t 1 ^ (n₁ * ab.2) * t 2 ^ (n₁ * n₂ - n₂ * ab.1 - n₁ * ab.2)
  have hT : T.Finite := finite_torusConfigurations (NeZero.pos n₁) (NeZero.pos n₂) ab.1 ab.2
  -- On the fibre of `(a, b)` every torus tiling has mass `φ / Z`.
  have hfib : ∑ ω ∈ S with heightChange n₁ n₂ {e | ω e = true} = ab, A.indicator (fun ω =>
      ENNReal.ofReal (torusTilingWeight n₁ n₂ (fun e => t e.k) ω / Z)) ω =
      ∑ ω ∈ S with heightChange n₁ n₂ {e | ω e = true} = ab,
        A.indicator (fun _ => ENNReal.ofReal (φ / Z)) ω := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hω
    obtain ⟨hω, rfl⟩ := hω
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA,
        torusTilingWeight_eq_pow_heightChange hω]
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA]
  -- The torus tilings in `A` with height change `(a, b)` are those of the fibre.
  have hcard : ((S.filter fun ω => heightChange n₁ n₂ {e | ω e = true} = ab).filter
      (· ∈ A)).card = (T ∩ A).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext ω
    simp [S, T, and_assoc]
  rw [hfib]
  simp only [Set.indicator_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rw [hcard, smul_apply, smul_eq_mul,
    ← ofReal_measureReal (μ := torusHeightMeasure n₁ n₂ ab.1 ab.2), torusHeightMeasure_real_apply,
    ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  -- When there is no torus tiling with height change `(a, b)` both sides vanish.
  rcases Nat.eq_zero_or_pos T.ncard with h | h
  · have : (T ∩ A).ncard = 0 :=
      Nat.eq_zero_of_le_zero (h ▸ Set.ncard_le_ncard Set.inter_subset_left hT)
    simp [this, h]
  · have hN : (T.ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp only [T] at hN ⊢
    rw [div_mul_div_comm, mul_right_comm φ, mul_div_mul_right _ _ hN]
    ring

/-- **For type weights the torus Boltzmann measure is a mixture of the torus measures
`μ^{(a,b)}_{n₁,n₂}`.** All torus tilings with height change `(a, b)` have the same weight
`t₁^{n₂ a} t₂^{n₁ b} t₃^{n₁ n₂ − n₂ a − n₁ b}`
(`TauCeti.torusTilingWeight_eq_pow_heightChange`), so conditioned on the height change `(a, b)` the
measure `μ^w_{n₁,n₂}` is uniform; `(a, b)` itself has probability the weight times the number of
torus tilings with height change `(a, b)`, divided by the partition function. The height changes
range over `[0, n₁] × [0, n₂]` by `TauCeti.IsTorusTiling.heightChange_le`. -/
theorem torusBoltzmannMeasure_typeWeight_eq_sum (t : Fin 3 → ℝ) :
    torusBoltzmannMeasure n₁ n₂ (fun e => t e.k) =
      ∑ ab ∈ Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1),
        ENNReal.ofReal (t 0 ^ (n₂ * ab.1) * t 1 ^ (n₁ * ab.2) *
            t 2 ^ (n₁ * n₂ - n₂ * ab.1 - n₁ * ab.2) *
            (torusConfigurations n₁ n₂ ab.1 ab.2).ncard /
            torusPartitionFunction n₁ n₂ (fun e => t e.k)) •
          torusHeightMeasure n₁ n₂ ab.1 ab.2 := by
  classical
  ext A -
  rw [torusBoltzmannMeasure_apply, FunLike.coe_sum, Finset.sum_apply]
  -- Group the torus tiling configurations by their height change, which lies in
  -- `[0, n₁] × [0, n₂]`.
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω => heightChange n₁ n₂ {e | ω e = true})
    (t := Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)) fun ω hω => ?_]
  · exact Finset.sum_congr rfl fun ab _ => sum_filter_heightChange_eq t A ab
  have hle := ((finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).mem_toFinset.1
    hω : IsTorusTiling n₁ n₂ {e | ω e = true}).heightChange_le
  simp only [Finset.mem_product, Finset.mem_range]
  constructor <;> nlinarith [NeZero.pos n₁, NeZero.pos n₂]

end TauCeti

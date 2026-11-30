/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Leibniz
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Boltzmann measures on torus tilings

For `n₁, n₂ ≥ 1` and an edge weight `w`, the torus Boltzmann measure `μ^w_{n₁,n₂}` is the measure
on configurations `ω : TriEdge → Bool` giving each configuration whose edge set is an `n₁ × n₂`
torus tiling `M` the mass `∏_{e ∈ M, e.v ∈ [0,n₁) × [0,n₂)} w(e) / Z`, where `Z` is the torus
partition function `TauCeti.torusPartitionFunction n₁ n₂ w`. For a nonnegative weight with
positive partition function it is a probability measure, and for positive weights the partition
function is positive.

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

* `TauCeti.torusBoltzmannMeasure_singleton`, `TauCeti.torusBoltzmannMeasure_compl`: the mass of a
  torus tiling, and the measure is carried by torus tilings.
* `TauCeti.isProbabilityMeasure_torusBoltzmannMeasure`, `TauCeti.torusPartitionFunction_pos`: for
  nonnegative weights with positive partition function it is a probability measure, and positive
  weights have positive partition function.
* `TauCeti.instVAddInvariantMeasureTorusBoltzmannMeasure`: for type weights it is invariant under
  all of `ℤ²`.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Section 2.2.2.
-/

public section

open MeasureTheory Pointwise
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
  (finite_setOf_isTorusTiling hn₁ hn₂).preimage fun ω _ ω' _ h => funext fun e => by
    simpa using Set.ext_iff.1 h e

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

open Classical in
/-- The weight of a configuration as a finite product over the edges with initial vertex in the
fundamental domain. -/
theorem torusTilingWeight_eq_prod (n₁ n₂ : ℕ) (w : TriEdge → ℝ) (ω : TriEdge → Bool) :
    torusTilingWeight n₁ n₂ w ω =
      ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ {e | ω e = true}),
        w e := by
  rw [torusTilingWeight_def, ← finprod_mem_finset_eq_prod]
  congr 1
  ext e
  simp [and_comm]

/-- The torus partition function as a sum of weights over the torus tiling configurations. -/
theorem torusPartitionFunction_eq_sum_torusTilingWeight (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (w : TriEdge → ℝ) :
    torusPartitionFunction n₁ n₂ w =
      ∑ ω ∈ (finite_torusTilingConfigurations hn₁ hn₂).toFinset, torusTilingWeight n₁ n₂ w ω := by
  classical
  rw [← finsum_mem_eq_finite_toFinset_sum, torusPartitionFunction_def]
  refine (finsum_mem_eq_of_bijOn (fun ω : TriEdge → Bool => {e | ω e = true})
    ⟨fun ω hω => hω, fun ω _ ω' _ h => funext fun e => by simpa using Set.ext_iff.1 h e,
      fun M hM => ⟨fun e => decide (e ∈ M), ?_, ?_⟩⟩ fun _ _ => rfl).symm
  · simpa only [mem_torusTilingConfigurations, decide_eq_true_eq, Set.ofPred_mem_eq,
      Set.mem_ofPred_eq] using hM
  · simp only [decide_eq_true_eq, Set.ofPred_mem_eq]

/-- For a positive weight the torus partition function is positive, for `n₁, n₂ ≥ 1`: the torus
has a tiling (the tiling by lozenges of type `3`). -/
theorem torusPartitionFunction_pos (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {w : TriEdge → ℝ}
    (hw : ∀ e, 0 < w e) : 0 < torusPartitionFunction n₁ n₂ w := by
  classical
  obtain ⟨M, hM, -⟩ := (exists_isTorusTiling_heightChange_eq_iff hn₁ hn₂ (a := 0) (b := 0)).2
    (by simp)
  rw [torusPartitionFunction_eq_sum hn₁ hn₂]
  exact Finset.sum_pos (fun M' _ => Finset.prod_pos fun e _ => hw e)
    ⟨M, (finite_setOf_isTorusTiling hn₁ hn₂).mem_toFinset.2 hM⟩

/-! ### Type weights -/

/-- **Translating a torus tiling shifts its directions.** The direction picked by `v +ᵥ M` at the
white face of `u` is the one picked by `M` at `u − [v]`. -/
theorem IsTorusTiling.torusChoice_vadd [NeZero n₁] [NeZero n₂] {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) (v : ℤ × ℤ) (u : Fin n₁ × Fin n₂) :
    torusChoice n₁ n₂ (v +ᵥ M) u = torusChoice n₁ n₂ M (u - torusIndex n₁ n₂ v) := by
  have key : ∀ k, (⟨torusPoint u, true⟩ : TriFace).edge k ∈ v +ᵥ M ↔
      (⟨torusPoint (u - torusIndex n₁ n₂ v), true⟩ : TriFace).edge k ∈ M := fun k => by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, TriFace.edge_mk_true, TriFace.edge_mk_true,
      TriEdge.vadd_mk]
    refine h.mem_iff_of_torusIndex_eq ?_ k
    split_ifs <;> simp [map_add, map_neg, torusIndex_torusPoint, sub_eq_neg_add, add_assoc]
  refine torusChoice_eq_of_unique ((key _).2 ((h.isTiling.edge_mem_iff_eq_torusChoice _).2 rfl))
    fun k hk => (h.isTiling.edge_mem_iff_eq_torusChoice _).1 ((key k).1 hk)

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
  ∑ ω ∈ (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
    ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / torusPartitionFunction n₁ n₂ w) • Measure.dirac ω

theorem torusBoltzmannMeasure_def (w : TriEdge → ℝ) :
    torusBoltzmannMeasure n₁ n₂ w =
      ∑ ω ∈ (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / torusPartitionFunction n₁ n₂ w) •
          Measure.dirac ω :=
  (rfl)

/-- The mass of a set `A` under the torus Boltzmann measure is the sum of the masses of the torus
tiling configurations in `A`. -/
theorem torusBoltzmannMeasure_apply (w : TriEdge → ℝ) (A : Set (TriEdge → Bool)) :
    torusBoltzmannMeasure n₁ n₂ w A =
      ∑ ω ∈ (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        A.indicator (fun ω =>
          ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / torusPartitionFunction n₁ n₂ w)) ω := by
  rw [torusBoltzmannMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- The torus Boltzmann measure gives a torus tiling configuration `ω` the mass
`ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / Z)`. -/
theorem torusBoltzmannMeasure_singleton (w : TriEdge → ℝ) {ω : TriEdge → Bool}
    (hω : ω ∈ torusTilingConfigurations n₁ n₂) :
    torusBoltzmannMeasure n₁ n₂ w {ω} =
      ENNReal.ofReal (torusTilingWeight n₁ n₂ w ω / torusPartitionFunction n₁ n₂ w) := by
  rw [torusBoltzmannMeasure_apply, Finset.sum_eq_single_of_mem ω
    ((finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).mem_toFinset.2 hω)
    fun ω' _ hne => Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne) _]
  exact Set.indicator_of_mem rfl _

/-- The torus Boltzmann measure is carried by the torus tiling configurations. -/
theorem torusBoltzmannMeasure_compl (w : TriEdge → ℝ) :
    torusBoltzmannMeasure n₁ n₂ w (torusTilingConfigurations n₁ n₂)ᶜ = 0 := by
  rw [torusBoltzmannMeasure_apply]
  refine Finset.sum_eq_zero fun ω hω => Set.indicator_of_notMem ?_ _
  exact not_not_intro <|
    (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).mem_toFinset.1 hω

/-- **The torus Boltzmann measure is a probability measure** for a nonnegative weight with
positive torus partition function. -/
theorem isProbabilityMeasure_torusBoltzmannMeasure {w : TriEdge → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hZ : 0 < torusPartitionFunction n₁ n₂ w) :
    IsProbabilityMeasure (torusBoltzmannMeasure n₁ n₂ w) := by
  refine ⟨?_⟩
  simp only [torusBoltzmannMeasure_apply, Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => div_nonneg (torusTilingWeight_nonneg hw ω) hZ.le,
    ← Finset.sum_div,
    ← torusPartitionFunction_eq_sum_torusTilingWeight (NeZero.pos n₁) (NeZero.pos n₂),
    div_self hZ.ne', ENNReal.ofReal_one]

/-- **For type weights the torus Boltzmann measure is invariant under all of `ℤ²`.** -/
instance instVAddInvariantMeasureTorusBoltzmannMeasure (t : Fin 3 → ℝ) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool)
      (torusBoltzmannMeasure n₁ n₂ fun e => t e.k) := by
  refine ⟨fun v A _ => ?_⟩
  rw [torusBoltzmannMeasure_apply, torusBoltzmannMeasure_apply]
  refine Finset.sum_nbij' (v +ᵥ ·) (-v +ᵥ ·) (fun ω hω => ?_) (fun ω hω => ?_)
    (fun ω _ => neg_vadd_vadd v ω) (fun ω _ => vadd_neg_vadd v ω) fun ω hω => ?_
  · simpa using hω
  · simpa using hω
  · have hω' :=
      (finite_torusTilingConfigurations (NeZero.pos n₁) (NeZero.pos n₂)).mem_toFinset.1 hω
    by_cases hA : v +ᵥ ω ∈ A
    · rw [Set.indicator_of_mem (by exact hA), Set.indicator_of_mem hA, torusTilingWeight_vadd hω']
    · rw [Set.indicator_of_notMem (by exact hA), Set.indicator_of_notMem hA]

end TauCeti

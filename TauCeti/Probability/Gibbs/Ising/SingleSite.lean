/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The single-site kernels of the Ising model

For the Ising model on `ℤ^d` at inverse temperature `β` and field `h`, both of any sign, the energy
in the volume `{i}` is `-(β S + h) σ_i`, where `S` is the sum of the spins at the `2d` neighbours of
`i` (`TauCeti.hamiltonian_isingPotential_singleton`). So the single-site kernel at `i` gives the
spin at `i` the value `+1` with probability `(1 + tanh (β S + h)) / 2`
(`TauCeti.measureReal_isingKernel_singleton_plusOn`).

A spin takes only two values, so two laws of the spin at `i` differ on every event by at most as
much as their probabilities of the value `+1` differ
(`MeasureTheory.Measure.abs_real_setOf_apply_mem_sub_le_plusOn`).

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Example 6.36, p. 293.
-/

public section

open Finset Function MeasureTheory

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- **The single-site energy of the Ising model** is `-(β S + h) σ_i`, with `S` the sum of the
spins at the neighbours of `i`. -/
theorem hamiltonian_isingPotential_singleton (i : Site d) (ω : Site d → Bool) :
    (isingPotential d β h).hamiltonian {i} ω =
      -(β * ∑ j ∈ (latticeGraph d).neighborFinset i, spin ω j + h) * spin ω i := by
  let P : Finset (Finset (Site d)) := ((latticeGraph d).neighborFinset i).image fun j ↦ {i, j}
  have hP : {i} ∉ P := fun hi ↦ by
    obtain ⟨j, hj, hij⟩ := mem_image.1 hi
    have hji : j ∈ ({i} : Finset (Site d)) := hij ▸ mem_insert_of_mem (mem_singleton_self j)
    exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hj).ne (mem_singleton.1 hji).symm
  have hinj : Set.InjOn (fun j ↦ ({i, j} : Finset (Site d)))
      ((latticeGraph d).neighborFinset i) := fun j hj k _ hjk ↦ by
    beta_reduce at hjk
    have hj' : j ∈ ({i, k} : Finset (Site d)) := hjk ▸ mem_insert_of_mem (mem_singleton_self j)
    exact (mem_insert.1 hj').elim (fun h ↦
      absurd h ((SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hj)).ne') mem_singleton.1
  -- Only the singleton `{i}` and the pairs of `i` with a neighbour contribute.
  have hzero (B : Finset (Site d)) (hB : B ∉ insert {i} P) :
      {B : Finset (Site d) | ¬Disjoint B {i}}.indicator
        (fun B ↦ isingPotential d β h B ω) B = 0 := by
    refine Set.indicator_apply_eq_zero.2 fun hBi ↦ ?_
    have hiB : i ∈ B := by simpa using hBi
    by_contra hne
    have h₀ : isingPotential d β h B ≠ 0 := fun h₀ ↦ hne (congrFun h₀ ω)
    by_cases hj : ∃ j ∈ B, j ≠ i
    · obtain ⟨j, hjB, hji⟩ := hj
      obtain ⟨hadj, rfl⟩ := adj_and_eq_pair_of_isingPotential_ne_zero h₀ hji.symm hiB hjB
      exact hB (mem_insert_of_mem (mem_image_of_mem _ (by simpa using hadj)))
    · push Not at hj
      exact hB (mem_insert.2 (.inl (eq_singleton_iff_unique_mem.2 ⟨hiB, hj⟩)))
  have hmem {B : Finset (Site d)} (hB : i ∈ B) : B ∈ {B : Finset (Site d) | ¬Disjoint B {i}} := by
    simpa using hB
  rw [Potential.hamiltonian_def,
    tsum_subtype {B : Finset (Site d) | ¬Disjoint B {i}} (fun B ↦ isingPotential d β h B ω),
    tsum_eq_sum hzero, sum_insert hP, sum_image hinj,
    Set.indicator_of_mem (hmem (mem_singleton_self i)), isingPotential_singleton,
    sum_congr rfl fun j hj ↦ by
      rw [Set.indicator_of_mem (hmem (mem_insert_self i {j})),
        isingPotential_pair ((SimpleGraph.mem_neighborFinset _ _ _).1 hj)],
    ← mul_sum, ← mul_sum]
  ring

/-- **The single-site kernel of the Ising model.** Given the other spins, the spin at `i` is `+1`
with probability `(1 + tanh (β S + h)) / 2`, with `S` the sum of the spins at the neighbours
of `i`. -/
theorem measureReal_isingKernel_singleton_plusOn (i : Site d) (ω : IsingConfig d) :
    (isingKernel d β h {i} ω).real (plusOn {i}) =
      (1 + Real.tanh (β * ∑ j ∈ (latticeGraph d).neighborFinset i, spin ω.val j + h)) / 2 := by
  set S := ∑ j ∈ (latticeGraph d).neighborFinset i, spin ω.val j
  have hH (s : Bool) : (isingPotential d β h).hamiltonian {i} (update ω.val i s) =
      -(β * S + h) * spin (update ω.val i s) i := by
    have hS : ∑ j ∈ (latticeGraph d).neighborFinset i, spin (update ω.val i s) j = S :=
      sum_congr rfl fun j hj ↦ by
        rw [spin_def, spin_def,
          update_of_ne ((SimpleGraph.mem_neighborFinset _ _ _).1 hj).ne']
    rw [hamiltonian_isingPotential_singleton, hS]
  have hset : plusOn {i} = Subtype.val ⁻¹' {x : Site d → Bool | x i ∈ ({false} : Finset Bool)} := by
    ext x
    simp
  have htrue : spin (update ω.val i true) i = -1 := spin_of_true (update_self ..)
  have hfalse : spin (update ω.val i false) i = 1 := spin_of_false (update_self ..)
  rw [measureReal_def, isingKernel_def, hset, Potential.gibbsKernel_apply_preimage,
    Potential.gibbsDistribution_singleton_apply_setOf_mem _ _ _ _ (MeasurableSet.of_discrete),
    sum_singleton, Fintype.sum_bool, ENNReal.toReal_ofReal (by positivity), hH, hH, htrue, hfalse,
    Real.tanh_eq]
  have := (add_pos (Real.exp_pos (β * S + h)) (Real.exp_pos (-(β * S + h)))).ne'
  simp only [mul_one, mul_neg, neg_neg]
  field_simp
  ring

/-- The spin at `i` takes two values, so under two probability measures the masses of an event
that depends only on this spin differ by at most as much as the probabilities of the
spin `+1`. -/
theorem _root_.MeasureTheory.Measure.abs_real_setOf_apply_mem_sub_le_plusOn
    (μ ν : Measure (IsingConfig d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (i : Site d) (A : Set Bool) :
    |μ.real {x | x.val i ∈ A} - ν.real {x | x.val i ∈ A}| ≤
      |μ.real (plusOn {i}) - ν.real (plusOn {i})| := by
  by_cases hf : false ∈ A <;> by_cases ht : true ∈ A
  · have : {x : IsingConfig d | x.val i ∈ A} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by cases hx : x.val i <;> simp [hx, hf, ht]
    simp [this]
  · have : {x : IsingConfig d | x.val i ∈ A} = plusOn {i} := by
      ext x
      cases hx : x.val i <;> simp [hx, hf, ht]
    rw [this]
  · have : {x : IsingConfig d | x.val i ∈ A} = (plusOn {i})ᶜ := by
      ext x
      cases hx : x.val i <;> simp [hx, hf, ht]
    rw [this, probReal_compl_eq_one_sub (measurableSet_plusOn _),
      probReal_compl_eq_one_sub (measurableSet_plusOn _), sub_sub_sub_cancel_left, abs_sub_comm]
  · have : {x : IsingConfig d | x.val i ∈ A} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ↦ by cases hx : x.val i <;> simp [hx, hf, ht]
    simp [this]

end TauCeti

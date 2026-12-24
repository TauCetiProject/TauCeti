/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.LinearMap.SurjectionCount

/-!
# Almost all linear maps from a large free module to a finite module are surjective

For a finite module `M` over any ring `R`, the proportion of surjections among the linear maps
`R ^ k → M` tends to `1` as `k` grows (`TauCeti.tendsto_natCard_linearMap_surjective_div`).
Together with `TauCeti.natCard_linearMap_surjective_eq_mul`, which counts surjections by their
kernels, this computes weighted counts `∑ 1 / |Aut M|` of finite modules as limits of counts of
submodules of free modules, as Cohen and Lenstra do for finite abelian groups.

## References

* H. Cohen and H. W. Lenstra, *Heuristics on class groups of number fields*, in *Number Theory
  Noordwijkerhout 1983*, Lecture Notes in Math. 1068, Springer, 1984, §3.
-/

public section

namespace TauCeti

open Filter Module Submodule Topology

variable {R : Type*} [Ring R]

/-- **Many random elements generate a finite module.** For a finite module `M`, the proportion of
the linear maps `R ^ k → M`, that is of the `k`-tuples of elements of `M`, which are surjective
tends to `1` as `k` tends to infinity. -/
theorem tendsto_natCard_linearMap_surjective_div (M : Type*) [AddCommGroup M] [Module R M]
    [Finite M] :
    Tendsto (fun k : ℕ ↦ (Nat.card {f : (Fin k → R) →ₗ[R] M // Function.Surjective f} : ℝ) /
      Nat.card M ^ k) atTop (𝓝 1) := by
  have hM : (0 : ℝ) < Nat.card M := by exact_mod_cast Nat.card_pos
  -- Linear maps out of `R ^ k` are `k`-tuples, and surjections are the generating ones.
  have hcard (k : ℕ) : Nat.card {f : (Fin k → R) →ₗ[R] M // Function.Surjective f} +
      Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} = Nat.card M ^ k := by
    rw [← Nat.card_congr (((Pi.basisFun R (Fin k)).constr ℕ).toEquiv.subtypeEquiv
        (p := fun v ↦ span R (Set.range v) = ⊤) fun v ↦ by
      rw [← LinearMap.range_eq_top, LinearEquiv.coe_toEquiv, Basis.constr_range]),
      ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_fun, Nat.card_fin]
  have hlim : Tendsto (fun k : ℕ ↦ 1 - (Nat.card (Submodule R M) : ℝ) * 2⁻¹ ^ k) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_mul (Nat.card (Submodule R M) : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun k ↦ ?_) fun k ↦ ?_
  · have h : (Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} : ℝ) ≤
        Nat.card (Submodule R M) * 2⁻¹ ^ k * Nat.card M ^ k := by
      rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
      exact_mod_cast two_pow_mul_natCard_span_range_ne_top_le (R := R) M k
    have h' : (Nat.card {f : (Fin k → R) →ₗ[R] M // Function.Surjective f} : ℝ) +
        Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} = Nat.card M ^ k := by
      exact_mod_cast hcard k
    rw [le_div_iff₀ (pow_pos hM k), sub_mul, one_mul]
    linarith
  · rw [div_le_one (pow_pos hM k)]
    exact_mod_cast (Nat.le_add_right _ _).trans_eq (hcard k)

end TauCeti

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
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.StdBasis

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

/-- The `k`-tuples of elements of a finite module `M` which do not generate `M` make up a
proportion of at most `#{N ≤ M} * 2⁻ᵏ` of all `k`-tuples: each of them lies in a proper submodule,
which contains at most half of the elements of `M`. -/
private theorem natCard_span_range_ne_top_le (M : Type*) [AddCommGroup M] [Module R M] [Finite M]
    (k : ℕ) :
    (Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} : ℝ) ≤
      Nat.card (Submodule R M) * 2⁻¹ ^ k * Nat.card M ^ k := by
  have : Finite (Submodule R M) := .of_injective _ SetLike.coe_injective
  have hhalf (L : Submodule R M) (hL : L ≠ ⊤) : 2 * Nat.card L ≤ Nat.card M := by
    have h := L.toAddSubgroup.one_lt_index_of_ne_top fun h ↦ hL (toAddSubgroup_injective h)
    rw [← L.toAddSubgroup.card_mul_index, mul_comm]
    exact Nat.mul_le_mul_left _ h
  let g : {v : Fin k → M // span R (Set.range v) ≠ ⊤} →
      Σ L : {L : Submodule R M // L ≠ ⊤}, Fin k → L.val :=
    fun v ↦ ⟨⟨_, v.property⟩, fun i ↦ ⟨v.val i, subset_span ⟨i, rfl⟩⟩⟩
  have hg : Function.Injective g := fun v w h ↦ Subtype.ext <| funext fun i ↦
    congrArg (fun p : Σ L : {L : Submodule R M // L ≠ ⊤}, Fin k → L.val ↦ (p.snd i : M)) h
  have := Fintype.ofFinite {L : Submodule R M // L ≠ ⊤}
  calc (Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} : ℝ)
      ≤ ∑ L : {L : Submodule R M // L ≠ ⊤}, (Nat.card L.val : ℝ) ^ k := by
        exact_mod_cast (Nat.card_le_card_of_injective g hg).trans_eq
          (by simp [Nat.card_sigma, Nat.card_fun])
    _ ≤ ∑ _L : {L : Submodule R M // L ≠ ⊤}, (2⁻¹ * Nat.card M : ℝ) ^ k := by
        gcongr with L
        rw [← div_eq_inv_mul, le_div_iff₀' two_pos]
        exact_mod_cast hhalf L.val L.property
    _ ≤ Nat.card (Submodule R M) * 2⁻¹ ^ k * Nat.card M ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc, Finset.card_univ,
          ← Nat.card_eq_fintype_card]
        gcongr
        exact Finite.card_subtype_le _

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
  · have h := natCard_span_range_ne_top_le (R := R) M k
    have h' : (Nat.card {f : (Fin k → R) →ₗ[R] M // Function.Surjective f} : ℝ) +
        Nat.card {v : Fin k → M // span R (Set.range v) ≠ ⊤} = Nat.card M ^ k := by
      exact_mod_cast hcard k
    rw [le_div_iff₀ (pow_pos hM k), sub_mul, one_mul]
    linarith
  · rw [div_le_one (pow_pos hM k)]
    exact_mod_cast (Nat.le_add_right _ _).trans_eq (hcard k)

end TauCeti

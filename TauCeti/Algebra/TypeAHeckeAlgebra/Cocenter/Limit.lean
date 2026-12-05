/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Basic

/-!
# Limits of block-multiplicative traces on the finite Hecke algebras

The elements `ζ_λ` (`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock`), for `λ` a partition of `n`,
span the cocenter of the Hecke algebra `Hₙ` on `n` strands. So every `x : Hₙ` is congruent modulo
commutators to a combination `∑ λ, c λ • ζ_λ`, with coefficients that do not depend on any trace
(`TauCeti.TypeAHeckeAlgebra.exists_sub_sum_mem_commutatorSubmodule`). A trace `τ` then takes the
value `∑ λ, c λ • τ ζ_λ` on `x`.

For a family of traces multiplicative on disjoint blocks of strands, the value on `ζ_λ` is the
product of the values on the cycle words `ζ_(λᵢ)`. Hence convergence on the cycle words implies
convergence everywhere: if block-multiplicative traces `φ a` on the finite Hecke algebras have cycle
values tending to those of a block-multiplicative trace `ψ`, then `φ a x` tends to `ψ x` for every
`x` on any number of strands
(`TauCeti.TypeAHeckeAlgebra.tendsto_apply_of_tendsto_cycleWord`). This is the topological form of
`TauCeti.TypeAHeckeAlgebra.trace_eq_of_cycleWord_values`, which is its case of a constant family.
It lets a trace be approximated by traces of finite models whose cycle values are only
asymptotically correct, as for truncations of infinite product models.

## Main results

* `TauCeti.TypeAHeckeAlgebra.exists_sub_sum_mem_commutatorSubmodule`: every element of the Hecke
  algebra on `n` strands is a combination of the elements `ζ_λ` modulo commutators.
* `TauCeti.TypeAHeckeAlgebra.tendsto_apply_of_tendsto_cycleWord`: convergence of
  block-multiplicative traces on the cycle words implies convergence on every element.

## References

* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7, for the comparison of traces through their cycle values.
-/

public section

open Filter Topology

namespace TauCeti.TypeAHeckeAlgebra

open InfiniteTypeAHeckeAlgebra (cycleBlock cycleBlock_mem_stage)

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- **The elements `ζ_λ` span the cocenter of the finite Hecke algebra.** Every element of the
Hecke algebra on `n` strands is congruent, modulo its commutator submodule, to a combination of the
preimages of the elements `ζ_λ`, for `λ` a partition of `n`. -/
theorem exists_sub_sum_mem_commutatorSubmodule {n : ℕ} (x : TypeAHeckeAlgebra R q n) :
    ∃ c : n.Partition → R, x - ∑ μ, c μ •
        (stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ ∈
      commutatorSubmodule R (TypeAHeckeAlgebra R q n) := by
  have hx : stageEquiv R q n x ∈ Submodule.span R (Set.range fun μ : n.Partition ↦
      (⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩ : InfiniteTypeAHeckeAlgebra.stage R q n)) ⊔
        commutatorSubmodule R (InfiniteTypeAHeckeAlgebra.stage R q n) := by
    rw [InfiniteTypeAHeckeAlgebra.span_cycleBlock_sup_commutatorSubmodule]
    trivial
  obtain ⟨y, hy, k, hk, hyk⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1 hy
  refine ⟨c, ?_⟩
  rw [← algEquiv_apply_mem_commutatorSubmodule_iff (stageEquiv R q n), map_sub, map_sum]
  simpa only [map_smul, AlgEquiv.apply_symm_apply, ← hyk, add_sub_cancel_left] using hk

/-- **Convergence of block-multiplicative traces is detected on the cycle words.** Let `φ a` be
families of trace functionals on the finite Hecke algebras, multiplicative along the block maps
`(x, y) ↦ castAdd x * natAdd y`, and let `ψ` be another such family. If the value of `φ a` on every
cycle word `ζₘ` tends to that of `ψ`, then `φ a x` tends to `ψ x` for every element `x` of the
Hecke algebra on any number of strands. -/
theorem tendsto_apply_of_tendsto_cycleWord [TopologicalSpace R] [IsTopologicalRing R] {α : Type*}
    {l : Filter α} {φ : α → ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R}
    {ψ : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R}
    (hφ : ∀ a n x y, φ a n (x * y) = φ a n (y * x)) (hψ : ∀ n x y, ψ n (x * y) = ψ n (y * x))
    (hφm : ∀ a b c x y, φ a (b + c) (castAdd R q b c x * natAdd R q b c y) = φ a b x * φ a c y)
    (hψm : ∀ a b x y, ψ (a + b) (castAdd R q a b x * natAdd R q a b y) = ψ a x * ψ b y)
    (h : ∀ m, Tendsto (fun a ↦ φ a m (cycleWord q m)) l (𝓝 (ψ m (cycleWord q m))))
    {n : ℕ} (x : TypeAHeckeAlgebra R q n) :
    Tendsto (fun a ↦ φ a n x) l (𝓝 (ψ n x)) := by
  obtain ⟨c, hc⟩ := exists_sub_sum_mem_commutatorSubmodule x
  -- Every trace sees `x` only through the combination of the `ζ_λ` it is congruent to.
  have key (τ : TypeAHeckeAlgebra R q n →ₗ[R] R) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
      τ x = ∑ μ, c μ * τ ((stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) := by
    have := (commutatorSubmodule_le_ker_iff τ).2 hτ hc
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, map_sum] at this
    simpa only [map_smul, smul_eq_mul] using this
  have h₀ : Tendsto (fun a ↦ φ a 0 1) l (𝓝 (ψ 0 1)) := by
    simpa only [cycleWord_zero] using h 0
  simp only [key _ (hφ _ n), key _ (hψ n), apply_stageEquiv_symm_cycleBlock (hφm _),
    apply_stageEquiv_symm_cycleBlock hψm]
  exact tendsto_finsetSum _ fun μ _ ↦
    (h₀.mul (tendsto_multiset_prod _ fun m _ ↦ h m)).const_mul _

end TauCeti.TypeAHeckeAlgebra

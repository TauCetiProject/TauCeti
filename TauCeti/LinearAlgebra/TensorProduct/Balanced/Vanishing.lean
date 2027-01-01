/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact

/-!
# Vanishing of balanced tensors

Let `A` be a ring, not necessarily commutative, `N` a right `A`-module and `M` a left `A`-module.
Every element of `N ⊗_A M` is a finite sum `∑ j, x j ⊗ m j`
(`TauCeti.BalancedTensorProduct.exists_sum_tmul_eq`). If the `m j` generate `M`, such a sum vanishes
exactly when it vanishes for a trivial reason: `x j = ∑ i, z i · b i j` for some `z i ∈ N` and
relations `∑ j, b i j • m j = 0` between the `m j`
(`TauCeti.BalancedTensorProduct.sum_tmul_eq_zero_iff`). For a commutative ring this is Mathlib's
`TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero`. If the `m j` do not generate `M`, the
criterion holds as soon as `N ⊗_A -` preserves the inclusion of their span
(`TauCeti.BalancedTensorProduct.sum_tmul_eq_zero_iff_of_injective_lTensor`).

The rows `b i` may be replaced by any finite family of rows whose span contains them
(`TauCeti.exists_forall_eq_sum_op_smul_of_mem_span`).

Whether such a sum vanishes does not depend on the ground ring
(`TauCeti.BalancedTensorProduct.sum_tmul_eq_zero_iff_int`), so the proof may work over `ℤ`. It
applies right exactness of `N ⊗_A -` to the presentation of `M` with generators `m j`.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4.
-/

public section

open MulOpposite

namespace TauCeti

namespace BalancedTensorProduct

section Semiring

variable {k A M N ι κ : Type*} [CommRing k] [Semiring A] [AddCommGroup M] [Module k M] [Module A M]
  [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N] [Fintype ι] [Fintype κ] {m : ι → M} {x : ι → N}

/-- A sum `∑ j, x j ⊗ m j` whose left entries are combinations of relations between the `m j` is
zero. -/
theorem sum_tmul_eq_zero_of_eq_sum {b : κ → ι → A} {z : κ → N}
    (hx : ∀ j, x j = ∑ i, op (b i j) • z i) (hb : ∀ i, ∑ j, b i j • m j = 0) :
    ∑ j, tmul k A (x j) (m j) = 0 := by
  simp only [hx, sum_tmul, balance]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [← tmul_sum, hb, tmul_zero]

end Semiring

variable {k A M N : Type*} [CommRing k] [Ring A] [AddCommGroup M] [Module k M] [Module A M]
  [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N] [SMul k A] [IsScalarTower k Aᵐᵒᵖ N]
  [IsScalarTower k A M] {ι : Type*} [Fintype ι] {m : ι → M} {x : ι → N}

/-- Vanishing of a sum of pure tensors in `N ⊗_A M` does not depend on the ground ring. -/
theorem sum_tmul_eq_zero_iff_int :
    ∑ j, tmul k A (x j) (m j) = 0 ↔ ∑ j, tmul ℤ A (x j) (m j) = 0 := by
  let φ : BalancedTensorProduct k A N M →+ BalancedTensorProduct ℤ A N M :=
    liftAddHom (curryAddHom (.id _)) fun a n y ↦ by simp [balance]
  let ψ : BalancedTensorProduct ℤ A N M →+ BalancedTensorProduct k A N M :=
    liftAddHom (curryAddHom (.id _)) fun a n y ↦ by simp [balance]
  exact ⟨fun h ↦ by simpa [φ] using congrArg φ h, fun h ↦ by simpa [ψ] using congrArg ψ h⟩

/-- **Vanishing criterion for balanced tensors.** If the `m j` generate the left module `M`, then
`∑ j, x j ⊗ m j = 0` in `N ⊗_A M` if and only if `x j = ∑ i, z i · b i j` for some `z i ∈ N` and
coefficients with `∑ j, b i j • m j = 0` for every `i`. -/
theorem sum_tmul_eq_zero_iff (hm : Submodule.span A (Set.range m) = ⊤) :
    ∑ j, tmul k A (x j) (m j) = 0 ↔ ∃ (r : ℕ) (b : Fin r → ι → A) (z : Fin r → N),
      (∀ j, x j = ∑ i, op (b i j) • z i) ∧ ∀ i, ∑ j, b i j • m j = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, hx, hb⟩ ↦ sum_tmul_eq_zero_of_eq_sum hx hb⟩
  -- The sum also vanishes over the ground ring `ℤ`, over which `A` is an algebra.
  have hℤ := sum_tmul_eq_zero_iff_int.mp h
  -- Tensor the presentation `ker g → A ^ ι → M` of `M` with `N`.
  let g := Fintype.linearCombination A m
  have hg : Function.Surjective g :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination A m).mp hm
  obtain ⟨w, hw⟩ := (lTensor_exact (k := ℤ) (M := N) g.exact_subtype_ker_map hg
    ((piRight ℤ A N ι).symm x)).mp (by
      simpa [g, Fintype.linearCombination_apply_single] using hℤ)
  obtain ⟨r, z, b, rfl⟩ := exists_sum_tmul_eq w
  refine ⟨r, fun i ↦ b i, z, fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa using (congrFun ((LinearEquiv.eq_symm_apply _).mp hw) j).symm
  · exact (Fintype.linearCombination_apply A m _).symm.trans (LinearMap.mem_ker.mp (b i).property)

/-- **Vanishing criterion for balanced tensors, without generators.** If `N ⊗_A -` preserves
injectivity of the inclusion into `M` of the span of the `m j`, then `∑ j, x j ⊗ m j = 0` in
`N ⊗_A M` if and only if `x j = ∑ i, z i · b i j` for some `z i ∈ N` and coefficients with
`∑ j, b i j • m j = 0` for every `i`. -/
theorem sum_tmul_eq_zero_iff_of_injective_lTensor
    (h : Function.Injective (lTensor k N (Submodule.span A (Set.range m)).subtype)) :
    ∑ j, tmul k A (x j) (m j) = 0 ↔ ∃ (r : ℕ) (b : Fin r → ι → A) (z : Fin r → N),
      (∀ j, x j = ∑ i, op (b i j) • z i) ∧ ∀ i, ∑ j, b i j • m j = 0 := by
  let m' (j : ι) : Submodule.span A (Set.range m) := ⟨m j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hm' : Submodule.span A (Set.range m') = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff _ _).mpr rfl
  have hsum : lTensor k N (Submodule.span A (Set.range m)).subtype (∑ j, tmul k A (x j) (m' j)) =
      ∑ j, tmul k A (x j) (m j) := by
    simp only [map_sum, lTensor_tmul, Submodule.subtype_apply, m']
  rw [← hsum, map_eq_zero_iff _ h, sum_tmul_eq_zero_iff hm']
  simp only [← Subtype.coe_inj, m', Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]

end BalancedTensorProduct

end TauCeti

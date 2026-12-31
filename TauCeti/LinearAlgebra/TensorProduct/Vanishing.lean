/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Elements of `M ⊗ N` that vanish in `M ⊗ P`

Let `f : N → P` be a linear map of modules over a commutative ring `R`, and `M` an `R`-module.
Mathlib's equational criterion for vanishing
(`TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero`) says when a sum `∑ᵢ mᵢ ⊗ pᵢ` is zero,
provided that the `mᵢ` generate `M`. This file deduces a description of the kernel of
`M ⊗ N → M ⊗ P` for arbitrary `M`.

## Main results

* `TauCeti.lTensor_eq_zero_iff_exists_vanishesTrivially`: an element of `M ⊗ N` maps to zero in
  `M ⊗ P` exactly when it is a finite sum `∑ᵢ mᵢ ⊗ nᵢ` such that `∑ᵢ mᵢ ⊗ f nᵢ` vanishes trivially.
-/

public section

open Submodule TensorProduct

namespace TauCeti

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {f : N →ₗ[R] P}

/-- An element of `M ⊗[R] N` dies in `M ⊗[R] P` exactly when it can be written as a finite sum
`∑ᵢ mᵢ ⊗ nᵢ` such that `∑ᵢ mᵢ ⊗ f nᵢ` vanishes trivially, that is, by finitely many linear relations
between the `mᵢ`. In Mathlib's `TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero` the `mᵢ` have
to generate `M`; here `M` is arbitrary and the expression is chosen. -/
theorem lTensor_eq_zero_iff_exists_vanishesTrivially {z : M ⊗[R] N} :
    f.lTensor M z = 0 ↔ ∃ (l : ℕ) (m : Fin l → M) (n : Fin l → N),
      z = ∑ i, m i ⊗ₜ n i ∧ VanishesTrivially R m (f ∘ n) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨M₁, hM₁, z₁, rfl⟩ := TensorProduct.exists_of_fg z
    have h₁ : (M₁.subtype).rTensor P (f.lTensor M₁ z₁) = 0 := by
      rwa [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
    obtain ⟨M₂, h, hM₂, h₂⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero hM₁ h₁
    have : Module.Finite R M₂ := Module.Finite.iff_fg.2 hM₂
    obtain ⟨l, m, hm⟩ := Module.Finite.exists_fin (R := R) (M := M₂)
    obtain ⟨n, hn⟩ := exists_eq_sum_tmul_of_span_eq_top hm
      (TensorProduct.comm R M₂ N ((inclusion h).rTensor N z₁))
    replace hn : (inclusion h).rTensor N z₁ = ∑ i, m i ⊗ₜ n i :=
      (TensorProduct.comm R M₂ N).injective (hn.trans (by simp))
    obtain ⟨k, a, y, hy, ha⟩ : VanishesTrivially R m (f ∘ n) :=
      vanishesTrivially_of_sum_tmul_eq_zero R hm <| by
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hn] at h₂
        simpa using h₂
    refine ⟨l, fun i ↦ m i, n, ?_, k, a, y, hy, fun j ↦ by simpa using congrArg M₂.subtype (ha j)⟩
    rw [← subtype_comp_inclusion M₁ M₂ h, LinearMap.rTensor_comp_apply, hn]
    simp
  · rintro ⟨l, m, n, rfl, h⟩
    simpa using sum_tmul_eq_zero_of_vanishesTrivially R h

end TauCeti

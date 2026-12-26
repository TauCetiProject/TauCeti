/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor
public import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Tensor zero-divisors among module maps

Over a field one can detect a nonzero tensor of maps on a single pure tensor.
Conversely, multiplication by a nonzero nonunit annihilates the quotient map
onto the corresponding principal quotient under tensor product.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u

/-- A scalar acting on the regular module is a tensor zero-divisor precisely
when it is nonzero and fails to be a unit. -/
theorem isTensorZeroDivisorHom_smul_id_iff {R : Type u} [CommRing R] (a : R) :
    IsTensorZeroDivisorHom (a • 𝟙 (ModuleCat.of R R)) ↔ a ≠ 0 ∧ ¬ IsUnit a := by
  rw [isTensorZeroDivisorHom_iff]
  constructor
  · rintro ⟨ha, M, N, g, hg, h⟩
    refine ⟨fun e ↦ ha (by simp [e]), fun hu ↦ hg ?_⟩
    ext x
    have e := congrArg (fun f ↦ f.hom ((1 : R) ⊗ₜ[R] x)) h
    change (a • (1 : R)) ⊗ₜ[R] g x = 0 at e
    have eq := congrArg (TensorProduct.lid R N) e
    simpa [hu.smul_eq_zero] using eq
  · rintro ⟨ha, hu⟩
    let I := Ideal.span ({a} : Set R)
    let g : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ I) := ModuleCat.ofHom I.mkQ
    refine ⟨?_, _, _, g, ?_, ?_⟩
    · intro h
      have e := congrArg (fun f ↦ f.hom (1 : R)) h
      exact ha (by simpa using (show a * 1 = 0 from e))
    · intro h
      have e := congrArg (fun f ↦ f.hom (1 : R)) h
      exact hu (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one I).mpr
        (Submodule.Quotient.mk_eq_zero I |>.mp e)))
    · apply ModuleCat.MonoidalCategory.tensor_ext
      intro x y
      change (a • x) ⊗ₜ[R] I.mkQ y = 0
      rw [TensorProduct.smul_tmul, ← map_smul]
      have hy : I.mkQ (a • y) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)
      rw [hy, TensorProduct.tmul_zero]

/-- Among nontrivial commutative rings, fields are exactly those for which
tensoring any two nonzero module maps gives a nonzero map. -/
theorem noTensorZeroDivisorsHom_moduleCat_iff (R : Type u) [CommRing R] [Nontrivial R] :
    NoTensorZeroDivisorsHom (ModuleCat.{u} R) ↔ IsField R := by
  constructor
  · intro h
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    apply IsUnit.exists_right_inv
    by_contra hu
    exact noTensorZeroDivisorsHom_def.mp h _
      ((isTensorZeroDivisorHom_smul_id_iff a).mpr ⟨ha, hu⟩)
  · intro h
    let := h.toField
    rw [noTensorZeroDivisorsHom_iff]
    intro X Y Z W f g hfg
    by_cases hf : f = 0
    · exact Or.inl hf
    right
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! he
      exact hf (by ext x; exact he x)
    ext z
    by_contra hz
    exact tmul_ne_zero (R := R) hx hz (congrArg (fun k ↦ k.hom (x ⊗ₜ[R] z)) hfg)

end TauCeti

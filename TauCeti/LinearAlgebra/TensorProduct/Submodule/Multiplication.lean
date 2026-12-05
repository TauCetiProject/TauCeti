/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Tensor multiplication by an invertible submodule

Multiplication identifies `M ⊗[R] N` with `M * N` whenever `N` has a multiplicative
inverse among the submodules of a commutative algebra. The base action need not be faithful.
This supplies the multiplication and base-change equivalences for character lines of torsors.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Multiplication onto the product of two submodules is bijective if the right-hand
submodule has a multiplicative inverse. No faithful scalar action is required. -/
theorem mulMap'_bijective_of_mul_eq_one (M N : Submodule R A)
    {P : Submodule R A} (h : P * N = 1) : Function.Bijective (Submodule.mulMap' M N) := by
  let m := Submodule.mulMap' M N
  -- Each expression of a scalar as a sum of inverse-submodule products lifts scalar
  -- multiplication on the tensor product through `m`.
  let L (z : A) := ∃ r : R, algebraMap R A r = z ∧
    ∃ l : ↥(M * N) →ₗ[R] M ⊗[R] N, l ∘ₗ m = r • LinearMap.id
  have liftScalar : L 1 := by
    refine Submodule.mul_induction_on (C := L) (h.symm ▸ Submodule.one_le.mp le_rfl) ?_ ?_
    · intro c hc d hd
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp (h ▸ Submodule.mul_mem_mul hc hd)
      have hmul : (M * N) * P ≤ M := by rw [mul_assoc, mul_comm N, h, mul_one]
      let f : ↥(M * N) →ₗ[R] M :=
        ((LinearMap.mulRight R c).comp (M * N).subtype).codRestrict M
          (fun x ↦ hmul (Submodule.mul_mem_mul x.property hc))
      refine ⟨r, hr, (TensorProduct.mk R M N).flip ⟨d, hd⟩ ∘ₗ f, ?_⟩
      apply TensorProduct.ext'
      intro a b
      obtain ⟨s, hs⟩ := Submodule.mem_one.mp
        (h ▸ Submodule.mul_mem_mul hc b.property)
      have hleft : f (m (a ⊗ₜ[R] b)) = s • a := by
        apply Subtype.ext
        simp only [f, m, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.mulRight_apply, Submodule.val_mulMap'_tmul, SetLike.val_smul,
          Algebra.smul_def, hs]
        ac_rfl
      have hright : s • (⟨d, hd⟩ : N) = r • b := by
        apply Subtype.ext
        simp only [SetLike.val_smul, Algebra.smul_def, hs, hr]
        ac_rfl
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, hleft,
        TensorProduct.smul_tmul, hright, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.tmul_smul]
    · intro x y hx hy
      obtain ⟨r, hr, f, hf⟩ := hx
      obtain ⟨s, hs, l, hl⟩ := hy
      exact ⟨r + s, by rw [map_add, hr, hs], f + l, by rw [LinearMap.add_comp, hf, hl, add_smul]⟩
  obtain ⟨r, hr, l, hl⟩ := liftScalar
  have hrl : r • LinearMap.id (R := R) (M := M ⊗[R] N) = LinearMap.id := by
    apply TensorProduct.ext'
    intro a b
    have ha : r • a = a := Subtype.ext (by simp [Algebra.smul_def, hr])
    rw [LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul', ha]
  exact ⟨Function.LeftInverse.injective (fun t ↦ LinearMap.congr_fun (hl.trans hrl) t),
    Submodule.mulMap'_surjective _ _⟩

end Submodule

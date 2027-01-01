/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Flat base change of common kernels

For a family of linear maps parametrized linearly by `P`, write `B : P →ₗ[R] M →ₗ[R] N` for
the action. The common kernel of the maps parametrized by a submodule `I` of `P` is Mathlib's
`I.orthogonalBilin B`. For example, take `P` to be a Hecke algebra and `I` the ideal cutting
out a newform in the sense of Diamond, Flach and Guo, *Adjoint motives of modular forms and
the Tamagawa number conjecture*, §§5.3–5.4.

If `I` is finitely generated, the common kernel commutes with flat scalar extension, in
particular rationalization. Neither the module acted on nor the target needs to be
torsion-free. The key point is to pass to generators **before** extending scalars, since
flatness preserves finite intersections but need not preserve infinite ones.
-/

public section

open TensorProduct

variable {R P M N : Type*}

namespace Submodule

section

variable [CommSemiring R] [AddCommMonoid P] [Module R P] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (S : Type*) [CommSemiring S] [Algebra R S]
  (B : P →ₗ[R] M →ₗ[R] N) {I : Submodule R P}

/-- The common kernel after extending the parameter submodule can be tested on the
original parameters. This test needs no flatness. -/
@[simp high]
theorem mem_orthogonalBilin_baseChange_iff {x : S ⊗[R] M} :
    x ∈ (I.baseChange S).orthogonalBilin (B.baseChange₂ S) ↔
      ∀ p ∈ I, (B p).baseChange S x = 0 := by
  rw [baseChange_eq_span, mem_orthogonalBilin_span, map_coe]
  simp

end

variable [CommRing R] [AddCommMonoid P] [Module R P] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Type*) [CommRing S] [Algebra R S]
  (B : P →ₗ[R] M →ₗ[R] N) {I : Submodule R P}

/-- The orthogonal complement of a finitely generated submodule for a module-valued
bilinear map commutes with flat base change. -/
theorem orthogonalBilin_baseChange_of_flat [Module.Flat R S] (hI : I.FG) :
    (I.baseChange S).orthogonalBilin (B.baseChange₂ S) = (I.orthogonalBilin B).baseChange S := by
  obtain ⟨n, f, rfl⟩ := fg_iff_exists_fin_generating_family.mp hI
  rw [baseChange_span, ← Set.range_comp]
  simp only [span_range_eq_iSup, orthogonalBilin_iSup, baseChange_iInf_of_flat,
    orthogonalBilin_span_singleton, Function.comp_apply, TensorProduct.mk_apply,
    LinearMap.baseChange₂_one_tmul, LinearMap.ker_baseChange_of_flat]

/-- Scalar extension identifies the tensor product of the common kernel with the
common kernel for the extended action. -/
noncomputable def orthogonalBilinBaseChangeEquiv [Module.Flat R S] (hI : I.FG) :
    S ⊗[R] I.orthogonalBilin B ≃ₗ[S] (I.baseChange S).orthogonalBilin (B.baseChange₂ S) :=
  (toBaseChange.toLinearEquiv S _).trans
    (LinearEquiv.ofEq _ _ (orthogonalBilin_baseChange_of_flat S B hI).symm)

/-- In the ambient tensor product the comparison is the scalar extension of the inclusion. -/
@[simp]
theorem coe_orthogonalBilinBaseChangeEquiv_apply [Module.Flat R S] (hI : I.FG)
    (z : S ⊗[R] I.orthogonalBilin B) :
    (orthogonalBilinBaseChangeEquiv S B hI z : S ⊗[R] M) =
      (I.orthogonalBilin B).subtype.baseChange S z := by
  induction z using TensorProduct.inductionOn with
  | tmul s x => simp [orthogonalBilinBaseChangeEquiv]
  | add x y hx hy => simp [hx, hy]

/-- The inverse comparison recovers the original element under the extended inclusion. -/
@[simp]
theorem subtype_baseChange_orthogonalBilinBaseChangeEquiv_symm_apply [Module.Flat R S]
    (hI : I.FG) (y : (I.baseChange S).orthogonalBilin (B.baseChange₂ S)) :
    (I.orthogonalBilin B).subtype.baseChange S
      ((orthogonalBilinBaseChangeEquiv S B hI).symm y) = (y : S ⊗[R] M) := by
  rw [← coe_orthogonalBilinBaseChangeEquiv_apply S B hI, LinearEquiv.apply_symm_apply]

/-- The comparison respects the filtration induced on the common kernel. Here `F` is
any one step of the filtration on `M`. -/
theorem comap_orthogonalBilinBaseChangeEquiv [Module.Flat R S] (hI : I.FG)
    (F : Submodule R M) :
    ((F.baseChange S).comap ((I.baseChange S).orthogonalBilin (B.baseChange₂ S)).subtype).comap
        (orthogonalBilinBaseChangeEquiv S B hI).toLinearMap =
      (F.comap (I.orthogonalBilin B).subtype).baseChange S := by
  rw [baseChange_comap_of_flat, ← comap_comp]
  apply congrArg (F.baseChange S).comap
  exact LinearMap.ext (coe_orthogonalBilinBaseChangeEquiv_apply S B hI)

end Submodule

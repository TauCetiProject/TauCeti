/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finiteness of tensor products

If an extension of scalars is finitely generated, a finitely generated submodule of the
original module already spans that extension. This does not require faithful flatness:
the submodule need not be the whole original module. More generally, a surjection from an
extension of scalars onto a finite module stays surjective on the extension of some finitely
generated submodule.

The tensor product of a finitely generated module with a finite module is a finite type.
-/

public section

open TensorProduct

namespace TauCeti

/-- If `S ⊗[R] M` is finite over `S`, some finitely generated submodule of `M` spans it
after extension of scalars. No flatness or finiteness of `M` is assumed. -/
theorem exists_fg_baseChange_eq_top (R S M : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Module.Finite S (S ⊗[R] M)] :
    ∃ P : Submodule R M, P.FG ∧ P.baseChange S = ⊤ := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := S ⊗[R] M)
  obtain ⟨P, hP, hspan⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (s : Set (S ⊗[R] M)) s.finite_toSet
  refine ⟨P, Module.Finite.iff_fg.mp hP, top_unique ?_⟩
  rw [← hs, Submodule.span_le]
  intro x hx
  obtain ⟨y, rfl⟩ := hspan hx
  exact ⟨y, congr_fun (LinearMap.baseChange_eq_lTensor (A := S) P.subtype) y⟩

/-- If a linear map from a scalar extension `S ⊗[R] M` onto a finite `S`-module is surjective, so is
its restriction to the scalar extension of some finitely generated submodule of `M`. No flatness or
finiteness of `M` is assumed. -/
theorem _root_.LinearMap.exists_fg_surjective_comp_baseChange_subtype {R S M P : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid P] [Module S P] [Module.Finite S P] (c : S ⊗[R] M →ₗ[S] P)
    (hc : Function.Surjective c) :
    ∃ N : Submodule R M, N.FG ∧ Function.Surjective (c ∘ₗ N.subtype.baseChange S) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := P)
  choose t ht using hc
  obtain ⟨N, hN, hspan⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (t '' (s : Set P)) (s.finite_toSet.image t)
  refine ⟨N, Module.Finite.iff_fg.mp hN, LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← hs, Submodule.span_le]
  intro x hx
  obtain ⟨y, hy⟩ := hspan (Set.mem_image_of_mem t hx)
  refine ⟨y, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor, hy, ht]

/-- The tensor product of a finitely generated module with a finite module is finite: it is a
quotient of `(Fin n → R) ⊗[R] N`, that is of `Fin n → N`. -/
instance finite_tensorProduct {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Finite R M] [Finite N] : Finite (M ⊗[R] N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have : Finite ((Fin n → R) ⊗[R] N) :=
    .of_equiv _ ((TensorProduct.comm R _ _).trans
      (TensorProduct.piScalarRight R R N (Fin n))).symm.toEquiv
  exact .of_surjective (f.rTensor N) (LinearMap.rTensor_surjective N hf)

end TauCeti

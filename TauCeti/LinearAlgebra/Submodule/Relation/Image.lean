/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Basic

/-!
# Inverse and image of a linear relation

The first coordinate is the input. Thus applying a composite to a submodule
applies the first relation and then the second one.
-/

public section

namespace Submodule

variable {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- Invert a linear relation by interchanging input and output. -/
def relInv (C : Submodule R (M × N)) : Submodule R (N × M) :=
  C.comap (LinearEquiv.prodComm R N M).toLinearMap

/-- The underlying set relation of the inverse is the inverse set relation. -/
@[simp]
theorem coe_relInv (C : Submodule R (M × N)) :
    (C.relInv : SetRel N M) = SetRel.inv (C : SetRel M N) := by
  ext
  exact Iff.rfl

/-- Membership in the inverse relation reverses the pair. -/
@[simp]
theorem mem_relInv {C : Submodule R (M × N)} {p : N × M} :
    p ∈ C.relInv ↔ p.swap ∈ C := Iff.rfl

/-- Inverting a relation twice recovers the original relation. -/
@[simp]
theorem relInv_relInv (C : Submodule R (M × N)) : C.relInv.relInv = C := by
  ext
  simp

/-- Inversion reverses relational composition. -/
@[simp]
theorem relInv_relComp (C : Submodule R (M × N)) (D : Submodule R (N × P)) :
    (C.relComp D).relInv = D.relInv.relComp C.relInv := by
  apply SetLike.coe_injective
  simp only [coe_relInv, coe_relComp, SetRel.inv_comp]

/-- The submodule of outputs related to some input in a given submodule. -/
def relImage (C : Submodule R (M × N)) (U : Submodule R M) : Submodule R N where
  carrier := SetRel.image (C : SetRel M N) U
  zero_mem' := ⟨0, U.zero_mem, C.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, h⟩ ⟨y, hy, k⟩
    exact ⟨x + y, U.add_mem hx hy, C.add_mem h k⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, h⟩
    exact ⟨r • x, U.smul_mem r hx, C.smul_mem r h⟩

/-- The underlying set is the relational image of the underlying set. -/
@[simp]
theorem coe_relImage (C : Submodule R (M × N)) (U : Submodule R M) :
    (C.relImage U : Set N) = SetRel.image (C : SetRel M N) U := by
  ext
  exact Iff.rfl

/-- Membership in the image is witnessed by an input in the given submodule. -/
@[simp]
theorem mem_relImage {C : Submodule R (M × N)} {U : Submodule R M} {y : N} :
    y ∈ C.relImage U ↔ ∃ x ∈ U, (x, y) ∈ C := Iff.rfl

/-- Enlarging the input submodule enlarges the image. -/
theorem relImage_mono (C : Submodule R (M × N)) : Monotone C.relImage :=
  fun _ _ h ↦ SetRel.image_subset_image (R := (C : SetRel M N)) h

/-- Images under a composite are successive images. -/
theorem relImage_relComp (C : Submodule R (M × N)) (D : Submodule R (N × P))
    (U : Submodule R M) : (C.relComp D).relImage U = D.relImage (C.relImage U) := by
  apply SetLike.coe_injective
  simp only [coe_relImage, coe_relComp, SetRel.image_comp]

/-- A graph acts on submodules by direct image. -/
@[simp]
theorem relImage_graph (f : M →ₗ[R] N) (U : Submodule R M) :
    f.graph.relImage U = U.map f := by
  apply SetLike.coe_injective
  rw [coe_relImage, LinearMap.coe_graph]
  exact (Set.image_eq f U).symm

/-- The inverse graph acts on submodules by inverse image. -/
@[simp]
theorem relImage_relInv_graph (f : M →ₗ[R] N) (V : Submodule R N) :
    f.graph.relInv.relImage V = V.comap f := by
  apply SetLike.coe_injective
  rw [coe_relImage, coe_relInv, LinearMap.coe_graph, SetRel.image_inv]
  exact (Set.preimage_eq f V).symm

end Submodule

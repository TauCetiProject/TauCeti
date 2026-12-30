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

/-- Membership in the inverse relation reverses the pair. -/
@[simp]
theorem mem_relInv {C : Submodule R (M × N)} {p : N × M} :
    p ∈ C.relInv ↔ p.swap ∈ C := by
  simp only [relInv, mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.prodComm_apply]

/-- The underlying set relation of the inverse is the inverse set relation. -/
@[simp]
theorem coe_relInv (C : Submodule R (M × N)) :
    (C.relInv : SetRel N M) = SetRel.inv (C : SetRel M N) := by
  ext ⟨x, y⟩
  rw [SetRel.mem_inv, SetLike.mem_coe, mem_relInv, Prod.swap_prod_mk, SetLike.mem_coe]

/-- Inverting the graph of the identity leaves the diagonal relation unchanged. -/
@[simp]
theorem relInv_graph_id :
    (LinearMap.id : M →ₗ[R] M).graph.relInv = LinearMap.id.graph := by
  apply SetLike.coe_injective
  rw [coe_relInv, LinearMap.coe_graph]
  exact SetRel.inv_id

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
def relImage (C : Submodule R (M × N)) (U : Submodule R M) : Submodule R N :=
  (C ⊓ U.comap (LinearMap.fst R M N)).map (LinearMap.snd R M N)

/-- Membership in the image is witnessed by an input in the given submodule. -/
@[simp]
theorem mem_relImage {C : Submodule R (M × N)} {U : Submodule R M} {y : N} :
    y ∈ C.relImage U ↔ ∃ x ∈ U, (x, y) ∈ C := by
  simp only [relImage, mem_map, mem_inf, mem_comap, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.exists, exists_eq_right]
  simp only [and_comm]

/-- The underlying set is the relational image of the underlying set. -/
@[simp]
theorem coe_relImage (C : Submodule R (M × N)) (U : Submodule R M) :
    (C.relImage U : Set N) = SetRel.image (C : SetRel M N) U := by
  ext y
  simp only [SetLike.mem_coe, mem_relImage, SetRel.mem_image]

/-- Enlarging the input submodule enlarges the image. -/
theorem relImage_mono (C : Submodule R (M × N)) : Monotone C.relImage := by
  intro U V h
  exact map_mono (inf_le_inf_left _ (comap_mono h))

/-- The monotone map on submodules induced by a linear relation. -/
def relImageHom (C : Submodule R (M × N)) : Submodule R M →o Submodule R N :=
  ⟨C.relImage, C.relImage_mono⟩

/-- The order homomorphism acts by relational image. -/
@[simp]
theorem relImageHom_apply (C : Submodule R (M × N)) (U : Submodule R M) :
    C.relImageHom U = C.relImage U := by
  simp [relImageHom]

/-- Images under a composite are successive images. -/
theorem relImage_relComp (C : Submodule R (M × N)) (D : Submodule R (N × P))
    (U : Submodule R M) : (C.relComp D).relImage U = D.relImage (C.relImage U) := by
  apply SetLike.coe_injective
  simp only [coe_relImage, coe_relComp, SetRel.image_comp]

/-- The order homomorphism of a composite acts in traversal order. -/
theorem relImageHom_relComp (A : Submodule R (M × N)) (B : Submodule R (N × P)) :
    (A.relComp B).relImageHom = B.relImageHom.comp A.relImageHom := by
  apply OrderHom.ext
  funext U
  simp only [OrderHom.comp_coe, Function.comp_apply, relImageHom_apply, relImage_relComp]

/-- A graph acts on submodules by direct image. -/
@[simp]
theorem _root_.LinearMap.relImage_graph (f : M →ₗ[R] N) (U : Submodule R M) :
    f.graph.relImage U = U.map f := by
  apply SetLike.coe_injective
  rw [coe_relImage, LinearMap.coe_graph, map_coe]
  exact (Set.image_eq f U).symm

/-- The inverse graph acts on submodules by inverse image. -/
@[simp]
theorem _root_.LinearMap.relImage_relInv_graph (f : M →ₗ[R] N) (V : Submodule R N) :
    f.graph.relInv.relImage V = V.comap f := by
  apply SetLike.coe_injective
  rw [coe_relImage, coe_relInv, LinearMap.coe_graph, SetRel.image_inv, comap_coe]
  exact (Set.preimage_eq f V).symm

end Submodule

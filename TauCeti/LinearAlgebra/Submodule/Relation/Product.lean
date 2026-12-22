/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Chains

/-!
# Binary direct sums of linear relations

The product relation groups the two inputs and the two outputs together. It commutes
with taking graphs, inversion and composition, so evaluating a word in arrows and
inverse arrows on a binary direct sum gives the product of its two evaluations.

The projections and inclusions are maps of relations, and pairs of maps of
relations induce maps between the corresponding product relations. Both chain
spaces split over binary products.
-/

public section

namespace Submodule

variable {R M N M' N' : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- The product of two linear relations, acting on each coordinate independently. -/
def relProd (C : Submodule R (M × M')) (D : Submodule R (N × N')) :
    Submodule R ((M × N) × (M' × N')) :=
  (C.prod D).comap (LinearEquiv.prodProdProdComm R M N M' N').toLinearMap

/-- The product of relations is the ordinary product submodule with its two
middle coordinates exchanged. -/
theorem relProd_def (C : Submodule R (M × M')) (D : Submodule R (N × N')) :
    C.relProd D = (C.prod D).comap (LinearEquiv.prodProdProdComm R M N M' N').toLinearMap :=
  (rfl)

/-- A step in a product relation is a step in each factor. -/
@[simp]
theorem mem_relProd {C : Submodule R (M × M')} {D : Submodule R (N × N')}
    {p : (M × N) × (M' × N')} :
    p ∈ C.relProd D ↔ (p.1.1, p.2.1) ∈ C ∧ (p.1.2, p.2.2) ∈ D := by
  simp only [relProd, mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.prodProdProdComm_apply,
    mem_prod]

/-- The product of graphs is the graph of the product map. -/
@[simp]
theorem _root_.LinearMap.graph_relProd_graph (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    f.graph.relProd g.graph = (f.prodMap g).graph := by
  ext ⟨x, y⟩
  simp [Prod.ext_iff]

variable (C : Submodule R (M × M')) (D : Submodule R (N × N'))

/-- Inversion acts componentwise on product relations. -/
@[simp]
theorem relInv_relProd : (C.relProd D).relInv = C.relInv.relProd D.relInv := by
  ext
  simp

/-- Composition acts componentwise on product relations. -/
theorem relProd_relComp_relProd {M'' N'' : Type*}
    [AddCommMonoid M''] [Module R M''] [AddCommMonoid N''] [Module R N'']
    (E : Submodule R (M' × M'')) (F : Submodule R (N' × N'')) :
    (C.relProd D).relComp (E.relProd F) = (C.relComp E).relProd (D.relComp F) := by
  ext p
  simp only [mem_relComp, mem_relProd, Prod.exists, exists_and_exists_comm, and_and_and_comm]

/-- The image of a product submodule is the product of the images. -/
@[simp]
theorem relImage_relProd (U : Submodule R M) (V : Submodule R N) :
    (C.relProd D).relImage (U.prod V) = (C.relImage U).prod (D.relImage V) := by
  ext p
  simp only [mem_relImage, mem_relProd, mem_prod, Prod.exists, exists_and_exists_comm,
    and_and_and_comm]

/-- The projections onto the first coordinates preserve the relations. -/
@[simp]
theorem relMapsTo_fst :
    (C.relProd D).RelMapsTo C (LinearMap.fst R M N) (LinearMap.fst R M' N') :=
  relMapsTo_iff.mpr fun _ _ h ↦ (mem_relProd.mp h).1

/-- The projections onto the second coordinates preserve the relations. -/
@[simp]
theorem relMapsTo_snd :
    (C.relProd D).RelMapsTo D (LinearMap.snd R M N) (LinearMap.snd R M' N') :=
  relMapsTo_iff.mpr fun _ _ h ↦ (mem_relProd.mp h).2

/-- The inclusions into the first summands preserve the relations. -/
@[simp]
theorem relMapsTo_inl :
    C.RelMapsTo (C.relProd D) (LinearMap.inl R M N) (LinearMap.inl R M' N') :=
  relMapsTo_iff.mpr fun _ _ h ↦ mem_relProd.mpr ⟨h, D.zero_mem⟩

/-- The inclusions into the second summands preserve the relations. -/
@[simp]
theorem relMapsTo_inr :
    D.RelMapsTo (C.relProd D) (LinearMap.inr R M N) (LinearMap.inr R M' N') :=
  relMapsTo_iff.mpr fun _ _ h ↦ mem_relProd.mpr ⟨C.zero_mem, h⟩

/-- Take the product of two maps of relations. -/
theorem RelMapsTo.prodMap {P Q P' Q' : Type*}
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    [AddCommMonoid P'] [Module R P'] [AddCommMonoid Q'] [Module R Q']
    {C : Submodule R (M × M')} {D : Submodule R (N × N')}
    {E : Submodule R (P × P')} {F : Submodule R (Q × Q')}
    {f : M →ₗ[R] P} {f' : M' →ₗ[R] P'} {g : N →ₗ[R] Q} {g' : N' →ₗ[R] Q'}
    (hf : C.RelMapsTo E f f') (hg : D.RelMapsTo F g g') :
    (C.relProd D).RelMapsTo (E.relProd F) (f.prodMap g) (f'.prodMap g') :=
  relMapsTo_iff.mpr fun _ _ h ↦ mem_relProd.mpr
    ⟨relMapsTo_iff.mp hf (mem_relProd.mp h).1, relMapsTo_iff.mp hg (mem_relProd.mp h).2⟩

section Chains

variable {R M N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  (C : Submodule R (M × M)) (D : Submodule R (N × N))

/-- The finite chains from zero split over a binary direct sum. -/
@[simp]
theorem relFiniteChain_relProd :
    (C.relProd D).relFiniteChain = C.relFiniteChain.prod D.relFiniteChain := by
  apply le_antisymm
  · apply relFiniteChain_le
    simp
  · rw [prod_le_iff, map_le_iff_le_comap, map_le_iff_le_comap]
    exact ⟨fun _ ↦ (C.relMapsTo_inl D).mem_relFiniteChain,
      fun _ ↦ (C.relMapsTo_inr D).mem_relFiniteChain⟩

/-- The infinite backward chains split over a binary direct sum. -/
@[simp]
theorem relInfiniteChain_relProd :
    (C.relProd D).relInfiniteChain = C.relInfiniteChain.prod D.relInfiniteChain := by
  apply le_antisymm
  · rw [le_prod_iff, map_le_iff_le_comap, map_le_iff_le_comap]
    exact ⟨fun _ ↦ (C.relMapsTo_fst D).mem_relInfiniteChain,
      fun _ ↦ (C.relMapsTo_snd D).mem_relInfiniteChain⟩
  · apply le_relInfiniteChain
    simp


end Chains

end Submodule

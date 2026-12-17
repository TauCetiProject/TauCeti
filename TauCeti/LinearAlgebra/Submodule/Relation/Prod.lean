/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Map

/-!
# Binary direct sums of linear relations

The product relation groups the two inputs and the two outputs together. It commutes
with taking graphs, inversion and composition, so evaluating a word in arrows and
inverse arrows on a binary direct sum gives the product of its two evaluations.

The two inclusions and projections preserve the relations. They split the chain
submodules, and induce a natural equivalence between the regular quotient of the sum
and the sum of the two regular quotients, intertwining the respective automorphisms.
-/

public section

namespace Submodule

section Prod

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

end Prod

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

/-- The numerator of the regular quotient splits over a binary direct sum. -/
@[simp]
theorem relSharp_relProd : (C.relProd D).relSharp = C.relSharp.prod D.relSharp := by
  ext x
  simp [relSharp_def, and_and_and_comm]

/-- The denominator of the regular quotient splits over a binary direct sum. -/
@[simp]
theorem relFlat_relProd : (C.relProd D).relFlat = C.relFlat.prod D.relFlat := by
  apply le_antisymm
  · rw [le_prod_iff, map_le_iff_le_comap, map_le_iff_le_comap]
    exact ⟨fun _ ↦ (C.relMapsTo_fst D).mem_relFlat, fun _ ↦ (C.relMapsTo_snd D).mem_relFlat⟩
  · rw [prod_le_iff, map_le_iff_le_comap, map_le_iff_le_comap]
    exact ⟨fun _ ↦ (C.relMapsTo_inl D).mem_relFlat, fun _ ↦ (C.relMapsTo_inr D).mem_relFlat⟩

end Chains

variable {R M N : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (C : Submodule R (M × M)) (D : Submodule R (N × N))

/-- The projections identify the regular quotient of a binary direct sum with
the product of the regular quotients. The inclusions give the inverse. -/
def relProdRegularEquiv : (C.relProd D).RelRegular ≃ₗ[R] C.RelRegular × D.RelRegular where
  toLinearMap :=
    ((C.relProd D).relRegularMap C _ (C.relMapsTo_fst D)).prod
      ((C.relProd D).relRegularMap D _ (C.relMapsTo_snd D))
  invFun :=
    (C.relRegularMap (C.relProd D) _ (C.relMapsTo_inl D)).coprod
      (D.relRegularMap (C.relProd D) _ (C.relMapsTo_inr D))
  left_inv z := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
    simp [LinearMap.prod_apply, ← Quotient.mk_add]
  right_inv z := by
    obtain ⟨x, y⟩ := z
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective _ y
    simp [LinearMap.prod_apply]

/-- The comparison is the pair of maps induced by the projections. -/
theorem relProdRegularEquiv_apply (z : (C.relProd D).RelRegular) :
    C.relProdRegularEquiv D z =
      ((C.relProd D).relRegularMap C _ (C.relMapsTo_fst D) z,
       (C.relProd D).relRegularMap D _ (C.relMapsTo_snd D) z) := by
  simp [relProdRegularEquiv, LinearMap.prod_apply]

/-- The inverse comparison adds the images under the two inclusions. -/
theorem relProdRegularEquiv_symm_apply (z : C.RelRegular × D.RelRegular) :
    (C.relProdRegularEquiv D).symm z =
      C.relRegularMap (C.relProd D) _ (C.relMapsTo_inl D) z.1 +
        D.relRegularMap (C.relProd D) _ (C.relMapsTo_inr D) z.2 := by
  simp [relProdRegularEquiv]

/-- On representatives the comparison takes the two coordinates separately. -/
@[simp]
theorem relProdRegularEquiv_apply_mk (x : (C.relProd D).relSharp) :
    C.relProdRegularEquiv D (Quotient.mk x) =
      (Quotient.mk (⟨x.val.1, (C.relMapsTo_fst D).mem_relSharp x.property⟩ : C.relSharp),
       Quotient.mk (⟨x.val.2, (C.relMapsTo_snd D).mem_relSharp x.property⟩ : D.relSharp)) := by
  simp [relProdRegularEquiv_apply]

/-- The inverse comparison pairs any two representatives. -/
@[simp]
theorem relProdRegularEquiv_symm_apply_mk (x : C.relSharp) (y : D.relSharp) :
    (C.relProdRegularEquiv D).symm (Quotient.mk x, Quotient.mk y) =
      Quotient.mk (⟨(x.val, y.val), (C.relSharp_relProd D).ge
        (mem_prod.mpr ⟨x.property, y.property⟩)⟩ : (C.relProd D).relSharp) := by
  apply (C.relProdRegularEquiv D).injective
  rw [LinearEquiv.apply_symm_apply, relProdRegularEquiv_apply_mk]

/-- The map induced by the left inclusion is the left inclusion of quotients. -/
@[simp]
theorem relProdRegularEquiv_apply_inl (x : C.RelRegular) :
    C.relProdRegularEquiv D (C.relRegularMap (C.relProd D) _ (C.relMapsTo_inl D) x) =
      (x, 0) := by
  obtain ⟨u, rfl⟩ := Quotient.mk_surjective _ x
  simp

/-- The map induced by the right inclusion is the right inclusion of quotients. -/
@[simp]
theorem relProdRegularEquiv_apply_inr (y : D.RelRegular) :
    C.relProdRegularEquiv D (D.relRegularMap (C.relProd D) _ (C.relMapsTo_inr D) y) =
      (0, y) := by
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective _ y
  simp

/-- Under the comparison, the regular automorphism acts componentwise. -/
theorem relProdRegularEquiv_relRegularEquiv (z : (C.relProd D).RelRegular) :
    C.relProdRegularEquiv D ((C.relProd D).relRegularEquiv z) =
      (C.relRegularEquiv.prodCongr D.relRegularEquiv) (C.relProdRegularEquiv D z) := by
  simp [relProdRegularEquiv_apply, relRegularMap_relRegularEquiv]

/-- The comparison is natural in maps of both relations. -/
theorem relProdRegularEquiv_relRegularMap {P Q : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {E : Submodule R (P × P)} {F : Submodule R (Q × Q)}
    {f : M →ₗ[R] P} {g : N →ₗ[R] Q}
    (hf : C.RelMapsTo E f f) (hg : D.RelMapsTo F g g) (z : (C.relProd D).RelRegular) :
    E.relProdRegularEquiv F
        ((C.relProd D).relRegularMap (E.relProd F) (f.prodMap g) (hf.prodMap hg) z) =
      ((C.relRegularMap E f hf).prodMap (D.relRegularMap F g hg)) (C.relProdRegularEquiv D z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp

end Submodule

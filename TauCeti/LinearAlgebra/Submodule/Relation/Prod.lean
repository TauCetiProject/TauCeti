/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Map
public import TauCeti.LinearAlgebra.Submodule.Relation.Product

/-!
# Chains and regular quotients of binary direct sums

The two inclusions and projections of a product relation split the chain
submodules. They induce a natural equivalence between the regular quotient of the sum
and the sum of the two regular quotients, intertwining the respective automorphisms.
-/

public section

namespace Submodule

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

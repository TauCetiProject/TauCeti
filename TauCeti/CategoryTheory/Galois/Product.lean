/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Equivalence
public import TauCeti.CategoryTheory.Galois.FiberFunctorIso
public import TauCeti.CategoryTheory.Galois.Topology
import TauCeti.CategoryTheory.Galois.Connected
import TauCeti.CategoryTheory.Galois.Transport
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Fundamental groups that are products

Let `C`, `D₁` and `D₂` be pre-Galois categories, `F : C ⥤ FintypeCat` a fibre functor, and
`P₁ : D₁ ⥤ C` and `P₂ : D₂ ⥤ C` functors such that `P₁ ⋙ F` and `P₂ ⋙ F` are again fibre functors.
Precomposition with `P₁` and with `P₂` gives a continuous homomorphism of profinite groups

`Aut F →ₜ* Aut (P₁ ⋙ F) × Aut (P₂ ⋙ F)`.

This file gives criteria for it to be surjective, injective and an isomorphism, in terms of the
products `P₁.obj A ⨯ P₂.obj B`. For one functor these are the criteria of
`TauCeti.CategoryTheory.Galois.Homomorphism`.

The homomorphism is surjective exactly when `P₁.obj A ⨯ P₂.obj B` is connected for all connected `A`
and `B`: its fibre is the product of the fibres of `A` and `B`, and transitivity of `Aut F` on it
says that pairs of automorphisms can be approximated by elements of `Aut F`. It is injective if
every connected object is a quotient of a subobject of some `P₁.obj Y₁ ⨯ P₂.obj Y₂`, as an element
of the kernel acts trivially on the fibres of these products.

A typical example is the category of finite étale covers of a product `X × Y`, with the base change
functors from the covers of `X` and of `Y`, in situations where the fundamental group of the product
is the product of the fundamental groups.

## Main definitions

* `CategoryTheory.PreGaloisCategory.mapAutProd P₁ P₂ F`: the continuous homomorphism from `Aut F` to
  `Aut (P₁ ⋙ F) × Aut (P₂ ⋙ F)`.
* `CategoryTheory.PreGaloisCategory.autProdEquiv`: under these criteria, the isomorphism of
  topological groups `Aut F ≃ₜ* Aut F₁ × Aut F₂` for fibre functors `F₁ ≅ P₁ ⋙ F` and
  `F₂ ≅ P₂ ⋙ F`.
* `CategoryTheory.PreGaloisCategory.equivContActionProd`: the resulting equivalence of `C` with the
  finite sets with a continuous action of `Aut F₁ × Aut F₂`.

## Main results

* `CategoryTheory.PreGaloisCategory.mapAutProd_surjective_iff`: `mapAutProd P₁ P₂ F` is surjective
  if and only if `P₁.obj A ⨯ P₂.obj B` is connected for all connected `A` and `B`.
* `CategoryTheory.PreGaloisCategory.mapAutProd_injective_of_forall_exists`: `mapAutProd P₁ P₂ F` is
  injective if every connected object of `C` is a quotient of a subobject of some
  `P₁.obj Y₁ ⨯ P₂.obj Y₂`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, Propositions 6.9 and 6.11.
-/

public section

universe u₁ u₂ u₃ u₄ u₅ u₆ w

namespace CategoryTheory.PreGaloisCategory

open Limits
open scoped FintypeCatDiscrete

variable {C : Type u₁} [Category.{u₂} C] {D₁ : Type u₃} [Category.{u₄} D₁]
  {D₂ : Type u₅} [Category.{u₆} D₂] (P₁ : D₁ ⥤ C) (P₂ : D₂ ⥤ C) (F : C ⥤ FintypeCat.{w})

/-- The continuous homomorphism `Aut F →ₜ* Aut (P₁ ⋙ F) × Aut (P₂ ⋙ F)` given by precomposition with
the functors `P₁` and `P₂`. -/
def mapAutProd : Aut F →ₜ* Aut (P₁ ⋙ F) × Aut (P₂ ⋙ F) :=
  .prod ⟨((Functor.whiskeringLeft _ _ _).obj P₁).mapAut F, continuous_mapAut_whiskeringLeft P₁ F⟩
    ⟨((Functor.whiskeringLeft _ _ _).obj P₂).mapAut F, continuous_mapAut_whiskeringLeft P₂ F⟩

/-- The first component of `mapAutProd` is precomposition with `P₁`. -/
@[simp]
theorem mapAutProd_apply_fst (σ : Aut F) :
    (mapAutProd P₁ P₂ F σ).1 = ((Functor.whiskeringLeft _ _ _).obj P₁).mapAut F σ :=
  (rfl)

/-- The second component of `mapAutProd` is precomposition with `P₂`. -/
@[simp]
theorem mapAutProd_apply_snd (σ : Aut F) :
    (mapAutProd P₁ P₂ F σ).2 = ((Functor.whiskeringLeft _ _ _).obj P₂).mapAut F σ :=
  (rfl)

/-- The first component of `mapAutProd P₁ P₂ F σ` acts on the fibre of `P₁.obj Y` as `σ`. -/
theorem mapAutProd_apply_fst_smul (σ : Aut F) {Y : D₁} (y : (P₁ ⋙ F).obj Y) :
    (mapAutProd P₁ P₂ F σ).1 • y = σ • (show F.obj (P₁.obj Y) from y) :=
  -- both sides are the component of `σ` at `P₁.obj Y` by definition
  (rfl)

/-- The second component of `mapAutProd P₁ P₂ F σ` acts on the fibre of `P₂.obj Y` as `σ`. -/
theorem mapAutProd_apply_snd_smul (σ : Aut F) {Y : D₂} (y : (P₂ ⋙ F).obj Y) :
    (mapAutProd P₁ P₂ F σ).2 • y = σ • (show F.obj (P₂.obj Y) from y) :=
  -- both sides are the component of `σ` at `P₂.obj Y` by definition
  (rfl)

section Prod

variable {A B : C} [HasBinaryProduct A B] [PreservesLimit (pair A B) F]

/-- If `F` preserves the product of `A` and `B`, a point of the fibre of `A ⨯ B` is determined by
its two projections. -/
theorem fiber_prod_ext {x y : F.obj (A ⨯ B)} (h₁ : F.map prod.fst x = F.map prod.fst y)
    (h₂ : F.map prod.snd x = F.map prod.snd y) : x = y :=
  Concrete.isLimit_ext _ (mapIsLimitOfPreservesOfIsLimit F _ _ (prodIsProd A B)) x y
    (by rintro ⟨⟨⟩⟩ <;> assumption)

end Prod

variable [PreGaloisCategory C] [FiberFunctor F]

/-- **Injectivity criterion.** The homomorphism `mapAutProd P₁ P₂ F` is injective if every connected
object `A` of `C` is a quotient of a subobject of some `P₁.obj Y₁ ⨯ P₂.obj Y₂`. -/
theorem mapAutProd_injective_of_forall_exists
    (h : ∀ (A : C) [IsConnected A], ∃ (Y₁ : D₁) (Y₂ : D₂) (Z : C) (i : Z ⟶ P₁.obj Y₁ ⨯ P₂.obj Y₂)
      (p : Z ⟶ A), Mono i ∧ Epi p) :
    Function.Injective (mapAutProd P₁ P₂ F) := by
  have := FiberFunctor.galoisCategory F
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_
  refine IsFundamentalGroup.non_trivial F σ fun X x ↦ ?_
  obtain ⟨A, j, a, rfl, _, _⟩ := fiber_in_connected_component F X x
  obtain ⟨Y₁, Y₂, Z, i, p, _, _⟩ := h A
  obtain ⟨z, rfl⟩ := surjective_on_fiber_of_epi F p a
  -- As an element of the kernel, `σ` fixes the fibres of `P₁.obj Y₁` and `P₂.obj Y₂`.
  have h₁ (y : (P₁ ⋙ F).obj Y₁) : σ • (show F.obj (P₁.obj Y₁) from y) = y := by
    rw [← mapAutProd_apply_fst_smul P₁ P₂, hσ, Prod.fst_one, one_smul]
  have h₂ (y : (P₂ ⋙ F).obj Y₂) : σ • (show F.obj (P₂.obj Y₂) from y) = y := by
    rw [← mapAutProd_apply_snd_smul P₁ P₂, hσ, Prod.snd_one, one_smul]
  have hz : σ • z = z := by
    apply ConcreteCategory.injective_of_mono_of_preservesPullback (F.map i)
    rw [← mulAction_naturality]
    exact fiber_prod_ext F ((mulAction_naturality F σ _ _).symm.trans (h₁ _))
      ((mulAction_naturality F σ _ _).symm.trans (h₂ _))
  rw [mulAction_naturality, mulAction_naturality, hz]

variable [PreGaloisCategory D₁] [PreGaloisCategory D₂]

/-- One direction of `mapAutProd_surjective_iff`: transitivity of `Aut F` on the fibres of products
of connected objects lets elements of `Aut F` approximate every pair of automorphisms. -/
private theorem mapAutProd_surjective_of_isConnected [FiberFunctor (P₁ ⋙ F)]
    [FiberFunctor (P₂ ⋙ F)] (h : ∀ (A : D₁) (B : D₂) [IsConnected A] [IsConnected B],
      IsConnected (P₁.obj A ⨯ P₂.obj B)) : Function.Surjective (mapAutProd P₁ P₂ F) := by
  have := FiberFunctor.galoisCategory F
  have := FiberFunctor.galoisCategory (P₁ ⋙ F)
  have := FiberFunctor.galoisCategory (P₂ ⋙ F)
  -- The image is compact, hence closed, so it suffices to approximate a pair `τ`.
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range (mapAutProd P₁ P₂ F)) :=
    (isCompact_range (mapAutProd P₁ P₂ F).continuous_toFun).isClosed
  refine Set.eq_univ_of_forall fun τ ↦ by_contra fun hτ ↦ ?_
  have hV : (τ * ·) ⁻¹' (Set.range (mapAutProd P₁ P₂ F))ᶜ ∈ nhds 1 :=
    (hcl.isOpen_compl.preimage (continuous_const_mul τ)).mem_nhds (by simpa using hτ)
  obtain ⟨⟨⟨Y₁, y₁, _⟩, ⟨Y₂, y₂, _⟩⟩, -, hY⟩ := ((nhds_one_has_basis_stabilizers
    (P₁ ⋙ F)).prod_nhds (nhds_one_has_basis_stabilizers (P₂ ⋙ F))).mem_iff.mp hV
  -- Some `σ` acts on `y₁` and `y₂` as `τ` does, by transitivity on `A ⨯ B` for the connected
  -- components `A` of `y₁` and `B` of `y₂`.
  obtain ⟨A, i, a, rfl, _, _⟩ := fiber_in_connected_component (P₁ ⋙ F) Y₁ y₁
  obtain ⟨B, j, b, rfl, _, _⟩ := fiber_in_connected_component (P₂ ⋙ F) Y₂ y₂
  have := h A B
  let e := fiberBinaryProductEquiv F (P₁.obj A) (P₂.obj B)
  obtain ⟨σ, hσ⟩ := (FiberFunctor.isPretransitive_of_isConnected F
    (P₁.obj A ⨯ P₂.obj B)).exists_smul_eq (e.symm (a, b)) (e.symm (τ.1 • a, τ.2 • b))
  have h₁ : (mapAutProd P₁ P₂ F σ).1 • a = τ.1 • a := by
    rw [mapAutProd_apply_fst_smul, ← fiberBinaryProductEquiv_symm_fst_apply F (τ.1 • a) (τ.2 • b),
      ← hσ, ← mulAction_naturality, fiberBinaryProductEquiv_symm_fst_apply]
  have h₂ : (mapAutProd P₁ P₂ F σ).2 • b = τ.2 • b := by
    rw [mapAutProd_apply_snd_smul, ← fiberBinaryProductEquiv_symm_snd_apply F (τ.1 • a) (τ.2 • b),
      ← hσ, ← mulAction_naturality, fiberBinaryProductEquiv_symm_snd_apply]
  refine hY (a := τ⁻¹ * mapAutProd P₁ P₂ F σ) ⟨?_, ?_⟩ (by simp)
  · rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mulAction_naturality, Prod.fst_mul,
      mul_smul, h₁, Prod.fst_inv, inv_smul_smul]
  · rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mulAction_naturality, Prod.snd_mul,
      mul_smul, h₂, Prod.snd_inv, inv_smul_smul]

/-- **Surjectivity criterion.** If `P₁ ⋙ F` and `P₂ ⋙ F` are fibre functors, the homomorphism
`mapAutProd P₁ P₂ F` is surjective if and only if `P₁.obj A ⨯ P₂.obj B` is connected for all
connected objects `A` of `D₁` and `B` of `D₂`. -/
theorem mapAutProd_surjective_iff [FiberFunctor (P₁ ⋙ F)] [FiberFunctor (P₂ ⋙ F)] :
    Function.Surjective (mapAutProd P₁ P₂ F) ↔
      ∀ (A : D₁) (B : D₂) [IsConnected A] [IsConnected B],
        IsConnected (P₁.obj A ⨯ P₂.obj B) := by
  refine ⟨fun h A B _ _ ↦ ?_, mapAutProd_surjective_of_isConnected P₁ P₂ F⟩
  have := FiberFunctor.galoisCategory F
  have := FiberFunctor.galoisCategory (P₁ ⋙ F)
  have := FiberFunctor.galoisCategory (P₂ ⋙ F)
  -- `Aut F` acts transitively on the product of the fibres of `A` and `B`
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected (P₁ ⋙ F) A
  obtain ⟨b⟩ := nonempty_fiber_of_isConnected (P₂ ⋙ F) B
  have : Nonempty (F.obj (P₁.obj A ⨯ P₂.obj B)) := ⟨(fiberBinaryProductEquiv F _ _).symm (a, b)⟩
  have : MulAction.IsPretransitive (Aut F) (F.obj (P₁.obj A ⨯ P₂.obj B)) := ⟨fun x y ↦ by
    obtain ⟨τ₁, h₁⟩ := (FiberFunctor.isPretransitive_of_isConnected (P₁ ⋙ F) A).exists_smul_eq
      (F.map prod.fst x) (F.map prod.fst y)
    obtain ⟨τ₂, h₂⟩ := (FiberFunctor.isPretransitive_of_isConnected (P₂ ⋙ F) B).exists_smul_eq
      (F.map prod.snd x) (F.map prod.snd y)
    obtain ⟨σ, hσ⟩ := h (τ₁, τ₂)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hσ
    rw [mapAutProd_apply_fst_smul] at h₁
    rw [mapAutProd_apply_snd_smul] at h₂
    exact ⟨σ, fiber_prod_ext F ((mulAction_naturality F σ _ x).symm.trans h₁)
      ((mulAction_naturality F σ _ x).symm.trans h₂)⟩⟩
  exact FiberFunctor.isConnected_of_isPretransitive F _

section Equiv

variable {P₁ P₂ F}
  (hs : ∀ (A : D₁) (B : D₂) [IsConnected A] [IsConnected B], IsConnected (P₁.obj A ⨯ P₂.obj B))
  (hi : ∀ (A : C) [IsConnected A], ∃ (Y₁ : D₁) (Y₂ : D₂) (Z : C)
    (i : Z ⟶ P₁.obj Y₁ ⨯ P₂.obj Y₂) (p : Z ⟶ A), Mono i ∧ Epi p)

include hs hi in
/-- If `P₁ ⋙ F` and `P₂ ⋙ F` are fibre functors, the hypotheses of the injectivity and of the
surjectivity criterion together make `mapAutProd P₁ P₂ F` bijective. -/
-- A separate statement, since `coe_ofBijectiveOfCompact` does not rewrite in `autProdEquiv_apply`
-- if the pair of the two proofs is written in the definition of `autProdEquiv`.
private theorem mapAutProd_bijective [FiberFunctor (P₁ ⋙ F)] [FiberFunctor (P₂ ⋙ F)] :
    Function.Bijective (mapAutProd P₁ P₂ F) :=
  ⟨mapAutProd_injective_of_forall_exists P₁ P₂ F hi, (mapAutProd_surjective_iff P₁ P₂ F).mpr hs⟩

variable {F₁ : D₁ ⥤ FintypeCat.{w}} {F₂ : D₂ ⥤ FintypeCat.{w}} [FiberFunctor F₁] [FiberFunctor F₂]
  (e₁ : P₁ ⋙ F ≅ F₁) (e₂ : P₂ ⋙ F ≅ F₂)

/-- **A fundamental group that is a product.** Suppose that `P₁.obj A ⨯ P₂.obj B` is connected for
connected `A` and `B`, and that every connected object of `C` is a quotient of a subobject of such a
product. For fibre functors `F₁ ≅ P₁ ⋙ F` and `F₂ ≅ P₂ ⋙ F`, the homomorphism `mapAutProd P₁ P₂ F`
gives an isomorphism of topological groups from `Aut F` to `Aut F₁ × Aut F₂`. -/
noncomputable def autProdEquiv : Aut F ≃ₜ* Aut F₁ × Aut F₂ :=
  have : FiberFunctor (P₁ ⋙ F) := .of_iso e₁.symm
  have : FiberFunctor (P₂ ⋙ F) := .of_iso e₂.symm
  (ContinuousMulEquiv.ofBijectiveOfCompact (mapAutProd P₁ P₂ F)
    (mapAutProd P₁ P₂ F).continuous_toFun (mapAutProd_bijective hs hi)).trans
    (e₁.continuousConjAut.prodCongr e₂.continuousConjAut)

/-- `autProdEquiv` is `mapAutProd` followed by conjugation along the isomorphisms of fibre
functors. -/
theorem autProdEquiv_apply (σ : Aut F) :
    autProdEquiv hs hi e₁ e₂ σ =
      (e₁.conjAut (((Functor.whiskeringLeft _ _ _).obj P₁).mapAut F σ),
        e₂.conjAut (((Functor.whiskeringLeft _ _ _).obj P₂).mapAut F σ)) := by
  rw [autProdEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.prodCongr_apply,
    ContinuousMulEquiv.coe_ofBijectiveOfCompact, Iso.continuousConjAut_apply,
    Iso.continuousConjAut_apply, mapAutProd_apply_fst, mapAutProd_apply_snd]

/-- The isomorphism `e₁` from the fibre of `P₁.obj Y` under `F` to the fibre of `Y` under `F₁`
takes the action of `σ` to that of the first component of `autProdEquiv hs hi e₁ e₂ σ`. -/
theorem autProdEquiv_apply_fst_smul (σ : Aut F) {Y : D₁} (y : F.obj (P₁.obj Y)) :
    (autProdEquiv hs hi e₁ e₂ σ).1 • e₁.hom.app Y y = e₁.hom.app Y (σ • y) := by
  rw [autProdEquiv_apply]
  -- the restriction of `σ` along `P₁` acts on this fibre as `σ` by definition
  exact e₁.conjAut_smul_hom_app (((Functor.whiskeringLeft _ _ _).obj P₁).mapAut F σ) y

/-- The isomorphism `e₂` from the fibre of `P₂.obj Y` under `F` to the fibre of `Y` under `F₂`
takes the action of `σ` to that of the second component of `autProdEquiv hs hi e₁ e₂ σ`. -/
theorem autProdEquiv_apply_snd_smul (σ : Aut F) {Y : D₂} (y : F.obj (P₂.obj Y)) :
    (autProdEquiv hs hi e₁ e₂ σ).2 • e₂.hom.app Y y = e₂.hom.app Y (σ • y) := by
  rw [autProdEquiv_apply]
  -- the restriction of `σ` along `P₂` acts on this fibre as `σ` by definition
  exact e₂.conjAut_smul_hom_app (((Functor.whiskeringLeft _ _ _).obj P₂).mapAut F σ) y

/-- **A Galois category as finite sets with an action of a product.** In the situation of
`autProdEquiv`, the category `C` is equivalent to the finite sets with a continuous action of
`Aut F₁ × Aut F₂`, through the fibre functor `F`. -/
-- Exposed, since the two sides of `compEquivContActionProdFstIso_hom_app_hom_hom` have the same
-- type only by unfolding `equivContActionProd`.
@[expose]
noncomputable def equivContActionProd : C ≌ ContAction FintypeCat.{w} (Aut F₁ × Aut F₂) :=
  have := FiberFunctor.galoisCategory F
  (functorToContAction F).asEquivalence.trans
    (ContAction.resEquiv _ (autProdEquiv hs hi e₁ e₂).symm)

/-- The set underlying the image of an object under `equivContActionProd` is its fibre. -/
theorem equivContActionProd_functor_comp_forget :
    (equivContActionProd hs hi e₁ e₂).functor ⋙ ObjectProperty.ι _ ⋙ Action.forget _ _ = F :=
  (rfl)

/-- The set underlying the image of `X` under `equivContActionProd` is the fibre of `X`. -/
@[simp]
theorem equivContActionProd_functor_obj_obj_V (X : C) :
    ((equivContActionProd hs hi e₁ e₂).functor.obj X).obj.V = F.obj X :=
  (rfl)

/-- Under `equivContActionProd`, an element `τ` of `Aut F₁ × Aut F₂` acts on the fibre of `X` as the
automorphism of `F` corresponding to it under `autProdEquiv`. -/
@[simp]
theorem equivContActionProd_functor_obj_obj_ρ_apply (X : C) (τ : Aut F₁ × Aut F₂) (x : F.obj X) :
    (((equivContActionProd hs hi e₁ e₂).functor.obj X).obj.ρ τ).asHom x =
      (autProdEquiv hs hi e₁ e₂).symm τ • x :=
  (rfl)

/-- On a morphism of `C`, the functor of `equivContActionProd` is the induced map of fibres. -/
@[simp]
theorem equivContActionProd_functor_map_hom_hom {X Y : C} (α : X ⟶ Y) :
    ((equivContActionProd hs hi e₁ e₂).functor.map α).hom.hom = F.map α :=
  (rfl)

/-- If a functor `G` to finite sets is isomorphic to `P ⋙ F`, and `Aut F` acts on its fibres through
a homomorphism `π` from `Aut F₁ × Aut F₂` to `Aut G`, then `equivContActionProd` sends `P.obj Y` to
the fibre of `Y` under `G`, with `Aut F₁ × Aut F₂` acting through `π`. -/
private noncomputable def compEquivContActionProdIso {D : Type*} [Category* D] {P : D ⥤ C}
    {G : D ⥤ FintypeCat.{w}} (e : P ⋙ F ≅ G) (π : Aut F₁ × Aut F₂ →ₜ* Aut G)
    (hπ : ∀ (σ : Aut F) {Y : D} (y : F.obj (P.obj Y)),
      π (autProdEquiv hs hi e₁ e₂ σ) • e.hom.app Y y = e.hom.app Y (σ • y)) :
    P ⋙ (equivContActionProd hs hi e₁ e₂).functor ≅
      functorToContAction G ⋙ ContAction.res _ π :=
  NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk _ (Action.mkIso (e.app Y) fun τ ↦ by
      have h (y : F.obj (P.obj Y)) : e.hom.app Y
          ((((equivContActionProd hs hi e₁ e₂).functor.obj (P.obj Y)).obj.ρ τ).asHom y) =
            π τ • e.hom.app Y y := by
        rw [equivContActionProd_functor_obj_obj_ρ_apply, ← hπ, ContinuousMulEquiv.apply_symm_apply]
      ext y
      -- On the right `τ` acts through `functorToContAction G`, that is by `π τ • ·`; see
      -- `Action.FintypeCat.ofMulAction_apply`.
      exact h y))
    fun α ↦ by
      ext : 2
      -- The maps underlying the two images of `α` are `F.map (P.map α)` and `G.map α` by
      -- definition, see `equivContActionProd_functor_map_hom_hom`.
      exact e.hom.naturality α

/-- Under `equivContActionProd`, the image of `P₁.obj Y` is the fibre of `Y` under `F₁`, with
`Aut F₁ × Aut F₂` acting through its first factor, naturally in `Y`. -/
noncomputable def compEquivContActionProdFstIso :
    P₁ ⋙ (equivContActionProd hs hi e₁ e₂).functor ≅
      functorToContAction F₁ ⋙ ContAction.res _ (.fst _ _) :=
  compEquivContActionProdIso hs hi e₁ e₂ e₁ (.fst _ _) (autProdEquiv_apply_fst_smul hs hi e₁ e₂)

/-- Under `equivContActionProd`, the image of `P₂.obj Y` is the fibre of `Y` under `F₂`, with
`Aut F₁ × Aut F₂` acting through its second factor, naturally in `Y`. -/
noncomputable def compEquivContActionProdSndIso :
    P₂ ⋙ (equivContActionProd hs hi e₁ e₂).functor ≅
      functorToContAction F₂ ⋙ ContAction.res _ (.snd _ _) :=
  compEquivContActionProdIso hs hi e₁ e₂ e₂ (.snd _ _) (autProdEquiv_apply_snd_smul hs hi e₁ e₂)

/-- The components of `compEquivContActionProdFstIso` are those of `e₁`. -/
@[simp]
theorem compEquivContActionProdFstIso_hom_app_hom_hom (Y : D₁) :
    ((compEquivContActionProdFstIso hs hi e₁ e₂).hom.app Y).hom.hom = e₁.hom.app Y :=
  (rfl)

/-- The components of `compEquivContActionProdSndIso` are those of `e₂`. -/
@[simp]
theorem compEquivContActionProdSndIso_hom_app_hom_hom (Y : D₂) :
    ((compEquivContActionProdSndIso hs hi e₁ e₂).hom.app Y).hom.hom = e₂.hom.app Y :=
  (rfl)

/-- The components of the inverse of `compEquivContActionProdFstIso` are those of the inverse of
`e₁`. -/
@[simp]
theorem compEquivContActionProdFstIso_inv_app_hom_hom (Y : D₁) :
    ((compEquivContActionProdFstIso hs hi e₁ e₂).inv.app Y).hom.hom = e₁.inv.app Y :=
  (rfl)

/-- The components of the inverse of `compEquivContActionProdSndIso` are those of the inverse of
`e₂`. -/
@[simp]
theorem compEquivContActionProdSndIso_inv_app_hom_hom (Y : D₂) :
    ((compEquivContActionProdSndIso hs hi e₁ e₂).inv.app Y).hom.hom = e₂.inv.app Y :=
  (rfl)

end Equiv

end CategoryTheory.PreGaloisCategory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Galois.FiberFunctorIso
public import TauCeti.CategoryTheory.Galois.Topology
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.CategoryTheory.Galois.Homomorphism
import TauCeti.CategoryTheory.Galois.Transport
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Equiv.Pi

/-!
# Fundamental groups that are products

Let `C`, `D₁` and `D₂` be pre-Galois categories, `F : C ⥤ FintypeCat` a fibre functor, and
`P₁ : D₁ ⥤ C` and `P₂ : D₂ ⥤ C` functors such that `P₁ ⋙ F` and `P₂ ⋙ F` are again fibre functors.
Precomposition with `P₁` and with `P₂` gives a continuous homomorphism of profinite groups

`Aut F →ₜ* Aut (P₁ ⋙ F) × Aut (P₂ ⋙ F)`.

This file gives criteria for it to be surjective, injective and an isomorphism, in terms of the
products `P₁.obj A ⨯ P₂.obj B`. For one functor these are the criteria of
`TauCeti.CategoryTheory.Galois.Homomorphism`. The same is done for a finite family of functors
`P i : D i ⥤ C`, in terms of the products `∏ᶜ fun i ↦ (P i).obj (A i)`.

The homomorphism is surjective exactly when `P₁.obj A ⨯ P₂.obj B` is connected for all connected `A`
and `B`: its fibre is the product of the fibres of `A` and `B`, and transitivity of `Aut F` on it
says that pairs of automorphisms can be approximated by elements of `Aut F`. It is injective if
every connected object is a quotient of a subobject of some `P₁.obj Y₁ ⨯ P₂.obj Y₂`, as an element
of the kernel acts trivially on the fibres of these products.

A typical example is the category of finite étale covers of a product `X × Y`, with the base change
functors from the covers of `X` and of `Y`, in situations where the fundamental group of the product
is the product of the fundamental groups.

An isomorphism of `Aut F` with a product of groups makes `C` equivalent to the finite sets with a
continuous action of this product, by
`CategoryTheory.PreGaloisCategory.functorToContActionEquivOfContinuousMulEquiv`.

## Main definitions

* `CategoryTheory.PreGaloisCategory.mapAutProd P₁ P₂ F`: the continuous homomorphism from `Aut F` to
  `Aut (P₁ ⋙ F) × Aut (P₂ ⋙ F)`.
* `CategoryTheory.PreGaloisCategory.autProdEquiv`: under these criteria, the isomorphism of
  topological groups `Aut F ≃ₜ* Aut F₁ × Aut F₂` for fibre functors `F₁ ≅ P₁ ⋙ F` and
  `F₂ ≅ P₂ ⋙ F`.
* `CategoryTheory.PreGaloisCategory.mapAutPi P F` and
  `CategoryTheory.PreGaloisCategory.autPiEquiv`: the same for a finite family of functors `P i`.
* `CategoryTheory.PreGaloisCategory.fiberPiEquiv`: the fibre of a product which `F` preserves is the
  product of the fibres.

## Main results

* `CategoryTheory.PreGaloisCategory.mapAutProd_surjective_iff`: `mapAutProd P₁ P₂ F` is surjective
  if and only if `P₁.obj A ⨯ P₂.obj B` is connected for all connected `A` and `B`.
* `CategoryTheory.PreGaloisCategory.mapAutProd_injective_of_forall_exists`: `mapAutProd P₁ P₂ F` is
  injective if every connected object of `C` is a quotient of a subobject of some
  `P₁.obj Y₁ ⨯ P₂.obj Y₂`.
* `CategoryTheory.PreGaloisCategory.mapAutPi_surjective_iff` and
  `CategoryTheory.PreGaloisCategory.mapAutPi_injective_of_forall_exists`: the same for a finite
  family of functors.

## References

* A. Grothendieck, *SGA 1*, Exposé V, Propositions 6.9 and 6.11.
-/

public section

universe u₁ u₂ u₃ u₄ u₅ u₆ w

namespace CategoryTheory.PreGaloisCategory

open Limits

variable {C : Type u₁} [Category.{u₂} C]

section Pair

variable {D₁ : Type u₃} [Category.{u₄} D₁] {D₂ : Type u₅} [Category.{u₆} D₂] (P₁ : D₁ ⥤ C)
  (P₂ : D₂ ⥤ C) (F : C ⥤ FintypeCat.{w})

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
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ FiberFunctor.eq_one_of_forall_exists F
    fun A _ ↦ ?_
  obtain ⟨Y₁, Y₂, Z, i, p, hi, hp⟩ := h A
  refine ⟨_, Z, i, p, hi, hp, fun x ↦ fiber_prod_ext F ?_ ?_⟩
  -- As an element of the kernel, `σ` fixes the fibres of `P₁.obj Y₁` and `P₂.obj Y₂`.
  · rw [← mulAction_naturality, ← mapAutProd_apply_fst_smul P₁ P₂, hσ, Prod.fst_one, one_smul]
  · rw [← mulAction_naturality, ← mapAutProd_apply_snd_smul P₁ P₂, hσ, Prod.snd_one, one_smul]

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
  refine fun τ ↦ (isCompact_range (mapAutProd P₁ P₂ F).continuous_toFun).isClosed.closure_subset
    (mem_closure_iff_nhds_one.mpr fun V hV ↦ ?_)
  obtain ⟨⟨⟨A, a, _⟩, ⟨B, b, _⟩⟩, -, hAB⟩ := ((nhds_one_has_basis_stabilizers
    (P₁ ⋙ F)).prod_nhds (nhds_one_has_basis_stabilizers (P₂ ⋙ F))).mem_iff.mp hV
  -- Some `σ` takes `τ⁻¹ • a` to `a` and `τ⁻¹ • b` to `b`, by transitivity on `A ⨯ B`.
  have := h A B
  let e := fiberBinaryProductEquiv F (P₁.obj A) (P₂.obj B)
  obtain ⟨σ, hσ⟩ := (FiberFunctor.isPretransitive_of_isConnected F
    (P₁.obj A ⨯ P₂.obj B)).exists_smul_eq (e.symm (τ.1⁻¹ • a, τ.2⁻¹ • b)) (e.symm (a, b))
  have h₁ : (mapAutProd P₁ P₂ F σ).1 • τ.1⁻¹ • a = a := by
    rw [mapAutProd_apply_fst_smul, ← fiberBinaryProductEquiv_symm_fst_apply F (τ.1⁻¹ • a)
      (τ.2⁻¹ • b), mulAction_naturality, hσ, fiberBinaryProductEquiv_symm_fst_apply]
  have h₂ : (mapAutProd P₁ P₂ F σ).2 • τ.2⁻¹ • b = b := by
    rw [mapAutProd_apply_snd_smul, ← fiberBinaryProductEquiv_symm_snd_apply F (τ.1⁻¹ • a)
      (τ.2⁻¹ • b), mulAction_naturality, hσ, fiberBinaryProductEquiv_symm_snd_apply]
  refine ⟨_, ⟨σ, rfl⟩, hAB ⟨?_, ?_⟩⟩
  · rwa [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Prod.fst_div, div_eq_mul_inv, mul_smul]
  · rwa [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Prod.snd_div, div_eq_mul_inv, mul_smul]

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

end Equiv

end Pair

section Pi

variable {ι : Type*} {D : ι → Type u₃} [∀ i, Category.{u₄} (D i)] (P : ∀ i, D i ⥤ C)

section

variable (F : C ⥤ FintypeCat.{w})

/-- The continuous homomorphism `Aut F →ₜ* ∀ i, Aut (P i ⋙ F)` given by precomposition with the
functors `P i`. -/
def mapAutPi : Aut F →ₜ* ∀ i, Aut (P i ⋙ F) where
  __ := MonoidHom.pi fun i ↦ ((Functor.whiskeringLeft _ _ _).obj (P i)).mapAut F
  continuous_toFun := continuous_pi fun i ↦ continuous_mapAut_whiskeringLeft (P i) F

/-- The components of `mapAutPi` are precomposition with the functors `P i`. -/
@[simp]
theorem mapAutPi_apply (σ : Aut F) (i : ι) :
    mapAutPi P F σ i = ((Functor.whiskeringLeft _ _ _).obj (P i)).mapAut F σ :=
  (rfl)

/-- The component at `i` of `mapAutPi P F σ` acts on the fibre of `(P i).obj Y` as `σ`. -/
theorem mapAutPi_apply_smul (σ : Aut F) {i : ι} {Y : D i} (y : (P i ⋙ F).obj Y) :
    mapAutPi P F σ i • y = σ • (show F.obj ((P i).obj Y) from y) :=
  -- both sides are the component of `σ` at `(P i).obj Y` by definition
  (rfl)

end

section Fiber

variable (F : C ⥤ FintypeCat.{w}) (A : ι → C) [HasProduct A]
  [PreservesLimit (Discrete.functor A) F]

/-- If `F` preserves the product of a family `A`, the points of the fibre of `∏ᶜ A` are the families
of points of the fibres: these are the morphisms from a one-point set. -/
private theorem bijective_map_π :
    Function.Bijective fun (x : F.obj (∏ᶜ A)) i ↦ F.map (Pi.π A i) x := by
  have h := isLimitFanMkObjOfIsLimit F A (Pi.π A) (productIsProduct A)
  let pt {X : FintypeCat.{w}} (x : X) : FintypeCat.of PUnit ⟶ X := FintypeCat.homMk fun _ ↦ x
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ⟨Fan.IsLimit.lift h (fun i ↦ pt (x i)) PUnit.unit, ?_⟩⟩
  · exact congr($(Fan.IsLimit.hom_ext h (pt x) (pt y) fun i ↦ by
      ext; exact congrFun hxy i) PUnit.unit)
  · funext i
    exact congr($(Fan.IsLimit.fac h (fun i ↦ pt (x i)) i) PUnit.unit)

/-- If `F` preserves the product of a family `A`, the fibre of `∏ᶜ A` is the product of the fibres.
For two objects this is Mathlib's `fiberBinaryProductEquiv`. -/
noncomputable def fiberPiEquiv : F.obj (∏ᶜ A) ≃ ∀ i, F.obj (A i) :=
  .ofBijective _ (bijective_map_π F A)

/-- The components of `fiberPiEquiv` are the maps of fibres induced by the projections. -/
@[simp]
theorem fiberPiEquiv_apply (x : F.obj (∏ᶜ A)) (i : ι) :
    fiberPiEquiv F A x i = F.map (Pi.π A i) x :=
  (rfl)

/-- The projections of a point of the fibre of `∏ᶜ A` given by a family of points. -/
@[simp]
theorem map_π_fiberPiEquiv_symm_apply (x : ∀ i, F.obj (A i)) (i : ι) :
    F.map (Pi.π A i) ((fiberPiEquiv F A).symm x) = x i := by
  rw [← fiberPiEquiv_apply, Equiv.apply_symm_apply]

end Fiber

variable [Finite ι] (F : C ⥤ FintypeCat.{w}) [PreGaloisCategory C] [FiberFunctor F]

/-- **Injectivity criterion for a finite family.** The homomorphism `mapAutPi P F` is injective if
every connected object `A` of `C` is a quotient of a subobject of some `∏ᶜ fun i ↦ (P i).obj (Y i)`.
-/
theorem mapAutPi_injective_of_forall_exists
    (h : ∀ (A : C) [IsConnected A], ∃ (Y : ∀ i, D i) (Z : C) (j : Z ⟶ ∏ᶜ fun i ↦ (P i).obj (Y i))
      (p : Z ⟶ A), Mono j ∧ Epi p) :
    Function.Injective (mapAutPi P F) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ FiberFunctor.eq_one_of_forall_exists F
    fun A _ ↦ ?_
  obtain ⟨Y, Z, j, p, hj, hp⟩ := h A
  refine ⟨_, Z, j, p, hj, hp, fun x ↦ (fiberPiEquiv F _).injective (funext fun i ↦ ?_)⟩
  -- As an element of the kernel, `σ` fixes the fibre of `(P i).obj (Y i)`.
  rw [fiberPiEquiv_apply, fiberPiEquiv_apply, ← mulAction_naturality, ← mapAutPi_apply_smul P, hσ,
    Pi.one_apply, one_smul]

variable [∀ i, PreGaloisCategory (D i)] [∀ i, FiberFunctor (P i ⋙ F)]

/-- One direction of `mapAutPi_surjective_iff`: transitivity of `Aut F` on the fibres of products
of connected objects lets elements of `Aut F` approximate every family of automorphisms. -/
private theorem mapAutPi_surjective_of_isConnected (h : ∀ A : ∀ i, D i, (∀ i, IsConnected (A i)) →
    IsConnected (∏ᶜ fun i ↦ (P i).obj (A i))) : Function.Surjective (mapAutPi P F) := by
  have := FiberFunctor.galoisCategory F
  have (i : ι) := FiberFunctor.galoisCategory (P i ⋙ F)
  -- The image is compact, hence closed, so it suffices to approximate a family `τ`.
  refine fun τ ↦ (isCompact_range (mapAutPi P F).continuous_toFun).isClosed.closure_subset
    (mem_closure_iff_nhds_one.mpr fun V hV ↦ ?_)
  rw [nhds_pi] at hV
  obtain ⟨⟨I, A⟩, -, hA⟩ := (Filter.hasBasis_pi fun i ↦
    nhds_one_has_basis_stabilizers (P i ⋙ F)).mem_iff.mp hV
  -- Some `σ` takes `(τ i)⁻¹ • a i` to `a i` for the points `a i` of the fibres of the `A i`, by
  -- transitivity on the product.
  have := h (fun i ↦ (A i).obj) fun i ↦ inferInstance
  let e := fiberPiEquiv F fun i ↦ (P i).obj (A i).obj
  obtain ⟨σ, hσ⟩ := (FiberFunctor.isPretransitive_of_isConnected F
    (∏ᶜ fun i ↦ (P i).obj (A i).obj)).exists_smul_eq (e.symm fun i ↦ (τ i)⁻¹ • (A i).pt)
      (e.symm fun i ↦ (A i).pt)
  refine ⟨_, ⟨σ, rfl⟩, hA fun i _ ↦ ?_⟩
  have hi := congr(F.map (Pi.π _ i) $hσ)
  rw [← mulAction_naturality, map_π_fiberPiEquiv_symm_apply, map_π_fiberPiEquiv_symm_apply,
    ← mapAutPi_apply_smul P] at hi
  rwa [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Pi.div_apply, div_eq_mul_inv, mul_smul]

/-- **Surjectivity criterion for a finite family.** If the `P i ⋙ F` are fibre functors, the
homomorphism `mapAutPi P F` is surjective if and only if `∏ᶜ fun i ↦ (P i).obj (A i)` is connected
for all connected objects `A i` of the `D i`. -/
theorem mapAutPi_surjective_iff : Function.Surjective (mapAutPi P F) ↔
    ∀ A : ∀ i, D i, (∀ i, IsConnected (A i)) → IsConnected (∏ᶜ fun i ↦ (P i).obj (A i)) := by
  refine ⟨fun h A _ ↦ ?_, mapAutPi_surjective_of_isConnected P F⟩
  have := FiberFunctor.galoisCategory F
  have (i : ι) := FiberFunctor.galoisCategory (P i ⋙ F)
  let e := fiberPiEquiv F fun i ↦ (P i).obj (A i)
  -- `Aut F` acts transitively on the product of the fibres of the `A i`
  have (i : ι) : Nonempty (F.obj ((P i).obj (A i))) := nonempty_fiber_of_isConnected (P i ⋙ F) (A i)
  have : Nonempty (F.obj (∏ᶜ fun i ↦ (P i).obj (A i))) := e.nonempty
  have : MulAction.IsPretransitive (Aut F) (F.obj (∏ᶜ fun i ↦ (P i).obj (A i))) := ⟨fun x y ↦ by
    choose τ hτ using fun i ↦ (FiberFunctor.isPretransitive_of_isConnected (P i ⋙ F)
      (A i)).exists_smul_eq (e x i) (e y i)
    obtain ⟨σ, rfl⟩ := h τ
    refine ⟨σ, e.injective (funext fun i ↦ ?_)⟩
    rw [← hτ, mapAutPi_apply_smul, fiberPiEquiv_apply, fiberPiEquiv_apply, mulAction_naturality]⟩
  exact FiberFunctor.isConnected_of_isPretransitive F _

variable {P F} (hs : ∀ A : ∀ i, D i, (∀ i, IsConnected (A i)) →
    IsConnected (∏ᶜ fun i ↦ (P i).obj (A i)))
  (hi : ∀ (A : C) [IsConnected A], ∃ (Y : ∀ i, D i) (Z : C)
    (j : Z ⟶ ∏ᶜ fun i ↦ (P i).obj (Y i)) (p : Z ⟶ A), Mono j ∧ Epi p)

include hs hi in
/-- If the `P i ⋙ F` are fibre functors, the hypotheses of the injectivity and of the surjectivity
criterion together make `mapAutPi P F` bijective. -/
-- A separate statement for the same reason as `mapAutProd_bijective`.
private theorem mapAutPi_bijective : Function.Bijective (mapAutPi P F) :=
  ⟨mapAutPi_injective_of_forall_exists P F hi, (mapAutPi_surjective_iff P F).mpr hs⟩

omit [∀ i, FiberFunctor (P i ⋙ F)]
variable {F' : ∀ i, D i ⥤ FintypeCat.{w}} [∀ i, FiberFunctor (F' i)] (e : ∀ i, P i ⋙ F ≅ F' i)

/-- **A fundamental group that is a finite product.** Suppose that `∏ᶜ fun i ↦ (P i).obj (A i)` is
connected for connected `A i`, and that every connected object of `C` is a quotient of a subobject
of such a product. For fibre functors `F' i ≅ P i ⋙ F`, the homomorphism `mapAutPi P F` gives an
isomorphism of topological groups from `Aut F` to the product of the `Aut (F' i)`. -/
noncomputable def autPiEquiv : Aut F ≃ₜ* ∀ i, Aut (F' i) :=
  have (i : ι) : FiberFunctor (P i ⋙ F) := .of_iso (e i).symm
  (ContinuousMulEquiv.ofBijectiveOfCompact (mapAutPi P F) (mapAutPi P F).continuous_toFun
    (mapAutPi_bijective hs hi)).trans (.piCongrRight fun i ↦ (e i).continuousConjAut)

/-- `autPiEquiv` is `mapAutPi` followed by conjugation along the isomorphisms of fibre functors. -/
theorem autPiEquiv_apply (σ : Aut F) (i : ι) : autPiEquiv hs hi e σ i =
    (e i).conjAut (((Functor.whiskeringLeft _ _ _).obj (P i)).mapAut F σ) := by
  rw [autPiEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.piCongrRight_apply,
    ContinuousMulEquiv.coe_ofBijectiveOfCompact, Iso.continuousConjAut_apply, mapAutPi_apply]

/-- The isomorphism `e i` from the fibre of `(P i).obj Y` under `F` to the fibre of `Y` under `F' i`
takes the action of `σ` to that of the component at `i` of `autPiEquiv hs hi e σ`. -/
theorem autPiEquiv_apply_smul (σ : Aut F) {i : ι} {Y : D i} (y : F.obj ((P i).obj Y)) :
    autPiEquiv hs hi e σ i • (e i).hom.app Y y = (e i).hom.app Y (σ • y) := by
  rw [autPiEquiv_apply]
  -- the restriction of `σ` along `P i` acts on this fibre as `σ` by definition
  exact (e i).conjAut_smul_hom_app (((Functor.whiskeringLeft _ _ _).obj (P i)).mapAut F σ) y

end Pi

end CategoryTheory.PreGaloisCategory

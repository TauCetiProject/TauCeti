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

Let `C` and `D i`, for `i` in a finite type, be pre-Galois categories, `F : C ⥤ FintypeCat` a fibre
functor, and `P i : D i ⥤ C` functors such that the `P i ⋙ F` are again fibre functors.
Precomposition with the `P i` gives a continuous homomorphism of profinite groups

`Aut F →ₜ* ∀ i, Aut (P i ⋙ F)`.

This file gives criteria for it to be surjective, injective and an isomorphism, in terms of the
products `∏ᶜ fun i ↦ (P i).obj (A i)`. For one functor these are the criteria of
`TauCeti.CategoryTheory.Galois.Homomorphism`.

The homomorphism is surjective exactly when `∏ᶜ fun i ↦ (P i).obj (A i)` is connected for all
connected `A i`: its fibre is the product of the fibres of the `A i`, and transitivity of `Aut F` on
it says that families of automorphisms can be approximated by elements of `Aut F`. It is injective
if every connected object is a quotient of a subobject of some `∏ᶜ fun i ↦ (P i).obj (Y i)`, as an
element of the kernel acts trivially on the fibres of these products.

For two functors `P₁` and `P₂`, the resulting isomorphism is also stated with the binary products
`P₁.obj A ⨯ P₂.obj B` and the group `Aut (P₁ ⋙ F) × Aut (P₂ ⋙ F)`.

A typical example is the category of finite étale covers of a product `X × Y`, with the base change
functors from the covers of `X` and of `Y`, in situations where the fundamental group of the product
is the product of the fundamental groups.

An isomorphism of `Aut F` with a product of groups makes `C` equivalent to the finite sets with a
continuous action of this product, by
`CategoryTheory.PreGaloisCategory.functorToContActionEquivOfContinuousMulEquiv`.

## Main definitions

* `CategoryTheory.PreGaloisCategory.mapAutPi P F`: the continuous homomorphism from `Aut F` to
  `∀ i, Aut (P i ⋙ F)`.
* `CategoryTheory.PreGaloisCategory.fiberPiEquiv`: the fibre of a finite product which `F` preserves
  is the product of the fibres.
* `CategoryTheory.PreGaloisCategory.autPiEquiv`: under these criteria, the isomorphism of
  topological groups `Aut F ≃ₜ* ∀ i, Aut (F' i)` for fibre functors `F' i ≅ P i ⋙ F`.
* `CategoryTheory.PreGaloisCategory.autProdEquiv`: the same for two functors, as an isomorphism
  `Aut F ≃ₜ* Aut F₁ × Aut F₂`.

## Main results

* `CategoryTheory.PreGaloisCategory.mapAutPi_surjective_iff`: `mapAutPi P F` is surjective if and
  only if `∏ᶜ fun i ↦ (P i).obj (A i)` is connected for all connected `A i`.
* `CategoryTheory.PreGaloisCategory.mapAutPi_injective_of_forall_exists`: `mapAutPi P F` is
  injective if every connected object of `C` is a quotient of a subobject of some
  `∏ᶜ fun i ↦ (P i).obj (Y i)`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, Propositions 6.9 and 6.11.
-/

public section

universe u₁ u₂ u₃ u₄ w

namespace CategoryTheory.PreGaloisCategory

open Limits

variable {C : Type u₁} [Category.{u₂} C]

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

variable [Finite ι]

section Fiber

variable (F : C ⥤ FintypeCat.{w}) (A : ι → C) [HasProduct A]
  [PreservesLimit (Discrete.functor A) F]

/-- If `F` preserves the product of a finite family `A`, the fibre of `∏ᶜ A` is the product of the
fibres. For two objects this is Mathlib's `fiberBinaryProductEquiv`. -/
noncomputable def fiberPiEquiv : F.obj (∏ᶜ A) ≃ ∀ i, F.obj (A i) :=
  (FintypeCat.equivEquivIso.symm (PreservesProduct.iso F A)).trans
    (FintypeCat.productEquiv fun i ↦ F.obj (A i))

/-- The components of `fiberPiEquiv` are the maps of fibres induced by the projections. -/
@[simp]
theorem fiberPiEquiv_apply (x : F.obj (∏ᶜ A)) (i : ι) :
    fiberPiEquiv F A x i = F.map (Pi.π A i) x := by
  simp [fiberPiEquiv, ← FintypeCat.comp_apply]

/-- The projections of a point of the fibre of `∏ᶜ A` given by a family of points. -/
@[simp]
theorem map_π_fiberPiEquiv_symm_apply (x : ∀ i, F.obj (A i)) (i : ι) :
    F.map (Pi.π A i) ((fiberPiEquiv F A).symm x) = x i := by
  rw [← fiberPiEquiv_apply, Equiv.apply_symm_apply]

end Fiber

variable (F : C ⥤ FintypeCat.{w}) [PreGaloisCategory C] [FiberFunctor F]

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
-- A separate statement, since `coe_ofBijectiveOfCompact` does not rewrite in `autPiEquiv_apply` if
-- the pair of the two proofs is written in the definition of `autPiEquiv`.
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

section Pair

/-- The pair of categories `D₁`, `D₂` as a family indexed by `WalkingPair`. Unlike Mathlib's
`CategoryTheory.Limits.pairFunction`, it is reducible, so that instances are found for its values at
`.left` and `.right`. -/
private abbrev PairCategory (D₁ D₂ : Type u₃) : WalkingPair → Type u₃
  | .left => D₁
  | .right => D₂

variable {D₁ D₂ : Type u₃} [Category.{u₄} D₁] [Category.{u₄} D₂]

private instance : ∀ j, Category.{u₄} (PairCategory D₁ D₂ j)
  | .left => inferInstanceAs (Category D₁)
  | .right => inferInstanceAs (Category D₂)

/-- The pair of functors `P₁`, `P₂` as a family indexed by `WalkingPair`. -/
private abbrev pairFunctor {E : Type*} [Category* E] (P₁ : D₁ ⥤ E) (P₂ : D₂ ⥤ E) :
    ∀ j, PairCategory D₁ D₂ j ⥤ E
  | .left => P₁
  | .right => P₂

variable [PreGaloisCategory C] [PreGaloisCategory D₁] [PreGaloisCategory D₂]

private instance : ∀ j, PreGaloisCategory (PairCategory D₁ D₂ j)
  | .left => inferInstanceAs (PreGaloisCategory D₁)
  | .right => inferInstanceAs (PreGaloisCategory D₂)

private instance (F₁ : D₁ ⥤ FintypeCat.{w}) (F₂ : D₂ ⥤ FintypeCat.{w}) [FiberFunctor F₁]
    [FiberFunctor F₂] : ∀ j, FiberFunctor (pairFunctor F₁ F₂ j)
  | .left => inferInstanceAs (FiberFunctor F₁)
  | .right => inferInstanceAs (FiberFunctor F₂)

/-- A product over `WalkingPair` is the binary product of its two factors. -/
private noncomputable def piObjWalkingPairIso (X : WalkingPair → C) : ∏ᶜ X ≅ X .left ⨯ X .right :=
  HasLimit.isoOfNatIso (diagramIsoPair (Discrete.functor X))

variable {P₁ : D₁ ⥤ C} {P₂ : D₂ ⥤ C} {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
  (hs : ∀ (A : D₁) (B : D₂) [IsConnected A] [IsConnected B], IsConnected (P₁.obj A ⨯ P₂.obj B))
  (hi : ∀ (A : C) [IsConnected A], ∃ (Y₁ : D₁) (Y₂ : D₂) (Z : C)
    (i : Z ⟶ P₁.obj Y₁ ⨯ P₂.obj Y₂) (p : Z ⟶ A), Mono i ∧ Epi p)
  {F₁ : D₁ ⥤ FintypeCat.{w}} {F₂ : D₂ ⥤ FintypeCat.{w}} [FiberFunctor F₁] [FiberFunctor F₂]
  (e₁ : P₁ ⋙ F ≅ F₁) (e₂ : P₂ ⋙ F ≅ F₂)

/-- **A fundamental group that is a product.** Suppose that `P₁.obj A ⨯ P₂.obj B` is connected for
connected `A` and `B`, and that every connected object of `C` is a quotient of a subobject of such a
product. For fibre functors `F₁ ≅ P₁ ⋙ F` and `F₂ ≅ P₂ ⋙ F`, precomposition with `P₁` and with `P₂`
gives an isomorphism of topological groups from `Aut F` to `Aut F₁ × Aut F₂`. This is `autPiEquiv`
for the family of the two functors. -/
noncomputable def autProdEquiv : Aut F ≃ₜ* Aut F₁ × Aut F₂ :=
  (autPiEquiv (P := pairFunctor P₁ P₂) (F' := pairFunctor F₁ F₂)
    (fun A hA ↦
      have : IsConnected (P₁.obj (A .left) ⨯ P₂.obj (A .right)) :=
        have := hA .left
        have := hA .right
        hs (A .left) (A .right)
      .of_iso (piObjWalkingPairIso _).symm)
    (fun A _ ↦
      have ⟨Y₁, Y₂, Z, i, p, _, hp⟩ := hi A
      let Y : ∀ j, PairCategory D₁ D₂ j := fun | .left => Y₁ | .right => Y₂
      ⟨Y, Z, i ≫ (piObjWalkingPairIso fun j ↦ (pairFunctor P₁ P₂ j).obj (Y j)).inv, p,
        mono_comp _ _, hp⟩)
    fun | .left => e₁ | .right => e₂).trans
  { toFun τ := (τ WalkingPair.left, τ WalkingPair.right)
    invFun τ := fun | .left => τ.1 | .right => τ.2
    left_inv _ := funext fun | .left => rfl | .right => rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := continuous_pi fun | .left => continuous_fst | .right => continuous_snd }

/-- `autProdEquiv` is precomposition with `P₁` and with `P₂`, followed by conjugation along the
isomorphisms of fibre functors. -/
theorem autProdEquiv_apply (σ : Aut F) :
    autProdEquiv hs hi e₁ e₂ σ =
      (e₁.conjAut (((Functor.whiskeringLeft _ _ _).obj P₁).mapAut F σ),
        e₂.conjAut (((Functor.whiskeringLeft _ _ _).obj P₂).mapAut F σ)) :=
  -- The components of `autProdEquiv` are those of `autPiEquiv` at `.left` and `.right`, by
  -- definition.
  Prod.ext (autPiEquiv_apply _ _ _ σ WalkingPair.left) (autPiEquiv_apply _ _ _ σ WalkingPair.right)

/-- The isomorphism `e₁` from the fibre of `P₁.obj Y` under `F` to the fibre of `Y` under `F₁`
takes the action of `σ` to that of the first component of `autProdEquiv hs hi e₁ e₂ σ`. -/
theorem autProdEquiv_apply_fst_smul (σ : Aut F) {Y : D₁} (y : F.obj (P₁.obj Y)) :
    (autProdEquiv hs hi e₁ e₂ σ).1 • e₁.hom.app Y y = e₁.hom.app Y (σ • y) :=
  -- This component is that of `autPiEquiv` at `.left` by definition.
  autPiEquiv_apply_smul (P := pairFunctor P₁ P₂) (F' := pairFunctor F₁ F₂) _ _ _ σ
    (i := WalkingPair.left) y

/-- The isomorphism `e₂` from the fibre of `P₂.obj Y` under `F` to the fibre of `Y` under `F₂`
takes the action of `σ` to that of the second component of `autProdEquiv hs hi e₁ e₂ σ`. -/
theorem autProdEquiv_apply_snd_smul (σ : Aut F) {Y : D₂} (y : F.obj (P₂.obj Y)) :
    (autProdEquiv hs hi e₁ e₂ σ).2 • e₂.hom.app Y y = e₂.hom.app Y (σ • y) :=
  -- This component is that of `autPiEquiv` at `.right` by definition.
  autPiEquiv_apply_smul (P := pairFunctor P₁ P₂) (F' := pairFunctor F₁ F₂) _ _ _ σ
    (i := WalkingPair.right) y

end Pair

end CategoryTheory.PreGaloisCategory

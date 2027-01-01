/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.FrobeniusCover.Splitting
public import TauCeti.CategoryTheory.Galois.Equivalence
public import TauCeti.CategoryTheory.Galois.Product
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.CategoryTheory.Galois.Connected
import TauCeti.Topology.Algebra.Group.Equiv.Pi

/-!
# Drinfeld's lemma for several factors

Let `k` be a finite field and let `P` be a product over `k` of finitely many schemes `X i` which are
smooth and geometrically connected over `k`. The étale fundamental group of `P` is in general not
the product of those of the `X i`. Drinfeld's lemma says that it becomes the product after adding
partial Frobenius maps: the finite étale covers of `P` with commuting partial Frobenius maps in the
factors `X i`, whose product is the Frobenius of the cover, are equivalent to the finite sets with a
continuous action of the product of the fundamental groups `π₁(X i)`
(`TauCeti.FiniteEtaleScheme.frobeniusCoverEquivContAction`). This equivalence sends a cover to its
geometric fibre at a geometric point of `P`, and the base change of a cover of `X i` to the
geometric fibre of that cover, with the action through the factor `π₁(X i)`. The base points of the
`X i` may be chosen independently of each other
(`TauCeti.FiniteEtaleScheme.exists_frobeniusCover_equivalence_contAction`). In particular, the
covers of a power `X ^ ι` with partial Frobenius maps are equivalent to the finite sets with a
continuous action of `ι → π₁(X)`, for one geometric point of `X`.

For two factors, where one partial Frobenius map determines the other, the corresponding result is
`TauCeti.FiniteEtaleScheme.equivariantEquivContAction`; it assumes less of the second factor.

## Proof

The category of covers with partial Frobenius maps is a Galois category with the geometric fibres as
fibre functors. Base change from the factors gives a homomorphism from its fundamental group to the
product of the `π₁(X i)`. It is surjective, as external products of connected covers of the `X i`
are connected objects, and injective, as every connected object is a quotient of an external product
(`TauCeti.FiniteEtaleScheme.FrobeniusCover.exists_isGalois_exists_surjective`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.autFrobeniusCoverFiberEquivPi`: the fundamental group of the category
  of covers with partial Frobenius maps is the product of the `π₁(X i)`.
* `TauCeti.FiniteEtaleScheme.frobeniusCoverEquivContAction`: Drinfeld's lemma, as an equivalence of
  categories.

## Main results

* `TauCeti.FiniteEtaleScheme.exists_epi_externalProductPi`: every connected cover with partial
  Frobenius maps is a quotient of an external product.
* `TauCeti.FiniteEtaleScheme.pullbackFrobeniusCoverCompEquivContActionIso`: the base changes from
  the factors under Drinfeld's lemma.
* `TauCeti.FiniteEtaleScheme.exists_frobeniusCover_equivalence_contAction`: Drinfeld's lemma for
  arbitrary geometric points of the factors.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemma 8.11.
* A. Grothendieck, *SGA 1*, Exposé V.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory
open scoped FintypeCatDiscrete

universe u

namespace TauCeti.FiniteEtaleScheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  (ha : Nat.card k = p ^ a) {ι : Type*} [Finite ι] {X : ι → Over (Spec (.of k))} {c : Fan X}
  (hc : IsLimit c)

/-- The product of the base changes of connected finite étale covers of the factors `X i` is a
connected object of the category of covers with partial Frobenius maps. -/
private theorem isConnected_piObj_pullbackFrobeniusCover (U : ∀ i, FiniteEtaleScheme (X i).left)
    [∀ i, IsConnected (U i)] :
    IsConnected (∏ᶜ fun i ↦ (pullbackFrobeniusCover ha hc i).obj (U i)) :=
  .of_iso (A := externalProductPi ha hc U)
    ((isLimitExternalProductPiπ ha hc U).conePointUniqueUpToIso (productIsProduct _))

variable [∀ i, Smooth (X i).hom] [∀ i, GeometricallyConnected (X i).hom]

variable {ha hc} in
/-- **Connected covers are quotients of external products.** Let the `X i` be finitely many smooth,
geometrically connected schemes over a finite field. For every connected object `T` of the category
of finite étale covers of their product with partial Frobenius maps, there are finite étale covers
`U i` of the `X i` with an epimorphism from their external product to `T`. -/
theorem exists_epi_externalProductPi (T : FrobeniusCover ha hc) [IsConnected T] :
    ∃ (U : ∀ i, FiniteEtaleScheme (X i).left) (β : externalProductPi ha hc U ⟶ T), Epi β := by
  classical
  obtain ⟨_, hT⟩ := (FrobeniusCover.isConnected_iff T).mp ‹_›
  obtain ⟨U, -, β, _⟩ := T.exists_isGalois_exists_surjective hT
  exact ⟨U, β, FrobeniusCover.epi_of_surjective β⟩

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ c.pt.left)

/-- **Drinfeld's lemma for fundamental groups.** Let the `X i` be finitely many smooth,
geometrically connected schemes over a finite field. The fundamental group at `z` of the category of
finite étale covers of their product with partial Frobenius maps is the product of the étale
fundamental groups of the `X i` at the images of `z`. -/
noncomputable def autFrobeniusCoverFiberEquivPi :
    Aut (FrobeniusCover.forget ha hc ⋙ fiber z) ≃ₜ* ∀ i, Aut (fiber (z ≫ (c.proj i).left)) :=
  autPiEquiv (fun U _ ↦ isConnected_piObj_pullbackFrobeniusCover ha hc U)
    (fun T _ ↦ have ⟨U, β, hβ⟩ := exists_epi_externalProductPi T
      ⟨U, _, ((isLimitExternalProductPiπ ha hc U).conePointUniqueUpToIso (productIsProduct _)).hom,
        β, inferInstance, hβ⟩)
    fun i ↦ pullbackFrobeniusCoverCompFiberIso ha hc i z

/-- An automorphism `σ` of the fibre functor on covers with partial Frobenius maps acts on the
fibres of finite étale covers of `X i` through the component at `i` of
`autFrobeniusCoverFiberEquivPi`. -/
theorem autFrobeniusCoverFiberEquivPi_apply_smul
    (σ : Aut (FrobeniusCover.forget ha hc ⋙ fiber z)) {i : ι} {U : FiniteEtaleScheme (X i).left}
    (y : (FrobeniusCover.forget ha hc ⋙ fiber z).obj ((pullbackFrobeniusCover ha hc i).obj U)) :
    autFrobeniusCoverFiberEquivPi ha hc z σ i •
        (pullbackFrobeniusCoverCompFiberIso ha hc i z).hom.app U y =
      (pullbackFrobeniusCoverCompFiberIso ha hc i z).hom.app U (σ • y) :=
  autPiEquiv_apply_smul _ _ _ σ y

/-- **Drinfeld's lemma for finite étale covers of a product of several schemes.** Let the `X i` be
finitely many smooth, geometrically connected schemes over a finite field, with a geometric point
`z` of their product. The finite étale covers of the product with commuting partial Frobenius maps
in the factors, whose product is the Frobenius of the cover, are equivalent to the finite sets with
a continuous action of the product of the étale fundamental groups of the `X i`. The set of a cover
is its geometric fibre at `z`. -/
-- Exposed, since the two sides of
-- `pullbackFrobeniusCoverCompEquivContActionIso_hom_app_hom_hom` have the same type only by
-- unfolding `frobeniusCoverEquivContAction`.
@[expose]
noncomputable def frobeniusCoverEquivContAction :
    FrobeniusCover ha hc ≌ ContAction FintypeCat (∀ i, Aut (fiber (z ≫ (c.proj i).left))) :=
  functorToContActionEquivOfContinuousMulEquiv _ (autFrobeniusCoverFiberEquivPi ha hc z).symm

/-- The set underlying the image of a cover with partial Frobenius maps is its geometric fibre. -/
theorem frobeniusCoverEquivContAction_functor_comp_forget :
    (frobeniusCoverEquivContAction ha hc z).functor ⋙ ObjectProperty.ι _ ⋙ Action.forget _ _ =
      FrobeniusCover.forget ha hc ⋙ fiber z :=
  (rfl)

/-- Under Drinfeld's lemma, the set underlying the image of a cover `T` with partial Frobenius maps
is the geometric fibre of `T`. -/
@[simp]
theorem frobeniusCoverEquivContAction_functor_obj_obj_V (T : FrobeniusCover ha hc) :
    ((frobeniusCoverEquivContAction ha hc z).functor.obj T).obj.V = (fiber z).obj T.cover :=
  (rfl)

/-- Under Drinfeld's lemma, an element `τ` of the product of the fundamental groups of the `X i`
acts on the geometric fibre of a cover with partial Frobenius maps as the automorphism of the fibre
functor corresponding to it under `autFrobeniusCoverFiberEquivPi`. -/
@[simp]
theorem frobeniusCoverEquivContAction_functor_obj_obj_ρ_apply (T : FrobeniusCover ha hc)
    (τ : ∀ i, Aut (fiber (z ≫ (c.proj i).left)))
    (t : (FrobeniusCover.forget ha hc ⋙ fiber z).obj T) :
    (((frobeniusCoverEquivContAction ha hc z).functor.obj T).obj.ρ τ).asHom t =
      (autFrobeniusCoverFiberEquivPi ha hc z).symm τ • t :=
  (rfl)

/-- Under Drinfeld's lemma, a morphism of covers with partial Frobenius maps goes to the induced map
of geometric fibres. -/
@[simp]
theorem frobeniusCoverEquivContAction_functor_map_hom_hom {T T' : FrobeniusCover ha hc}
    (α : T ⟶ T') : ((frobeniusCoverEquivContAction ha hc z).functor.map α).hom.hom =
      (fiber z).map α.hom :=
  (rfl)

/-- Under Drinfeld's lemma, the base change of a finite étale cover of `X i` corresponds to its
fibre, on which the product of the fundamental groups acts through that of `X i`. -/
noncomputable def pullbackFrobeniusCoverCompEquivContActionIso (i : ι) :
    pullbackFrobeniusCover ha hc i ⋙ (frobeniusCoverEquivContAction ha hc z).functor ≅
      functorToContAction (fiber (z ≫ (c.proj i).left)) ⋙
        ContAction.res _ (ContinuousMonoidHom.proj i) :=
  -- By definition, `frobeniusCoverEquivContAction` is given by restriction along
  -- `(autFrobeniusCoverFiberEquivPi ha hc z).symm`.
  Iso.compFunctorToContActionResIso (pullbackFrobeniusCoverCompFiberIso ha hc i z)
    (autFrobeniusCoverFiberEquivPi ha hc z).symm.toContinuousMonoidHom
    (ContinuousMonoidHom.proj i) fun τ _ y ↦ by
      simpa using autFrobeniusCoverFiberEquivPi_apply_smul ha hc z
        ((autFrobeniusCoverFiberEquivPi ha hc z).symm τ) y

/-- The components of `pullbackFrobeniusCoverCompEquivContActionIso` are those of
`pullbackFrobeniusCoverCompFiberIso`. -/
@[simp]
theorem pullbackFrobeniusCoverCompEquivContActionIso_hom_app_hom_hom (i : ι)
    (U : FiniteEtaleScheme (X i).left) :
    ((pullbackFrobeniusCoverCompEquivContActionIso ha hc z i).hom.app U).hom.hom =
      (pullbackFrobeniusCoverCompFiberIso ha hc i z).hom.app U :=
  Iso.compFunctorToContActionResIso_hom_app_hom_hom _ _ _ _ _

/-- The components of the inverse of `pullbackFrobeniusCoverCompEquivContActionIso` are those of the
inverse of `pullbackFrobeniusCoverCompFiberIso`. -/
@[simp]
theorem pullbackFrobeniusCoverCompEquivContActionIso_inv_app_hom_hom (i : ι)
    (U : FiniteEtaleScheme (X i).left) :
    ((pullbackFrobeniusCoverCompEquivContActionIso ha hc z i).inv.app U).hom.hom =
      (pullbackFrobeniusCoverCompFiberIso ha hc i z).inv.app U :=
  Iso.compFunctorToContActionResIso_inv_app_hom_hom _ _ _ _ _

/-- **Drinfeld's lemma with arbitrary base points.** Let the `X i` be finitely many smooth,
geometrically connected schemes over a finite field, with a geometric point `x i` of each of them.
The finite étale covers of the product of the `X i` with partial Frobenius maps are equivalent to
the finite sets with a continuous action of the product of the étale fundamental groups of the `X i`
at the points `x i`, in such a way that the base change of a finite étale cover of `X i` corresponds
to its fibre at `x i`, with the action through the factor at `i`. -/
theorem exists_frobeniusCover_equivalence_contAction {Ω : ι → Type u} [∀ i, Field (Ω i)]
    [∀ i, IsSepClosed (Ω i)] (x : ∀ i, Spec (.of (Ω i)) ⟶ (X i).left) :
    ∃ E : FrobeniusCover ha hc ≌ ContAction FintypeCat (∀ i, Aut (fiber (x i))),
      ∀ i, Nonempty (pullbackFrobeniusCover ha hc i ⋙ E.functor ≅
        functorToContAction (fiber (x i)) ⋙ ContAction.res _ (ContinuousMonoidHom.proj i)) := by
  have : GeometricallyConnected c.pt.hom := .of_isLimit_fan hc
  obtain ⟨y⟩ : Nonempty c.pt.left := inferInstance
  let z := c.pt.left.fromSpecAlgebraicClosure y
  -- Change the base points from the images of `z` to the `x i` along paths `γ i`.
  have γ (i : ι) : fiber (z ≫ (c.proj i).left) ≅ fiber (x i) := Classical.arbitrary _
  let θ := (autFrobeniusCoverFiberEquivPi ha hc z).trans
    (.piCongrRight fun i ↦ (γ i).continuousConjAut)
  have hθ (σ) (i : ι) : θ σ i = (γ i).conjAut (autFrobeniusCoverFiberEquivPi ha hc z σ i) := by
    simp [θ]
  -- By definition, the functor of this equivalence is given by restriction along `θ.symm`, see
  -- `functorToContActionEquivOfContinuousMulEquiv_functor`.
  refine ⟨functorToContActionEquivOfContinuousMulEquiv _ θ.symm, fun i ↦
    ⟨Iso.compFunctorToContActionResIso (pullbackFrobeniusCoverCompFiberIso ha hc i z ≪≫ γ i)
      θ.symm.toContinuousMonoidHom (ContinuousMonoidHom.proj i) fun τ U y ↦ ?_⟩⟩
  obtain ⟨σ, rfl⟩ := θ.surjective τ
  simp only [ContinuousMonoidHom.proj_apply, ContinuousMulEquiv.coe_toContinuousMonoidHom,
    ContinuousMulEquiv.symm_apply_apply, hθ, Iso.trans_hom, NatTrans.comp_app,
    FintypeCat.comp_apply]
  rw [← autFrobeniusCoverFiberEquivPi_apply_smul, Iso.conjAut_smul_hom_app]

end TauCeti.FiniteEtaleScheme

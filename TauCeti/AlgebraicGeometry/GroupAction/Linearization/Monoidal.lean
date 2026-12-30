/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Linearization
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal

/-!
# Tensor products of linearized modules

Let a monoid scheme `G` act on a scheme `X` over `S`. The tensor product of two `G`-linearized
modules on `X` has a linearization: the tensor product of the two isomorphisms, read through the
comparisons of the pullbacks along the action and along the projection with tensor products. With
it, `LinearizedModules G X` is a symmetric monoidal category whose unit is the structure sheaf with
the trivial linearization, and forgetting the linearization is a braided monoidal functor.

## Main declarations

* `TauCeti.SchemeAction.Linearization.tensor`: the tensor product of two linearizations.
* `TauCeti.SchemeAction.LinearizedModules.symmetricCategory`: the symmetric monoidal category of
  linearized modules.
* `TauCeti.SchemeAction.LinearizedModules.braidedForget`: the functor forgetting the linearization
  is braided.

## Implementation notes

The tensor product follows `DescentDatum.ModuleDatum.tensor`, using the same two lemmas on
`pullHom` for the cocycle and unit laws. The helpers `diagonal` and `diagonalMap`
follow the monoidal construction for `Inserter.IsoInserter`.

We follow `CategoryTheory.Pseudofunctor.Representation` both in checking equivariance in the
categorical pullback and in inducing the monoidal structure through the forgetful functor.
The monoidal structure on the categorical pullback gives equivariance of tensor products of
maps, whiskerings, the associator and the unitors. The braiding is equivariant because the
pullbacks along the action and the projection are braided.

The proof that the forgetful functor preserves the braiding follows the construction
for `FrobeniusConnectionModuleCat`, in particular its private lemma `μ_comp_map_braidingIso`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules

universe u

namespace TauCeti.SchemeAction

variable {S : Scheme.{u}} {G X : Over S} [MonObj G] [ModObj G X]

namespace Linearization

/-- The tensor product of two linearizations: the tensor product of the two isomorphisms, carried
along the comparisons of the pullbacks along the action and the projection with tensor products. -/
def tensor {M N : X.left.Modules} (ρ : Linearization G X M) (σ : Linearization G X N) :
    Linearization G X (M ⊗ N) where
  iso := (Functor.Monoidal.μIso (pullback γ[G,X].left) M N).symm ≪≫ (ρ.iso ⊗ᵢ σ.iso) ≪≫
    Functor.Monoidal.μIso (pullback (snd G X).left) M N
  -- The two `pullHom_tensor` lemmas are stated for `δ ≫ (φ ⊗ₘ ψ) ≫ μ`, which is the forward map of
  -- `iso` by definition.
  cocycle := (modulesPullHom_comp_modulesPullHom_eq_iff _ _ _).mpr <|
    pullHom_tensor_comp_pullHom_tensor _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((modulesPullHom_comp_modulesPullHom_eq_iff _ _ _).mp ρ.cocycle)
      ((modulesPullHom_comp_modulesPullHom_eq_iff _ _ _).mp σ.cocycle)
  unit := (modulesPullHom_eq_id_iff _).mpr <|
    pullHom_tensor_eq_id ρ.iso.hom σ.iso.hom _ _ _ _
      ((modulesPullHom_eq_id_iff _).mp ρ.unit) ((modulesPullHom_eq_id_iff _).mp σ.unit)

/-- The isomorphism of a tensor product of linearizations is the tensor product of the two
isomorphisms, read through the comparisons of the two pullbacks with tensor products. -/
@[simp]
theorem tensor_iso {M N : X.left.Modules} (ρ : Linearization G X M) (σ : Linearization G X N) :
    (ρ.tensor σ).iso =
      (Functor.Monoidal.μIso (pullback γ[G,X].left) M N).symm ≪≫ (ρ.iso ⊗ᵢ σ.iso) ≪≫
        Functor.Monoidal.μIso (pullback (snd G X).left) M N :=
  (rfl)

end Linearization

namespace LinearizedModules

open scoped Limits.CategoricalPullback

-- Both components are the same module, so a morphism between such objects with equal components
-- is an equivariant morphism.
private abbrev diagonal (A : LinearizedModules G X) :
    (pullback γ[G,X].left) ⊡ (pullback (snd G X).left) :=
  ⟨A.obj, A.obj, A.linearization.iso⟩

private abbrev diagonalMap {A B : LinearizedModules G X} (f : A ⟶ B) : diagonal A ⟶ diagonal B :=
  ⟨f.hom, f.hom, f.comm.symm⟩

/-- The tensor product of linearized modules has the tensor product linearization, and the unit has
the trivial one. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (LinearizedModules G X) where
  tensorObj A B := ⟨A.obj ⊗ B.obj, A.linearization.tensor B.linearization⟩
  -- Not `LinearizedModules.trivial G X`: the unitors below need the unit's underlying module to
  -- unfold reducibly.
  tensorUnit := ⟨𝟙_ X.left.Modules, Linearization.trivial G X⟩
  tensorHom f g := homMk (f.hom ⊗ₘ g.hom) (by
    simpa using (diagonalMap f ⊗ₘ diagonalMap g).w.symm)
  whiskerLeft A _ _ g := homMk (A.obj ◁ g.hom) (by
    simpa using (diagonal A ◁ diagonalMap g).w.symm)
  whiskerRight f B := homMk (f.hom ▷ B.obj) (by
    simpa using (diagonalMap f ▷ diagonal B).w.symm)
  associator A B C := isoMk (α_ A.obj B.obj C.obj) (by
    simpa using (α_ (diagonal A) (diagonal B) (diagonal C)).hom.w.symm)
  leftUnitor A := isoMk (λ_ A.obj) (by
    simpa [pullback_η, pullback_ε] using (λ_ (diagonal A)).hom.w.symm)
  rightUnitor A := isoMk (ρ_ A.obj) (by
    simpa [pullback_η, pullback_ε] using (ρ_ (diagonal A)).hom.w.symm)

/-- The module underlying a tensor product is the tensor product of the underlying modules. -/
@[simp]
theorem tensorObj_obj (A B : LinearizedModules G X) : (A ⊗ B).obj = A.obj ⊗ B.obj :=
  rfl

/-- The linearization of a tensor product is the tensor product of the linearizations. -/
@[simp]
theorem tensorObj_linearization (A B : LinearizedModules G X) :
    (A ⊗ B).linearization = A.linearization.tensor B.linearization :=
  rfl

/-- The unit of the tensor product is the structure sheaf with the trivial linearization. -/
theorem tensorUnit_eq_trivial : 𝟙_ (LinearizedModules G X) = trivial G X :=
  rfl

/-- The module underlying the unit is the structure sheaf. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (LinearizedModules G X)).obj = 𝟙_ X.left.Modules :=
  rfl

/-- The linearization of the unit is the trivial one. -/
@[simp]
theorem tensorUnit_linearization :
    (𝟙_ (LinearizedModules G X)).linearization = Linearization.trivial G X :=
  rfl

/-- The map of modules underlying `f ⊗ₘ g` is the tensor product of the underlying maps. -/
@[simp]
theorem tensorHom_hom {A B C D : LinearizedModules G X} (f : A ⟶ B) (g : C ⟶ D) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  homMk_hom _ _

/-- The map of modules underlying `A ◁ g` is `A.obj ◁ g.hom`. -/
@[simp]
theorem whiskerLeft_hom (A : LinearizedModules G X) {B C : LinearizedModules G X} (g : B ⟶ C) :
    (A ◁ g).hom = A.obj ◁ g.hom :=
  homMk_hom _ _

/-- The map of modules underlying `f ▷ C` is `f.hom ▷ C.obj`. -/
@[simp]
theorem whiskerRight_hom {A B : LinearizedModules G X} (f : A ⟶ B) (C : LinearizedModules G X) :
    (f ▷ C).hom = f.hom ▷ C.obj :=
  homMk_hom _ _

/-- The map of modules underlying the associator is the associator. -/
@[simp]
theorem associator_hom_hom (A B C : LinearizedModules G X) :
    (α_ A B C).hom.hom = (α_ A.obj B.obj C.obj).hom :=
  isoMk_hom_hom _ _

/-- The map of modules underlying the inverse of the associator is the inverse of the associator. -/
@[simp]
theorem associator_inv_hom (A B C : LinearizedModules G X) :
    (α_ A B C).inv.hom = (α_ A.obj B.obj C.obj).inv :=
  isoMk_inv_hom _ _

/-- The map of modules underlying the left unitor is the left unitor. -/
@[simp]
theorem leftUnitor_hom_hom (A : LinearizedModules G X) : (λ_ A).hom.hom = (λ_ A.obj).hom :=
  isoMk_hom_hom _ _

/-- The map of modules underlying the inverse of the left unitor is its inverse. -/
@[simp]
theorem leftUnitor_inv_hom (A : LinearizedModules G X) : (λ_ A).inv.hom = (λ_ A.obj).inv :=
  isoMk_inv_hom _ _

/-- The map of modules underlying the right unitor is the right unitor. -/
@[simp]
theorem rightUnitor_hom_hom (A : LinearizedModules G X) : (ρ_ A).hom.hom = (ρ_ A.obj).hom :=
  isoMk_hom_hom _ _

/-- The map of modules underlying the inverse of the right unitor is its inverse. -/
@[simp]
theorem rightUnitor_inv_hom (A : LinearizedModules G X) : (ρ_ A).inv.hom = (ρ_ A.obj).inv :=
  isoMk_inv_hom _ _

/-- Linearized modules form a monoidal category. -/
instance monoidalCategory : MonoidalCategory (LinearizedModules G X) :=
  Monoidal.induced (forget G X)
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      -- Unfold the object map so the endpoints of each identity comparison match.
      whiskerLeft_eq _ _ _ _ := by simp [forget]
      whiskerRight_eq _ _ := by simp [forget]
      tensorHom_eq _ _ := by simp [forget]
      associator_eq _ _ _ := by simp [forget]
      leftUnitor_eq _ := by simp [forget]
      rightUnitor_eq _ := by simp [forget] }

/-- The functor forgetting the linearization is monoidal. -/
instance monoidalForget : (forget G X).Monoidal :=
  Monoidal.fromInducedMonoidal (forget G X) _

/-- The tensor comparison of the functor forgetting the linearization is the identity. -/
@[simp]
theorem forget_μ (A B : LinearizedModules G X) :
    Functor.LaxMonoidal.μ (forget G X) A B = 𝟙 (A.obj ⊗ B.obj) :=
  (rfl)

/-- The inverse tensor comparison of the functor forgetting the linearization is the identity. -/
@[simp]
theorem forget_δ (A B : LinearizedModules G X) :
    Functor.OplaxMonoidal.δ (forget G X) A B = 𝟙 (A.obj ⊗ B.obj) :=
  (rfl)

/-- The unit comparison of the functor forgetting the linearization is the identity. -/
@[simp]
theorem forget_ε : Functor.LaxMonoidal.ε (forget G X) = 𝟙 (𝟙_ X.left.Modules) :=
  (rfl)

/-- The inverse unit comparison of the functor forgetting the linearization is the identity. -/
@[simp]
theorem forget_η : Functor.OplaxMonoidal.η (forget G X) = 𝟙 (𝟙_ X.left.Modules) :=
  (rfl)

/-- The functor forgetting the linearization takes a morphism `A ⊗ B ⟶ B ⊗ A` with underlying map
the braiding of modules to that braiding, up to the tensor comparisons. -/
private theorem forget_μ_comp_map_of_hom_eq_braiding {A B : LinearizedModules G X}
    {f : A ⊗ B ⟶ B ⊗ A} (hf : f.hom = (β_ A.obj B.obj).hom) :
    Functor.LaxMonoidal.μ (forget G X) A B ≫ (forget G X).map f =
      (β_ ((forget G X).obj A) ((forget G X).obj B)).hom ≫
        Functor.LaxMonoidal.μ (forget G X) B A := by
  rw [forget_μ, forget_μ, forget_map, hf]
  -- `(forget G X).obj A` is `A.obj` by definition, so both sides are the braiding of modules
  -- composed with an identity.
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Linearized modules form a braided category, with the braiding of the underlying modules. -/
instance braidedCategory : BraidedCategory (LinearizedModules G X) :=
  .ofFaithful (forget G X)
    (fun A B ↦ isoMk (β_ A.obj B.obj) (by simp))
    fun _ _ ↦ by exact forget_μ_comp_map_of_hom_eq_braiding (isoMk_hom_hom _ _)

/-- The map of modules underlying the braiding is the braiding. -/
@[simp]
theorem braiding_hom_hom (A B : LinearizedModules G X) :
    (β_ A B).hom.hom = (β_ A.obj B.obj).hom :=
  isoMk_hom_hom _ _

/-- The map of modules underlying the inverse of the braiding is the inverse of the braiding. -/
@[simp]
theorem braiding_inv_hom (A B : LinearizedModules G X) :
    (β_ A B).inv.hom = (β_ A.obj B.obj).inv :=
  isoMk_inv_hom _ _

/-- The functor forgetting the linearization is braided. -/
instance braidedForget : (forget G X).Braided where
  braided _ _ := by exact forget_μ_comp_map_of_hom_eq_braiding (braiding_hom_hom _ _)

/-- Linearized modules form a symmetric monoidal category. -/
instance symmetricCategory : SymmetricCategory (LinearizedModules G X) :=
  .ofFaithful (forget G X)

end LinearizedModules

/-- Transporting two linearizations along isomorphisms of modules and then taking the tensor product
is the same as transporting the tensor product along the tensor product of the isomorphisms. -/
theorem Linearization.tensor_ofIso {M M' N N' : X.left.Modules} (ρ : Linearization G X M)
    (σ : Linearization G X N) (e : M ≅ M') (f : N ≅ N') :
    (ρ.ofIso e).tensor (σ.ofIso f) = (ρ.tensor σ).ofIso (e ⊗ᵢ f) :=
  .symm <| ((ρ.tensor σ).ofIso_eq_iff _ _).mpr <| by
    simpa using ((LinearizedModules.isoOfIso ρ e).hom ⊗ₘ (LinearizedModules.isoOfIso σ f).hom).comm

end TauCeti.SchemeAction

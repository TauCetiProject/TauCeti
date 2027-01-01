/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.LeftLinear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Basic

/-!
# Functors which are invariant under transport

Let a monoid `H` act on categories `C p`, for `p` in a category `Γ`, and let `L` be a coherent
equivariant lift of these actions, with transport functors `L.actionTransport g : C p ⥤ C q`. Let
`P p : C p ⥤ D` be functors to a fixed category. A *transport cocone* on the functors `P p` consists
of isomorphisms `L.actionTransport g ⋙ P q ≅ P p`, for the arrows `g : p ⟶ q`, which are compatible
with composition. It expresses that transport does not change the values of the functors `P p`. The
functors are not required to be equivariant.

Compatibility with identities follows from compatibility with composition
(`TauCeti.EquivariantGroupoidLift.TransportCocone.iso_id_hom_app`). If `L` is the pullback of a lift
`M` along a functor `ψ`, a transport cocone can be given by isomorphisms for the transport of `M`
along the images of arrows by `ψ` (`TauCeti.EquivariantGroupoidLift.TransportCocone.ofPullback`).

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Chapter 5, for cocones over
  pseudofunctors.
-/

public section

universe v₃ u₃ v₂' u₂' w v u₂ v₁ u₁

namespace TauCeti.EquivariantGroupoidLift

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H]
  {C : Γ → Type w} [∀ p, Category.{v} (C p)] [∀ p, MonoidalLeftAction (Discrete H) (C p)]
  {D : Type u₃} [Category.{v₃} D]

/-- **Transport cocones**: coherent isomorphisms `L.actionTransport g ⋙ P q ≅ P p`, which express
that the functors `P p : C p ⥤ D` are invariant under the transport of the lift `L`. -/
@[ext]
structure TransportCocone (L : EquivariantGroupoidLift Γ fun p ↦ pseudofunctor H (C p))
    (P : ∀ p, C p ⥤ D) where
  /-- The isomorphism of `P p` with the composite of transport along `g : p ⟶ q` and `P q`. -/
  iso {p q : Γ} (g : p ⟶ q) : L.actionTransport g ⋙ P q ≅ P p
  /-- The isomorphisms are compatible with composition of arrows. -/
  iso_comp_hom_app {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r) (hgh : g ≫ h = gh) (X : C p) :
    (P r).map ((L.actionTransportComp g h gh hgh).hom.app X) ≫ (iso gh).hom.app X =
      (iso h).hom.app ((L.actionTransport g).obj X) ≫ (iso g).hom.app X

namespace TransportCocone

attribute [reassoc] iso_comp_hom_app

variable {L : EquivariantGroupoidLift Γ fun p ↦ pseudofunctor H (C p)} {P : ∀ p, C p ⥤ D}

/-- At an identity, the isomorphism of a transport cocone is given by the unit isomorphism of
transport. -/
@[simp]
theorem iso_id_hom_app (c : L.TransportCocone P) (p : Γ) (X : C p) :
    (c.iso (𝟙 p)).hom.app X = (P p).map ((L.actionTransportId p).hom.app X) := by
  -- The normalized transport data of `L` are its transport functors and isomorphisms by definition.
  have hl : (L.actionTransportComp (𝟙 p) (𝟙 p) (𝟙 p) (Category.comp_id _)).hom.app X =
      (L.actionTransport (𝟙 p)).map ((L.actionTransportId p).hom.app X) := by
    rw [L.actionTransportComp_eq_transportComp, L.actionTransportId_eq_transportId]
    exact L.normalizedTransport.transportComp_left_unitality (𝟙 p) X
  -- The composition law for two identities gives the isomorphism at the transport of `X`.
  have h := (cancel_mono _).1 (c.iso_comp_hom_app (𝟙 p) (𝟙 p) (𝟙 p) (Category.comp_id _) X)
  -- It determines the isomorphism at `X`, by naturality along the unit isomorphism of `X`.
  have hn := (c.iso (𝟙 p)).hom.naturality ((L.actionTransportId p).hom.app X)
  rw [Functor.comp_map, ← hl, h] at hn
  exact (cancel_epi _).1 hn

section Pullback

variable {Λ : Type u₂'} [Category.{v₂'} Λ] (M : EquivariantGroupoidLift Γ fun p ↦
    pseudofunctor H (C p)) (ψ : Λ ⥤ Γ) {Q : ∀ l, C (ψ.obj l) ⥤ D}

/-- A transport cocone for the pullback of a lift `M` along `ψ`, from isomorphisms for the transport
of `M` along the images of arrows by `ψ`. -/
@[expose] def ofPullback (ρ : ∀ {l l' : Λ} (g : l ⟶ l'), M.transport (ψ.map g) ⋙ Q l' ≅ Q l)
    (hρ : ∀ {l l' l'' : Λ} (g : l ⟶ l') (h : l' ⟶ l'') (gh : l ⟶ l'') (hgh : g ≫ h = gh)
      (X : C (ψ.obj l)),
      (Q l'').map ((M.transportComp (ψ.map g) (ψ.map h) (ψ.map gh)
          (by rw [← hgh, ψ.map_comp])).hom.app X) ≫ (ρ gh).hom.app X =
        (ρ h).hom.app ((M.transport (ψ.map g)).obj X) ≫ (ρ g).hom.app X) :
    (M.pullback ψ).TransportCocone Q where
  -- The transport functors of the pullback are those of `M` by definition.
  iso g := ρ g
  iso_comp_hom_app g h gh hgh X :=
    (congrArg (fun e ↦ (Q _).map (e.hom.app X) ≫ _)
      (((M.pullback ψ).actionTransportComp_eq_transportComp g h gh hgh).trans
        (M.pullback_transportComp ψ g h gh hgh))).trans (hρ g h gh hgh X)

@[simp]
theorem ofPullback_iso_hom_app
    (ρ : ∀ {l l' : Λ} (g : l ⟶ l'), M.transport (ψ.map g) ⋙ Q l' ≅ Q l)
    (hρ : ∀ {l l' l'' : Λ} (g : l ⟶ l') (h : l' ⟶ l'') (gh : l ⟶ l'') (hgh : g ≫ h = gh)
      (X : C (ψ.obj l)),
      (Q l'').map ((M.transportComp (ψ.map g) (ψ.map h) (ψ.map gh)
          (by rw [← hgh, ψ.map_comp])).hom.app X) ≫ (ρ gh).hom.app X =
        (ρ h).hom.app ((M.transport (ψ.map g)).obj X) ≫ (ρ g).hom.app X)
    {l l' : Λ} (g : l ⟶ l') (X : C (ψ.obj l)) :
    ((ofPullback M ψ ρ hρ).iso g).hom.app X = (ρ g).hom.app X :=
  (rfl)

end Pullback

end TransportCocone

end TauCeti.EquivariantGroupoidLift

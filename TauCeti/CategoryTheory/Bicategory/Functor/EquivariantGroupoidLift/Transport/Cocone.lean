/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.LeftLinear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Cocone

/-!
# Functors which are invariant under transport

Let a monoid `H` act on categories `C p`, for `p` in a category `Γ`, and let `L` be a coherent
equivariant lift of these actions, with transport functors `L.actionTransport g : C p ⥤ C q`. Let
`P p : C p ⥤ D` be functors to a fixed category. A *transport cocone* on the functors `P p` consists
of isomorphisms `L.actionTransport g ⋙ P q ≅ P p`, for the arrows `g : p ⟶ q`, which are compatible
with composition. It expresses that transport does not change the values of the functors `P p`. The
functors are not required to be equivariant. This is a pseudo-cocone on the pseudofunctor of the
transport functors (`TauCeti.EquivariantGroupoidLift.TransportCocone.toCocone`) whose functors are
given in advance.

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

open _root_.CategoryTheory MonoidalCategory MonoidalLeftAction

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

/-- **The pseudo-cocone of a transport cocone**, on the pseudofunctor of the transport functors of
`L`: a transport cocone is a pseudo-cocone whose functors are the given functors `P p`. -/
-- Exposed because the statement of `toCocone_iso` typechecks only if the functors of `c.toCocone`
-- unfold to the functors `P p`.
@[expose, simps]
noncomputable def toCocone (c : L.TransportCocone P) :
    CategoryTheory.FilteredTwoColimit.Cocone L.transportPseudofunctor D where
  -- The transport pseudofunctor has the values `C p` and the functors `L.actionTransport g`, by
  -- definition.
  app p := P p
  iso g := c.iso g
  iso_comp_hom_app g h gh hgh X := by
    -- The comparison of `L.transportPseudofunctor` at `g ≫ h = gh` is the inverse of
    -- `L.actionTransportComp g h gh hgh`.
    have hX : (L.transportPseudofunctor.compIso g h gh hgh X).hom =
        (L.actionTransportComp g h gh hgh).inv.app X := by
      rw [Pseudofunctor.compIso_hom, L.transportPseudofunctor_mapComp' g h gh hgh,
        L.actionTransportComp_eq_transportComp]
      simp only [Cat.Hom.isoMk_hom, Iso.symm_hom, NatTrans.toCatHom₂_toNatTrans]
    rw [hX]
    exact ((((P _).mapIso ((L.actionTransportComp g h gh hgh).app X)).inv_comp_eq).2
      (c.iso_comp_hom_app g h gh hgh X).symm).symm

/-- At an identity, the isomorphism of a transport cocone is given by the unit isomorphism of
transport. -/
@[simp]
theorem iso_id_hom_app (c : L.TransportCocone P) (p : Γ) (X : C p) :
    (c.iso (𝟙 p)).hom.app X = (P p).map ((L.actionTransportId p).hom.app X) := by
  rw [L.actionTransportId_eq_transportId]
  -- The unit isomorphism of the transport pseudofunctor is that of `L`.
  exact (c.toCocone.iso_id_hom_app X).trans (congrArg (P p).map
    ((Pseudofunctor.idIso_hom L.transportPseudofunctor (A := p) X).trans
      (L.transportPseudofunctor_mapId_hom_toNatTrans_app _ X)))

section Pullback

variable {Λ : Type u₂'} [Category.{v₂'} Λ] (M : EquivariantGroupoidLift Γ fun p ↦
    pseudofunctor H (C p)) (ψ : Λ ⥤ Γ) {Q : ∀ l, C (ψ.obj l) ⥤ D}

/-- A transport cocone for the pullback of a lift `M` along `ψ`, from isomorphisms for the transport
of `M` along the images of arrows by `ψ`. -/
-- Exposed so that the isomorphisms of the cocones built from it, such as the reductions of
-- `TauCeti.CurrentAlgebra.ArtinianLift.infinitesimalSystem`, unfold to the given ones.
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

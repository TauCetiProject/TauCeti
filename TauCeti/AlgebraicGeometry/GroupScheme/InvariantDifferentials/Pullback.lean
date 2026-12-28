/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Big.BaseChangeHom

/-!
# Pullback of invariant differentials along a morphism of monoid schemes

A morphism `f : G ⟶ H` of monoid schemes over `S` that preserves the unit sections induces a
map `ω_{H/S} ⟶ ω_{G/S}` on invariant differentials. This map is natural in the morphism, with
identity and composition laws.

## Main declarations

* `TauCeti.GroupScheme.pullbackMap`: the map `ω_{H/S} ⟶ ω_{G/S}` induced by a morphism
  `f : G ⟶ H` preserving the unit sections.
* `TauCeti.GroupScheme.pullbackMap_def`: its defining formula.
* `TauCeti.GroupScheme.pullbackMap_id` and `TauCeti.GroupScheme.pullbackMap_comp`: its identity
  and composition laws.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S : Scheme.{u}}

/-- The commutative square expressing that a morphism of monoid schemes is over the base. -/
theorem pullbackMapCommSq (G H : Over S) (f : G ⟶ H) :
    CommSq f.left G.hom H.hom (𝟙 S) :=
  CommSq.mk (by rw [Over.w f, Category.comp_id])

/-- The map on invariant differentials induced by a morphism of monoid schemes compatible with
the unit sections. -/
noncomputable def pullbackMap (G H : Over S) [MonObj G] [MonObj H]
    (f : G ⟶ H) (hleft : η[G].left ≫ f.left = η[H].left) :
    invariantDifferentials H ⟶ invariantDifferentials G :=
  (invariantDifferentialsIso H).inv ≫
    (Scheme.Modules.pullbackCongr hleft).inv.app H.hom.relativeDifferentials ≫
    Scheme.Modules.baseChangeHom (pullbackMapCommSq G H f).relativeDifferentialsPullbackHom
      η[G].left ≫
    (invariantDifferentialsIso G).hom

/-- Defining formula for `pullbackMap`. -/
theorem pullbackMap_def (G H : Over S) [MonObj G] [MonObj H]
    (f : G ⟶ H) (hleft : η[G].left ≫ f.left = η[H].left) :
    pullbackMap G H f hleft =
      (invariantDifferentialsIso H).inv ≫
        (Scheme.Modules.pullbackCongr hleft).inv.app H.hom.relativeDifferentials ≫
        Scheme.Modules.baseChangeHom (pullbackMapCommSq G H f).relativeDifferentialsPullbackHom
          η[G].left ≫
        (invariantDifferentialsIso G).hom :=
  (rfl)

/-- `pullbackMap` is constant on equal morphisms. -/
theorem pullbackMap_congr (G H : Over S) [MonObj G] [MonObj H] {f g : G ⟶ H}
    (hfg : f = g) (hf : η[G].left ≫ f.left = η[H].left)
    (hg : η[G].left ≫ g.left = η[H].left) :
    pullbackMap G H f hf = pullbackMap G H g hg := by
  subst hfg
  rfl

/-- Pullback of invariant differentials along the identity of a monoid scheme is the identity. -/
@[simp]
theorem pullbackMap_id (G : Over S) [MonObj G]
    (hleft : η[G].left ≫ Over.Hom.left (𝟙 G) = η[G].left) :
    pullbackMap G G (𝟙 G) hleft = 𝟙 (invariantDifferentials G) := by
  simp only [Over.id_left] at hleft
  rw [pullbackMap_def]
  have hθ : (pullbackMapCommSq G G (𝟙 G)).relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackId G.left).hom.app G.hom.relativeDifferentials := by
    simp [CommSq.relativeDifferentialsPullbackHom_id]
  rw [hθ, Scheme.Modules.baseChangeHom_pullbackId_hom_app]
  have hc : hleft = Category.comp_id η[G].left := Subsingleton.elim _ _
  rw [hc]
  simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id]

/-- Pullback of invariant differentials is contravariantly functorial. -/
@[reassoc]
theorem pullbackMap_comp {G H K : Over S} [MonObj G] [MonObj H] [MonObj K]
    (f : G ⟶ H) (g : H ⟶ K)
    (hf : η[G].left ≫ f.left = η[H].left)
    (hg : η[H].left ≫ g.left = η[K].left) :
    pullbackMap G K (f ≫ g)
        (by rw [Over.comp_left, ← Category.assoc, hf, hg] :
          η[G].left ≫ (f ≫ g).left = η[K].left) =
      pullbackMap H K g hg ≫ pullbackMap G H f hf := by
  have hgrel : (pullbackMapCommSq G K (f ≫ g)).relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackComp f.left g.left).inv.app K.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback f.left).map
          (pullbackMapCommSq H K g).relativeDifferentialsPullbackHom ≫
        (pullbackMapCommSq G H f).relativeDifferentialsPullbackHom := by
    have h := CategoryTheory.CommSq.relativeDifferentialsPullbackHom_comp
      (pullbackMapCommSq G H f) (pullbackMapCommSq H K g)
    simpa [pullbackMapCommSq] using h
  unfold pullbackMap
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc]
  apply (cancel_epi (invariantDifferentialsIso K).inv).mpr
  simp only [← Category.assoc]
  apply (cancel_mono (invariantDifferentialsIso G).hom).mpr
  simp only [Category.assoc]
  rw [hgrel]
  exact Scheme.Modules.baseChangeHom_pullbackComp_inv_app_comp_eq
    (α := (pullbackMapCommSq G H f).relativeDifferentialsPullbackHom)
    (β := (pullbackMapCommSq H K g).relativeDifferentialsPullbackHom)
    hf hg

end

end TauCeti.GroupScheme

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence

/-!
# Pullback of invariant differentials along a morphism of monoid schemes

A unit-compatible commutative square with top morphism `p : G'.left ⟶ G.left` over
`g : S' ⟶ S` induces a map `g^* ω_{G/S} ⟶ ω_{G'/S'}` on invariant differentials. In particular a
morphism `f : G ⟶ H` of monoid schemes over `S` that preserves the unit sections induces a map
`ω_{H/S} ⟶ ω_{G/S}` on invariant differentials. This map is natural in the morphism, with
identity and composition laws.

## Main declarations

* `TauCeti.GroupScheme.invariantDifferentialsPullbackHom`: the map `g^* ω_{G/S} ⟶ ω_{G'/S'}`
  induced by a unit-compatible commutative square.
* `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_def`: its defining formula.
* `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_id`,
  `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_comp` and
  `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_congr`: its identity, composition and
  congruence laws.
* `TauCeti.GroupScheme.pullbackMap`: the map `ω_{H/S} ⟶ ω_{G/S}` induced by a morphism
  `f : G ⟶ H` preserving the unit sections.
* `TauCeti.GroupScheme.pullbackMap_def`: its defining formula.
* `TauCeti.GroupScheme.pullbackMap_id` and `TauCeti.GroupScheme.pullbackMap_comp`: its identity
  and composition laws.
* `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_comp_pullbackMap` and
  `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_pullbackMap_left`: precomposition laws
  for `pullbackMap`.
* `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_naturality`: naturality of the pullback
  map of invariant differentials over a commutative square.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S : Scheme.{u}}

/-- The map on invariant differentials induced by a morphism of monoid schemes compatible with
the unit sections. -/
noncomputable def invariantDifferentialsPullbackHom
    {S S' : Scheme.{u}} (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (sq : CommSq p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (Scheme.Modules.pullback g).obj (invariantDifferentials G) ⟶ invariantDifferentials G' :=
  (Scheme.Modules.pullback g).map (invariantDifferentialsIso G).inv ≫
    (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).hom.app
      G.hom.relativeDifferentials ≫
    (Scheme.Modules.pullback η[G'].left).map sq.relativeDifferentialsPullbackHom ≫
    (invariantDifferentialsIso G').hom

/-- Defining formula for `invariantDifferentialsPullbackHom`. -/
theorem invariantDifferentialsPullbackHom_def
    {S S' : Scheme.{u}} (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (sq : CommSq p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    invariantDifferentialsPullbackHom g G G' p sq hunit =
      (Scheme.Modules.pullback g).map (invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).hom.app
          G.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback η[G'].left).map sq.relativeDifferentialsPullbackHom ≫
        (invariantDifferentialsIso G').hom :=
  (rfl)

/-- The map on invariant differentials of the identity square is the pullback identity
comparison. -/
@[simp]
theorem invariantDifferentialsPullbackHom_id (G : Over S) [MonObj G] :
    invariantDifferentialsPullbackHom (𝟙 S) G G (𝟙 G.left)
      (Over.hom_commSq G G (𝟙 G)) (by simp) =
      (Scheme.Modules.pullbackId S).hom.app (invariantDifferentials G) := by
  rw [invariantDifferentialsPullbackHom_def]
  have key : ∀ (sq : CommSq (𝟙 S) (η[G].left) (η[G].left) (𝟙 G.left)),
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app
          G.hom.relativeDifferentials =
        (Scheme.Modules.pullbackId S).hom.app
            ((Scheme.Modules.pullback (η[G].left)).obj G.hom.relativeDifferentials) ≫
          (Scheme.Modules.pullback (η[G].left)).map
            ((Scheme.Modules.pullbackId G.left).inv.app G.hom.relativeDifferentials) := by
    intro sq
    let C : CommSq (η[G].left) (𝟙 S) (𝟙 G.left) (η[G].left) :=
      ⟨by simp⟩
    have hsq : sq = C.flip := Subsingleton.elim _ _
    rw [hsq, ← Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip C
      G.hom.relativeDifferentials]
    exact Scheme.Modules.pullbackCompIsoOfCommSq_id_inv_app (η[G].left) (by simp)
      G.hom.relativeDifferentials
  rw [key]
  have hrel : (Over.hom_commSq G G (𝟙 G)).relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackId G.left).hom.app G.hom.relativeDifferentials :=
    CommSq.relativeDifferentialsPullbackHom_id _
  rw [hrel]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, (Scheme.Modules.pullbackId S).hom.naturality
    (invariantDifferentialsIso G).inv]
  simp only [CategoryTheory.Functor.id_map]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The map on invariant differentials is compatible with pasting two unit-compatible
commutative squares. -/
@[reassoc]
theorem invariantDifferentialsPullbackHom_comp
    {S S' S'' : Scheme.{u}} {g₁ : S' ⟶ S} {g₂ : S'' ⟶ S'}
    (G : Over S) [MonObj G] (G' : Over S') [MonObj G'] (G'' : Over S'') [MonObj G'']
    (p₁ : G'.left ⟶ G.left) (sq₁ : CommSq p₁ G'.hom G.hom g₁)
    (hunit₁ : η[G'].left ≫ p₁ = g₁ ≫ η[G].left)
    (p₂ : G''.left ⟶ G'.left) (sq₂ : CommSq p₂ G''.hom G'.hom g₂)
    (hunit₂ : η[G''].left ≫ p₂ = g₂ ≫ η[G'].left) :
    invariantDifferentialsPullbackHom (g₂ ≫ g₁) G G'' (p₂ ≫ p₁)
        (sq₂.horiz_comp sq₁)
        ((CommSq.mk hunit₂).vert_comp (CommSq.mk hunit₁)).w =
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app (invariantDifferentials G) ≫
        (Scheme.Modules.pullback g₂).map
          (invariantDifferentialsPullbackHom g₁ G G' p₁ sq₁ hunit₁) ≫
        invariantDifferentialsPullbackHom g₂ G' G'' p₂ sq₂ hunit₂ := by
  simp only [invariantDifferentialsPullbackHom_def]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (Scheme.Modules.pullback g₂)
    (invariantDifferentialsIso G').hom (invariantDifferentialsIso G').inv, Iso.hom_inv_id]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  have hnat :
      (Scheme.Modules.pullback (g₂ ≫ g₁)).map (invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackComp g₂ g₁).inv.app
          ((Scheme.Modules.pullback (η[G].left)).obj G.hom.relativeDifferentials) =
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app (invariantDifferentials G) ≫
        (Scheme.Modules.pullback g₂).map ((Scheme.Modules.pullback g₁).map
          (invariantDifferentialsIso G).inv) := by
    simpa only [Functor.comp_map] using
      (Scheme.Modules.pullbackComp g₂ g₁).inv.naturality (invariantDifferentialsIso G).inv
  rw [← reassoc_of% hnat]
  apply (cancel_epi ((Scheme.Modules.pullback (g₂ ≫ g₁)).map
    (invariantDifferentialsIso G).inv)).mpr
  have hH : (sq₂.horiz_comp sq₁).relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackComp p₂ p₁).inv.app G.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback p₂).map sq₁.relativeDifferentialsPullbackHom ≫
        sq₂.relativeDifferentialsPullbackHom :=
    CommSq.relativeDifferentialsPullbackHom_comp sq₂ sq₁
  rw [hH]
  simp only [Functor.map_comp]
  simp only [Category.assoc]
  let C₁ : CommSq g₁ (η[G'].left) (η[G].left) p₁ := ⟨hunit₁.symm⟩
  let C₂ : CommSq g₂ (η[G''].left) (η[G'].left) p₂ := ⟨hunit₂.symm⟩
  rw [reassoc_of% (Scheme.Modules.pullbackCompIsoOfCommSq_horiz_comp_hom_app C₂ C₁
    G.hom.relativeDifferentials)]
  have hnat₂ := (Scheme.Modules.pullbackCompIsoOfCommSq C₂).hom.naturality
    sq₁.relativeDifferentialsPullbackHom
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat₂
  rw [reassoc_of% hnat₂]

/-- The map on invariant differentials is conjugate under equal top and bottom maps of the
commutative squares. -/
@[reassoc]
theorem invariantDifferentialsPullbackHom_congr
    {S S' : Scheme.{u}} (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    {g₁ g₂ : S' ⟶ S} {p₁ p₂ : G'.left ⟶ G.left}
    (sq₁ : CommSq p₁ G'.hom G.hom g₁) (sq₂ : CommSq p₂ G'.hom G.hom g₂)
    (hp : p₁ = p₂) (hg : g₁ = g₂)
    (hunit₁ : η[G'].left ≫ p₁ = g₁ ≫ η[G].left)
    (hunit₂ : η[G'].left ≫ p₂ = g₂ ≫ η[G].left) :
    (Scheme.Modules.pullbackCongr hg).hom.app (invariantDifferentials G) ≫
        invariantDifferentialsPullbackHom g₂ G G' p₂ sq₂ hunit₂ =
      invariantDifferentialsPullbackHom g₁ G G' p₁ sq₁ hunit₁ := by
  subst hp
  subst hg
  have hsq : sq₁ = sq₂ := Subsingleton.elim _ _
  subst hsq
  simp only [Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

/-- The map on invariant differentials induced by a morphism of monoid schemes compatible with
the unit sections. -/
noncomputable def pullbackMap (G H : Over S) [MonObj G] [MonObj H]
    (f : G ⟶ H) (hleft : η[G].left ≫ f.left = η[H].left) :
    invariantDifferentials H ⟶ invariantDifferentials G :=
  (Scheme.Modules.pullbackId S).inv.app (invariantDifferentials H) ≫
    invariantDifferentialsPullbackHom (𝟙 S) H G f.left (Over.hom_commSq G H f)
      (by simpa using hleft)

/-- Defining formula for `pullbackMap`. -/
theorem pullbackMap_def (G H : Over S) [MonObj G] [MonObj H]
    (f : G ⟶ H) (hleft : η[G].left ≫ f.left = η[H].left) :
    pullbackMap G H f hleft =
      (Scheme.Modules.pullbackId S).inv.app (invariantDifferentials H) ≫
        invariantDifferentialsPullbackHom (𝟙 S) H G f.left (Over.hom_commSq G H f)
          (by simpa using hleft) :=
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
theorem pullbackMap_id (G : Over S) [MonObj G] :
    pullbackMap G G (𝟙 G) (by rw [Over.id_left, Category.comp_id]) =
      𝟙 (invariantDifferentials G) := by
  rw [pullbackMap_def]
  have hgen : invariantDifferentialsPullbackHom (𝟙 S) G G (Over.Hom.left (𝟙 G))
      (Over.hom_commSq G G (𝟙 G))
      (by simp [Over.id_left]) =
      (Scheme.Modules.pullbackId S).hom.app (invariantDifferentials G) := by
    simpa only [Over.id_left] using invariantDifferentialsPullbackHom_id G
  rw [hgen]
  simp

/-- Postcomposing the pullback map of a unit-compatible commutative square with `pullbackMap`
along a morphism over the source base rewrites to the pullback map of the composite top
morphism, through the identity comparison of the base pullback. -/
@[reassoc]
theorem invariantDifferentialsPullbackHom_comp_pullbackMap
    {S S' : Scheme.{u}} {g : S' ⟶ S}
    (H : Over S) [MonObj H]
    (H' : Over S') [MonObj H']
    (q : H'.left ⟶ H.left) (sq : CommSq q H'.hom H.hom g)
    (hq : η[H'].left ≫ q = g ≫ η[H].left)
    (G' : Over S') [MonObj G'] (f' : G' ⟶ H')
    (hleft' : η[G'].left ≫ f'.left = η[H'].left) :
    invariantDifferentialsPullbackHom g H H' q sq hq ≫
        pullbackMap G' H' f' hleft' =
      (Scheme.Modules.pullbackCongr (Category.id_comp g)).inv.app
          (invariantDifferentials H) ≫
        invariantDifferentialsPullbackHom (𝟙 S' ≫ g) H G' (f'.left ≫ q)
          ((Over.hom_commSq G' H' f').horiz_comp sq)
          (((CommSq.mk (by simpa using hleft')).vert_comp (CommSq.mk hq)).w) := by
  rw [pullbackMap_def]
  have hunit_f' : η[G'].left ≫ f'.left = 𝟙 S' ≫ η[H'].left := by simpa using hleft'
  have hcompR := invariantDifferentialsPullbackHom_comp (S := S) (S' := S') (S'' := S')
    (g₁ := g) (g₂ := 𝟙 S') (G := H) (G' := H') (G'' := G')
    q sq hq f'.left (Over.hom_commSq G' H' f') hunit_f'
  have hmap := Scheme.Modules.pullbackCongr_inv_app_comp_pullbackComp_inv_app_map
    (M := invariantDifferentials H) (N := invariantDifferentials H')
    (f := invariantDifferentialsPullbackHom g H H' q sq hq)
  rw [← Category.assoc, ← hmap]
  simp only [Category.assoc]
  rw [← hcompR]

/-- Precomposing the pullback map of a unit-compatible commutative square with `pullbackMap`
along a morphism over the target base rewrites to the pullback map of the composite top
morphism, through the identity comparison of the base pullback. -/
@[reassoc]
theorem invariantDifferentialsPullbackHom_pullbackMap_left
    {S S' : Scheme.{u}} {g : S' ⟶ S}
    (G H : Over S) [MonObj G] [MonObj H] (f : G ⟶ H)
    (hleft : η[G].left ≫ f.left = η[H].left)
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (Hp : CommSq p G'.hom G.hom g)
    (hp : η[G'].left ≫ p = g ≫ η[G].left) :
    (Scheme.Modules.pullback g).map (pullbackMap G H f hleft) ≫
        invariantDifferentialsPullbackHom g G G' p Hp hp =
      (Scheme.Modules.pullbackCongr (Category.comp_id g)).inv.app
          (invariantDifferentials H) ≫
        invariantDifferentialsPullbackHom (g ≫ 𝟙 S) H G' (p ≫ f.left)
          (Hp.horiz_comp (Over.hom_commSq G H f))
          (((CommSq.mk hp).vert_comp (CommSq.mk (by simpa using hleft))).w) := by
  rw [pullbackMap_def]
  simp only [Functor.map_comp, Category.assoc]
  have hunit_f : η[G].left ≫ f.left = 𝟙 S ≫ η[H].left := by simpa using hleft
  have hcompL := invariantDifferentialsPullbackHom_comp (S := S) (S' := S) (S'' := S')
    (g₁ := 𝟙 S) (g₂ := g) (G := H) (G' := G) (G'' := G')
    f.left (Over.hom_commSq G H f) hunit_f p Hp hp
  rw [(Scheme.Modules.pullbackComp_id_hom_inv_app g (invariantDifferentials H)).symm]
  simp only [Category.assoc]
  rw [← hcompL]

/-- Naturality of `invariantDifferentialsPullbackHom` with respect to morphisms of monoid
schemes over a commutative square. -/
@[reassoc]
theorem invariantDifferentialsPullbackHom_naturality
    {S S' : Scheme.{u}} {g : S' ⟶ S}
    (G H : Over S) [MonObj G] [MonObj H] (f : G ⟶ H)
    (hleft : η[G].left ≫ f.left = η[H].left)
    (G' H' : Over S') [MonObj G'] [MonObj H']
    (p : G'.left ⟶ G.left) (Hp : CommSq p G'.hom G.hom g)
    (hp : η[G'].left ≫ p = g ≫ η[G].left)
    (q : H'.left ⟶ H.left) (Hq : CommSq q H'.hom H.hom g)
    (hq : η[H'].left ≫ q = g ≫ η[H].left)
    (f' : G' ⟶ H') (hleft' : η[G'].left ≫ f'.left = η[H'].left)
    (hf : p ≫ f.left = f'.left ≫ q) :
    (Scheme.Modules.pullback g).map (pullbackMap G H f hleft) ≫
        invariantDifferentialsPullbackHom g G G' p Hp hp =
      invariantDifferentialsPullbackHom g H H' q Hq hq ≫
        pullbackMap G' H' f' hleft' := by
  rw [invariantDifferentialsPullbackHom_pullbackMap_left G H f hleft G' p Hp hp,
    invariantDifferentialsPullbackHom_comp_pullbackMap (g := g) H H' q Hq hq G' f' hleft']
  have hunitL : η[G'].left ≫ (p ≫ f.left) = (g ≫ 𝟙 S) ≫ η[H].left :=
    ((CommSq.mk hp).vert_comp (CommSq.mk (by simpa using hleft))).w
  have hunitR : η[G'].left ≫ (f'.left ≫ q) = (𝟙 S' ≫ g) ≫ η[H].left :=
    ((CommSq.mk (by simpa using hleft')).vert_comp (CommSq.mk hq)).w
  have hg : g ≫ 𝟙 S = 𝟙 S' ≫ g := by
    rw [Category.comp_id, Category.id_comp]
  have hcongrLaw := invariantDifferentialsPullbackHom_congr (S := S) (S' := S')
    (G := H) (G' := G')
    (g₁ := g ≫ 𝟙 S) (g₂ := 𝟙 S' ≫ g)
    (p₁ := p ≫ f.left) (p₂ := f'.left ≫ q)
    (Hp.horiz_comp (Over.hom_commSq G H f))
    ((Over.hom_commSq G' H' f').horiz_comp Hq)
    hf hg hunitL hunitR
  rw [← hcongrLaw, ← Category.assoc]
  simp [Scheme.Modules.pullbackCongr]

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
  rw [pullbackMap_def G K (f ≫ g), pullbackMap_def H K g]
  have hgh : η[G].left ≫ f.left = 𝟙 S ≫ η[H].left := by simpa using hf
  have hhk : η[H].left ≫ g.left = 𝟙 S ≫ η[K].left := by simpa using hg
  have hgk : η[G].left ≫ (f ≫ g).left = 𝟙 S ≫ η[K].left := by
    rw [Over.comp_left, ← Category.assoc, hf, hg]
    simp
  have hcompU : η[G].left ≫ (f.left ≫ g.left) = (𝟙 S ≫ 𝟙 S) ≫ η[K].left :=
    ((CommSq.mk hgh).vert_comp (CommSq.mk hhk)).w
  have hcongrLaw := invariantDifferentialsPullbackHom_congr (S := S) (S' := S)
    (G := K) (G' := G) (g₁ := 𝟙 S) (g₂ := 𝟙 S ≫ 𝟙 S)
    (p₁ := (f ≫ g).left) (p₂ := f.left ≫ g.left)
    (Over.hom_commSq G K (f ≫ g))
    ((Over.hom_commSq G H f).horiz_comp (Over.hom_commSq H K g))
    (Over.comp_left f g) (Category.id_comp (𝟙 S)).symm hgk hcompU
  rw [← hcongrLaw]
  simp only [Category.assoc]
  rw [invariantDifferentialsPullbackHom_comp_pullbackMap (g := 𝟙 S) (H := K) (H' := H)
    (q := g.left) (sq := Over.hom_commSq H K g) (hq := hhk) (G' := G) (f' := f)
    (hleft' := hf)]
  simp [Scheme.Modules.pullbackCongr]
end

end TauCeti.GroupScheme

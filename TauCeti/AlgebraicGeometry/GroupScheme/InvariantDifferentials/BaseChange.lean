/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Base change of invariant differentials

Let `G` be a monoid scheme over `S` and `G'` a monoid scheme over `S'`. Given a cartesian square
with top morphism `p : G'.left ⟶ G.left` and bottom morphism `g : S' ⟶ S` over which the unit
section of `G'` is the base change of the unit section of `G`, the pullback of the invariant
differentials of `G` along `g` is the module of invariant differentials of `G'`.

## Main declarations

* `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso`: the base-change isomorphism of
  invariant differentials, with its hom formula
  `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom`.
* `TauCeti.GroupScheme.invariantDifferentialsBundleBaseChangeIso` and
  `TauCeti.GroupScheme.invariantDifferentialsDetBaseChangeIso`: the base-change isomorphisms of
  invariant-differential bundles and of their determinants.
* `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_id` and
  `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_comp`: base change of invariant
  differentials is compatible with the identity square and with composition of squares.
* `TauCeti.GroupScheme.invariantDifferentialsPullbackHom_naturality`: naturality of the pullback
  map of invariant differentials over a commutative square.
* `TauCeti.GroupScheme.rank_invariantDifferentialsBundle_baseChange`: base change preserves the
  rank at corresponding points.

## References

* The Stacks Project, Tag 01V0, base change of relative differentials.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S S' : Scheme.{u}}

/-- On a cartesian square, the pullback map on invariant differentials is an isomorphism. -/
instance isIso_invariantDifferentialsPullbackHom
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    IsIso (invariantDifferentialsPullbackHom g G G' p H.toCommSq hunit) := by
  rw [invariantDifferentialsPullbackHom_def]
  let _ : IsIso H.toCommSq.relativeDifferentialsPullbackHom :=
    H.isIso_relativeDifferentialsPullbackHom
  infer_instance

/-- Base change of invariant differentials along a cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (Scheme.Modules.pullback g).obj (invariantDifferentials G) ≅ invariantDifferentials G' :=
  @asIso _ _ _ _ (invariantDifferentialsPullbackHom g G G' p H.toCommSq hunit)
    (isIso_invariantDifferentialsPullbackHom g G G' p H hunit)

/-- On underlying modules, the base-change isomorphism of invariant differentials is the
general pullback map of the cartesian square. -/
@[simp]
theorem invariantDifferentialsBaseChangeIso_hom
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom =
      invariantDifferentialsPullbackHom g G G' p H.toCommSq hunit :=
  @asIso_hom _ _ _ _ (invariantDifferentialsPullbackHom g G G' p H.toCommSq hunit)
    (isIso_invariantDifferentialsPullbackHom g G G' p H hunit)

/-- Base change of invariant differentials along the identity square is the identity pullback
comparison. -/
theorem invariantDifferentialsBaseChangeIso_id (G : Over S) [MonObj G] :
    (invariantDifferentialsBaseChangeIso (𝟙 S) G G (𝟙 G.left)
      IsPullback.of_id_fst (by simp)).hom =
      (Scheme.Modules.pullbackId S).hom.app (invariantDifferentials G) := by
  rw [invariantDifferentialsBaseChangeIso_hom]
  convert invariantDifferentialsPullbackHom_id G

/-- Base change of invariant differentials is compatible with pasting two unit-compatible
cartesian squares. -/
theorem invariantDifferentialsBaseChangeIso_comp {S'' : Scheme.{u}}
    (g₂ : S'' ⟶ S') (g₁ : S' ⟶ S) (G : Over S) [MonObj G]
    (G' : Over S') [MonObj G'] (G'' : Over S'') [MonObj G'']
    (p₁ : G'.left ⟶ G.left) (H₁ : IsPullback p₁ G'.hom G.hom g₁)
    (hunit₁ : η[G'].left ≫ p₁ = g₁ ≫ η[G].left)
    (p₂ : G''.left ⟶ G'.left) (H₂ : IsPullback p₂ G''.hom G'.hom g₂)
    (hunit₂ : η[G''].left ≫ p₂ = g₂ ≫ η[G'].left) :
    (invariantDifferentialsBaseChangeIso (g₂ ≫ g₁) G G'' (p₂ ≫ p₁)
        (H₂.paste_horiz H₁)
        (by rw [← Category.assoc, hunit₂, Category.assoc, hunit₁, ← Category.assoc])).hom =
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app (invariantDifferentials G) ≫
        (Scheme.Modules.pullback g₂).map
          (invariantDifferentialsBaseChangeIso g₁ G G' p₁ H₁ hunit₁).hom ≫
        (invariantDifferentialsBaseChangeIso g₂ G' G'' p₂ H₂ hunit₂).hom := by
  simp only [invariantDifferentialsBaseChangeIso_hom]
  exact invariantDifferentialsPullbackHom_comp G G' G'' p₁ H₁.toCommSq hunit₁
    p₂ H₂.toCommSq hunit₂

section

open Scheme.Modules

private lemma invariantDifferentialsPullbackHom_pullbackMap_left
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
          (by
            have hunit_f : η[G].left ≫ f.left = 𝟙 S ≫ η[H].left := by simpa using hleft
            rw [← Category.assoc, hp, Category.assoc, hunit_f, ← Category.assoc]) := by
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
  have hunit_f : η[G].left ≫ f.left = 𝟙 S ≫ η[H].left := by simpa using hleft
  have hunit_f' : η[G'].left ≫ f'.left = 𝟙 S' ≫ η[H'].left := by simpa using hleft'
  have hunitL : η[G'].left ≫ (p ≫ f.left) = (g ≫ 𝟙 S) ≫ η[H].left := by
    rw [← Category.assoc, hp, Category.assoc, hunit_f, ← Category.assoc]
  have hunitR : η[G'].left ≫ (f'.left ≫ q) = (𝟙 S' ≫ g) ≫ η[H].left := by
    rw [← Category.assoc, hunit_f', Category.assoc, hq, ← Category.assoc]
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

/-- Naturality of the invariant-differential base-change isomorphism with respect to change of the
monoid scheme. -/
theorem invariantDifferentialsBaseChangeIso_pullbackMap
    {S S' : Scheme.{u}} {g : S' ⟶ S}
    (G H : Over S) [MonObj G] [MonObj H] (f : G ⟶ H)
    (hleft : η[G].left ≫ f.left = η[H].left)
    (G' H' : Over S') [MonObj G'] [MonObj H']
    (p : G'.left ⟶ G.left) (Hp : IsPullback p G'.hom G.hom g)
    (hp : η[G'].left ≫ p = g ≫ η[G].left)
    (q : H'.left ⟶ H.left) (Hq : IsPullback q H'.hom H.hom g)
    (hq : η[H'].left ≫ q = g ≫ η[H].left)
    (f' : G' ⟶ H')
    (hf : p ≫ f.left = f'.left ≫ q) :
    (Scheme.Modules.pullback g).map (pullbackMap G H f hleft) ≫
        (invariantDifferentialsBaseChangeIso g G G' p Hp hp).hom =
      (invariantDifferentialsBaseChangeIso g H H' q Hq hq).hom ≫
        pullbackMap G' H' f' (by
          apply Hq.hom_ext
          · calc
              (η[G'].left ≫ f'.left) ≫ q = η[G'].left ≫ (f'.left ≫ q) := by
                rw [Category.assoc]
              _ = η[G'].left ≫ (p ≫ f.left) := by rw [hf]
              _ = (η[G'].left ≫ p) ≫ f.left := by rw [Category.assoc]
              _ = (g ≫ η[G].left) ≫ f.left := by rw [hp]
              _ = g ≫ (η[G].left ≫ f.left) := by rw [Category.assoc]
              _ = g ≫ η[H].left := by rw [hleft]
              _ = η[H'].left ≫ q := by rw [hq]
          · calc
              (η[G'].left ≫ f'.left) ≫ H'.hom = η[G'].left ≫ (f'.left ≫ H'.hom) := by
                rw [Category.assoc]
              _ = η[G'].left ≫ G'.hom := by rw [Over.w f']
              _ = 𝟙 S' := by
                simpa only [Over.tensorUnit_hom] using (Over.w η[G'])
              _ = η[H'].left ≫ H'.hom := by
                symm
                simpa only [Over.tensorUnit_hom] using (Over.w η[H'])) := by
  rw [invariantDifferentialsBaseChangeIso_hom, invariantDifferentialsBaseChangeIso_hom]
  exact invariantDifferentialsPullbackHom_naturality G H f hleft G' H' p Hp.toCommSq hp
    q Hq.toCommSq hq f' _ hf
end

/-- The base change of the invariant-differential bundle of a smooth monoid scheme along a
cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBundleBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
        (invariantDifferentialsBundle G) ≅
      invariantDifferentialsBundle G' := by
  letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
  let eModule :
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
          (invariantDifferentialsBundle G)).obj ≅
        (invariantDifferentialsBundle G').obj :=
    eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
        (invariantDifferentialsBundle G)) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≪≫
      invariantDifferentialsBaseChangeIso g G G' p H hunit ≪≫
      eqToIso (invariantDifferentialsBundle_obj G').symm
  exact ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree S') eModule

/-- On underlying modules, the base-change isomorphism of invariant-differential bundles is the
base-change isomorphism of invariant differentials. -/
theorem invariantDifferentialsBundleBaseChangeIso_hom_hom
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit).hom.hom =
      eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
          (invariantDifferentialsBundle G)) ≫
        eqToHom (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≫
        (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom ≫
        eqToHom (invariantDifferentialsBundle_obj G').symm :=
  by
    let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    rfl

/-- Base change of invariant-differential bundles preserves rank at corresponding points. -/
theorem rank_invariantDifferentialsBundle_baseChange
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) (s : S') :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (invariantDifferentialsBundle G').rank s =
      (invariantDifferentialsBundle G).rank (g s) := by
  let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
  rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply g
    (invariantDifferentialsBundle G) s]
  exact (congrArg (fun r => r s)
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)))).symm

/-- The base change of the determinant of the invariant-differential bundle along a cartesian
square of smooth monoid schemes respecting the unit sections. -/
noncomputable def invariantDifferentialsDetBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det
          (invariantDifferentialsBundle G)) ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det (invariantDifferentialsBundle G') :=
  by
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
      (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)

/-- `invariantDifferentialsDetBaseChangeIso` is the determinant pullback comparison applied to
the base-change comparison of invariant-differential bundles. -/
theorem invariantDifferentialsDetBaseChangeIso_def
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    invariantDifferentialsDetBaseChangeIso g G G' p H hunit =
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit) :=
  by
    let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    rfl

end

end TauCeti.GroupScheme

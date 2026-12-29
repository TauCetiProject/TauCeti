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

section

open Scheme.Modules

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

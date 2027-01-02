/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.LocalScalars
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp

/-!
# The base change map for higher direct images

Consider a commutative square of schemes

```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```

that is, `g' ≫ f = f' ≫ g`. This file constructs the base change map

`TauCeti.AlgebraicGeometry.higherDirectImageBaseChange h q : g^* R^q f_* M ⟶ R^q f'_* g'^* M`,

natural in the sheaf of modules `M`, together with its transpose under `g^* ⊣ g_*`

`TauCeti.AlgebraicGeometry.higherDirectImageBaseChangeTranspose h q :
  R^q f_* M ⟶ g_* R^q f'_* g'^* M`.

No hypothesis on `f`, `g` or `M` is needed, and the square need not be cartesian.

`R^q f_* M` is the sheafification of the presheaf of modules `V ↦ H^q(f⁻¹ V, M)`
(`Scheme.Hom.higherDirectImagePresheafSheafificationIso`). Over an open `V` of `Y`, pullback on
cohomology along `g'` (`Scheme.Hom.cohomologyOnPullback`) is a map
`H^q(f⁻¹ V, M) ⟶ H^q(g'⁻¹ f⁻¹ V, g'^* M) = H^q(f'⁻¹ g⁻¹ V, g'^* M)`, compatible with restriction,
so these maps form a morphism from that presheaf to `g_* R^q f'_* g'^* M`
(`TauCeti.AlgebraicGeometry.higherDirectImagePresheafBaseChangeToPresheaf`). Sheafification and the
adjunction `g^* ⊣ g_*` turn it into the base change map.

These maps are linear over the functions on each open `V` of `Y`
(`TauCeti.AlgebraicGeometry.higherDirectImagePresheafMapBaseChange_app_smul`). The library's
module structure on `H^q(f⁻¹ V, M)` is over the global functions of `X` only, so a function `r` on
`V` is made to act through the cohomology of the open subscheme `f⁻¹ V`
(`AlgebraicGeometry.Scheme.Opens.cohomologyOnPullbackι`, which is injective), where it acts as
`f^* r` (`Scheme.Hom.cohomologyOnPullbackι_higherDirectImagePresheafToPresheafIso_hom_app_smul`).
Pullback on cohomology along `g'` carries this action to the action of the pullback of `r` along
the restriction `f'⁻¹ g⁻¹ V ⟶ f⁻¹ V` of `g'`
(`AlgebraicGeometry.Scheme.Hom.cohomologyOnPullbackι_cohomologyOnPullback_smul`), which is
`f'^* g^* r` since the square commutes.

Over an affine open `V` of `Y` with `g⁻¹ V` affine, for quasi-compact quasi-separated `f` and `f'`
and quasi-coherent `M`, the sections of the transposed base change map are pullback on cohomology,
under the identifications of sections of higher direct images with cohomology
(`TauCeti.AlgebraicGeometry.higherDirectImageBaseChangeTranspose_app_sectionsAddEquiv`). For
affine `Y` and `V = ⊤` this is the map `Scheme.Hom.cohomologyPullback` whose linear extension is
the flat base change map `TauCeti.AlgebraicGeometry.cohomologyBaseChange` over an affine base.

Similarly, on any open `V'` of `Y'` lying over an open `V` of `Y`, and without hypotheses on `f`,
`f'` or `M`, the base change map itself sends the pullback of the section defined by a class in
`H^q(f⁻¹ V, M)` to the section defined by its pullback to `H^q(f'⁻¹ V', g'^* M)`
(`higherDirectImageBaseChange_app_app_pullbackSectionsLE_cohomologyOnToHigherDirectImage`).

## Main declarations

* `TauCeti.AlgebraicGeometry.higherDirectImageBaseChange`: the base change map
  `g^* R^q f_* M ⟶ R^q f'_* g'^* M`, natural in `M`;
* `TauCeti.AlgebraicGeometry.higherDirectImageBaseChangeTranspose`: its transpose
  `R^q f_* M ⟶ g_* R^q f'_* g'^* M`;
* `higherDirectImageBaseChangeTranspose_app_app_cohomologyOnToHigherDirectImage`
  computes the transpose on sections represented by cohomology classes over any open `V`
  by pulling back the classes;
* `TauCeti.AlgebraicGeometry.higherDirectImageBaseChangeTranspose_app_sectionsAddEquiv`
  identifies the entire map on sections with pullback when `V` and `g⁻¹ V` are affine,
  `f` and `f'` are quasi-compact and quasi-separated and `M` is quasi-coherent;
* `higherDirectImageBaseChange_app_app_pullbackSectionsLE_cohomologyOnToHigherDirectImage`
  computes the base change map itself on pullbacks of such sections over any open `U` of `Y` to
  any open `V ≤ g⁻¹ U` of `Y'`;
* `higherDirectImageBaseChange_app_app_pullbackSectionsLE_sectionsAddEquiv`:
  its case for affine opens `U` and `V`, with `f` and `f'` quasi-compact and quasi-separated and `M`
  quasi-coherent, where the classes give all sections. The open `g⁻¹ U` is arbitrary;
* `higherDirectImageSectionsLinearEquiv_higherDirectImageBaseChange_app_app`: the same formula for
  any open `U` and affine `V`, read in the cohomology of the open subschemes `f'⁻¹ V` and `f⁻¹ U`,
  for `f'` quasi-compact and quasi-separated and `g'^* M` quasi-coherent.

## References

* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base
  change, for which this is the comparison map.
* The construction over an arbitrary base, with linearity proved over the functions on each open of
  `Y` rather than over the functions of an affine `Y`, follows the approach of the Tau Ceti pull
  request [#45755](https://github.com/TauCetiProject/TauCeti/pull/45755) by Axel Delaval, Jie Xu
  and Shitan Xu; the proofs here were written independently.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

variable (h : g' ≫ f = f' ≫ g) (q : ℕ)

/-- The base change map on the presheaves `V ↦ H^q(f⁻¹ V, M)` of a commutative square
`g' ≫ f = f' ≫ g`, as a morphism of abelian presheaves on `Y`: over an open `V` of `Y` it is the
pullback `H^q(f⁻¹ V, M) ⟶ H^q(g'⁻¹ f⁻¹ V, g'^* M) = H^q(f'⁻¹ g⁻¹ V, g'^* M)`. -/
def higherDirectImagePresheafMapBaseChange (M : X.Modules) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj ((f.higherDirectImagePresheaf q).obj M) ⟶
      (TopologicalSpace.Opens.map g.base).op ⋙
        (PresheafOfModules.toPresheaf Y'.ringCatSheaf.obj).obj
          ((f'.higherDirectImagePresheaf q).obj ((Scheme.Modules.pullback g').obj M)) :=
  (f.higherDirectImagePresheafToPresheafIso M q).hom ≫
    Functor.whiskerLeft (TopologicalSpace.Opens.map f.base).op
      (g'.cohomologyPresheafPullback M q) ≫
    Functor.whiskerRight (preimageSquareIso h).hom
      (((SheafOfModules.toSheaf X'.ringCatSheaf).obj
        ((Scheme.Modules.pullback g').obj M)).cohomologyPresheaf q) ≫
    Functor.whiskerLeft (TopologicalSpace.Opens.map g.base).op
      (f'.higherDirectImagePresheafToPresheafIso _ q).inv

/-- The base change map on presheaves is, over an open `V` of `Y`, the pullback
`H^q(f⁻¹ V, M) ⟶ H^q(g'⁻¹ f⁻¹ V, g'^* M) = H^q(f'⁻¹ g⁻¹ V, g'^* M)` read through the
identifications of the presheaves `V ↦ H^q(f⁻¹ V, M)` with cohomology. -/
lemma higherDirectImagePresheafMapBaseChange_app_apply (M : X.Modules) (V : Y.Opens)
    (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafMapBaseChange h q M).app (op V) x =
      (f'.higherDirectImagePresheafToPresheafIso _ q).inv.app (op (g ⁻¹ᵁ V))
        (cohomologyOnRes _ q (preimage_preimage_eq_of_comp_eq h V).le
          (g'.cohomologyOnPullback M q (f ⁻¹ᵁ V)
            ((f.higherDirectImagePresheafToPresheafIso M q).hom.app (op V) x))) := by
  dsimp only [higherDirectImagePresheafMapBaseChange, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [cohomologyPresheafPullback_app]
  -- The component of `preimageSquareIso h` is an `eqToHom` between opens. Morphisms of opens are
  -- proofs of inclusions, so it is definitionally the `homOfLE` of the inclusion that defines
  -- `cohomologyOnRes`, and the cohomology presheaf maps along both agree by definition.
  rfl

/-- The base change map on presheaves is semilinear over the functions on each open `V` of `Y`,
which act on `H^q(f'⁻¹ g⁻¹ V, g'^* M)` through `g`. -/
lemma higherDirectImagePresheafMapBaseChange_app_smul (M : X.Modules) (V : Y.Opens)
    (r : Γ(Y, V)) (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafMapBaseChange h q M).app (op V)
        ((show Y.ringCatSheaf.obj.obj (op V) from r) • x) =
      (show Y'.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ V)) from g.app V r) •
        (show ((f'.higherDirectImagePresheaf q).obj _).obj (op (g ⁻¹ᵁ V)) from
          (higherDirectImagePresheafMapBaseChange h q M).app (op V) x) := by
  -- Compare both sides in the cohomology of the open subscheme `f'⁻¹ g⁻¹ V`, on which functions on
  -- `f'⁻¹ g⁻¹ V` act, through the injective `Scheme.Opens.cohomologyOnPullbackι`.
  have hle := (preimage_preimage_eq_of_comp_eq h V).le
  let e := (f'.higherDirectImagePresheafToPresheafIso ((Scheme.Modules.pullback g').obj M)
    q).hom.app (op (g ⁻¹ᵁ V))
  have he (z : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
      e ((higherDirectImagePresheafMapBaseChange h q M).app (op V) z) =
        cohomologyOnRes _ q hle (g'.cohomologyOnPullback M q (f ⁻¹ᵁ V)
          ((f.higherDirectImagePresheafToPresheafIso M q).hom.app (op V) z)) := by
    rw [higherDirectImagePresheafMapBaseChange_app_apply]
    exact Iso.inv_hom_id_app_apply _ _ _
  apply (ConcreteCategory.bijective_of_isIso e).injective
  apply (f' ⁻¹ᵁ g ⁻¹ᵁ V).cohomologyOnPullbackι_injective _ q
  rw [cohomologyOnPullbackι_higherDirectImagePresheafToPresheafIso_hom_app_smul, he, he,
    g'.cohomologyOnPullbackι_cohomologyOnPullback_smul M q (f ⁻¹ᵁ V) _ hle _ _ _
      (cohomologyOnPullbackι_higherDirectImagePresheafToPresheafIso_hom_app_smul f M q V r x),
    resLE_appTop_topIso_inv]
  -- The two pullbacks of `r` to `f'⁻¹ g⁻¹ V` agree since the square commutes.
  have hr := ConcreteCategory.congr_hom
    (CommSq.app_comp_app_eq_app_comp_appLE (i := f') (j := g') ⟨h.symm⟩ V) r
  simp only [CommRingCat.comp_apply] at hr
  rw [← hr]

/-- The base change map on presheaves is natural in the coefficient module. -/
lemma higherDirectImagePresheafMapBaseChange_app_map {M N : X.Modules} (φ : M ⟶ N)
    (V : Y.Opens) (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafMapBaseChange h q N).app (op V)
        (((f.higherDirectImagePresheaf q).map φ).app (op V) x) =
      ((f'.higherDirectImagePresheaf q).map ((Scheme.Modules.pullback g').map φ)).app
        (op (g ⁻¹ᵁ V)) ((higherDirectImagePresheafMapBaseChange h q M).app (op V) x) := by
  rw [higherDirectImagePresheafMapBaseChange_app_apply,
    higherDirectImagePresheafMapBaseChange_app_apply,
    higherDirectImagePresheafToPresheafIso_hom_app_map,
    ← higherDirectImagePresheafToPresheafIso_inv_app_cohomologyOnMap]
  refine congrArg _ ((congrArg _ (ConcreteCategory.congr_hom
    (g'.cohomologyOnMap_comp_cohomologyOnPullback φ q _) _)).trans ?_)
  exact (cohomologyOnMap_cohomologyOnRes _ q _ _).symm

/-- The base change map `H^q(f⁻¹ V, M) ⟶ Γ(g⁻¹ V, R^q f'_* g'^* M)` over the opens `V` of `Y`,
as a morphism of abelian presheaves on `Y` into the pushforward along `g`. -/
def higherDirectImagePresheafBaseChangeToPresheaf (M : X.Modules) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj ((f.higherDirectImagePresheaf q).obj M) ⟶
      ((Scheme.Modules.pushforward g).obj
        ((f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M))).presheaf :=
  higherDirectImagePresheafMapBaseChange h q M ≫
    Functor.whiskerLeft (TopologicalSpace.Opens.map g.base).op
      ((PresheafOfModules.toPresheaf Y'.ringCatSheaf.obj).map
        ((f'.higherDirectImagePresheafToSheaf q).app _))

/-- The base change map into `g_* R^q f'_* g'^* M` is the base change map of presheaves followed
by sheafification. -/
lemma higherDirectImagePresheafBaseChangeToPresheaf_app_apply (M : X.Modules) (V : Y.Opens)
    (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafBaseChangeToPresheaf h q M).app (op V) x =
      ((f'.higherDirectImagePresheafToSheaf q).app _).app (op (g ⁻¹ᵁ V))
        ((higherDirectImagePresheafMapBaseChange h q M).app (op V) x) :=
  (rfl)

/-- The base change map into `g_* R^q f'_* g'^* M` is linear over the functions on each open of
`Y`. -/
lemma higherDirectImagePresheafBaseChangeToPresheaf_app_smul (M : X.Modules) (V : Y.Opens)
    (r : Γ(Y, V)) (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafBaseChangeToPresheaf h q M).app (op V)
        ((show Y.ringCatSheaf.obj.obj (op V) from r) • x) =
      r • (show Γ((Scheme.Modules.pushforward g).obj
          ((f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M)), V) from
          (higherDirectImagePresheafBaseChangeToPresheaf h q M).app (op V) x) := by
  rw [higherDirectImagePresheafBaseChangeToPresheaf_app_apply,
    higherDirectImagePresheafBaseChangeToPresheaf_app_apply,
    higherDirectImagePresheafMapBaseChange_app_smul]
  -- Functions on `V` act on sections of `g_* N` over `V` through `g.app V`, by definition.
  exact (((f'.higherDirectImagePresheafToSheaf q).app _).app _).hom.map_smul _ _

/-- The base change map into `g_* R^q f'_* g'^* M` is natural in `M`. -/
lemma higherDirectImagePresheafBaseChangeToPresheaf_app_map {M N : X.Modules} (φ : M ⟶ N)
    (V : Y.Opens) (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafBaseChangeToPresheaf h q N).app (op V)
        (((f.higherDirectImagePresheaf q).map φ).app (op V) x) =
      ((f'.higherDirectImage q).map ((Scheme.Modules.pullback g').map φ)).app (g ⁻¹ᵁ V)
        ((higherDirectImagePresheafBaseChangeToPresheaf h q M).app (op V) x) := by
  rw [higherDirectImagePresheafBaseChangeToPresheaf_app_apply,
    higherDirectImagePresheafBaseChangeToPresheaf_app_apply,
    higherDirectImagePresheafMapBaseChange_app_map]
  exact (f'.higherDirectImage_map_app_presheafToSheaf
    ((Scheme.Modules.pullback g').map φ) q (g ⁻¹ᵁ V) _).symm

/-- The base change map from the presheaf of modules `V ↦ H^q(f⁻¹ V, M)` to
`g_* R^q f'_* g'^* M`, as a morphism of presheaves of modules. -/
def higherDirectImagePresheafBaseChange (M : X.Modules) :
    (f.higherDirectImagePresheaf q).obj M ⟶
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).obj
        ((Scheme.Modules.pushforward g).obj
          ((f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M))) :=
  PresheafOfModules.homMk (higherDirectImagePresheafBaseChangeToPresheaf h q M) fun U r x ↦
    higherDirectImagePresheafBaseChangeToPresheaf_app_smul h q M U.unop r x

/-- The base change map of presheaves of modules has the same underlying maps of sections as the
base change map of abelian presheaves `higherDirectImagePresheafBaseChangeToPresheaf`. -/
lemma higherDirectImagePresheafBaseChange_app_apply (M : X.Modules) (V : Y.Opens)
    (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafBaseChange h q M).app (op V) x =
      (higherDirectImagePresheafBaseChangeToPresheaf h q M).app (op V) x :=
  (rfl)

/-- The base change map of presheaves of modules is natural in the coefficient module. -/
lemma higherDirectImagePresheafBaseChange_naturality {M N : X.Modules} (φ : M ⟶ N) :
    (f.higherDirectImagePresheaf q).map φ ≫ higherDirectImagePresheafBaseChange h q N =
      higherDirectImagePresheafBaseChange h q M ≫
        (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map
          ((Scheme.Modules.pushforward g).map
            ((f'.higherDirectImage q).map ((Scheme.Modules.pullback g').map φ))) := by
  ext V x
  exact higherDirectImagePresheafBaseChangeToPresheaf_app_map h q φ V.unop x

/-- **The base change map, transposed.** For a commutative square `g' ≫ f = f' ≫ g`, the map
`R^q f_* M ⟶ g_* R^q f'_* g'^* M`, natural in `M`. Over an open `V` of `Y` it is the
sheafification of the pullback `H^q(f⁻¹ V, M) ⟶ H^q(f'⁻¹ g⁻¹ V, g'^* M)`
(`higherDirectImagePresheafToSheaf_comp_higherDirectImageBaseChangeTranspose`). -/
def higherDirectImageBaseChangeTranspose :
    f.higherDirectImage q ⟶ Scheme.Modules.pullback g' ⋙ f'.higherDirectImage q ⋙
      Scheme.Modules.pushforward g where
  app M := ((f.higherDirectImagePresheafSheafificationIso q).app M).inv ≫
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv _ _).symm
      (higherDirectImagePresheafBaseChange h q M)
  naturality M N φ := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
    have h₁ := (f.higherDirectImagePresheafSheafificationIso q).inv.naturality φ
    have h₂ := adj.homEquiv_naturality_left_symm ((f.higherDirectImagePresheaf q).map φ)
      (higherDirectImagePresheafBaseChange h q N)
    have h₃ := adj.homEquiv_naturality_right_symm (higherDirectImagePresheafBaseChange h q M)
      ((Scheme.Modules.pushforward g).map
        ((f'.higherDirectImage q).map ((Scheme.Modules.pullback g').map φ)))
    rw [higherDirectImagePresheafBaseChange_naturality] at h₂
    simp only [Iso.app_inv, Functor.comp_map]
    -- Chain the three squares with `Eq.trans`: it identifies `Y.PresheafOfModules` with
    -- `PresheafOfModules Y.ringCatSheaf.obj` in the objects, which `rw` does not.
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))).trans
      ((congrArg (_ ≫ ·) (h₂.symm.trans h₃)).trans (Category.assoc _ _ _).symm)

-- Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
/-- On sections, the transposed base change map is natural in the coefficient module. -/
lemma _root_.CategoryTheory.CommSq.higherDirectImageBaseChangeTranspose_app_app_map
    (w : CommSq g' f' f g) (q : ℕ) {N K : X.Modules} (k : N ⟶ K)
    {V : Y.Opens} (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((higherDirectImageBaseChangeTranspose w.w q).app K).app V
        (((f.higherDirectImage q).map k).app V x) =
      ((f'.higherDirectImage q).map ((pullback g').map k)).app (g ⁻¹ᵁ V)
        (((higherDirectImageBaseChangeTranspose w.w q).app N).app V x) := by
  rw [Scheme.Modules.Hom.app_app_eq_of_comp_eq
      ((higherDirectImageBaseChangeTranspose w.w q).naturality k) x,
    Functor.comp_map, Functor.comp_map]
  exact ConcreteCategory.congr_hom (pushforward_map_app g _ V) _

/-- The transposed base change map restricts, on the presheaf `V ↦ H^q(f⁻¹ V, M)`, to the base
change map of presheaves: it is the sheafification of pullback on cohomology. -/
lemma higherDirectImagePresheafToSheaf_comp_higherDirectImageBaseChangeTranspose (M : X.Modules) :
    (f.higherDirectImagePresheafToSheaf q).app M ≫
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map
        ((higherDirectImageBaseChangeTranspose h q).app M) =
      higherDirectImagePresheafBaseChange h q M := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  have e₂ : (f.higherDirectImagePresheafSheafificationIso q).hom.app M ≫
      (higherDirectImageBaseChangeTranspose h q).app M =
        (adj.homEquiv _ _).symm (higherDirectImagePresheafBaseChange h q M) :=
    Iso.hom_inv_id_app_assoc _ _ _
  rw [higherDirectImagePresheafToSheaf_app, Category.assoc]
  refine (congrArg (adj.unit.app _ ≫ ·) ((Functor.map_comp (SheafOfModules.forget _ ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)) _ _).symm.trans
      (congrArg _ e₂))).trans ?_
  exact (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- **The base change map.** For a commutative square `g' ≫ f = f' ≫ g` of schemes, the base
change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` of higher direct images, natural in the sheaf of
modules `M`. It is adjoint to `higherDirectImageBaseChangeTranspose`, whose sections are
pullback on cohomology. -/
def higherDirectImageBaseChange :
    f.higherDirectImage q ⋙ Scheme.Modules.pullback g ⟶
      Scheme.Modules.pullback g' ⋙ f'.higherDirectImage q :=
  Functor.whiskerRight (higherDirectImageBaseChangeTranspose h q) (Scheme.Modules.pullback g) ≫
    Functor.whiskerLeft (Scheme.Modules.pullback g' ⋙ f'.higherDirectImage q)
      (Scheme.Modules.pullbackPushforwardAdjunction g).counit

/-- The higher direct image base change maps for two commutative squares with the same
vertical arrows and equal horizontal arrows agree under the pullback identifications. -/
@[reassoc]
lemma _root_.CategoryTheory.CommSq.higherDirectImageBaseChange_congr
    {g₁ g₂ : Y' ⟶ Y} {g₁' g₂' : X' ⟶ X}
    (w₁ : CommSq g₁' f' f g₁) (w₂ : CommSq g₂' f' f g₂) (hg : g₁ = g₂) (hg' : g₁' = g₂')
    (q : ℕ) (M : X.Modules) :
    (pullbackCongr hg).hom.app _ ≫ (higherDirectImageBaseChange w₂.w q).app M =
      (higherDirectImageBaseChange w₁.w q).app M ≫
        (f'.higherDirectImage q).map ((pullbackCongr hg').hom.app M) := by
  subst hg hg'
  simp

/-- The base change map is adjoint to `higherDirectImageBaseChangeTranspose`. -/
lemma higherDirectImageBaseChange_app (M : X.Modules) :
    (higherDirectImageBaseChange h q).app M =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
        ((higherDirectImageBaseChangeTranspose h q).app M) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_counit _ _ _).symm

/-- The base change map is adjoint to `higherDirectImageBaseChangeTranspose`. -/
lemma homEquiv_higherDirectImageBaseChange_app (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv ((f.higherDirectImage q).obj M)
        ((f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M))
        ((higherDirectImageBaseChange h q).app M) =
      (higherDirectImageBaseChangeTranspose h q).app M := by
  rw [higherDirectImageBaseChange_app]
  exact Equiv.apply_symm_apply _ _

/-- **Sections of the base change map.** Over an open `V` of `Y`, the transposed base change map
sends the section of `R^q f_* M` defined by a class `c ∈ H^q(f⁻¹ V, M)` to the section of
`R^q f'_* g'^* M` over `g⁻¹ V` defined by the pullback of `c` to
`H^q(g'⁻¹ f⁻¹ V, g'^* M) = H^q(f'⁻¹ g⁻¹ V, g'^* M)`. -/
-- Apply before simp rewrites the section type with `pushforward_obj_obj`.
@[simp↓]
lemma higherDirectImageBaseChangeTranspose_app_app_cohomologyOnToHigherDirectImage
    (M : X.Modules) (V : Y.Opens)
    (c : cohomologyOn M q (f ⁻¹ᵁ V)) :
    ((higherDirectImageBaseChangeTranspose h q).app M).app V
        (f.cohomologyOnToHigherDirectImage M q V c) =
      f'.cohomologyOnToHigherDirectImage ((pullback g').obj M) q (g ⁻¹ᵁ V)
        (cohomologyOnRes _ q (preimage_preimage_eq_of_comp_eq h V).le
          (g'.cohomologyOnPullback M q (f ⁻¹ᵁ V) c)) := by
  rw [cohomologyOnToHigherDirectImage_apply, cohomologyOnToHigherDirectImage_apply]
  have e := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.app (op V))
    (higherDirectImagePresheafToSheaf_comp_higherDirectImageBaseChangeTranspose h q M))
    ((f.higherDirectImagePresheafToPresheafIso M q).inv.app (op V) c)
  refine e.trans (((higherDirectImagePresheafBaseChange_app_apply h q M V _).trans
    (higherDirectImagePresheafBaseChangeToPresheaf_app_apply h q M V _)).trans (congrArg _ ?_))
  refine ((higherDirectImagePresheafMapBaseChange_app_apply h q M V _).trans ?_)
  simp only [Iso.inv_hom_id_app_apply]

/-- **Compatibility with cohomology over affine opens.** For quasi-compact quasi-separated `f` and
`f'`, quasi-coherent `M`, an affine open `V` of `Y` and `g⁻¹ V` affine, the base change map on
sections over `V`, read through `Γ(V, R^q f_* M) = H^q(f⁻¹ V, M)` and
`Γ(g⁻¹ V, R^q f'_* g'^* M) = H^q(f'⁻¹ g⁻¹ V, g'^* M)`, is pullback on cohomology along `g'`. -/
theorem higherDirectImageBaseChangeTranspose_app_sectionsAddEquiv
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (M : X.Modules) [M.IsQuasicoherent] {V : Y.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen (g ⁻¹ᵁ V)) (c : cohomologyOn M q (f ⁻¹ᵁ V)) :
    ((higherDirectImageBaseChangeTranspose h q).app M).app V
        (f.higherDirectImageSectionsAddEquiv M q hV c) =
      f'.higherDirectImageSectionsAddEquiv _ q hV'
        (cohomologyOnRes _ q (preimage_preimage_eq_of_comp_eq h V).le
          (g'.cohomologyOnPullback M q (f ⁻¹ᵁ V) c)) := by
  rw [higherDirectImageSectionsAddEquiv_eq_cohomologyOnToHigherDirectImage,
    higherDirectImageSectionsAddEquiv_eq_cohomologyOnToHigherDirectImage,
    higherDirectImageBaseChangeTranspose_app_app_cohomologyOnToHigherDirectImage]

/-- **Sections of the base change map on pulled-back sections.** For opens `U` of `Y` and
`V ≤ g⁻¹ U` of `Y'`, the base change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` sends the pullback to
`V` of a section `s` of `R^q f_* M` over `U` to the restriction to `V` of the image of `s` under
the transposed map `R^q f_* M ⟶ g_* R^q f'_* g'^* M`. -/
lemma higherDirectImageBaseChange_app_app_pullbackSectionsLE (M : X.Modules) (U : Y.Opens)
    (V : Y'.Opens) (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ((f.higherDirectImage q).obj M, U)) :
    ((higherDirectImageBaseChange h q).app M).app V (g.pullbackSectionsLE _ U V hVU s) =
      ((f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M)).presheaf.map
        (homOfLE hVU).op (((higherDirectImageBaseChangeTranspose h q).app M).app U s) := by
  rw [pullbackSectionsLE_apply, ← homEquiv_higherDirectImageBaseChange_app,
    pullbackPushforwardAdjunction_homEquiv_app_apply]
  exact PresheafOfModules.naturality_apply ((higherDirectImageBaseChange h q).app M).val
    (homOfLE hVU).op _

/-- **Sections of the base change map that come from cohomology.** For opens `U` of `Y` and
`V ≤ g⁻¹ U` of `Y'`, the base change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` sends the pullback to
`V` of the section of `R^q f_* M` over `U` defined by a class `c ∈ H^q(f⁻¹ U, M)` to the section of
`R^q f'_* g'^* M` over `V` defined by the restriction of the pullback of `c` to
`H^q(f'⁻¹ V, g'^* M)`. -/
-- Apply before simp rewrites the section types with `Functor.comp_obj`.
@[simp↓]
lemma higherDirectImageBaseChange_app_app_pullbackSectionsLE_cohomologyOnToHigherDirectImage
    (M : X.Modules) {U : Y.Opens} {V : Y'.Opens} (hVU : V ≤ g ⁻¹ᵁ U)
    (c : cohomologyOn M q (f ⁻¹ᵁ U)) :
    ((higherDirectImageBaseChange h q).app M).app V
        (g.pullbackSectionsLE _ U V hVU (f.cohomologyOnToHigherDirectImage M q U c)) =
      f'.cohomologyOnToHigherDirectImage ((pullback g').obj M) q V
        (cohomologyOnRes _ q ((CommSq.mk h).preimage_le_preimage_of_le hVU)
          (g'.cohomologyOnPullback M q (f ⁻¹ᵁ U) c)) := by
  rw [higherDirectImageBaseChange_app_app_pullbackSectionsLE,
    higherDirectImageBaseChangeTranspose_app_app_cohomologyOnToHigherDirectImage,
    ← cohomologyOnToHigherDirectImage_cohomologyOnRes, cohomologyOnRes_comp_apply]

/-- **Sections of the base change map over affine opens.** For quasi-compact quasi-separated `f`
and `f'`, quasi-coherent `M`, affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `Y'`, the base change map
sends the pullback to `V` of the section of `R^q f_* M` over `U` defined by a class
`c ∈ H^q(f⁻¹ U, M)` to the section of `R^q f'_* g'^* M` over `V` defined by the restriction of the
pullback of `c` to `H^q(f'⁻¹ V, g'^* M)`. Unlike
`higherDirectImageBaseChangeTranspose_app_sectionsAddEquiv`, the inverse image `g⁻¹ U` need not be
affine. -/
theorem higherDirectImageBaseChange_app_app_pullbackSectionsLE_sectionsAddEquiv [QuasiCompact f]
    [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f'] (M : X.Modules) [M.IsQuasicoherent]
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (c : cohomologyOn M q (f ⁻¹ᵁ U)) :
    ((higherDirectImageBaseChange h q).app M).app V
        (g.pullbackSectionsLE _ U V hVU (f.higherDirectImageSectionsAddEquiv M q hU c)) =
      f'.higherDirectImageSectionsAddEquiv _ q hV
        (cohomologyOnRes _ q ((CommSq.mk h).preimage_le_preimage_of_le hVU)
          (g'.cohomologyOnPullback M q (f ⁻¹ᵁ U) c)) := by
  rw [higherDirectImageSectionsAddEquiv_eq_cohomologyOnToHigherDirectImage,
    higherDirectImageSectionsAddEquiv_eq_cohomologyOnToHigherDirectImage,
    higherDirectImageBaseChange_app_app_pullbackSectionsLE_cohomologyOnToHigherDirectImage]

/-- For quasi-compact quasi-separated `f'`, a module `M` with quasi-coherent pullback `g'^* M`, an
open `U` of `Y`, an affine open `V ≤ g⁻¹ U` of `Y'` and a class `c ∈ H^q(f⁻¹ U, M)`,
`Scheme.Hom.higherDirectImageSectionsLinearEquiv` sends the image under the base change map of the
pullback of the section defined by `c` to the pullback of `c` along `f'⁻¹ V ⟶ f⁻¹ U`, read in the
cohomology of the open subschemes. -/
lemma higherDirectImageSectionsLinearEquiv_higherDirectImageBaseChange_app_app
    [QuasiCompact f'] [QuasiSeparated f'] (M : X.Modules) [((pullback g').obj M).IsQuasicoherent]
    {U : Y.Opens} {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (c : cohomologyOn M q (f ⁻¹ᵁ U)) :
    let hle := (CommSq.mk h).preimage_le_preimage_of_le hVU
    f'.higherDirectImageSectionsLinearEquiv _ q hV (((higherDirectImageBaseChange h q).app M).app
        V (g.pullbackSectionsLE _ U V hVU (f.cohomologyOnToHigherDirectImage M q U c))) =
      g'.cohomologyResLETransport M q hle
        ((g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) hle).cohomologyOnPullback _ q ⊤
          ((f ⁻¹ᵁ U).cohomologyOnPullbackι M q c)) := by
  intro hle
  rw [← Scheme.Hom.cohomologyOnPullbackι_cohomologyOnRes_cohomologyOnPullback,
    higherDirectImageBaseChange_app_app_pullbackSectionsLE_cohomologyOnToHigherDirectImage,
    ← higherDirectImageSectionsAddEquiv_eq_cohomologyOnToHigherDirectImage _ _ q hV]
  exact f'.higherDirectImageSectionsLinearEquiv_higherDirectImageSectionsAddEquiv _ q hV _

end BaseChange

end TauCeti.AlgebraicGeometry

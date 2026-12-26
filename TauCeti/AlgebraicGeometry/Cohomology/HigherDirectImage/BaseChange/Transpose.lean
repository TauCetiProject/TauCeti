/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Transpose
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Bending

/-!
# Base change for the transpose of a pairing on higher direct images

Consider a commutative square of schemes

```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```

Let `E` be a finite locally free sheaf on `Y`, and let `φ : f^* E ⊗ A ⟶ L` be a pairing of sheaves
of modules on `X`. Assume that the base change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M`
(`TauCeti.AlgebraicGeometry.higherDirectImageBaseChange`) is an isomorphism for `M = A` and for
`M = (f^* E)ᵛ ⊗ L`. Then the pullback along `g` of the transpose

`R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L`

of `φ` (`AlgebraicGeometry.Scheme.Hom.higherDirectImageTranspose`) is an isomorphism if and only if
the transpose

`R^q f'_* g'^* A ⟶ (g^* E)ᵛ ⊗ R^q f'_* g'^* L`

of the pullback of `φ` to `X'` is an isomorphism. The two morphisms are not identified with each
other.

The assumption holds in particular in two cases:

* The square is cartesian, `g` is flat, `f` is quasi-compact and quasi-separated, and `A` and `L`
  are quasi-coherent. The criteria are stated separately for this case.
* `g` is the inclusion of an open subscheme `U` of `Y` and `f'` is the restriction `f ∣_ U`. Here
  `f`, `A` and `L` are arbitrary
  (`AlgebraicGeometry.Scheme.Hom.isIso_higherDirectImageBaseChange_app_morphismRestrict`). With
  `AlgebraicGeometry.Scheme.Modules.isIso_iff_of_isOpenCover`, this checks on an open cover of `Y`
  whether the transpose of `φ` is an isomorphism.

## Main results

In the namespace `CategoryTheory.CommSq`, for any commutative square as above:

* `isIso_pullback_map_higherDirectImageTranspose_iff`: the criterion for any pairing `φ`.
* `isIso_pullback_map_higherDirectImageTranspose_evaluationPairing_iff`: the criterion for the
  evaluation pairing of `t : E ⟶ f_* Q` and `μ : Q ⊗ A ⟶ L`. The pairing on `X'` is then the
  evaluation pairing of the pullbacks of `t` and `μ`.

In the namespace `CategoryTheory.IsPullback`, for a cartesian square with `g` flat and `f`
quasi-compact and quasi-separated, and for quasi-coherent sheaves `A` and `L`:

* `isIso_pullback_map_higherDirectImageTranspose_iff_of_flat`: the first criterion.
* `isIso_pullback_map_higherDirectImageTranspose_evaluationPairing_iff_of_flat`: the second.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open Functor.OplaxMonoidal

universe u

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

namespace CategoryTheory.CommSq

variable (w : CommSq g' f' f g) (E : FiniteLocallyFreeSheaf Y) {A L : X.Modules}

/-- **Base change for the transpose of a pairing.** Consider a commutative square
`g' ≫ f = f' ≫ g`. Let `E` be a finite locally free sheaf on `Y`, let `A` and `L` be sheaves of
modules on `X`, and let `φ : f^* E ⊗ A ⟶ L` be a pairing. Suppose that the base change map
`g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism for `M = A` and for `M = (f^* E)ᵛ ⊗ L`. The
pullback along `g` of the transpose `R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L` of `φ` is an isomorphism if and
only if the transpose `R^q f'_* g'^* A ⟶ (g^* E)ᵛ ⊗ R^q f'_* g'^* L` of the pairing
`f'^* g^* E ⊗ g'^* A ≅ g'^* (f^* E ⊗ A) ⟶ g'^* L` is one. -/
theorem isIso_pullback_map_higherDirectImageTranspose_iff
    (φ : ((pullback f).obj E).obj ⊗ A ⟶ L) (q : ℕ)
    [IsIso ((higherDirectImageBaseChange w.w q).app A)]
    [IsIso ((higherDirectImageBaseChange w.w q).app ((dual ((pullback f).obj E)).obj ⊗ L))] :
    IsIso ((Scheme.Modules.pullback g).map (f.higherDirectImageTranspose E φ q)) ↔
      IsIso (f'.higherDirectImageTranspose ((pullback g).obj E)
        ((((pullbackCompIsoOfCommSq w).inv.app E).hom ≫
            (pullbackCompιIso g').hom.app ((pullback f).obj E)) ▷
              (Scheme.Modules.pullback g').obj A ≫
          inv (δ (Scheme.Modules.pullback g') ((pullback f).obj E).obj A) ≫
            (Scheme.Modules.pullback g').map φ) q) := by
  let G := Scheme.Modules.pullback g'
  let : G.Monoidal := Functor.Monoidal.ofOplaxMonoidal _
  let F := (pullback f).obj E
  let := exactPairingDualObj F
  let := exactPairingDualObj ((pullback f').obj ((pullback g).obj E))
  let ψ := (tensorLeftAdjunction (dual F).obj F.obj).homEquiv A L φ
  -- Both sides say that `R^q f'_*` inverts the pullback to `X'` of the transpose `ψ` on `X`.
  trans IsIso ((f'.higherDirectImage q).map (G.map ψ))
  · have : IsIso ((higherDirectImageBaseChange w.w q).app ((tensorLeft (dual F).obj).obj L)) :=
      inferInstanceAs (IsIso ((higherDirectImageBaseChange w.w q).app ((dual F).obj ⊗ L)))
    have hbc := (higherDirectImageBaseChange w.w q).naturality ψ
    dsimp only [Functor.comp_map] at hbc
    rw [Scheme.Hom.higherDirectImageTranspose_def, Functor.map_comp, isIso_comp_right_iff,
      Functor.map_comp, Functor.map_comp, isIso_comp_right_iff,
      ← isIso_comp_right_iff _ ((higherDirectImageBaseChange w.w q).app _), hbc,
      isIso_comp_left_iff]
  · let e : ((pullback f').obj ((pullback g).obj E)).obj ≅ G.obj F.obj :=
      asIso (((pullbackCompIsoOfCommSq w).inv.app E).hom ≫
        (pullbackCompιIso g').hom.app F)
    rw [Scheme.Hom.isIso_higherDirectImageTranspose_iff]
    -- By definition of the monoidal structure on `G`, its tensorator `μ` is `inv (δ G _ _)`.
    exact G.isIso_map_map_tensorLeftAdjunction_homEquiv_iff (f'.higherDirectImage q)
      (Y := (dual F).obj) (W := (dual ((pullback f').obj ((pullback g).obj E))).obj) e φ

/-- **Base change for the transpose of a multiplication.** Consider a commutative square
`g' ≫ f = f' ≫ g`. Let `E` be a finite locally free sheaf on `Y`, let `Q`, `A` and `L` be sheaves of
modules on `X`, and let `t : E ⟶ f_* Q` and `μ : Q ⊗ A ⟶ L` be morphisms. Suppose that the base
change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism for `M = A` and for
`M = (f^* E)ᵛ ⊗ L`. The pullback along `g` of the transpose `R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L` of the
evaluation pairing `f^* E ⊗ A ⟶ L` of `t` and `μ` is an isomorphism if and only if the transpose
`R^q f'_* g'^* A ⟶ (g^* E)ᵛ ⊗ R^q f'_* g'^* L` of the evaluation pairing of
`g^* E ⟶ g^* f_* Q ⟶ f'_* g'^* Q` and `g'^* Q ⊗ g'^* A ≅ g'^* (Q ⊗ A) ⟶ g'^* L` is one. -/
theorem isIso_pullback_map_higherDirectImageTranspose_evaluationPairing_iff {Q : X.Modules}
    (t : E.obj ⟶ (Scheme.Modules.pushforward f).obj Q) (μ : Q ⊗ A ⟶ L) (q : ℕ)
    [IsIso ((higherDirectImageBaseChange w.w q).app A)]
    [IsIso ((higherDirectImageBaseChange w.w q).app ((dual ((pullback f).obj E)).obj ⊗ L))] :
    IsIso ((Scheme.Modules.pullback g).map (f.higherDirectImageTranspose E
        ((pullbackCompιIso f).hom.app E ▷ A ≫ f.evaluationPairing t μ) q)) ↔
      IsIso (f'.higherDirectImageTranspose ((pullback g).obj E)
        ((pullbackCompιIso f').hom.app ((pullback g).obj E) ▷ (Scheme.Modules.pullback g').obj A ≫
          f'.evaluationPairing
            ((pullbackCompιIso g).hom.app E ≫ (Scheme.Modules.pullback g).map t ≫
              (Scheme.Modules.pushforwardBaseChange w).app Q)
            (inv (δ (Scheme.Modules.pullback g') Q A) ≫
              (Scheme.Modules.pullback g').map μ)) q) := by
  -- The two ways to compare the pullbacks of `E` to `X'` as sheaves of modules agree.
  have hE : ((pullbackCompIsoOfCommSq w).inv.app E).hom ≫
      (pullbackCompιIso g').hom.app ((pullback f).obj E) ≫
        (Scheme.Modules.pullback g').map ((pullbackCompιIso f).hom.app E) =
      (pullbackCompιIso f').hom.app ((pullback g).obj E) ≫
        (Scheme.Modules.pullback f').map ((pullbackCompιIso g).hom.app E) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq w).inv.app E.obj := by
    simp only [pullbackCompIsoOfCommSq_inv_app_hom, pullbackCompιIso_hom_app, eqToHom_map,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc]
  have hδ : inv (δ (Scheme.Modules.pullback g') ((pullback f).obj E).obj A) ≫
      (Scheme.Modules.pullback g').map
        ((pullbackCompιIso f).hom.app E ▷ A ≫ f.evaluationPairing t μ) =
      (Scheme.Modules.pullback g').map ((pullbackCompιIso f).hom.app E) ▷ _ ≫
        inv (δ (Scheme.Modules.pullback g') _ A) ≫
          (Scheme.Modules.pullback g').map (f.evaluationPairing t μ) := by
    rw [IsIso.inv_comp_eq, δ_natural_left_assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]
  rw [w.isIso_pullback_map_higherDirectImageTranspose_iff, hδ, f'.evaluationPairing_comp,
    w.evaluationPairing_pullback_map_comp_pushforwardBaseChange]
  simp only [← comp_whiskerRight_assoc, Category.assoc]
  -- This uses `hE` up to writing `E.obj` as the image of `E` under the inclusion functor.
  exact iff_of_eq (congrArg (fun k ↦ IsIso (f'.higherDirectImageTranspose _ (k ▷ _ ≫ _) q)) hE)

end CategoryTheory.CommSq

namespace CategoryTheory.IsPullback

variable (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f] [QuasiSeparated f]
  (E : FiniteLocallyFreeSheaf Y) {A L : X.Modules} [A.IsQuasicoherent] [L.IsQuasicoherent]

/-- **Flat base change for the transpose of a pairing.** Consider a cartesian square with `g` flat
and `f` quasi-compact and quasi-separated. Let `E` be a finite locally free sheaf on `Y`, let `A`
and `L` be quasi-coherent sheaves on `X`, and let `φ : f^* E ⊗ A ⟶ L` be a pairing. The pullback
along `g` of the transpose `R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L` of `φ` is an isomorphism if and only if the
transpose `R^q f'_* g'^* A ⟶ (g^* E)ᵛ ⊗ R^q f'_* g'^* L` of the pairing
`f'^* g^* E ⊗ g'^* A ≅ g'^* (f^* E ⊗ A) ⟶ g'^* L` is one. -/
theorem isIso_pullback_map_higherDirectImageTranspose_iff_of_flat
    (φ : ((pullback f).obj E).obj ⊗ A ⟶ L) (q : ℕ) :
    IsIso ((Scheme.Modules.pullback g).map (f.higherDirectImageTranspose E φ q)) ↔
      IsIso (f'.higherDirectImageTranspose ((pullback g).obj E)
        ((((pullbackCompIsoOfCommSq H.toCommSq).inv.app E).hom ≫
            (pullbackCompιIso g').hom.app ((pullback f).obj E)) ▷
              (Scheme.Modules.pullback g').obj A ≫
          inv (δ (Scheme.Modules.pullback g') ((pullback f).obj E).obj A) ≫
            (Scheme.Modules.pullback g').map φ) q) := by
  have := H.isIso_higherDirectImageBaseChange_app q A
  have := H.isIso_higherDirectImageBaseChange_app q ((dual ((pullback f).obj E)).obj ⊗ L)
  exact H.toCommSq.isIso_pullback_map_higherDirectImageTranspose_iff E φ q

/-- **Flat base change for the transpose of a multiplication.** Consider a cartesian square with `g`
flat and `f` quasi-compact and quasi-separated. Let `E` be a finite locally free sheaf on `Y`, let
`A` and `L` be quasi-coherent sheaves on `X`, and let `t : E ⟶ f_* Q` and `μ : Q ⊗ A ⟶ L` be
morphisms, for any sheaf of modules `Q` on `X`. The pullback along `g` of the transpose
`R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L` of their evaluation pairing `f^* E ⊗ A ⟶ L` is an isomorphism if and
only if the transpose `R^q f'_* g'^* A ⟶ (g^* E)ᵛ ⊗ R^q f'_* g'^* L` of the evaluation pairing of
`g^* E ⟶ g^* f_* Q ⟶ f'_* g'^* Q` and `g'^* Q ⊗ g'^* A ≅ g'^* (Q ⊗ A) ⟶ g'^* L` is one. -/
theorem isIso_pullback_map_higherDirectImageTranspose_evaluationPairing_iff_of_flat {Q : X.Modules}
    (t : E.obj ⟶ (Scheme.Modules.pushforward f).obj Q) (μ : Q ⊗ A ⟶ L) (q : ℕ) :
    IsIso ((Scheme.Modules.pullback g).map (f.higherDirectImageTranspose E
        ((pullbackCompιIso f).hom.app E ▷ A ≫ f.evaluationPairing t μ) q)) ↔
      IsIso (f'.higherDirectImageTranspose ((pullback g).obj E)
        ((pullbackCompιIso f').hom.app ((pullback g).obj E) ▷ (Scheme.Modules.pullback g').obj A ≫
          f'.evaluationPairing
            ((pullbackCompιIso g).hom.app E ≫ (Scheme.Modules.pullback g).map t ≫
              (Scheme.Modules.pushforwardBaseChange H.toCommSq).app Q)
            (inv (δ (Scheme.Modules.pullback g') Q A) ≫
              (Scheme.Modules.pullback g').map μ)) q) := by
  have := H.isIso_higherDirectImageBaseChange_app q A
  have := H.isIso_higherDirectImageBaseChange_app q ((dual ((pullback f).obj E)).obj ⊗ L)
  exact H.toCommSq.isIso_pullback_map_higherDirectImageTranspose_evaluationPairing_iff E t μ q

end CategoryTheory.IsPullback

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Fiber
public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw.Finite

/-!
# Finite endomorphisms of abelian schemes are isogenies

A finite endomorphism `f` of an abelian scheme `A` over any base `S` is an isogeny: on each fibre
over a residue field it is a finite endomorphism of an abelian variety, hence an isogeny for
dimension reasons (`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_of_isFinite`), and
isogenies are detected on the fibres
(`TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_iff_forall_baseChange_fromSpecResidueField`).
Since `A` is proper over `S`, so is `f`, and `f` is finite as soon as some composite `f ≫ g` with
a morphism of schemes `g` is locally quasi-finite (Zariski's main theorem,
`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`).

When `A` carries an ample class with the parallelogram law, multiplication by every nonzero
integer is finite
(`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.isFinite_zpow_id_left_of_isAmple`), in
every characteristic. So every endomorphism `f` that divides a nonzero integer `n`, in the sense
that `f ≫ g = [n]` for some `g`, is an isogeny. This applies to multiplication by a nonzero
element `a` of the ring of integers of a number field acting on `A`, since `a` divides its norm.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_of_isFinite`: a finite endomorphism of an
  abelian scheme is an isogeny.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_of_locallyQuasiFinite_comp`: an endomorphism
  `f` with `f ≫ g` locally quasi-finite for some morphism of schemes `g` is an isogeny.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsogeny_of_comp_eq_mulBy`: on an abelian scheme with an
  ample class with the parallelogram law, an endomorphism dividing a nonzero integer is an
  isogeny.

## References

* B. Edixhoven, G. van der Geer, B. Moonen, *Abelian Varieties* (draft), ch. V §1.
* Adapted from `New.ThetaObject.isIsogeny_smul_id` in `src/Lib/Shimura/HeckeTower/Model.lean` of
  leanprover-community/riemann-hypothesis
  (<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0),
  where `A` is the abelian scheme of an object of a theta family over a local ring and `f` is
  multiplication by `a ∈ 𝓞_E`.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {A : AbelianScheme S}

/-- A finite endomorphism of an abelian scheme over any base is an isogeny. -/
theorem isIsogeny_of_isFinite (f : A ⟶ A) [IsFinite (toOverHom f).left] : IsIsogeny f := by
  refine (isIsogeny_iff_forall_baseChange_fromSpecResidueField f).mpr fun s ↦ ?_
  -- The fibre of `f` over `s` is a finite endomorphism of an abelian variety over `κ(s)`.
  let g := (baseChangeFunctor (S.fromSpecResidueField s)).map f
  have : IsFinite (toOverHom g).left := by
    rw [toOverHom_baseChangeFunctor_map]
    exact MorphismProperty.overPullbackMap (S.fromSpecResidueField s) (toOverHom f) ‹_›
  refine (isIsogeny_toAbelianVarietyFunctor_map_iff (k := S.residueField s) g).mp ?_
  have h : AbelianVariety.Hom.toSchemeHom
      (toAbelianVarietyFunctor (K := S.residueField s) |>.map g) = (toOverHom g).left :=
    congrArg Over.Hom.left (toOverHom_toAbelianVarietyFunctor_map (K := S.residueField s) g)
  have : IsFinite (AbelianVariety.Hom.toSchemeHom
      (toAbelianVarietyFunctor (K := S.residueField s) |>.map g)) := by
    rw [h]
    exact this
  exact AbelianVariety.isIsogeny_of_isFinite _ le_rfl

/-- An endomorphism `f` of an abelian scheme is an isogeny if `f ≫ g` is locally quasi-finite for
some morphism of schemes `g`, for instance a finite one. -/
theorem isIsogeny_of_locallyQuasiFinite_comp (f : A ⟶ A) {X : Scheme.{u}} (g : A.toScheme ⟶ X)
    [LocallyQuasiFinite ((toOverHom f).left ≫ g)] : IsIsogeny f := by
  -- `f` is proper, since `A` is proper over `S`.
  have : IsProper ((toOverHom f).left ≫ A.toOver.hom) := by
    rw [Over.w]
    infer_instance
  have : IsProper (toOverHom f).left := IsProper.of_comp _ A.toOver.hom
  have : LocallyQuasiFinite (toOverHom f).left := LocallyQuasiFinite.of_comp _ g
  have : IsFinite (toOverHom f).left := IsFinite.of_isProper_of_locallyQuasiFinite _
  exact isIsogeny_of_isFinite f

/-- On an abelian scheme carrying an ample class with the parallelogram law, an endomorphism `f`
with `f ≫ g = [n]` for some morphism `g` over the base and some integer `n ≠ 0` is an isogeny. -/
theorem isIsogeny_of_comp_eq_mulBy {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.ParallelogramLaw c) (hample : c.IsAmple) (f : A ⟶ A)
    (g : A.toOver ⟶ A.toOver) {n : ℤ} (hn : n ≠ 0) (h : toOverHom f ≫ g = A.mulBy n) :
    IsIsogeny f := by
  have : IsFinite ((toOverHom f).left ≫ g.left) := by
    rw [← Over.comp_left, h, mulBy_eq_zpow]
    exact hc.isFinite_zpow_id_left_of_isAmple hample hn
  exact isIsogeny_of_locallyQuasiFinite_comp f g.left

end TauCeti.AlgebraicGeometry.AbelianScheme

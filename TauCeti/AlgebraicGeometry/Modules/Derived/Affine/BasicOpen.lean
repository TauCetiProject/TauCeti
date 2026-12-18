/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Vanishing of `M~` on basic opens of an affine scheme

For a commutative ring `A` and an object `M` of the derived category `D(A)`, write `M~` for its
image in `D(𝒪_{Spec A})` under the functor induced by `N ↦ N~`; it is the object underlying
`(DQCoh.affineEquiv A).functor.obj M` (`DQCoh.affineEquiv_functor_obj_obj`). This file computes
when the derived restriction of `M~` to an open of `Spec A` vanishes.

* `isZero_derivedRestrict_tilde_iff`: on any open `W`, the derived restriction of `M~` is zero
  exactly when the sheaves `Hⁿ(M)~` restrict to zero on `W`. Derived restriction and `N ↦ N~` are
  exact, so they commute with cohomology, and an object of a derived category is zero exactly when
  its cohomology is.
* `isZero_derivedRestrict_tilde_basicOpen_iff`: the derived restriction of `M~` to the basic open
  `D(f)` is zero exactly when every element of every cohomology module `Hⁿ(M)` is killed by a power
  of `f`, the power depending on the element (`Module.IsTorsion'` for `Submonoid.powers f`).
* `isZero_derivedRestrict_tilde_iSup_basicOpen_iff`: for a family `f i`, the derived restriction
  of `M~` to the union of the `D(f i)` is zero exactly when every element of every `Hⁿ(M)` is
  killed by a power of each `f i`.
* `isZero_derivedRestrict_tilde_singleFunctor_basicOpen_iff`: for an `A`-module `N` placed in one
  degree, the derived restriction of `N~` to `D(f)` is zero exactly when every element of `N` is
  killed by a power of `f`.

So the objects of `D(A)` whose cohomology is power torsion for each of `f₁, …, f_r`, those on
which the shifts of the Koszul object of `f₁, …, f_r` detect vanishing
(`TauCeti.koszulDerived.isZero_of_forall_shift_hom_eq_zero`), are the objects whose image in
`D(𝒪_{Spec A})` vanishes on `D(f₁) ∪ ⋯ ∪ D(f_r)`.

## References

* [Stacks: Lemma 36.13.7](https://stacks.math.columbia.edu/tag/08EH), whose hypothesis that an
  object vanishes on `D(f)` this file translates into the derived category of `A`.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w w' w'' u

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The derived restriction of `M~` to an open `W` of `Spec A` is zero exactly when, in every
degree `n`, the sheaf `Hⁿ(M)~` restricts to zero on `W`. -/
theorem isZero_derivedRestrict_tilde_iff (W : (Spec A).Opens)
    [HasDerivedCategory.{w''} W.toScheme.Modules] (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero (W.ι.derivedRestrict.obj ((tilde.functor A).mapDerivedCategory.obj M)) ↔
      ∀ n : ℤ, IsZero ((tilde ((homologyFunctor (ModuleCat.{u} A) n).obj M)).restrict W.ι) :=
  (Functor.isZero_mapDerivedCategory_obj_iff _ _).trans <| forall_congr' fun n ↦
    ((Scheme.Modules.restrictFunctor W.ι).mapIso
      (((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso n).app M)).isZero_iff

/-- **Vanishing on a union of basic opens.** For a family `f i` of elements of `A`, the derived
restriction of `M~` to the union of the basic opens `D(f i)` is zero exactly when every element of
every cohomology module of `M` is killed by a power of each `f i`, the power depending on the
element. -/
theorem isZero_derivedRestrict_tilde_iSup_basicOpen_iff {ι : Type*} (f : ι → A)
    [HasDerivedCategory.{w''}
      (⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero ((⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).ι.derivedRestrict.obj
        ((tilde.functor A).mapDerivedCategory.obj M)) ↔
      ∀ i (n : ℤ), Module.IsTorsion' ((homologyFunctor (ModuleCat.{u} A) n).obj M)
        (Submonoid.powers (f i)) := by
  simp only [isZero_derivedRestrict_tilde_iff, isZero_tilde_restrict_iSup_basicOpen_iff]
  exact forall_comm

/-- **Vanishing on a basic open.** For `f` in `A`, the derived restriction of `M~` to the basic
open `D(f)` is zero exactly when every element of every cohomology module of `M` is killed by a
power of `f`, the power depending on the element. -/
theorem isZero_derivedRestrict_tilde_basicOpen_iff (f : A)
    [HasDerivedCategory.{w''} ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero (((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).ι.derivedRestrict.obj
        ((tilde.functor A).mapDerivedCategory.obj M)) ↔
      ∀ n : ℤ, Module.IsTorsion' ((homologyFunctor (ModuleCat.{u} A) n).obj M)
        (Submonoid.powers f) := by
  simp only [isZero_derivedRestrict_tilde_iff, isZero_tilde_restrict_basicOpen_iff]

/-- For an `A`-module `N` placed in degree `d`, the derived restriction of `N~` to the basic open
`D(f)` is zero exactly when every element of `N` is killed by a power of `f`: the cohomology of
`N` placed in degree `d` is `N` in degree `d` and zero elsewhere. -/
theorem isZero_derivedRestrict_tilde_singleFunctor_basicOpen_iff (f : A)
    [HasDerivedCategory.{w''} ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).toScheme.Modules]
    (N : ModuleCat.{u} A) (d : ℤ) :
    IsZero (((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).ι.derivedRestrict.obj
        ((tilde.functor A).mapDerivedCategory.obj ((singleFunctor _ d).obj N))) ↔
      Module.IsTorsion' N (Submonoid.powers f) := by
  rw [isZero_derivedRestrict_tilde_basicOpen_iff]
  let e := (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) d).app N
  refine ⟨fun h x ↦ ?_, fun h n x ↦ ?_⟩
  · obtain ⟨a, ha⟩ := @h d (e.inv x)
    exact ⟨a, by simpa using congr(e.hom $ha)⟩
  · obtain rfl | hn := eq_or_ne n d
    · obtain ⟨a, ha⟩ := @h (e.hom x)
      exact ⟨a, e.toLinearEquiv.injective (by simpa using ha)⟩
    · -- in degrees other than `d` the cohomology vanishes, so it is trivially torsion
      have hz : IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj ((singleFunctor _ d).obj N)) :=
        hn.lt_or_gt.elim (fun h ↦ isZero_of_isGE _ d n h) (fun h ↦ isZero_of_isLE _ d n h)
      exact ⟨1, (ModuleCat.subsingleton_of_isZero hz).elim _ _⟩

end TauCeti.AlgebraicGeometry.Coherent

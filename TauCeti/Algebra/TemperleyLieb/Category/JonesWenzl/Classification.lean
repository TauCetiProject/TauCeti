/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Semisimple
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.Generation

/-!
# The generic classification of the simple objects of the Temperley–Lieb category

Let `δ` be a loop value for which every quantum integer `[k]` with `k > 0` is invertible. For every
`a`, the Jones–Wenzl projection `f_a` cuts out an object `X_a` of the additive and idempotent
envelope `Karoubi (Mat_ (TLCat R δ))` of the Temperley–Lieb category
(`TauCeti.TLCat.genericJonesWenzl`). The object `X_0` is isomorphic to the tensor unit
(`TauCeti.TLCat.nonempty_genericJonesWenzl_zero_iso_tensorUnit`). Over a local ring, the objects
`X_0, X_1, …` form a split simple family (`TauCeti.TLCat.isSplitSimpleFamily_genericJonesWenzl`):
the endomorphisms of each are the scalars, there are no nonzero morphisms between distinct ones, and
every object of the envelope is a finite biproduct of them.

Over a field this classifies the simple objects: an object is simple exactly when it is isomorphic
to `X_a` for exactly one `a` (`TauCeti.TLCat.simple_iff_existsUnique_iso_genericJonesWenzl`). The
envelope is an abelian category, by `TauCeti.IsSplitSimpleFamily.abelian`, and it is finite
semisimple (`TauCeti.TLCat.isFiniteSemisimpleCategory_of_qInt_ne_zero`). Its Hom spaces are
finite-dimensional, by `TauCeti.IsSplitSimpleFamily.moduleFinite_hom`.

The proof decomposes the objects of the category `TLCat R δ` first: `of n` is a direct summand of a
finite biproduct of `X_0, …, X_n` by the Clebsch–Gordan rule
(`TauCeti.TLCat.additiveClosure_jonesWenzlFamily_toKaroubi_of`).

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §§2.4 and 4.
-/

public section

open CategoryTheory Idempotents Limits MonoidalCategory

namespace TauCeti.TLCat

universe u

section LocalRing

variable {R : Type u} [CommRing R] {δ : R}

/-- The objects `X_0, X_1, …` cut out by the Jones–Wenzl projections in the additive and idempotent
envelope, when `[k]` is a unit for every `k > 0`. -/
noncomputable abbrev genericJonesWenzl (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) (a : ℕ) :
    Karoubi (Mat_ (TLCat R δ)) :=
  (Karoubi.toEnvelope (TLCat R δ)).obj
    (jonesWenzlObj a fun k hk ↦ h k (Finset.mem_Icc.1 hk).1)

/-- The Jones–Wenzl object `X_0` is isomorphic to the tensor unit of the envelope. -/
theorem nonempty_genericJonesWenzl_zero_iso_tensorUnit
    (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) :
    Nonempty (genericJonesWenzl h 0 ≅ 𝟙_ (Karoubi (Mat_ (TLCat R δ)))) :=
  ⟨(Karoubi.toEnvelope (TLCat R δ)).mapIso (eqToIso (jonesWenzlObj_zero _)) ≪≫
    (Functor.Monoidal.εIso (Karoubi.toEnvelope (TLCat R δ))).symm⟩

/-- **The Jones–Wenzl objects are a split simple family** in the additive and idempotent envelope of
the Temperley–Lieb category over a local ring in which `[k]` is a unit for every `k > 0`: each has
only scalar endomorphisms, distinct ones have no nonzero morphisms between them, and every object is
a finite biproduct of them. -/
theorem isSplitSimpleFamily_genericJonesWenzl [IsLocalRing R]
    (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) :
    IsSplitSimpleFamily R (genericJonesWenzl h) := by
  refine .of_forall_prop (fun a ↦ ?_) (fun a b hab ↦ ⟨fun g g' ↦ ?_⟩) fun P _ _ hP Y ↦ ?_
  · -- `R ≃ End X_a` in `Karoubi (TLCat R δ)`, and the functor to the envelope is fully faithful.
    let e := endJonesWenzlObjEquiv (δ := δ) a fun k hk ↦ h k (Finset.mem_Icc.1 hk).1
    exact bijective_algebraMap_of_linearEquiv
      (e.trans ((Karoubi.fullyFaithfulToEnvelope _).algEquivEnd R _)).toLinearEquiv
  · exact (Karoubi.fullyFaithfulToEnvelope _).homEquiv.symm.injective <|
      (jonesWenzlObj_hom_eq_zero hab _).trans (jonesWenzlObj_hom_eq_zero hab _).symm
  · refine P.prop_of_toEnvelope (fun X ↦ ?_) Y
    refine additiveClosure_le_iff.2 ?_ _ (additiveClosure_jonesWenzlFamily_toKaroubi_of X.as
      fun k hk ↦ h k (Finset.mem_Icc.1 hk).1)
    exact P.prop_of_isLimit_fan (biproduct.isLimit _) fun c ↦ hP c

end LocalRing

section Field

variable {K : Type u} [Field K] {δ : K}

/-- **The generic Temperley–Lieb category is semisimple**: over a field in which `[k] ≠ 0` for every
`k > 0`, the additive and idempotent envelope, with the abelian structure given by the split simple
family of the Jones–Wenzl objects, is a finite semisimple category. -/
theorem isFiniteSemisimpleCategory_of_qInt_ne_zero (h : ∀ k : ℕ, 0 < k → qInt K δ k ≠ 0) :
    letI := (isSplitSimpleFamily_genericJonesWenzl fun k hk ↦ (h k hk).isUnit).abelian
    IsFiniteSemisimpleCategory (Karoubi (Mat_ (TLCat K δ))) :=
  letI := (isSplitSimpleFamily_genericJonesWenzl fun k hk ↦ (h k hk).isUnit).abelian
  (isSplitSimpleFamily_genericJonesWenzl fun k hk ↦ (h k hk).isUnit).isFiniteSemisimpleCategory

/-- **The simple objects of the generic Temperley–Lieb category are the Jones–Wenzl objects**: over
a field in which `[k] ≠ 0` for every `k > 0`, an object of the additive and idempotent envelope is
simple exactly when it is isomorphic to `X_a` for exactly one `a`. -/
theorem simple_iff_existsUnique_iso_genericJonesWenzl (h : ∀ k : ℕ, 0 < k → qInt K δ k ≠ 0)
    (Y : Karoubi (Mat_ (TLCat K δ))) :
    Simple Y ↔ ∃! a, Nonempty (genericJonesWenzl (fun k hk ↦ (h k hk).isUnit) a ≅ Y) :=
  (isSplitSimpleFamily_genericJonesWenzl fun k hk ↦ (h k hk).isUnit).simple_iff_existsUnique_iso Y

end Field

end TauCeti.TLCat

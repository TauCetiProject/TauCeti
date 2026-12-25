/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.FinitePresentation
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate

import TauCeti.RingTheory.Frobenius.QuasiInverse

/-!
# Factoring Frobenius through finitely presented `p`-radical morphisms of affine schemes

Let `f : A →+* B` be a finitely presented `p`-radical map of rings of characteristic `p`, so that
`Spec f : Spec B ⟶ Spec A` is a finite, finitely presented universal homeomorphism. Then some
iterate `F^N` of the absolute Frobenius factors through `Spec f` on both sides: there is
`g : Spec A ⟶ Spec B` with `Spec f ≫ g = F^N` on `Spec B` and `g ≫ Spec f = F^N` on `Spec A`.
Consequently every functor on schemes that inverts the absolute Frobenius inverts `Spec f`.

The proof is `Spec` of the ring-level Frobenius quasi-inverse
`RingHom.exists_comp_eq_iterateFrobenius_of_finitePresentation`.

## Main results

* `AlgebraicGeometry.Scheme.exists_SpecMap_comp_eq_iterateFrobenius`: Frobenius factors through
  `Spec f` on both sides for a finitely presented `p`-radical ring map `f`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), proof of Proposition 11.41.
* [Stacks Project, Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), Lemma 29.47.9.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]

/-- **Frobenius factors through finitely presented `p`-radical morphisms of affine schemes.** If
`f : A →+* B` is a finitely presented `p`-radical map of rings of characteristic `p`, there are
`N` and `g : Spec A ⟶ Spec B` such that `Spec f ≫ g` and `g ≫ Spec f` are the `N`-fold absolute
Frobenius of `Spec B` and of `Spec A`. -/
theorem exists_SpecMap_comp_eq_iterateFrobenius {A B : Type u} [CommRing A] [CommRing B]
    [CharP A p] [CharP B p] (f : A →+* B) [IsPRadical f p] (hf : f.FinitePresentation) :
    ∃ (N : ℕ) (g : Spec (.of A) ⟶ Spec (.of B)),
      Spec.map (CommRingCat.ofHom f) ≫ g =
          (Spec (.of B)).iterateFrobenius p (natCast_spec_eq_zero _) N ∧
        g ≫ Spec.map (CommRingCat.ofHom f) =
          (Spec (.of A)).iterateFrobenius p (natCast_spec_eq_zero _) N := by
  obtain ⟨N, g, hgf, hfg⟩ := f.exists_comp_eq_iterateFrobenius_of_finitePresentation p hf
  refine ⟨N, Spec.map (CommRingCat.ofHom g), ?_, ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hfg, Spec_map_iterateFrobenius]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hgf, Spec_map_iterateFrobenius]

end AlgebraicGeometry.Scheme

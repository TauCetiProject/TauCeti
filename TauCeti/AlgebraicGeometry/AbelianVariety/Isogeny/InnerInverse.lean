/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility

/-!
# Inner inverses up to isogeny of homomorphisms of abelian varieties

Every homomorphism `f : A ⟶ B` of abelian varieties over a field has an inner inverse up to isogeny:
there are `g : B ⟶ A` and `n ≠ 0` with `f ∘ g ∘ f = n f`. This is what makes the endomorphism
algebra of an abelian variety semisimple. To construct `g`, factor `f` through its image `I`. By
Poincaré reducibility the surjection `A ⟶ I` has a section up to isogeny and the inclusion `I ⟶ B`
has a retraction up to isogeny, and `g` is their composition.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_comp_eq_zpow`: every homomorphism has an
  inner inverse up to isogeny.

## References

* D. Mumford, *Abelian Varieties*, §19, Theorem 1 and its corollaries.
* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §10, Proposition 10.1.
-/

public section

open CategoryTheory

open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **Homomorphisms of abelian varieties are von Neumann regular up to isogeny.** For every
homomorphism `f : A ⟶ B` of abelian varieties over a field there is a homomorphism `g : B ⟶ A` such
that `f ∘ g ∘ f = n f` for an integer `n ≠ 0`. In this multiplicative notation `n f` is `f ^ n`. -/
theorem exists_comp_comp_eq_zpow (f : A ⟶ B) :
    ∃ (g : B ⟶ A) (n : ℤ), n ≠ 0 ∧ f ≫ g ≫ f = f ^ n := by
  -- Combine a section of `A ⟶ image f` with a retraction of `image f ⟶ B`.
  obtain ⟨s, m, hm, hs⟩ := exists_comp_eq_mulBy_of_surjective (toImage f)
  obtain ⟨r, n, hn, hr⟩ := exists_comp_eq_mulBy_of_isFinite (imageι f) inferInstance
  refine ⟨r ≫ s, n * m, mul_ne_zero hn hm, ?_⟩
  calc f ≫ (r ≫ s) ≫ f = toImage f ≫ (imageι f ≫ r) ≫ (s ≫ toImage f) ≫ imageι f := by simp
    _ = f ^ (n * m) := by simp [hr, hs, mulBy_eq_zpow, zpow_mul]

end TauCeti.AlgebraicGeometry.AbelianVariety

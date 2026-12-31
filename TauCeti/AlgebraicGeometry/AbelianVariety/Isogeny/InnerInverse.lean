/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility

/-!
# Inner inverses up to isogeny of homomorphisms of abelian varieties

Every homomorphism `f : A ⟶ B` of abelian varieties over a field has an inner inverse up to isogeny:
there are `g : B ⟶ A` and `n ≠ 0` with `f ∘ g ∘ f = n f`. This is what makes the endomorphism
algebra of an abelian variety semisimple. To construct `g`, factor `f` through its image `I`. By
Poincaré reducibility the surjection `A ⟶ I` has a section up to isogeny and the inclusion `I ⟶ B`
has a retraction up to isogeny, and `g` is their composition.

As inner inverses are defined over the ground field, factorizations of homomorphisms descend, up to
multiples, along every extension of fields.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_comp_eq_zpow`: every homomorphism has an
  inner inverse up to isogeny.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_comp_eq_pow_of_baseChange_comp_comp_eq`:
  if a homomorphism over `K` factors as `i ≫ r ≫ p` over an extension field, with `i` and `p`
  defined over `K`, then so does a positive multiple of it over `K`.

## References

* D. Mumford, *Abelian Varieties*, §19, Theorem 1 and its corollaries.
* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §10, Proposition 10.1.
-/

public section

open CategoryTheory AlgebraicGeometry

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

/-- Let `L / K` be any field extension, and let `i : C ⟶ A`, `p : B ⟶ D` and `g : C ⟶ D` be
homomorphisms of abelian varieties over `K`. If `g` is of the form `i ≫ r ≫ p` for a homomorphism
`r : A_L ⟶ B_L` over `L`, then a positive multiple of `g`, in this multiplicative notation a power
`g ^ n` with `n ≠ 0`, is of the form `i ≫ r₀ ≫ p` for a homomorphism `r₀ : A ⟶ B` over `K`.

If `L / K` is algebraic, `exists_forall_comp_eq_pow_of_baseChange` gives an `r₀` which works for all
equations `i ≫ r = g` and `r ≫ p = g` satisfied by a given `r`. -/
theorem exists_comp_comp_eq_pow_of_baseChange_comp_comp_eq {C D : AbelianVariety K}
    {L : Type u} [Field L] [Algebra K L] {i : C ⟶ A} {p : B ⟶ D} {g : C ⟶ D}
    {r : A.baseChange L ⟶ B.baseChange L}
    (hr : Hom.baseChange i L ≫ r ≫ Hom.baseChange p L = Hom.baseChange g L) :
    ∃ (r₀ : A ⟶ B) (n : ℕ), n ≠ 0 ∧ i ≫ r₀ ≫ p = g ^ n := by
  -- Sandwich `g` between inner inverses up to isogeny of `i` and `p`, which are defined over `K`.
  obtain ⟨i', m, hm, hi⟩ := exists_comp_comp_eq_zpow i
  obtain ⟨p', n, hn, hp⟩ := exists_comp_comp_eq_zpow p
  have h : i ≫ (i' ≫ g ≫ p') ≫ p = g ^ (m * n) := by
    refine Hom.baseChange_injective _ _ L ?_
    have hi := congrArg (Hom.baseChange · L) hi
    have hp := congrArg (Hom.baseChange · L) hp
    simp only [Hom.baseChange_comp, Hom.baseChange_zpow] at hi hp ⊢
    rw [← hr]
    calc _ = (Hom.baseChange i L ≫ Hom.baseChange i' L ≫ Hom.baseChange i L) ≫ r ≫
          (Hom.baseChange p L ≫ Hom.baseChange p' L ≫ Hom.baseChange p L) := by
          simp only [Category.assoc]
      _ = _ := by simp [hi, hp, Hom.comp_zpow, Hom.zpow_comp, zpow_mul]
  -- Change the sign of `i' ≫ g ≫ p'` if `m * n` is negative.
  refine ⟨(i' ≫ g ≫ p') ^ (m * n).sign, (m * n).natAbs, by simp [hm, hn], ?_⟩
  rw [Hom.zpow_comp, Hom.comp_zpow, h, ← zpow_mul, Int.mul_sign_self, zpow_natCast]

end TauCeti.AlgebraicGeometry.AbelianVariety

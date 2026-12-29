/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse

/-!
# Integral quasi-inverses of isogenies of abelian schemes over a field

An isogeny `f : A ⟶ B` of abelian schemes over `Spec K`, for a field `K`, admits a homomorphism
`g : B ⟶ A` such that both composites of `f` and `g` are multiplication by the degree of `f`. This
is the statement for abelian varieties
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.exists_comp_eq_mulBy_deg`), carried along the
equivalence between abelian schemes over `Spec K` and abelian varieties over `K`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.exists_toOverHom_comp_eq_mulBy_deg`: the
  quasi-inverse of an isogeny.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 8.6 and §10.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {K : Type u} [Field K] {A B : AbelianScheme (Spec (.of K))}

/-- An isogeny of abelian schemes over a field admits a homomorphism in the reverse direction whose
two composites with the isogeny are multiplication by its degree. -/
theorem IsIsogeny.exists_toOverHom_comp_eq_mulBy_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ g : B ⟶ A,
      toOverHom (f ≫ g) = A.mulBy (AbelianVariety.deg (toAbelianVarietyHom f)) ∧
      toOverHom (g ≫ f) = B.mulBy (AbelianVariety.deg (toAbelianVarietyHom f)) := by
  obtain ⟨g', h₁, h₂⟩ :=
    ((isIsogeny_toAbelianVarietyHom_iff f).2 hf).exists_comp_eq_mulBy_deg
  have : (toAbelianVarietyFunctor (K := K)).IsEquivalence := by
    rw [← fieldEquivalence_functor]
    infer_instance
  obtain ⟨g, hg⟩ := (toAbelianVarietyFunctor (K := K)).map_surjective g'
  obtain rfl : toAbelianVarietyHom g = g' := (toAbelianVarietyFunctor_map g).symm.trans hg
  have key {C : AbelianScheme (Spec (.of K))} {n : ℤ} {u : C ⟶ C}
      (hu : toAbelianVarietyHom u = AbelianVariety.mulBy C.toAbelianVariety n) :
      toOverHom u = C.mulBy n :=
    -- Applied as terms: `C.toAbelianVariety.toOver` is `C.toOver` only after unfolding.
    (toOverHom_toAbelianVarietyHom u).symm.trans <|
      (congrArg AbelianVariety.Hom.toOverHom hu).trans (toOverHom_mulBy_toAbelianVariety C n)
  exact ⟨g, key ((toAbelianVarietyHom_comp _ _).trans h₁),
    key ((toAbelianVarietyHom_comp _ _).trans h₂)⟩

end TauCeti.AlgebraicGeometry.AbelianScheme

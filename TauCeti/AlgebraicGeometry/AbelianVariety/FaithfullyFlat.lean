/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced

/-!
# Surjective homomorphisms of abelian varieties are faithfully flat

Every surjective homomorphism `f : A ⟶ B` of abelian varieties over a field `K` is faithfully
flat, with no hypothesis on the dimensions of `A` and `B`
(`TauCeti.AlgebraicGeometry.AbelianVariety.flat_of_surjective`). This is the case of group
schemes of finite type with geometrically reduced target,
`TauCeti.GroupScheme.flat_of_surjective`: the homomorphism is proper, hence of finite type,
and the target is smooth, hence geometrically reduced. Conversely, a flat homomorphism of abelian
varieties is open and closed, hence surjective
(`TauCeti.AlgebraicGeometry.AbelianVariety.surjective_of_flat`). So an étale homomorphism, which is
also finite, is an isogeny (`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_of_etale`).

In particular an isogeny of abelian varieties, defined as a finite surjective homomorphism, is
flat (`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.flat`). So over a field the definition
of `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny`, finite and surjective, agrees with the
definition `TauCeti.GroupScheme.IsIsogeny` of isogenies of group schemes over an arbitrary base,
finite, flat and surjective
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_groupScheme_isIsogeny`).

## Main results

In the namespace `TauCeti.AlgebraicGeometry.AbelianVariety`:

* `flat_of_surjective`: a surjective homomorphism of abelian varieties is flat, hence
  faithfully flat.
* `surjective_of_flat`: a flat homomorphism of abelian varieties is surjective.
* `isIsogeny_of_etale`: an étale homomorphism of abelian varieties is an isogeny.
* `IsIsogeny.flat`: an isogeny of abelian varieties is flat.
* `isIsogeny_iff_groupScheme_isIsogeny`: a homomorphism of abelian varieties is an isogeny
  exactly when the underlying homomorphism of group schemes over `Spec K` is a group-scheme
  isogeny.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik (3)
  22, Springer, 1990, Chapter I, §1, p. 5, for isogenies of abelian schemes.
* The Stacks Project, Tag 0529, generic flatness over a reduced locally Noetherian base.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **Surjective homomorphisms of abelian varieties are flat.** -/
theorem flat_of_surjective (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)] :
    Flat (Hom.toSchemeHom f) := by
  exact GroupScheme.flat_of_surjective (Hom.toOverHom f)

/-- **Flat homomorphisms of abelian varieties are surjective**: the image is open, closed and
nonempty, and the target is connected. -/
theorem surjective_of_flat (f : A ⟶ B) [Flat (Hom.toSchemeHom f)] :
    Surjective (Hom.toSchemeHom f) := by
  exact ⟨Set.range_eq_univ.1 <| IsClopen.eq_univ
    ⟨(Hom.toSchemeHom f).isClosedMap.isClosed_range, (Hom.toSchemeHom f).isOpenMap.isOpen_range⟩
    (Set.range_nonempty _)⟩

/-- **An étale homomorphism of abelian varieties is an isogeny.** Neither finiteness nor
surjectivity has to be assumed. -/
theorem isIsogeny_of_etale (f : A ⟶ B) [Etale (Hom.toSchemeHom f)] : IsIsogeny f :=
  -- `f` is proper and quasi-finite, so finite, and it is flat, so surjective
  (isIsogeny_iff f).2 ⟨.of_isProper_of_locallyQuasiFinite _, surjective_of_flat f⟩

/-- An isogeny of abelian varieties is flat: it is a surjective homomorphism. -/
theorem IsIsogeny.flat {f : A ⟶ B} (hf : IsIsogeny f) : Flat (Hom.toSchemeHom f) :=
  have := hf.surjective
  flat_of_surjective f

/-- **Isogenies of abelian varieties are group-scheme isogenies.** A homomorphism of abelian
varieties is an isogeny, finite and surjective, exactly when the underlying homomorphism of group
schemes over `Spec K` is finite, flat and surjective. -/
theorem isIsogeny_iff_groupScheme_isIsogeny (f : A ⟶ B) :
    IsIsogeny f ↔ GroupScheme.IsIsogeny ((CommGrp.forget₂Grp _).map f.hom) := by
  rw [GroupScheme.isIsogeny_iff, isIsogeny_iff, ← toOverHom_eq_forget₂Grp_map]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, IsIsogeny.flat ((isIsogeny_iff f).mpr ⟨h₁, h₂⟩), h₂⟩,
    fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩⟩

end TauCeti.AlgebraicGeometry.AbelianVariety

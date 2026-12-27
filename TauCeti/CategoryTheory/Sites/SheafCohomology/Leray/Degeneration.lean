/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.SpectralSequence

/-!
# Degeneration of the Leray spectral sequence

Let `pf : Sheaf K Ab ⥤ Sheaf J Ab` be an additive functor between categories of abelian sheaves
on sites `(D, K)` and `(C, J)`, for instance the pushforward `f_*` of a morphism of sites. The
Leray spectral sequence `E₂^{p,q} = Hᵖ(C, Rᵠ f_* F)` of an abelian sheaf `F`
(`CategoryTheory.Functor.leraySpectralSequence`) is first quadrant, and its term `E₂^{p,q}`
vanishes as soon as the cohomology group `Hᵖ(C, Rᵠ f_* F)` does
(`CategoryTheory.Functor.isZero_leraySpectralSequence_page_two_X`), in particular as soon as the
higher direct image `Rᵠ f_* F` does
(`CategoryTheory.Functor.isZero_rightDerivedSpectralSequence_page_two_X`, for any right derived
spectral sequence).

So the vanishing of higher direct images makes the spectral sequence collapse onto its bottom row
`E₂^{p,0} = Hᵖ(C, R⁰ f_* F)`. These are the instances, for `H` hypercohomology, of the collapse of
any first-quadrant right derived spectral sequence:

* if `Rᵠ f_* F = 0` for all `q > 0`, it degenerates at `E₂`
  (`CategoryTheory.Functor.leraySpectralSequence_degeneratesAt_two`);
* in total degree `n`, the bottom edge morphism `E₂^{n,0} ↠ E_∞^{n,0} ↪ Hⁿ` from the bottom row to
  the abutment consists of two isomorphisms when `Rᵠ f_* F = 0` for `0 < q ≤ n`: no differential
  reaches `E₂^{n,0}`
  (`CategoryTheory.Functor.isIso_leraySpectralObject_spectralSequencePageXToEInfty`, which only
  needs `0 < q < n`), and every other graded piece of the abutment in degree `n` vanishes
  (`CategoryTheory.Functor.isIso_leraySpectralObject_EInftyToAbutment`).

When `f_*` has an exact left adjoint `f⁻¹` and the constant sheaves satisfy `ℤ ≅ f⁻¹ ℤ`, as for a
morphism of sites, the abutment is identified with `Hⁿ(D, F)`
(`CategoryTheory.Functor.leraySpectralObjectCohomologyAbutmentIso`), and through this and
`E₂^{n,0} ≅ Hⁿ(C, f_* F)` the bottom edge morphism is the edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` of
`CategoryTheory.Sheaf.H.lerayEdge` (`CategoryTheory.Sheaf.H.ofHom_lerayEdge`). The isomorphisms of
this file are the spectral-sequence form of Leray's acyclicity theorem, which
`CategoryTheory.Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived` proves by dimension shifting;
here no adjoint is needed.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732), for the
  Leray spectral sequence, and Lemma 21.14.6 (Tag 0733), for its degeneration when the higher
  direct images vanish.
-/

public section

open CategoryTheory Limits Abelian.SpectralObject

namespace CategoryTheory.Functor

universe v w

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}]
  [HasSheafify K AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]

variable (pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}) [pf.Additive]

/-- **`E₂^{p,q}` vanishes with `Hᵖ(C, Rᵠ f_* F)`.** The term `E₂^{p,q}` of the Leray spectral
sequence vanishes when the sheaf cohomology group `Hᵖ(C, Rᵠ f_* F)` does. -/
lemma isZero_leraySpectralSequence_page_two_X [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
    (F : Sheaf K AddCommGrpCat.{v}) (p q : ℕ)
    (h : IsZero ((Sheaf.functorH J p).obj ((pf.rightDerived q).obj F))) :
    IsZero (((leraySpectralSequence pf F).page 2).X (p, q)) :=
  h.of_iso (pf.leraySpectralSequenceSecondPageXIso F p q)

/-- **Degeneration of the Leray spectral sequence.** If the higher direct images `Rᵠ f_* F`
vanish for all `q > 0`, the Leray spectral sequence of `F` degenerates at `E₂`: it is concentrated
on the bottom row, and all its differentials from the page `2` on vanish. -/
theorem leraySpectralSequence_degeneratesAt_two (F : Sheaf K AddCommGrpCat.{v})
    (hF : ∀ q : ℕ, 0 < q → IsZero ((pf.rightDerived q).obj F)) :
    (leraySpectralSequence pf F).DegeneratesAt 2 :=
  pf.rightDerivedSpectralSequence_degeneratesAt_two _ F hF

/-- **No differential reaches `E₂^{n,0}`.** If the higher direct images `Rᵠ f_* F` vanish for
`0 < q < n`, the epimorphism `E₂^{n,0} ↠ E_∞^{n,0}` of the Leray spectral sequence is an
isomorphism. -/
theorem isIso_leraySpectralObject_spectralSequencePageXToEInfty (F : Sheaf K AddCommGrpCat.{v})
    (n : ℕ) (hF : ∀ q : ℕ, 0 < q → q < n → IsZero ((pf.rightDerived q).obj F)) :
    IsIso ((pf.leraySpectralObject F).spectralSequencePageXToEInfty 2 le_rfl ((n : ℤ), 0) n
      (add_zero _).symm ((pf.leraySpectralObject F).isZero₁_of_isFirstQuadrant _ _ _
        (by simp) _)) :=
  pf.isIso_rightDerivedSpectralObject_spectralSequencePageXToEInfty _ F n hF

/-- **`E_∞^{n,0}` is the whole abutment.** If the higher direct images `Rᵠ f_* F` vanish for
`0 < q ≤ n`, the edge map `E_∞^{n,0} ↪ Hⁿ` from the bottom row of the Leray spectral sequence into
its abutment is an isomorphism. -/
theorem isIso_leraySpectralObject_EInftyToAbutment (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ)
    (hF : ∀ q : ℕ, 0 < q → q ≤ n → IsZero ((pf.rightDerived q).obj F)) :
    IsIso ((pf.leraySpectralObject F).EInftyToAbutment 0 n
      ((pf.leraySpectralObject F).isZero_abutmentFiltration
        ((pf.leraySpectralObject F).isZero₁_of_isFirstQuadrant _ _ _ le_rfl _))) :=
  pf.isIso_rightDerivedSpectralObject_EInftyToAbutment _ F n hF

end CategoryTheory.Functor

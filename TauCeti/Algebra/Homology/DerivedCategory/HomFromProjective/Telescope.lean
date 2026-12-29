/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.SmulSequence.Telescope
public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Morphisms from a sequential colimit of copies of the ring

Let `a` be a sequence of elements of a commutative ring `A`, and let `L` be the colimit of the
sequence `A →a₀ A →a₁ A → ⋯` whose `k`-th transition is multiplication by `aₖ`. When `a` is cofinal
in a multiplicative set `S`, this colimit is the localization `S⁻¹A`
(`LinearMap.localizationSequentialCoconeIsColimit`). For an object `M` of `D(A)`, with no
boundedness assumption, `RHom_A(L, M) = 0` if and only if the telescope map
`(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of `a` is bijective on every cohomology module `Hⁿ(M)`
(`TauCeti.forall_singleFunctor_hom_eq_zero_iff_bijective_seqTelescope`). For the constant sequence
`a = f`, with `L = A[1/f]`, this is the cohomological criterion for derived `f`-completeness
(Stacks, Tag 091P; see Tag 091U for completeness with respect to an ideal).

## Implementation notes

The telescope sequence `0 → ⨁ₖ A → ⨁ₖ A → L → 0` (`ModuleCat.shortExact_telescopeShortComplex`)
is a resolution of `L` by free modules of length one, so the criterion of
`CategoryTheory.ShortComplex.ShortExact.forall_singleFunctor_hom_eq_zero_iff` applies, and
`ModuleCat.bijective_telescopeShortComplex_f_comp_iff` identifies its condition with the
bijectivity of the telescope map.

## References

* [Stacks Project, Section 15.94, Tag 091N](https://stacks.math.columbia.edu/tag/091N),
  Lemma 15.94.1 (Tag 091P) and Lemma 15.94.6(2) (Tag 091U).
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, proof of
  Lemma B.2, for the case of the localization of `ℤ[q]` at all `q ^ m - 1`.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- **Morphisms from a sequential colimit of copies of the ring.** Let `c` be a colimit cocone over
the sequence `A →a₀ A →a₁ A → ⋯` of multiplications by the terms of `a`, for instance the
localization at a multiplicative set in which `a` is cofinal. For every object `M` of `D(A)`, with
no boundedness assumption, every map from `c.pt` placed in degree zero to every shift of `M`
vanishes, that is `RHom_A(c.pt, M) = 0`, if and only if the telescope map
`(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` is bijective on every cohomology module `Hⁿ(M)`. -/
theorem forall_singleFunctor_hom_eq_zero_iff_bijective_seqTelescope (a : ℕ → A)
    {c : Cocone ((ModuleCat.of A A).smulSequence a)} (hc : IsColimit c)
    (M : DerivedCategory (ModuleCat.{u} A)) :
    (∀ (n : ℤ) (φ : (singleFunctor (ModuleCat.{u} A) 0).obj c.pt ⟶ M⟦n⟧), φ = 0) ↔
      ∀ n : ℤ,
        Function.Bijective (seqTelescope ((homologyFunctor (ModuleCat.{u} A) n).obj M) a) := by
  let F := (ModuleCat.of A A).smulSequence a
  -- The telescope sequence `0 → ⨁ₖ A → ⨁ₖ A → c.pt → 0` is a free resolution of `c.pt`.
  have : ∀ n, Module.Projective A (F.obj n) := fun _ ↦ inferInstanceAs (Module.Projective A A)
  have : Projective (ModuleCat.telescopeShortComplex F c).X₁ := by
    rw [ModuleCat.telescopeShortComplex_X₁]
    exact ModuleCat.projective_of_categoryTheory_projective _
  have : Projective (ModuleCat.telescopeShortComplex F c).X₂ := by
    rw [ModuleCat.telescopeShortComplex_X₂]
    exact ModuleCat.projective_of_categoryTheory_projective _
  have h :=
    (ModuleCat.shortExact_telescopeShortComplex F hc).forall_singleFunctor_hom_eq_zero_iff M
  rw [ModuleCat.telescopeShortComplex_X₃] at h
  exact h.trans (forall_congr' fun n ↦ ModuleCat.bijective_telescopeShortComplex_f_comp_iff a c _)

end TauCeti

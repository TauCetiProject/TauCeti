/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Basic
public import TauCeti.Algebra.Homology.Split

/-!
# Contracting a split cochain complex onto its homology

Let `K` be a cochain complex, indexed by `ℤ`, in an abelian category.  Write `Zᵢ` for its cycles,
`Hᵢ` for its homology and `Bᵢ = ker (Zᵢ ⟶ Hᵢ)` for its boundaries.  Suppose that the inclusion
`Zᵢ ⟶ Kᵢ` of the cycles is a split monomorphism and the projection `Zᵢ ⟶ Hᵢ` onto the homology
is a split epimorphism in every degree.  Then `K` has a special contraction
(`TauCeti.SpecialContraction`) onto the complex `K.homologyComplex` of its homology objects with
zero differentials (`CochainComplex.homologyContraction`).  Its inclusion is
`HomologicalComplex.fromHomologyComplex`, which induces the identity on homology, and its
projection is `HomologicalComplex.toHomologyComplex`.

Since `Kᵢ ⟶ Bᵢ₊₁` is the cokernel of `Zᵢ ⟶ Kᵢ`, the cycles split off when the boundaries are
projective, and the homology splits off the cycles when it is projective.  So a cochain complex
whose homology objects and boundaries are projective contracts onto its homology
(`CochainComplex.nonempty_specialContraction_homologyComplex_of_projective`).  Projectivity of
the terms is not a separate hypothesis: it follows, since `Kᵢ ≅ Bᵢ ⊕ Hᵢ ⊕ Bᵢ₊₁`.  The complex
need not be bounded, and `CochainComplex.homologyContraction` itself, which assumes only the
splittings, applies to complexes whose terms are not projective.  An additive functor, such as
the base change `ModuleCat.extendScalars` along a ring homomorphism, preserves such a contraction
(`TauCeti.SpecialContraction.map`).

Neither projectivity hypothesis can be dropped.  Over `ℤ`, the complex `ℤ ⟶ ℤ` given by
multiplication by `2` has homology `ℤ ⧸ 2` in one degree, which admits no nonzero map to `ℤ`, so it
is not a retract of the complex.  The complex `⊕_{q ∈ ℚ} ℤ ⟶ ℚ` sending `e_q` to `q` is surjective
with free kernel, so its homology is projective, while its boundaries `ℚ` are not projective.  A
contraction would give a homotopy `h : ℚ ⟶ ⊕_{q ∈ ℚ} ℤ` with `d h = 1`, making `ℚ` a direct
summand of a free module.

The contraction is obtained from the homotopy equivalence
`HomologicalComplex.homotopyEquivHomologyComplex` with `TauCeti.Contraction.ofHomotopyEquiv`, and
the side conditions are arranged by `TauCeti.Contraction.normalize`, which keeps the inclusion and
the projection.

## Main definitions

* `CochainComplex.homologyContraction`: the special contraction of a split cochain complex onto
  its homology.

## Main results

* `CochainComplex.homologyContraction_incl` and `CochainComplex.homologyContraction_proj`: its
  inclusion and projection.
* `CochainComplex.nonempty_specialContraction_homologyComplex_of_projective`: a cochain complex
  with projective homology and boundaries contracts onto its homology.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 1.4 (split complexes).
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Section 5.5.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

section Split

variable [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]

/-- A cochain complex whose cycles split off its terms and whose homology splits off its cycles
contracts onto the complex of its homology objects with zero differentials.  The inclusion is
`HomologicalComplex.fromHomologyComplex` and the projection is
`HomologicalComplex.toHomologyComplex`; both depend on the chosen splittings. -/
def homologyContraction : TauCeti.SpecialContraction K K.homologyComplex :=
  (TauCeti.Contraction.ofHomotopyEquiv K.homotopyEquivHomologyComplex (by simp)).normalize

/-- The inclusion of the contraction onto the homology is the inclusion of the complex of homology
objects. -/
@[simp]
lemma homologyContraction_incl : K.homologyContraction.incl = K.fromHomologyComplex := by
  simp [homologyContraction]

/-- The projection of the contraction onto the homology is the projection onto the complex of
homology objects. -/
@[simp]
lemma homologyContraction_proj : K.homologyContraction.proj = K.toHomologyComplex := by
  simp [homologyContraction]

end Split

/-- A cochain complex in an abelian category whose homology objects `Hᵢ` and boundaries
`Bᵢ = ker (Zᵢ ⟶ Hᵢ)` are projective contracts onto the complex of its homology objects with zero
differentials.  The terms are then automatically projective, and the complex need not be
bounded. -/
theorem nonempty_specialContraction_homologyComplex_of_projective
    [∀ i, Projective (K.homology i)] [∀ i, Projective (kernel (K.homologyπ i))] :
    Nonempty (TauCeti.SpecialContraction K K.homologyComplex) :=
  have (i : ℤ) : IsSplitMono (K.iCycles i) :=
    K.isSplitMono_iCycles_of_projective_kernel_homologyπ (j := i + 1) rfl
  ⟨K.homologyContraction⟩

end CochainComplex

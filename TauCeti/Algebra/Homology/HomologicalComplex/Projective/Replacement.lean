/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.Algebra.Homology.HomologicalComplex.Replacement
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective replacements of complexes

In an abelian category with enough projectives, every complex whose terms have projective dimension
`< d` receives a quasi-isomorphism from a complex with projective terms
(`HomologicalComplex.exists_quasiIso_of_hasProjectiveDimensionLT`). This is the replacement by
syzygies `HomologicalComplex.exists_quasiIso_of_syzygies` for the classes of objects of projective
dimension `≤ n`. The complexes may have any shape in which every index is both the source and the
target of a relation, so they may be unbounded in both directions or cyclic; no bound on the complex
itself is needed.

## Main results

* `HomologicalComplex.exists_quasiIso_of_hasProjectiveDimensionLT`: complexes with terms of
  bounded projective dimension have projective replacements.

## References

* T. Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters **25**
  (2018), 199–236, Section 3.
-/

public section

universe v u

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- In an abelian category with enough projectives, a complex whose terms all have projective
dimension `< d` receives a quasi-isomorphism from a complex with projective terms. Every index of
the shape must be both the source and the target of a relation. -/
theorem exists_quasiIso_of_hasProjectiveDimensionLT [EnoughProjectives C]
    (hc : ∀ i, ∃ j, c.Rel i j) (hc' : ∀ j, ∃ i, c.Rel i j) (X : HomologicalComplex C c) (d : ℕ)
    (hd : ∀ i, HasProjectiveDimensionLT (X.X i) d) :
    ∃ (P : HomologicalComplex C c) (_ : ∀ i, Projective (P.X i)) (π : P ⟶ X), QuasiIso π := by
  let D (n : ℕ) : ObjectProperty C := fun Y ↦ HasProjectiveDimensionLT Y (n + 1)
  have hD : D 0 = isProjective C := by
    ext Y
    exact projective_iff_hasProjectiveDimensionLT_one.symm
  have : (D 0).IsClosedUnderIsomorphisms := hD ▸ inferInstance
  have : (D 0).IsClosedUnderBinaryProducts := hD ▸ inferInstance
  have : (D 0).ContainsZero := hD ▸ inferInstance
  obtain ⟨P, π, hP, hπ, -⟩ := X.exists_quasiIso_of_syzygies hc hc' D
    (fun n Y _ ↦ ⟨_, Projective.π Y, hD ▸ Projective.projective_over Y, inferInstance⟩)
    (fun n S hS h₂ h₃ ↦
      -- by definition of `D`, the hypothesis `h₂` bounds the projective dimension of `S.X₂`
      have : HasProjectiveDimensionLT S.X₂ 1 := h₂
      hS.hasProjectiveDimensionLT_X₁ (n + 1) (hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by lia))
        h₃) d
    fun i ↦ hasProjectiveDimensionLT_of_ge _ d (d + 1) (by lia)
  exact ⟨P, fun i ↦ hD.le _ (hP i), π, hπ⟩

end HomologicalComplex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ProjectiveLine.Representability
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Geometry of the Picard scheme of the projective line

The Picard scheme of the projective line over a field is flat and locally of finite
presentation. Its degree summands are open and closed copies of the base. The infinitude of
the degree summands prevents the scheme from being quasi-compact.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (k : Type u) [Field k]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "π" => (projectiveLine k ↘ S₀)

/-- The morphism from the copy of the base classifying twists of degree `n`. -/
def picardSchemeDegreeι (n : ℤ) : Over.mk (𝟙 S₀) ⟶ picardScheme π :=
  picardClassCoproductι n ≫ (degreeCoproductIsoPicardScheme k).hom

/-- Each degree summand of the Picard scheme is open. -/
instance isOpenImmersion_picardSchemeDegreeι (n : ℤ) :
    IsOpenImmersion (picardSchemeDegreeι k n).left := by
  rw [picardSchemeDegreeι, Over.comp_left]
  infer_instance

/-- Each degree summand of the Picard scheme is closed. -/
instance isClosedImmersion_picardSchemeDegreeι (n : ℤ) :
    IsClosedImmersion (picardSchemeDegreeι k n).left := by
  rw [picardSchemeDegreeι, Over.comp_left]
  infer_instance

/-- The Picard scheme of the projective line is flat over the field. -/
instance flat_picardScheme_hom : Flat (picardScheme π).hom := by
  let e := degreeCoproductIsoPicardScheme k
  apply (MorphismProperty.cancel_left_of_respectsIso @Flat e.hom.left _).mp
  rw [Over.w e.hom]
  infer_instance

/-- The Picard scheme of the projective line is locally of finite presentation over the field. -/
instance locallyOfFinitePresentation_picardScheme_hom :
    LocallyOfFinitePresentation (picardScheme π).hom := by
  let e := degreeCoproductIsoPicardScheme k
  apply (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation e.hom.left _).mp
  rw [Over.w e.hom]
  infer_instance

/-- The infinitely many nonempty degree summands make the Picard scheme of the projective
line non-quasi-compact over the field. -/
theorem not_quasiCompact_picardScheme_hom : ¬QuasiCompact (picardScheme π).hom := by
  intro h
  let e := degreeCoproductIsoPicardScheme k
  let : CompactSpace (picardScheme π).left :=
    QuasiCompact.compactSpace_of_compactSpace (picardScheme π).hom
  exact not_compactSpace_picardClassCoproduct (S := S₀) (ι := ℤ)
    (QuasiCompact.compactSpace_of_compactSpace e.hom.left)

end

end TauCeti.AlgebraicGeometry.projectiveLine

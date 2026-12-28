/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Composition
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Rational points of a fiber

A rational point of the scheme-theoretic fiber over a closed point gives a rational section
through that point. In particular, a fiber isomorphic to the projective line over the ground
field lies over a point of residue degree one.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

universe v

variable {k : Type v} [Field k] {Y Y' : Scheme.{v}} [Y.Over (Spec (.of k))]
  [Y'.Over (Spec (.of k))] {I : Y.IdealSheafData} (b : Y ⟶ Y')
  [b.IsOver (Spec (.of k))] {x : Y'}

/-- A rational point on the scheme-theoretic fiber over a closed point gives a rational point
of the target through that point. -/
theorem exists_section_of_fiber (hx : IsClosed ({x} : Set Y'))
    (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)
    (s : Spec (.of k) ⟶ I.subscheme) (hs : s ≫ (I.subscheme ↘ Spec (.of k)) = 𝟙 _) :
    ∃ σ : Spec (.of k) ⟶ Y',
      σ ≫ (Y' ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) ∧ σ (IsLocalRing.closedPoint k) = x := by
  refine ⟨s ≫ I.subschemeι ≫ b, ?_, ?_⟩
  · simpa only [Category.assoc, HomIsOver.comp_over] using hs
  · let y : Y := I.subschemeι (s (IsLocalRing.closedPoint k))
    have hz : y ∈ (I.support : Set Y) := I.range_subschemeι ▸ Set.mem_range_self _
    rw [← hfib, b.coe_support_comap_ker_fromSpecResidueField hx,
      Set.mem_preimage, Set.mem_singleton_iff] at hz
    exact (Scheme.Hom.comp_apply s (I.subschemeι ≫ b) _).trans
      ((Scheme.Hom.comp_apply I.subschemeι b _).trans hz)

/-- If the fiber over a closed point is isomorphic to `ℙ¹_k` over `k`, the point has a
`k`-rational section. -/
theorem exists_section_of_fiber_iso_projectiveLine (hx : IsClosed ({x} : Set Y'))
    (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)
    (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))] :
    ∃ σ : Spec (.of k) ⟶ Y',
      σ ≫ (Y' ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) ∧ σ (IsLocalRing.closedPoint k) = x :=
  exists_section_of_fiber b hx hfib (projectiveLine.infinitySection k ≫ e.hom)
    (by rw [Category.assoc, HomIsOver.comp_over, projectiveLine.infinitySection_over])

/-- The residue degree of a closed point whose fiber is `ℙ¹_k` over `k` is one. -/
theorem residueDegree_eq_one_of_fiber_iso_projectiveLine (hx : IsClosed ({x} : Set Y'))
    (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)
    (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))] :
    (Y' ↘ Spec (.of k)).residueDegree x = 1 := by
  obtain ⟨σ, hσ, rfl⟩ := exists_section_of_fiber_iso_projectiveLine b hx hfib e
  exact residueDegree_eq_one_of_section hσ _

end AlgebraicGeometry.Scheme.Hom

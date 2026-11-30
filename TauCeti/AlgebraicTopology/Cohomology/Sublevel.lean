/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.Topology.Order.Sublevel
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Singular cohomology of sublevel and band pairs

For a continuous function `f : X → ℝ` and `a' ≤ b` with `a < a'` or `a' = b`, excising `{f < a}`
from the sublevel pair `({f ≤ b}, {f ≤ a'})` shows that the inclusion of pairs
`TauCeti.bandCollarPairInclusion f a ha'b : (f⁻¹[a, b], f⁻¹[a, a']) ⟶ ({f ≤ b}, {f ≤ a'})`
induces isomorphisms on relative singular cohomology in every degree
(`TopPair.isIso_singularCohomologyMap_bandCollarPairInclusion`), and a collar `f⁻¹[a, a']`
traversed at unit speed by a flow carries no cohomology relative to `f⁻¹(a)`
(`TauCeti.isZero_singularCohomology_collar`).

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti

/-- A collar `f⁻¹[a, a']` which the flow `φ` crosses at unit speed carries no cohomology relative
to its lower level `f⁻¹(a)`: following the flow down to the level `a` is a strong deformation
retraction. -/
theorem isZero_singularCohomology_collar {X : Type w} [TopologicalSpace X] {f : X → ℝ}
    {a a' : ℝ} (hf : Continuous f) (φ : Flow ℝ X)
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ a' → f (φ t x) = f x - t)
    (hLN : f ⁻¹' {a} ⊆ f ⁻¹' Icc a a') {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of X) hLN).singularCohomology R k N n) := by
  obtain ⟨r, ⟨G⟩⟩ := exists_collarDeformation hf φ hφf hLN
  exact TopPair.isZero_singularCohomology_ofInclusion_of_homotopyRel hLN r G R k N n

end TauCeti

namespace TopPair

/-- **Collar excision for continuous real functions, in cohomology.** For a continuous function
`f : X → ℝ` and `a' ≤ b` with `a < a'` or `a' = b`, excising `{f < a}` from `({f ≤ b}, {f ≤ a'})`
shows that
`TauCeti.bandCollarPairInclusion f a ha'b : (f⁻¹[a, b], f⁻¹[a, a']) ⟶ ({f ≤ b}, {f ≤ a'})`
induces isomorphisms on relative singular cohomology in every degree. -/
theorem isIso_singularCohomologyMap_bandCollarPairInclusion
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (M : C) {X : Type w} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {a a' b : ℝ} (ha'b : a' ≤ b) (hlt : a < a' ∨ a' = b) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TauCeti.bandCollarPairInclusion f a ha'b) n) := by
  obtain ⟨h₁, h₂, U, h₃, h₄, h₅⟩ :=
    TauCeti.exists_open_cover_bandCollarPairInclusion hf ha'b hlt
  exact isIso_singularCohomologyMap_of_open_cover (R := R) (k := k) (M := M) _ h₁ h₂ U h₃ h₄ h₅ n

end TopPair

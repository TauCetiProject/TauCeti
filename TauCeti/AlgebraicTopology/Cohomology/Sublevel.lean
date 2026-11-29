/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.Topology.Order.Sublevel
import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Singular cohomology of sublevel and band pairs

For a continuous function `f : X → ℝ` and `a' ≤ b` with `a < a'` or `a' = b`, excising `{f < a}`
from the sublevel pair `({f ≤ b}, {f ≤ a'})` shows that the inclusion of pairs
`TauCeti.bandCollarPairInclusion f a ha'b : (f⁻¹[a, b], f⁻¹[a, a']) ⟶ ({f ≤ b}, {f ≤ a'})`
induces isomorphisms on relative singular cohomology in every degree
(`TopPair.isIso_singularCohomologyMap_bandCollarPairInclusion`).

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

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

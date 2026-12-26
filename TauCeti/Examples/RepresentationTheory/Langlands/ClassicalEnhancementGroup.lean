/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.Classical.EnhancementGroup
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.Topology.Instances.Matrix

/-!
# Enhancement groups for special orthogonal and unitary groups

Let a topological group `W` act continuously on the complex special orthogonal group of an
invertible matrix `J` by conjugations by invertible matrices, as in the L-group of an even special
orthogonal group. For the product topology on the semidirect product, the enhancement group of every
homomorphism to it has exponent dividing two. The same holds for a continuous action on `GL n ℂ` in
which each element acts trivially or by `g ↦ J (gᵀ)⁻¹ J⁻¹`, as in the L-group of a unitary group.
-/

public section

open Matrix SemidirectProduct Topology
open scoped SemidirectProduct

namespace TauCeti.Examples.ClassicalEnhancementGroup

variable {n D W : Type*} [Fintype n] [DecidableEq n] [Group D] [Group W] [TopologicalSpace W]
  [IsTopologicalGroup W]

/-- The complex special orthogonal group of the matrix `J`. -/
abbrev specialOrthogonal (J : GL n ℂ) : Subgroup (GL n ℂ) :=
  ConstantForm.pointsSubgroup (J : Matrix n n ℂ) ⊓ (GeneralLinearGroup.det : GL n ℂ →* ℂˣ).ker

/-- Enhancement groups for special orthogonal groups have exponent dividing two. -/
theorem enhancementGroup_specialOrthogonal_sq_eq_one {J : GL n ℂ}
    {α : W →* MulAut (specialOrthogonal J)}
    (hα : ∀ w, ∃ x : GL n ℂ, ∀ g : specialOrthogonal J, (α w g : GL n ℂ) = x * g * x⁻¹)
    (hcont : Continuous fun p : W × specialOrthogonal J ↦ α p.1 p.2)
    (ψ : D →* specialOrthogonal J ⋊[α] W) :
    have := isTopologicalGroup_of_continuous_action hcont
    ∀ g : ψ.EnhancementGroup rightHom, g ^ 2 = 1 :=
  have := isTopologicalGroup_of_continuous_action hcont
  ((isClassical_pointsSubgroup_inf_ker_det J).isClassicalAction_subtype
    hα).enhancementGroup_sq_eq_one .subtypeVal continuous_inl ψ

/-- Enhancement groups for unitary groups have exponent dividing two. -/
theorem enhancementGroup_unitary_sq_eq_one (J : GL n ℂ) {α : W →* MulAut (GL n ℂ)}
    (hα : ∀ w, α w = 1 ∨ ∀ g : GL n ℂ,
      (α w g : Matrix n n ℂ) = J * (↑g⁻¹ : Matrix n n ℂ)ᵀ * (↑J⁻¹ : Matrix n n ℂ))
    (hcont : Continuous fun p : W × GL n ℂ ↦ α p.1 p.2) (ψ : D →* GL n ℂ ⋊[α] W) :
    have := isTopologicalGroup_of_continuous_action hcont
    ∀ g : ψ.EnhancementGroup rightHom, g ^ 2 = 1 :=
  have := isTopologicalGroup_of_continuous_action hcont
  (isClassicalAction_generalLinearGroup J hα).enhancementGroup_sq_eq_one .id continuous_inl ψ

end TauCeti.Examples.ClassicalEnhancementGroup

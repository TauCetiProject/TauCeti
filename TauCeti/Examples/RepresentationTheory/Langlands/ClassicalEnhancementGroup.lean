/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Topology
public import TauCeti.RepresentationTheory.Langlands.Classical.EnhancementGroup
public import TauCeti.Topology.Algebra.Group.Semidirect.Product

/-!
# Enhancement groups for special orthogonal and unitary groups

Let a topological group `W` act continuously, by conjugations by invertible matrices, on the group
of complex matrices of determinant one that are isometries of an invertible matrix `J`. For
symmetric `J` this is the special orthogonal group, and the L-group of an even special orthogonal
group is of this kind. For the product topology on the semidirect product, the enhancement group of
every homomorphism to it has exponent dividing two. The same holds for a continuous action on
`GL n ℂ` in which each element acts by a conjugation or by `g ↦ J (gᵀ)⁻¹ J⁻¹` for an invertible
matrix `J`, as in the L-group of a unitary group.
-/

public section

open Matrix SemidirectProduct Topology
open scoped SemidirectProduct

namespace TauCeti.Examples.ClassicalEnhancementGroup

variable {n D W : Type*} [Fintype n] [DecidableEq n] [Group D] [Group W] [TopologicalSpace W]
  [IsTopologicalGroup W]

/-- The group of complex matrices of determinant one that are isometries of the form `J`. It is the
special orthogonal group of `J` when `J` is symmetric. -/
abbrev specialIsometryGroup (J : GL n ℂ) : Subgroup (GL n ℂ) :=
  ConstantForm.pointsSubgroup (J : Matrix n n ℂ) ⊓ (GeneralLinearGroup.det : GL n ℂ →* ℂˣ).ker

/-- For a continuous action by conjugations by invertible matrices on a group of isometries of
determinant one, such as a special orthogonal group, enhancement groups have exponent dividing
two. -/
theorem enhancementGroup_specialIsometryGroup_sq_eq_one {J : GL n ℂ}
    {α : W →* MulAut (specialIsometryGroup J)}
    (hα : ∀ w, ∃ x : GL n ℂ, ∀ g : specialIsometryGroup J, (α w g : GL n ℂ) = x * g * x⁻¹)
    (hcont : Continuous fun p : W × specialIsometryGroup J ↦ α p.1 p.2)
    (ψ : D →* specialIsometryGroup J ⋊[α] W) :
    have := isTopologicalGroup_of_continuous_action hcont
    ∀ g : ψ.EnhancementGroup rightHom, g ^ 2 = 1 :=
  have := isTopologicalGroup_of_continuous_action hcont
  have hJ := ConstantForm.isFixedInvertedUnitsUpToComponent_pointsSubgroup_inf_ker_det J
  (hJ.isFixedInvertedAction_subtype hα).enhancementGroup_sq_eq_one
    (by simpa only [Subgroup.coe_subtype] using .subtypeVal) continuous_inl ψ

/-- For a continuous action on `GL n ℂ` in which each element acts by conjugation by an invertible
matrix or by `g ↦ J (gᵀ)⁻¹ J⁻¹` for an invertible matrix `J`, as in the L-group of a unitary group,
enhancement groups have exponent dividing two. -/
theorem enhancementGroup_generalLinearGroup_sq_eq_one {α : W →* MulAut (GL n ℂ)}
    (hα : ∀ w, (∃ x : GL n ℂ, ∀ g, α w g = x * g * x⁻¹) ∨ ∃ J : GL n ℂ, ∀ g : GL n ℂ,
      (α w g : Matrix n n ℂ) = J * (↑g⁻¹ : Matrix n n ℂ)ᵀ * (↑J⁻¹ : Matrix n n ℂ))
    (hcont : Continuous fun p : W × GL n ℂ ↦ α p.1 p.2) (ψ : D →* GL n ℂ ⋊[α] W) :
    have := isTopologicalGroup_of_continuous_action hcont
    ∀ g : ψ.EnhancementGroup rightHom, g ^ 2 = 1 :=
  have := isTopologicalGroup_of_continuous_action hcont
  (isFixedInvertedAction_generalLinearGroup hα).enhancementGroup_sq_eq_one
    (by simpa only [MonoidHom.coe_id] using .id) continuous_inl ψ

end TauCeti.Examples.ClassicalEnhancementGroup

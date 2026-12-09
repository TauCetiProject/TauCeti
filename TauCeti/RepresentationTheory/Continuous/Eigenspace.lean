/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Eigenspace subrepresentations

Let a monoid `G` act on a normed space `E` by a continuous representation `π`, and let `Γ` be a
bounded operator on `E` commuting with every `π g`. Then every eigenspace of `Γ` is invariant under
`π` (`ContRepresentation.apply_mem_eigenspace`), so `π` restricts to it
(`ContRepresentation.eigenspaceRepresentation`). The restriction is strongly continuous when `π`
is (`ContRepresentation.continuous_eigenspaceRepresentation_apply`), and unitary when `π` is
(`ContRepresentation.IsUnitary.eigenspaceRepresentation`).

## Main declarations

* `ContRepresentation.eigenspaceRepresentation`: the restriction of `π` to an eigenspace of an
  operator commuting with `π`.
-/

public section

open Module Module.End

namespace ContRepresentation

variable {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) {Γ : E →L[𝕜] E}

/-- **Eigenspaces of an operator commuting with a representation are invariant.** -/
theorem apply_mem_eigenspace (hΓ : ∀ g, Commute Γ (π g)) {c : 𝕜} (g : G) {x : E}
    (hx : x ∈ eigenspace (Γ : End 𝕜 E) c) : π g x ∈ eigenspace (Γ : End 𝕜 E) c :=
  mapsTo_genEigenspace_of_comm (f := (Γ : End 𝕜 E)) (g := (π g : End 𝕜 E))
    (LinearMap.ext fun y ↦ congr($((hΓ g).eq) y)) c 1 hx

/-- The restriction of a representation `π` to the `c`-eigenspace of an operator `Γ` commuting with
every `π g`. -/
def eigenspaceRepresentation (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜) :
    ContRepresentation 𝕜 G (eigenspace (Γ : End 𝕜 E) c) :=
  π.subrepresentation _ fun g _ hx ↦ π.apply_mem_eigenspace hΓ g hx

variable {π} (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜)

@[simp]
theorem coe_eigenspaceRepresentation_apply (g : G) (x : eigenspace (Γ : End 𝕜 E) c) :
    (π.eigenspaceRepresentation hΓ c g x : E) = π g x :=
  coe_subrepresentation_apply g x

/-- The restriction of a strongly continuous representation to an eigenspace is strongly
continuous. -/
theorem continuous_eigenspaceRepresentation_apply [TopologicalSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (x : eigenspace (Γ : End 𝕜 E) c) :
    Continuous fun g ↦ π.eigenspaceRepresentation hΓ c g x :=
  continuous_subrepresentation_apply hπ x

/-- The restriction of a unitary representation to an eigenspace is unitary. -/
theorem IsUnitary.eigenspaceRepresentation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {π : ContRepresentation 𝕜 G E} {Γ : E →L[𝕜] E} (hπ : π.IsUnitary)
    (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜) : (π.eigenspaceRepresentation hΓ c).IsUnitary :=
  hπ.subrepresentation _

end ContRepresentation

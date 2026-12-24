/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.SeparatedMap
import TauCeti.FieldTheory.KrullTopology
import TauCeti.Topology.Algebra.Group.Covering

/-!
# Lifting homomorphisms from Galois groups after a finite extension

Let `M / K` be a field extension, possibly transcendental. A continuous homomorphism from `Gal(M/K)`
to the target of a homomorphism that is a local homeomorphism, for instance of a covering
homomorphism, lifts after a finite extension of `K`, and two such lifts agree after a further finite
extension.

## Main results

* `IsLocalHomeomorph.exists_intermediateField_lift`: a continuous homomorphism from `Gal(M/K)` lifts
  through a local homeomorphism after a finite extension.
* `IsLocallyInjective.exists_intermediateField_lift_eq`: two lifts through a locally injective map
  agree after a finite extension.
-/

public section

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **Lifting after a finite extension.** Let `p` be a homomorphism that is a local homeomorphism,
and `σ` a continuous homomorphism from `Gal(M/K)` to its target. Then the restriction of `σ` to
`Gal(M/E)`, for some finite extension `E` of `K` in `M`, lifts through `p` to a continuous
homomorphism. -/
theorem IsLocalHomeomorph.exists_intermediateField_lift {G Q : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [Group Q] [TopologicalSpace Q] {p : G →* Q}
    (hp : IsLocalHomeomorph p) (σ : Gal(M/K) →ₜ* Q) :
    ∃ E : IntermediateField K M, FiniteDimensional K E ∧
      ∃ σ' : E.fixingSubgroup →ₜ* G, ∀ γ : E.fixingSubgroup, p (σ' γ) = σ γ := by
  obtain ⟨U, σ', hσ'⟩ := MonoidHom.exists_openSubgroup_lift_of_isLocalHomeomorph hp σ
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K M U).mp U.mem_nhds_one
  exact ⟨E, hE, σ'.comp ⟨Subgroup.inclusion hEU, continuous_inclusion hEU⟩, fun γ ↦ hσ' _⟩

/-- **Uniqueness of lifts after a finite extension.** Let `σ₁'` and `σ₂'` be continuous lifts
through a locally injective map `p` of the restrictions of `σ` to `Gal(M/E₁)` and `Gal(M/E₂)`, for
finite extensions `E₁` and `E₂` of `K` in `M`. Then `σ₁'` and `σ₂'` agree on `Gal(M/E)` for a finite
extension `E` containing `E₁` and `E₂`. -/
theorem IsLocallyInjective.exists_intermediateField_lift_eq {G Q : Type*} [Monoid G]
    [TopologicalSpace G] {p : G → Q} (hp : IsLocallyInjective p) {σ : Gal(M/K) → Q}
    {E₁ E₂ : IntermediateField K M} [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    {σ₁' : E₁.fixingSubgroup →ₜ* G} {σ₂' : E₂.fixingSubgroup →ₜ* G}
    (h₁ : ∀ γ, p (σ₁' γ) = σ γ) (h₂ : ∀ γ, p (σ₂' γ) = σ γ) :
    ∃ E : IntermediateField K M, FiniteDimensional K E ∧ ∃ (hE₁ : E₁ ≤ E) (hE₂ : E₂ ≤ E),
      ∀ γ : E.fixingSubgroup,
        σ₁' (Subgroup.inclusion (E₁.fixingSubgroup_antitone hE₁) γ) =
          σ₂' (Subgroup.inclusion (E₂.fixingSubgroup_antitone hE₂) γ) := by
  let E₀ := E₁ ⊔ E₂
  have hE₁ : E₀.fixingSubgroup ≤ E₁.fixingSubgroup := E₁.fixingSubgroup_antitone le_sup_left
  have hE₂ : E₀.fixingSubgroup ≤ E₂.fixingSubgroup := E₂.fixingSubgroup_antitone le_sup_right
  have hopen : IsOpen {γ : E₀.fixingSubgroup |
      σ₁' (Subgroup.inclusion hE₁ γ) = σ₂' (Subgroup.inclusion hE₂ γ)} :=
    hp.isOpen_eqLocus (σ₁'.continuous_toFun.comp (continuous_inclusion hE₁))
      (σ₂'.continuous_toFun.comp (continuous_inclusion hE₂))
      (funext fun γ ↦ (h₁ (Subgroup.inclusion hE₁ γ)).trans (h₂ (Subgroup.inclusion hE₂ γ)).symm)
  -- the open subset of `Gal(M/E₀)` on which the lifts agree contains some `Gal(M/E₃)`
  obtain ⟨E₃, _, hE₃⟩ := (krullTopology_mem_nhds_one_iff K M _).mp
    ((E₀.fixingSubgroup_isOpen.isOpenMap_subtypeVal _ hopen).mem_nhds ⟨1, by simp, rfl⟩)
  refine ⟨E₀ ⊔ E₃, inferInstance, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    fun γ ↦ ?_⟩
  obtain ⟨δ, hδ, hδγ⟩ := hE₃ (E₃.fixingSubgroup_antitone le_sup_right γ.property)
  obtain rfl : δ = Subgroup.inclusion (E₀.fixingSubgroup_antitone le_sup_left) γ :=
    Subtype.ext hδγ
  exact hδ

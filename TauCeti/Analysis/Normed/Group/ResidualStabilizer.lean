/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Stabilizer of a function modulo the open unit ball

For a continuous function from a compact group into an ultrametric group,
left translation by any element of a suitable open subgroup preserves every
value modulo the open unit ball.
-/

public section

namespace TauCeti

variable {G E : Type*} [Group G] [SeminormedAddCommGroup E] [IsUltrametricDist E]
  (f : G → E)

/-- The left translations fixing `f` modulo the open unit ball. -/
def residualStabilizer : Subgroup G where
  carrier := {g | ∀ x, ‖f (g * x) - f x‖ < 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh x := by
    rw [mul_assoc, ← sub_add_sub_cancel _ (f (h * x))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hg _) (hh _))
  inv_mem' {g} hg x := by
    rw [norm_sub_rev]
    simpa only [mul_inv_cancel_left] using hg (g⁻¹ * x)

/-- Membership is pointwise congruence with the left translate. -/
@[simp]
theorem mem_residualStabilizer (g : G) : g ∈ residualStabilizer f ↔ ∀ x, ‖f (g * x) - f x‖ < 1 :=
  (Iff.rfl)

/-- The stabilizer of a continuous function modulo the open unit ball is open
when the domain is compact. -/
theorem isOpen_residualStabilizer [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]
    (hc : Continuous f) : IsOpen (residualStabilizer f : Set G) := by
  let D := {p : G × G | ‖f (p.1 * p.2) - f p.2‖ < 1}
  have ho : IsOpen D :=
    isOpen_lt (((hc.comp (continuous_fst.mul continuous_snd)).sub
      (hc.comp continuous_snd)).norm) continuous_const
  have hsub : ({1} : Set G) ×ˢ (Set.univ : Set G) ⊆ D := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    have he : x = 1 := Set.mem_singleton_iff.mp hx
    simp [D, he]
  obtain ⟨U, V, hu, _, h1, hv, h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hsub
  apply (residualStabilizer f).isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset (hu.mem_nhds (h1 rfl)) ?_
  intro g hg
  rw [SetLike.mem_coe, mem_residualStabilizer]
  exact fun x ↦ h (a := (g, x)) ⟨hg, hv (Set.mem_univ _)⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tangent spaces of subgroups in a linear representation

Use the algebra of the representation as the common ambient space.
For every subgroup and every representation, tangent vectors are exactly
the generators of exponential lines in the image of the subgroup
(`Subgroup.mem_linearTangent_iff`). For a closed subgroup and a closed embedding, logarithms of
elements near one are tangent (`Subgroup.eventually_log_mem_linearTangent`).
The map `TauCeti.linearExp` lifts the exponential to the group. For an injective representation, on
tangent vectors the lift lies in the subgroup and maps back to the given exponential.
-/

public section

open Set Module Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R]

/-- The tangent space at the identity of a subgroup in a linear representation. -/
noncomputable def linearTangent (ρ : G →* Rˣ) (H : Subgroup G) : Submodule ℝ R :=
  (H.map ρ).linearLieSubalgebra.toSubmodule

variable {ρ : G →* Rˣ} {H K : Subgroup G} {z : R}

theorem linearTangent_def (ρ : G →* Rˣ) (H : Subgroup G) :
    linearTangent ρ H = (H.map ρ).linearLieSubalgebra.toSubmodule := (rfl)

/-- Tangent vectors are the elements of the linear Lie subalgebra of the image. -/
theorem mem_linearTangent_iff_mem_linearLieSubalgebra :
    z ∈ linearTangent ρ H ↔ z ∈ (H.map ρ).linearLieSubalgebra := by
  rw [linearTangent_def, LieSubalgebra.mem_toSubmodule]

/-- Inclusion of subgroups gives inclusion of tangent spaces. -/
theorem linearTangent_mono (ρ : G →* Rˣ) (h : H ≤ K) :
    linearTangent ρ H ≤ linearTangent ρ K :=
  Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono h)

/-- A vector is tangent to a subgroup if and only if the whole exponential line belongs to the
image of the subgroup. -/
theorem mem_linearTangent_iff :
    z ∈ linearTangent ρ H ↔ ∀ t : ℝ, TauCeti.expUnit (t • z) ∈ H.map ρ :=
  Subgroup.mem_linearLieSubalgebra_iff.trans
    Subgroup.mem_linearLieAlgebra_iff

/-- For an injective representation, a vector belongs to the tangent space if and only
if the entire path that represents its exponential line belongs to the subgroup. -/
theorem mem_linearTangent_iff_forall_mem {u : ℝ → G} (hρ : Function.Injective ρ)
    (hu : ∀ t : ℝ, ρ (u t) = TauCeti.expUnit (t • z)) :
    z ∈ linearTangent ρ H ↔ ∀ t, u t ∈ H := by
  simp only [mem_linearTangent_iff, ← hu, Subgroup.mem_map_iff_mem hρ]

end Subgroup

open Filter NormedSpace

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

/-- Logarithms of subgroup elements near one belong to the tangent space
in the chosen representation. -/
theorem eventually_log_mem_linearTangent {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∀ᶠ u : H in 𝓝 1, log (ρ u.val).val ∈ linearTangent ρ H := by
  let f (u : H) : H.map ρ := ⟨ρ u.val, u.val, u.property, rfl⟩
  have hc : Continuous f := (hρ.continuous.comp continuous_subtypeVal).subtype_mk _
  have ht := hc.tendsto 1
  have hf : f 1 = 1 := by
    apply Subtype.ext
    simp [f]
  rw [hf] at ht
  have hk : IsClosed (H.map ρ : Set Rˣ) := hρ.isClosedMap _ hH
  filter_upwards [ht.eventually (eventually_log_mem_linearLieAlgebra_of_isClosed hk)] with u hu
  exact mem_linearTangent_iff_mem_linearLieSubalgebra.mpr
    (Subgroup.mem_linearLieSubalgebra_iff.mpr hu)

end Subgroup

open Subgroup

namespace TauCeti

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]

section

variable [CompleteSpace R]

/-- The exponential in a linear representation. Only values on
tangent vectors to the group are used. -/
noncomputable def linearExp (ρ : G →* Rˣ) (v : R) : G :=
  Function.invFun ρ (TauCeti.expUnit v)

/-- The lifted exponential uses the chosen inverse of the representation. -/
theorem linearExp_def (ρ : G →* Rˣ) (v : R) :
    linearExp ρ v = Function.invFun ρ (TauCeti.expUnit v) := (rfl)

variable {ρ : G →* Rˣ} {v : R}

/-- A group element with image `expUnit v` is the lift of that exponential. -/
theorem linearExp_eq_of_map_eq_expUnit (hρ : Function.Injective ρ) {g : G}
    (he : ρ g = TauCeti.expUnit v) :
    linearExp ρ v = g := by
  rw [linearExp_def, ← he, Function.leftInverse_invFun hρ g]

@[simp] theorem linearExp_zero (hρ : Function.Injective ρ) : linearExp ρ 0 = 1 :=
  linearExp_eq_of_map_eq_expUnit hρ (by simp)

variable [TopologicalSpace G]

/-- Small exponentials in a linear representation lie in any prescribed
identity neighborhood. -/
theorem eventually_forall_mem_of_map_eq_expUnit (hρ : IsInducing ρ) {V : Set G}
    (hv : V ∈ 𝓝 1) :
    ∀ᶠ v : R in 𝓝 0, ∀ g : G, ρ g = TauCeti.expUnit v → g ∈ V := by
  obtain ⟨U, hu, huv⟩ := hρ.nhds_eq_comap 1 ▸ hv
  have ht := (TauCeti.continuous_expUnit (R := R)).tendsto 0
  rw [map_one] at hu
  rw [TauCeti.expUnit_zero] at ht
  filter_upwards [ht hu] with v hh
  intro g hg
  apply huv
  rwa [Set.mem_preimage, hg]

end

variable [FiniteDimensional ℝ R]

variable {ρ : G →* Rˣ} {H : Subgroup G} {v : R} (hρ : Function.Injective ρ)

include hρ in
private theorem linearExp_mem_and_map (hv : v ∈ linearTangent ρ H) :
    linearExp ρ v ∈ H ∧ ρ (linearExp ρ v) = TauCeti.expUnit v := by
  obtain ⟨g, hg, he⟩ := mem_linearTangent_iff.mp hv 1
  rw [one_smul] at he
  rw [linearExp_eq_of_map_eq_expUnit hρ he]
  exact ⟨hg, he⟩

include hρ in
/-- For an injective representation, a tangent vector exponentiates to an element of the
subgroup. -/
theorem linearExp_mem (hv : v ∈ linearTangent ρ H) :
    linearExp ρ v ∈ H :=
  (linearExp_mem_and_map hρ hv).1

include hρ in
/-- An injective representation sends the lifted exponential of a tangent vector to the exponential
of the vector. -/
theorem map_linearExp (hv : v ∈ linearTangent ρ H) :
    ρ (linearExp ρ v) = TauCeti.expUnit v :=
  (linearExp_mem_and_map hρ hv).2

/-- The lifted exponential is continuous on any continuous family of tangent vectors
of a subgroup. -/
theorem continuous_linearExp [TopologicalSpace G] (he : IsEmbedding ρ)
    {Z : Type*} [TopologicalSpace Z]
    {f : Z → R} (hf : Continuous f) (hm : ∀ z, f z ∈ linearTangent ρ H) :
    Continuous (fun z ↦ linearExp ρ (f z)) := by
  rw [he.continuous_iff]
  simp only [Function.comp_def, fun z ↦ map_linearExp he.injective (hm z)]
  exact TauCeti.continuous_expUnit.comp hf

end TauCeti

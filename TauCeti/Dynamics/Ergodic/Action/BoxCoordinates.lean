/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.SplitNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Coordinates on a compact local box

The local inverse of the orbit map is measurable. Shifting the split
coordinates by one half gives scalar coordinates in the unit interval.
Only coordinate differences enter the estimate on displacements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  (L : LocalBox G X)

theorem LocalBox.lift_eq_one_of_notMem {x : X} (h : x ∉ L.domain) : L.lift x = 1 := by
  rw [LocalBox.lift, dite_eq_right h]

/-- The inverse on the box, extended by one, is measurable. -/
theorem LocalBox.measurable_lift [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] : Measurable L.lift := by
  let f (g : L.K) := (g : G) • L.center
  have := isCompact_iff_compactSpace.mp L.compact
  have hf : Continuous f := continuous_subtypeVal.smul continuous_const
  have hi : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact (L.lift_smul p.property).symm.trans ((congrArg L.lift hpq).trans
      (L.lift_smul q.property))
  have he := (hf.isClosedEmbedding hi).measurableEmbedding
  intro s hs
  have h₁ : L.lift ⁻¹' s ∩ L.domain = f '' (Subtype.val ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨L.lift x, (L.lift_spec h).1⟩, hx, (L.lift_spec h).2⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, p.property, rfl⟩
      change L.lift ((p : G) • L.center) ∈ s
      rw [L.lift_smul p.property]
      exact hp
  have h₂ : L.lift ⁻¹' s ∩ L.domainᶜ = (fun _ : X ↦ (1 : G)) ⁻¹' s ∩ L.domainᶜ := by
    ext x
    exact and_congr_left fun h ↦ by rw [mem_preimage, L.lift_eq_one_of_notMem h]; rfl
  rw [← inter_union_compl (L.lift ⁻¹' s) L.domain, h₁, h₂]
  exact (he.measurableSet_image.mpr (measurable_subtypeVal hs)).union
    ((measurable_const hs).inter L.compact_domain.isClosed.measurableSet.compl)

namespace SplitCoordinates

variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

/-- A scalar coordinate of the local representative. -/
noncomputable def scalar (i : ι) (x : X) : ℝ := C.coord (L.lift x) i + 1 / 2

theorem scalar_apply (i : ι) (x : X) : C.scalar L i x = C.coord (L.lift x) i + 1 / 2 := rfl

theorem measurable_scalar [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] (i : ι) : Measurable (C.scalar L i) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact ((measurable_pi_apply i).comp (C.continuous_coord.measurable.comp L.measurable_lift)).add
    measurable_const

theorem scalar_mem (hK : ∀ g ∈ L.K, ‖C.coord g‖ ≤ 1 / 2) (i : ι) (x : X) :
    C.scalar L i x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ L.domain
  · have h := (norm_le_pi_norm (C.coord (L.lift x)) i).trans
      (hK _ (L.lift_spec hx).1)
    rw [Real.norm_eq_abs, abs_le] at h
    rw [scalar, mem_Icc]
    constructor <;> linarith
  · norm_num [scalar, L.lift_eq_one_of_notMem hx]

theorem scalar_sub (i : ι) (x y : X) :
    C.scalar L i y - C.scalar L i x = C.coord (L.lift y) i - C.coord (L.lift x) i := by
  simp [scalar]

/-- The scalar coordinates control every displacement up to the mesh depth. -/
theorem exists_scalar_mesh [IsTopologicalGroup G] :
    ∃ q : ℕ, 1 < q ∧ ∀ x y : X, ∀ k : ℕ,
      (∀ i, |C.scalar L i y - C.scalar L i x| < ((q : ℝ) ^ k)⁻¹) →
      ∀ j < k, D^[j] (L.lift y / L.lift x) ∈ L.U := by
  obtain ⟨q, hq, h⟩ := C.exists_mesh_scale (L.compact.insert 1) L.nhds
  have hlift (x : X) : L.lift x ∈ insert 1 L.K := by
    by_cases hx : x ∈ L.domain
    · exact mem_insert_of_mem _ (L.lift_spec hx).1
    · rw [L.lift_eq_one_of_notMem hx]
      exact mem_insert _ _
  refine ⟨q, hq, fun x y k hxy ↦ h _ (hlift x) _ k ?_⟩
  simpa only [C.scalar_sub] using hxy

end SplitCoordinates

end MulAction

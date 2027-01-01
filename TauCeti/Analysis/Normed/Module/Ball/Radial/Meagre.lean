/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Meagre cones and meagre sets of directions

A subset `s` of a real normed space `E` that is invariant under multiplication by positive scalars
is the cone over the set of its points on a sphere `sphere (0 : E) r`, `0 < r`. If `E` is second
countable and `s` is meagre in `E`, then the points of `s` on the sphere form a meagre subset of
the sphere (`IsMeagre.preimage_val_sphere`).

Away from the origin, the polar coordinates `homeomorphSphereProd` identify `s` with the product
of its trace on the sphere and the positive half-line. A product `A ×ˢ univ` with a nonempty Baire
factor is meagre only if `A` is, by the Kuratowski–Ulam theorem
(`IsMeagre.eventually_isMeagre_curry_right`).

This is how a category statement about directions, represented by vectors, is read on the space of
directions represented by unit vectors.
-/

public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Meagre cones have meagre traces on spheres.** Let `s` be a meagre subset of a second
countable real normed space `E`, invariant under multiplication by positive scalars. Then the
points of `s` on the sphere of radius `r > 0` about the origin form a meagre subset of that
sphere. -/
theorem IsMeagre.preimage_val_sphere [SecondCountableTopology E] {s : Set E} (hs : IsMeagre s)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ v ∈ s, c • v ∈ s) {r : ℝ} (hr : 0 < r) :
    IsMeagre (((↑) : sphere (0 : E) r → E) ⁻¹' s) := by
  set e := homeomorphSphereProd E r hr
  -- Read `s` away from the origin in polar coordinates.
  have h₁ : IsMeagre (((↑) : ({0}ᶜ : Set E) → E) ⁻¹' s) :=
    hs.preimage_of_isOpenMap continuous_subtypeVal isOpen_compl_singleton.isOpenMap_subtypeVal
  have h₂ := h₁.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
  have hprod : e.symm ⁻¹' (((↑) : ({0}ᶜ : Set E) → E) ⁻¹' s) =
      (((↑) : sphere (0 : E) r → E) ⁻¹' s) ×ˢ univ := by
    ext ⟨u, t, ht⟩
    have ht' : 0 < t := ht
    simp only [mem_preimage, homeomorphSphereProd_symm_apply_coe, mem_prod, mem_univ, and_true, e]
    refine ⟨fun h ↦ ?_, hsmul t ht' _⟩
    simpa [smul_smul, inv_mul_cancel₀ ht'.ne'] using hsmul t⁻¹ (inv_pos.2 ht') _ h
  rw [hprod] at h₂
  -- By Kuratowski–Ulam, comeagrely many horizontal slices are meagre, and the half-line is Baire.
  have : BaireSpace (Ioi (0 : ℝ)) := isOpen_Ioi.baireSpace
  have : (residual (Ioi (0 : ℝ))).NeBot :=
    ⟨fun h ↦ not_isMeagre_of_isOpen (X := Ioi (0 : ℝ)) isOpen_univ univ_nonempty
      (by simp [IsMeagre, h])⟩
  obtain ⟨t, ht⟩ := h₂.eventually_isMeagre_curry_right.exists
  simpa using ht

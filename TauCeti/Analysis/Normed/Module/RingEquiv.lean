/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Transport of a normed space structure along an isometric field isomorphism

A normed space over `𝕜` is also a normed space over every normed field `𝕜'` isometrically
isomorphic to `𝕜`, with the same norm. This reduces statements over an `RCLike` field to the real
and complex numbers. The real structure obtained in this way is the given one if there is one,
because a normed group is a real normed space in at most one way
(`TauCeti.subsingleton_real_normedSpace`).
-/

public section

/-- Along a norm-preserving isomorphism `e` of normed fields, every seminormed space over the
first field carries a normed space structure over the second for which `e a` acts as `a`. -/
theorem RingEquiv.exists_normedSpace_forall_smul_eq {𝕜 𝕜' : Type*} [NormedField 𝕜]
    [NormedField 𝕜'] (e : 𝕜 ≃+* 𝕜') (he : ∀ a, ‖e a‖ = ‖a‖) (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∃ _ : NormedSpace 𝕜' E, ∀ (a : 𝕜) (v : E), e a • v = a • v := by
  let : Module 𝕜' E := Module.compHom E e.symm.toRingHom
  have hact (a : 𝕜') (v : E) : a • v = e.symm a • v := by
    simp [MulAction.compHom_smul_def]
  have he' (a : 𝕜') : ‖e.symm a‖ = ‖a‖ := by simpa using (he (e.symm a)).symm
  exact ⟨{ norm_smul_le a v := by simpa only [hact, he'] using norm_smul_le (e.symm a) v },
    fun a v ↦ by rw [hact, e.symm_apply_apply]⟩

/-- A normed group carries at most one structure of a real normed space. -/
instance TauCeti.subsingleton_real_normedSpace (E : Type*) [NormedAddCommGroup E] :
    Subsingleton (NormedSpace ℝ E) where
  allEq i₁ i₂ := by
    have h : i₁.toModule = i₂.toModule := Module.ext' _ _ fun r x ↦
      @map_real_smul E _ i₁.toModule _ _ _ _ i₂.toModule _ _ _ (E →+ E) _ _
        (AddMonoidHom.id E) continuous_id r x
    cases i₁
    cases i₂
    congr

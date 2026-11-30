/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Embedded presentations of regular levels

An embedding with image equal to a regular level is diffeomorphic to the preferred regular-level
atlas. That comparison identifies its tangent image with the kernel of the defining derivative.
-/

public section

open Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {𝕜 E V F H G M N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 V G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {m : ℕ∞ω} [IsManifold J m N] {φ : N → F} {c : F} {n : ℕ}

/-- An embedding onto a regular level is a diffeomorphism to its preferred regular-level atlas. -/
theorem exists_diffeomorph_regularLevel (f : SmoothEmbedding I J m M N) (hm : 1 ≤ m)
    (hφ : ∀ y, φ y = c → ContMDiffAt J 𝓘(𝕜, F) m φ y)
    (hreg : IsRegularValue J 𝓘(𝕜, F) φ c) (hlevel : {y | φ y = c} = range f)
    (hn : finrank 𝕜 V - finrank 𝕜 F = n) :
    letI := regularLevelChartedSpace (fun y hy ↦ (hφ y hy).of_le hm) hreg hn
    ∃ e : M ≃ₘ^m⟮I, 𝓘(𝕜, Fin n → 𝕜)⟯ {y : N // φ y = c}, ∀ x, (e x : N) = f x := by
  let := regularLevelChartedSpace (fun y hy ↦ (hφ y hy).of_le hm) hreg hn
  exact f.isSmoothEmbedding.exists_diffeomorph_of_range_eq
    (isSmoothEmbedding_coe_regularLevel hm hφ hreg hn) (hlevel.symm.trans Subtype.range_coe.symm)

/-- An embedded presentation of a regular level has tangent image equal to the kernel of the
defining derivative. -/
theorem range_mfderiv_eq_ker_mfderiv_of_regularLevel (f : SmoothEmbedding I J m M N) (hm : 1 ≤ m)
    (hφ : ∀ y, φ y = c → ContMDiffAt J 𝓘(𝕜, F) m φ y)
    (hreg : IsRegularValue J 𝓘(𝕜, F) φ c) (hlevel : {y | φ y = c} = range f)
    (hn : finrank 𝕜 V - finrank 𝕜 F = n) (x : M) :
    (mfderiv I J f x).range = (mfderiv J 𝓘(𝕜, F) φ (f x)).ker := by
  let hφ₁ := fun y hy ↦ (hφ y hy).of_le hm
  let := regularLevelChartedSpace hφ₁ hreg hn
  have : IsManifold J 1 N := IsManifold.of_le hm
  obtain ⟨e, he⟩ := f.exists_diffeomorph_regularLevel hm hφ hreg hlevel hn
  have hcomp : (Subtype.val : {y : N // φ y = c} → N) ∘ e = f := funext he
  rw [← hcomp, e.range_mfderiv_comp_diffeomorph (zero_lt_one.trans_le hm).ne', Function.comp_apply,
    range_mfderiv_coe_regularLevel hφ₁ hreg hn]

end TauCeti.SmoothEmbedding

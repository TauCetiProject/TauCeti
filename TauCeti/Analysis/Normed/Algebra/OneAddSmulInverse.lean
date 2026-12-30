/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import TauCeti.Algebra.Algebra.OneAddSmulInverse
import TauCeti.Analysis.Normed.Ring.Units

/-!
# The transform `T ↦ T (1 + ω T)⁻¹` in a normed ring

Let `ω` be a scalar. On the elements `T` of an algebra for which `1 + ω T` is invertible, the
transform `T ↦ T (1 + ω T)⁻¹` is injective, with inverse `T' ↦ T' (1 - ω T')⁻¹`
(`IsUnit.mul_ringInverse_mul_ringInverse_one_add_neg_smul`). In a seminormed ring inversion is
continuous on the units (`NormedRing.continuousOn_inverse`), so the transform is a homeomorphism
onto its image. The ring need not be complete, and the scalars need no topology.

## Main results

* `IsUnit.tendsto_mul_ringInverse_one_add_smul_iff`: `Tᵢ (1 + ω Tᵢ)⁻¹ → T₀ (1 + ω T₀)⁻¹` if and
  only if `Tᵢ → T₀`.
-/

public section

open Filter Topology
open scoped Ring

namespace IsUnit

variable {R A ι : Type*} [CommRing R] [SeminormedRing A] [Algebra R A] {l : Filter ι} {ω : R}
  {T : ι → A} {T₀ : A}

private theorem tendsto_mul_ringInverse_one_add_smul (h₀ : IsUnit (1 + ω • T₀))
    (h : ∀ᶠ i in l, IsUnit (1 + ω • T i)) (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun i ↦ T i * (1 + ω • T i)⁻¹ʳ) l (𝓝 (T₀ * (1 + ω • T₀)⁻¹ʳ)) := by
  refine hT.mul ((NormedRing.continuousOn_inverse _ h₀).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨Tendsto.const_add 1 ?_, h⟩))
  simpa only [Algebra.smul_def] using hT.const_mul (algebraMap R A ω)

/-- For elements `Tᵢ` and `T₀` with `1 + ω T₀` and eventually `1 + ω Tᵢ` invertible,
`Tᵢ (1 + ω Tᵢ)⁻¹ → T₀ (1 + ω T₀)⁻¹` if and only if `Tᵢ → T₀`. -/
theorem tendsto_mul_ringInverse_one_add_smul_iff (h₀ : IsUnit (1 + ω • T₀))
    (h : ∀ᶠ i in l, IsUnit (1 + ω • T i)) :
    Tendsto (fun i ↦ T i * (1 + ω • T i)⁻¹ʳ) l (𝓝 (T₀ * (1 + ω • T₀)⁻¹ʳ)) ↔
      Tendsto T l (𝓝 T₀) := by
  refine ⟨fun hT ↦ ?_, tendsto_mul_ringInverse_one_add_smul h₀ h⟩
  -- Apply the transform with the scalar `-ω`, which undoes the one with `ω`.
  have := tendsto_mul_ringInverse_one_add_smul
    (TauCeti.isUnit_one_add_neg_smul_mul_ringInverse ω T₀)
    (.of_forall fun i ↦ TauCeti.isUnit_one_add_neg_smul_mul_ringInverse ω (T i)) hT
  rw [h₀.mul_ringInverse_mul_ringInverse_one_add_neg_smul] at this
  exact this.congr' (h.mono fun i hi ↦ hi.mul_ringInverse_mul_ringInverse_one_add_neg_smul)

end IsUnit

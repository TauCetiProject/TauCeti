/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The bounded inclusions between `lp` spaces

For `1 ≤ p ≤ q` every `ℓᵖ` family is an `ℓ^q` family, and its `ℓ^q` norm is at most its `ℓᵖ` norm.
Mathlib has the inclusion as a function `lp.inclusion` and as a linear map
`lp.inclusionLinearMap`. This file bundles it as a bounded linear map `lp.inclusionCLM` of norm at
most one, with norm exactly one as soon as one of the fibres is nontrivial.

## Main declarations

* `lp.inclusionCLM`: the inclusion `ℓᵖ → ℓ^q` as a continuous linear map.
* `lp.norm_inclusionCLM_le`, `lp.norm_inclusionCLM`: its operator norm.
-/

public section

open scoped ENNReal

namespace lp

variable {ι : Type*} {𝕜 : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p q r : ℝ≥0∞}

/-- The inclusion sends a family supported at one index to the same family. -/
@[simp]
theorem inclusion_single [DecidableEq ι] (h : p ≤ q) (i : ι) (x : E i) :
    inclusion h (lp.single p i x) = lp.single q i x :=
  lp.ext <| by simp [lp.coeFn_single]

section Ring

variable (𝕜 E) [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- The inclusion `ℓᵖ → ℓ^q`, for `1 ≤ p ≤ q`, as a continuous linear map. -/
noncomputable def inclusionCLM (h : p ≤ q) : lp E p →L[𝕜] lp E q :=
  (inclusionLinearMap 𝕜 E h).mkContinuous 1 fun f ↦ by
    simpa using norm_le_norm_of_exponent_le (g := inclusion h f)
      (zero_lt_one.trans_le Fact.out).ne' h fun _ ↦ le_rfl

@[simp]
theorem inclusionCLM_apply (h : p ≤ q) (f : lp E p) : inclusionCLM 𝕜 E h f = inclusion h f :=
  (rfl)

@[simp]
theorem toLinearMap_inclusionCLM (h : p ≤ q) :
    (inclusionCLM 𝕜 E h : lp E p →ₗ[𝕜] lp E q) = inclusionLinearMap 𝕜 E h :=
  (rfl)

@[simp]
theorem inclusionCLM_self : inclusionCLM 𝕜 E (le_refl p) = .id 𝕜 (lp E p) := by
  ext; simp

@[simp]
theorem inclusionCLM_comp_inclusionCLM (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusionCLM 𝕜 E hqr).comp (inclusionCLM 𝕜 E hpq) = inclusionCLM 𝕜 E (hpq.trans hqr) := by
  ext; simp

end Ring

section Field

variable (𝕜 E) [NontriviallyNormedField 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The inclusion `ℓᵖ → ℓ^q` is a contraction. -/
theorem norm_inclusionCLM_le (h : p ≤ q) : ‖inclusionCLM 𝕜 E h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The inclusion `ℓᵖ → ℓ^q` has norm one if some fibre `E i` is nontrivial. -/
theorem norm_inclusionCLM (h : p ≤ q) (i : ι) [Nontrivial (E i)] : ‖inclusionCLM 𝕜 E h‖ = 1 := by
  classical
  refine (norm_inclusionCLM_le 𝕜 E h).antisymm ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : E i)
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  have hle := (inclusionCLM 𝕜 E h).le_opNorm (lp.single p i x)
  rw [inclusionCLM_apply, inclusion_single, lp.norm_single hp,
    lp.norm_single (hp.trans_le h)] at hle
  exact one_le_of_le_mul_right₀ (norm_pos_iff.mpr hx) hle

end Field

end lp

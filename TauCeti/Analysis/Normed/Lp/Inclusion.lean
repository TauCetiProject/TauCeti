/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The bounded inclusions between `lp` spaces

For `1 ≤ p ≤ q` every `ℓᵖ` family is an `ℓ^q` family, and its `ℓ^q` norm is at most its `ℓᵖ` norm.
Mathlib has the inclusion as a function `lp.inclusion` and as a linear map
`lp.inclusionLinearMap`. This file bundles it as a bounded linear map `lp.inclusionCLM` of norm at
most one, with norm exactly one as soon as one of the fibres is nontrivial.

For real or complex scalars, compressing the inclusion `ℓ¹ → ℓ∞` to `m` coordinates gives `m⁻¹`
times the identity of `m`-dimensional Euclidean space: this multiple of the identity factors
through the inclusion by two contractions.

## Main declarations

* `lp.inclusionCLM`: the inclusion `ℓᵖ → ℓ^q` as a continuous linear map.
* `lp.norm_inclusionCLM_le`, `lp.norm_inclusionCLM`: its operator norm.
* `lp.exists_comp_inclusionCLM_comp_eq_inv_card_smul_id`: `(card κ)⁻¹` times the identity of
  `EuclideanSpace 𝕜 κ` factors through `ℓ¹(ι) → ℓ∞(ι)` by contractions, for a finite `κ` embedded
  in `ι`.

## References

* M. Ullrich, Lean-SNumbers (Apache-2.0), <https://github.com/mario-ullrich/Lean-SNumbers>,
  blueprint Chapter 8: an earlier Lean formalization of the compression to finitely many
  coordinates, used there for the Hilbert numbers of the inclusion `ℓ¹ → ℓ∞`.
-/

public section

open scoped ENNReal lp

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

section Compression

variable (𝕜) [RCLike 𝕜] {κ : Type*} [Fintype κ]

/-- **Compression of `ℓ¹ → ℓ∞` to finitely many coordinates.** For a finite family of distinct
coordinates, given by `f : κ ↪ ι`, the operator `(card κ)⁻¹ • id` on `EuclideanSpace 𝕜 κ` factors
through the inclusion `ℓ¹(ι) → ℓ∞(ι)` by operators of norm at most one. -/
theorem exists_comp_inclusionCLM_comp_eq_inv_card_smul_id (f : κ ↪ ι) :
    ∃ (A : EuclideanSpace 𝕜 κ →L[𝕜] ℓ¹(ι, 𝕜)) (B : ℓ^∞(ι, 𝕜) →L[𝕜] EuclideanSpace 𝕜 κ),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ B ∘L inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞) ∘L A =
        (Fintype.card κ : 𝕜)⁻¹ • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 κ) := by
  classical
  let c : 𝕜 := ((√(Fintype.card κ))⁻¹ : ℝ)
  have hc : ‖c‖ = (√(Fintype.card κ))⁻¹ := by simp [c, abs_of_nonneg]
  let A₀ : EuclideanSpace 𝕜 κ →L[𝕜] ℓ¹(ι, 𝕜) :=
    ∑ i, lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ 𝕜) 1 (f i) ∘L EuclideanSpace.proj i
  let B₀ : ℓ^∞(ι, 𝕜) →L[𝕜] EuclideanSpace 𝕜 κ :=
    (EuclideanSpace.equiv κ 𝕜).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) ∞ (f i)
  have hA₀ (x : EuclideanSpace 𝕜 κ) : A₀ x = ∑ i, lp.single 1 (f i) (x i) := by
    simp [A₀]
  have hB₀ (y : ℓ^∞(ι, 𝕜)) (i : κ) : B₀ y i = y (f i) := by
    simp [B₀, lp.evalCLM_apply]
  refine ⟨c • A₀, c • B₀, ?_, ?_, ?_⟩
  · -- `∑ |xᵢ| ≤ √m ‖x‖₂` by Cauchy–Schwarz.
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [smul_apply, norm_smul, hc, one_mul, hA₀]
    refine inv_mul_le_of_le_mul₀ (by positivity) (by positivity) ?_
    exact (norm_sum_le _ _).trans
      ((PiLp.sum_norm_le_sqrt_card_mul_norm x).trans_eq' (by simp [lp.norm_single]))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [smul_apply, norm_smul, hc, one_mul]
    refine inv_mul_le_of_le_mul₀ (by positivity) (by positivity) ?_
    refine PiLp.norm_le_sqrt_card_mul_of_forall_norm_le fun i ↦ ?_
    rw [hB₀]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero y (f i)
  · have hcc : c * c = (Fintype.card κ : 𝕜)⁻¹ := by
      rw [← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
      simp
    ext x i
    have hcoord : A₀ x (f i) = x i := by
      rw [hA₀, lp.sum_single_apply_of_injOn_of_mem f.injective.injOn (Finset.mem_univ i)]
    simp [hB₀, hcoord, ← hcc, mul_assoc]

end Compression

end lp

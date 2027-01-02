/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice

/-!
# Wiener amalgam estimates on Euclidean space

The sum of local suprema on the integer translates of the closed unit cube controls
sampling at one arbitrary point of each cube. Conversely, uniform bounds on such finite
sample sums control the amalgam norm. Translates of a Schwartz function have uniformly
bounded amalgam norm.

See Faulhuber, *Time-Frequency Analysis*, Definition 8.23, p. 116. We take ordinary
suprema, which agree with the essential suprema there for continuous functions.
-/

public section

noncomputable section

open scoped ENNReal SchwartzMap

namespace TauCeti

variable {ι F : Type*}

local notation "V" => EuclideanSpace ℝ ι
local notation "Q" => Set.Icc (0 : ι → ℝ) 1

/-- The extended Wiener amalgam norm, the sum of the suprema of the norm over
the integer translates of the closed unit cube. -/
def wienerAmalgamENorm [ENorm F] (u : V → F) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, ⨆ t : Q, ‖u (WithLp.toLp 2 fun i ↦ t.val i + k i)‖ₑ

theorem wienerAmalgamENorm_def [ENorm F] (u : V → F) :
    wienerAmalgamENorm u =
      ∑' k : ι → ℤ, ⨆ t : Q, ‖u (WithLp.toLp 2 fun i ↦ t.val i + k i)‖ₑ :=
  (rfl)

@[simp] theorem wienerAmalgamENorm_zero [TopologicalSpace F] [ESeminormedAddMonoid F] :
    wienerAmalgamENorm (0 : V → F) = 0 := by
  simp [wienerAmalgamENorm]

/-- The triangle inequality holds even when some cube suprema are infinite. -/
theorem wienerAmalgamENorm_add_le [TopologicalSpace F] [ESeminormedAddMonoid F]
    (u v : V → F) :
    wienerAmalgamENorm (u + v) ≤ wienerAmalgamENorm u + wienerAmalgamENorm v := by
  rw [wienerAmalgamENorm, wienerAmalgamENorm, wienerAmalgamENorm, ← tsum_add]
  refine tsum_le_tsum fun k ↦ iSup_le fun t ↦ ?_
  rw [Pi.add_apply]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_) <;> exact le_iSup_of_le t le_rfl

/-- The amalgam norm is homogeneous under actions with multiplicative extended norm. -/
@[simp] theorem wienerAmalgamENorm_const_smul {𝕜 : Type*} [ENorm 𝕜] [ENorm F]
    [SMul 𝕜 F] [ENormSMulClass 𝕜 F] (c : 𝕜) (u : V → F) :
    wienerAmalgamENorm (c • u) = ‖c‖ₑ * wienerAmalgamENorm u := by
  simp only [wienerAmalgamENorm, Pi.smul_apply, eNorm_smul, ← ENNReal.mul_iSup,
    ENNReal.tsum_mul_left]

/-- The amalgam norm is bounded by `C` exactly when every finite sum of samples,
with one sample taken independently in each cube, is bounded by `C`. -/
theorem wienerAmalgamENorm_le_iff [ENorm F] (u : V → F) {C : ℝ≥0∞} :
    wienerAmalgamENorm u ≤ C ↔
      ∀ (s : Finset (ι → ℤ)) (t : (ι → ℤ) → Q),
        ∑ k ∈ s, ‖u (WithLp.toLp 2 fun i ↦ (t k).val i + k i)‖ₑ ≤ C := by
  let a (k : ι → ℤ) (x : Q) := ‖u (WithLp.toLp 2 fun i ↦ x.val i + k i)‖ₑ
  have he (k : ι → ℤ) : ⨆ x, a k x = ⨆ t : (ι → ℤ) → Q, a k (t k) :=
    (Function.Surjective.iSup_comp (f := fun t : (ι → ℤ) → Q ↦ t k)
      (fun x ↦ ⟨fun _ ↦ x, rfl⟩) (a k)).symm
  have hd : ∀ t r : (ι → ℤ) → Q, ∃ v : (ι → ℤ) → Q,
      ∀ k, a k (t k) ≤ a k (v k) ∧ a k (r k) ≤ a k (v k) := by
    refine fun t r ↦ ⟨fun k ↦ if a k (t k) ≤ a k (r k) then r k else t k, fun k ↦ ?_⟩
    dsimp only
    split
    · exact ⟨by assumption, le_rfl⟩
    · exact ⟨le_rfl, le_of_not_ge (by assumption)⟩
  rw [wienerAmalgamENorm, tsum_eq_iSup_sum, iSup_le_iff]
  refine forall_congr' fun s ↦ ?_
  have hh : ∑ k ∈ s, ⨆ x, a k x = ⨆ t : (ι → ℤ) → Q, ∑ k ∈ s, a k (t k) := by
    simp_rw [he]
    exact ENNReal.finsetSum_iSup (f := fun k (t : (ι → ℤ) → Q) ↦ a k (t k)) hd
  rw [hh, iSup_le_iff]

/-- For a nonnegative real bound, the finite-sample criterion may be stated with real sums. -/
theorem wienerAmalgamENorm_le_ofReal_iff [SeminormedAddGroup F] (u : V → F) {C : ℝ}
    (hC : 0 ≤ C) :
    wienerAmalgamENorm u ≤ ENNReal.ofReal C ↔
      ∀ (s : Finset (ι → ℤ)) (t : (ι → ℤ) → Q),
        ∑ k ∈ s, ‖u (WithLp.toLp 2 fun i ↦ (t k).val i + k i)‖ ≤ C := by
  simp only [wienerAmalgamENorm_le_iff, ← ofReal_norm,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, ENNReal.ofReal_le_ofReal_iff hC]

end TauCeti

open TauCeti

namespace SchwartzMap

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "V" => EuclideanSpace ℝ ι
local notation "Q" => Set.Icc (0 : ι → ℝ) 1

/-- All translates of a Schwartz function have uniformly bounded Wiener amalgam norm. -/
theorem exists_wienerAmalgamENorm_comp_add_right_le (f : 𝓢(V, F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V, wienerAmalgamENorm (fun y ↦ f (y + x)) ≤ ENNReal.ofReal C := by
  let b := EuclideanSpace.basisFun ι ℝ
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousOn
  obtain ⟨u, hu, hle⟩ := ZLattice.exists_summable_forall_norm_poisson_left_le
    (Submodule.span ℤ (Set.range b.toBasis)) f (R + R)
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hu₀ (ℓ) : 0 ≤ u ℓ := (norm_nonneg _).trans
    (hle ℓ 0 (mem_closedBall_zero_iff.mpr (by simpa using add_nonneg hR₀ hR₀)))
  refine ⟨∑' ℓ, u ℓ, tsum_nonneg hu₀, fun x ↦
    (wienerAmalgamENorm_le_ofReal_iff _ (tsum_nonneg hu₀)).2 fun s t ↦ ?_⟩
  let n : ι → ℤ := fun i ↦ ⌊x i⌋
  let r : ι → ℝ := fun i ↦ Int.fract (x i)
  have hr : r ∈ Q := ⟨fun i ↦ Int.fract_nonneg _, fun i ↦ (Int.fract_lt_one _).le⟩
  let e := (Equiv.addRight n).toEmbedding.trans b.latticeEquiv.toEquiv.toEmbedding
  refine le_trans ?_ (hu.sum_le_tsum (s.map e) fun k _ ↦ hu₀ k)
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hball : WithLp.toLp 2 (t k).val + WithLp.toLp 2 r ∈ Metric.closedBall (0 : V) (R + R) :=
    mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
      (add_le_add (hR _ (t k).property) (hR _ hr)))
  refine le_trans (le_of_eq ?_) (hle (e k) _ hball)
  have he (i : ι) : (e k : V) i = (k i : ℝ) + n i := by
    have h := b.repr_latticeEquiv (k + n) i
    rw [EuclideanSpace.basisFun_repr, Pi.add_apply, Int.cast_add] at h
    exact h
  congr 2
  ext i
  simp only [PiLp.add_apply, he, r, n]
  rw [add_add_add_comm, Int.fract_add_floor]

end SchwartzMap

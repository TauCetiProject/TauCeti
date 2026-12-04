/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# The cube map and the invertibility hypothesis of the Hölder inverse function theorem

The cube map `x ↦ x³` on `ℝ` is a smooth bijection (`Examples.HolderCube.contMDiff_cube`,
`Examples.HolderCube.bijective_cube`) whose derivative vanishes at the interior point `0`
(`Examples.HolderCube.mfderiv_cube_zero`). Its inverse, the real cube root
`Examples.HolderCube.cubeRoot`, is `C^{0,1/3}` (`Examples.HolderCube.contMDiffHolder_cubeRoot`)
and is not differentiable at `0` (`Examples.HolderCube.not_mdifferentiableAt_cubeRoot_zero`), so
it is not `C^{k,α}` at `0` for any `k ≥ 1`
(`Examples.HolderCube.not_contMDiffHolderAt_cubeRoot_zero`). A smooth bijection whose
differential is not invertible at one point therefore need not have a differentiable inverse: the
invertibility hypotheses of the inverse function theorems for `C^{k,α}` maps cannot be dropped.

The Hölder bound for the cube root comes from the inequality `|u - v|³ ≤ 4 |u³ - v³|`
(`Examples.HolderCube.abs_sub_pow_three_le`), which holds because
`4 (u² + u v + v²) - (u - v)² = 3 (u + v)²` is nonnegative.
-/
public section

open Set
open scoped Manifold NNReal Topology ContDiff

namespace TauCeti.Examples.HolderCube

/-- The real cube root, `y ↦ sign(y) |y|^{1/3}`. -/
noncomputable def cubeRoot (y : ℝ) : ℝ :=
  SignType.sign y * |y| ^ (1 / 3 : ℝ)

/-- The defining formula of `cubeRoot`. -/
theorem cubeRoot_def (y : ℝ) : cubeRoot y = SignType.sign y * |y| ^ (1 / 3 : ℝ) := by
  rw [cubeRoot]

/-- The cube of the cube root is the identity. -/
theorem cubeRoot_pow_three (y : ℝ) : cubeRoot y ^ 3 = y := by
  have h : (|y| ^ (1 / 3 : ℝ)) ^ 3 = |y| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
    norm_num
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [cubeRoot_def, sign_neg hy, mul_pow, h, abs_of_neg hy]
    norm_num
  · simp [cubeRoot_def]
  · rw [cubeRoot_def, sign_pos hy, mul_pow, h, abs_of_pos hy]
    norm_num

/-- The cube root of a cube is the original number. -/
theorem cubeRoot_pow_three_left (x : ℝ) : cubeRoot (x ^ 3) = x :=
  (Odd.strictMono_pow (R := ℝ) (by decide)).injective (cubeRoot_pow_three (x ^ 3))

/-- The cube map is a bijection of `ℝ`. -/
theorem bijective_cube : Function.Bijective fun x : ℝ ↦ x ^ 3 :=
  ⟨(Odd.strictMono_pow (R := ℝ) (by decide)).injective,
    fun y ↦ ⟨cubeRoot y, cubeRoot_pow_three y⟩⟩

/-- The cube map is smooth. -/
theorem contMDiff_cube : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun x : ℝ ↦ x ^ 3 :=
  contMDiff_iff_contDiff.2 (contDiff_id.pow 3)

/-- The differential of the cube map vanishes at `0`. -/
theorem mfderiv_cube_zero : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0 = 0 := by
  rw [mfderiv_eq_fderiv]
  ext
  simp [(hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt.fderiv]

/-- The differential of the cube map at `0` is not invertible. -/
theorem not_isInvertible_mfderiv_cube_zero :
    ¬ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0).IsInvertible := by
  rw [mfderiv_cube_zero]
  rintro ⟨e, he⟩
  have h : e (1 : ℝ) = 0 := by rw [← ContinuousLinearEquiv.coe_coe, he]; rfl
  have h1 : (1 : ℝ) = 0 := e.injective (h.trans (map_zero e).symm)
  exact one_ne_zero h1

/-- `|u - v|³ ≤ 4 |u³ - v³|`, since `4 (u² + u v + v²) - (u - v)² = 3 (u + v)² ≥ 0`. -/
theorem abs_sub_pow_three_le (u v : ℝ) : |u - v| ^ 3 ≤ 4 * |u ^ 3 - v ^ 3| := by
  have hfac : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
  have hq : (u - v) ^ 2 ≤ 4 * (u ^ 2 + u * v + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
  have hq0 : 0 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]
  rw [hfac, abs_mul, abs_of_nonneg hq0, pow_succ', sq_abs]
  calc |u - v| * (u - v) ^ 2 ≤ |u - v| * (4 * (u ^ 2 + u * v + v ^ 2)) :=
        mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = 4 * (|u - v| * (u ^ 2 + u * v + v ^ 2)) := by ring

/-- The cube root is `1/3`-Hölder with constant `2`: `|∛a - ∛b| ≤ 2 |a - b|^{1/3}`. -/
theorem holderWith_cubeRoot : HolderWith 2 (1 / 3) cubeRoot := by
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun a _ b _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq]
  set u := cubeRoot a
  set v := cubeRoot b
  have hab : a - b = u ^ 3 - v ^ 3 := by rw [cubeRoot_pow_three, cubeRoot_pow_three]
  have hexp : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  rw [hexp, NNReal.coe_ofNat, hab]
  have hkey := abs_sub_pow_three_le u v
  -- Take cube roots of `|u - v|³ ≤ 4 |u³ - v³|`.
  have hroot : |u - v| ≤ 4 ^ (1 / 3 : ℝ) * |u ^ 3 - v ^ 3| ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    calc |u - v| = (|u - v| ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          norm_num
      _ ≤ (4 * |u ^ 3 - v ^ 3|) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hkey (by norm_num)
  have h4 : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    rw [show (2 : ℝ) = (2 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  exact hroot.trans (mul_le_mul_of_nonneg_right h4 (by positivity))

/-- The cube root is continuous. -/
theorem continuous_cubeRoot : Continuous cubeRoot :=
  holderWith_cubeRoot.continuous (by norm_num)

/-- **The cube root is `C^{0,1/3}`.** -/
theorem contMDiffHolder_cubeRoot : ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 0 (1 / 3) cubeRoot := by
  refine contMDiffHolder_iff.2 fun x ↦ contMDiffHolderAt_iff.2 ?_
  refine ⟨continuous_cubeRoot.continuousAt, 1, one_pos, 2, by simp, ?_, ?_⟩
  · rw [Nat.cast_zero, contDiffOn_zero]
    exact continuous_cubeRoot.continuousOn
  · rw [holderOnWith_iteratedFDerivWithin_zero_iff]
    simpa [writtenInExtChartAt] using holderWith_cubeRoot.holderOnWith _

/-- **The cube root is not differentiable at `0`**: otherwise the chain rule applied to
`(∛y)³ = y` would give `1 = 3 (∛0)² · ∛'(0) = 0`. -/
theorem not_mdifferentiableAt_cubeRoot_zero : ¬ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) cubeRoot 0 := by
  intro h
  rw [mdifferentiableAt_iff_differentiableAt] at h
  have hcomp : HasDerivAt (fun y ↦ cubeRoot y ^ 3)
      ((3 : ℕ) * cubeRoot 0 ^ (3 - 1) * deriv cubeRoot 0) 0 :=
    h.hasDerivAt.pow 3
  have hid : HasDerivAt (fun y ↦ cubeRoot y ^ 3) 1 0 := by
    simpa only [cubeRoot_pow_three] using hasDerivAt_id' (0 : ℝ)
  have h0 : cubeRoot 0 = 0 := by simp [cubeRoot_def]
  have := hcomp.unique hid
  simp [h0] at this

/-- The cube root is not `C^{k,α}` at `0` for any `k ≥ 1` and any `α`. -/
theorem not_contMDiffHolderAt_cubeRoot_zero {k : ℕ} (hk : 1 ≤ k) (α : ℝ≥0) :
    ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) k α cubeRoot 0 :=
  fun h ↦ not_mdifferentiableAt_cubeRoot_zero
    (h.contMDiffAt.mdifferentiableAt (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)))

end TauCeti.Examples.HolderCube

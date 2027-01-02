/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.PDE.YangMills.HeatFlow.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# A spatially constant Yang–Mills heat flow with values in the quaternions

On `ℝ⁴` let `A₁ = f(s) i`, `A₂ = f(s) j`, `A₃ = f(s) k`, `A₄ = 0` and `A_s = 0`, where
`f(s) = (1 + 16 s)^(-1/2)` is the solution of `f' = -8 f³`, `f(0) = 1`. This is a covariant
Yang–Mills heat flow on `(-1/16, ∞)`, with a nonabelian curvature.

It fixes the order of the curvature indices in the curvature equation
`D_sF_{ij} - D^ℓD_ℓF_{ij} = -2 ∑ ℓ, [F_{iℓ}, F_{jℓ}]`. At `s = 0` one has `F₁₂ = 2k`, `F₁₃ = -2j`,
`F₂₃ = 2i`, `D_sF₁₂ = -32k` and `D^ℓD_ℓF₁₂ = -16k`, and the right-hand side is
`-2 [F₁₃, F₂₃] = -16k`. With one of the curvature pairs reversed it would be `16k`.
-/

public section

noncomputable section

open ContinuousLinearMap Set
open scoped ContDiff Quaternion Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.QuaternionHeatFlow

/-- Four-dimensional Euclidean space. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The `i`-th standard basis vector of `ℝ⁴`. -/
local notation "𝐞" => EuclideanSpace.basisFun (Fin 4) ℝ

/-- The solution `(1 + 16 s)^(-1/2)` of `f' = -8 f³`. -/
def amplitude (s : ℝ) : ℝ := (√(1 + 16 * s))⁻¹

/-- The amplitude is `(1 + 16 s)^(-1/2)`. -/
theorem amplitude_def (s : ℝ) : amplitude s = (√(1 + 16 * s))⁻¹ :=
  (rfl)

private theorem amplitude_zero : amplitude 0 = 1 := by simp [amplitude]

private theorem contDiffAt_amplitude {s : ℝ} (hs : -1 / 16 < s) : ContDiffAt ℝ ∞ amplitude s := by
  have h : 0 < 1 + 16 * s := by linarith
  exact ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt h.ne').inv
    (Real.sqrt_pos.2 h).ne'

private theorem hasDerivAt_amplitude {s : ℝ} (hs : -1 / 16 < s) :
    HasDerivAt amplitude (-8 * amplitude s ^ 3) s := by
  have h : 0 < 1 + 16 * s := by linarith
  have h' : HasDerivAt amplitude _ s := (hasDerivAt_inv (Real.sqrt_pos.2 h).ne').comp s
    ((((hasDerivAt_id' s).const_mul 16).const_add 1).sqrt h.ne')
  refine h'.congr_deriv ?_
  have := (Real.sqrt_pos.2 h).ne'
  simp only [amplitude]
  field_simp
  norm_num

/-! ### Spatially constant connections with values in a normed algebra -/

section Constant

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The connection `(1 + 16 s)^(-1/2) T` on `ℝ × ℝ⁴`, for a constant one-form `T` on `ℝ⁴`. Its
`s`-component is `0`. -/
def spatiallyConstantConnection (T : ℝ⁴ →L[ℝ] 𝔸) (z : ℝ × ℝ⁴) : ℝ × ℝ⁴ →L[ℝ] 𝔸 :=
  amplitude z.1 • T ∘L ContinuousLinearMap.snd ℝ ℝ ℝ⁴

variable {s : ℝ} (T : ℝ⁴ →L[ℝ] 𝔸) (x u v w : ℝ⁴)

/-- The value of the connection on a space-time vector `(a, v)`. -/
@[simp]
theorem spatiallyConstantConnection_apply (z : ℝ × ℝ⁴) (a : ℝ) :
    spatiallyConstantConnection T z (a, v) = amplitude z.1 • T v := by
  simp [spatiallyConstantConnection]

private theorem contDiffAt_spatiallyConstantConnection (hs : -1 / 16 < s) :
    ContDiffAt ℝ ∞ (spatiallyConstantConnection T) (s, x) := by
  have h : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ⁴ ↦ amplitude z.1) (s, x) :=
    ContDiffAt.comp (g := amplitude) (f := Prod.fst) (s, x) (contDiffAt_amplitude hs)
      contDiffAt_fst
  exact h.smul contDiffAt_const

/-- The covariant derivative of a function `g(s) c` of the heat time. -/
private theorem covariantDerivative_smul {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' s) (c : 𝔸)
    (a : ℝ) :
    connectionCovariantDerivative ℝ (spatiallyConstantConnection T) (fun z ↦ g z.1 • c) (s, x)
        (a, v) =
      (a * g') • c + (amplitude s * g s) • ⁅T v, c⁆ := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ⁴ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ⁴) (s, x) :=
    hasFDerivAt_fst
  have h : HasFDerivAt (fun z : ℝ × ℝ⁴ ↦ g z.1 • c) _ (s, x) :=
    (HasDerivAt.comp_hasFDerivAt (s, x) hg hfst).smul_const c
  rw [connectionCovariantDerivative_apply, h.fderiv, spatiallyConstantConnection_apply]
  simp [Ring.lie_def, smul_sub, smul_smul, mul_comm]

/-- The curvature `F_{(a, v), (0, w)} = a f' T_w + f² [T_v, T_w]`. -/
private theorem curvature (hs : -1 / 16 < s) (a : ℝ) :
    connectionCurvature ℝ (spatiallyConstantConnection T) (s, x) (a, v) (0, w) =
      (a * (-8 * amplitude s ^ 3)) • T w + amplitude s ^ 2 • ⁅T v, T w⁆ := by
  have hA : DifferentiableAt ℝ (spatiallyConstantConnection T) (s, x) :=
    (contDiffAt_spatiallyConstantConnection T x hs).differentiableAt (by simp)
  have h := covariantDerivative_smul T x w (hasDerivAt_amplitude hs) (T v) 0
  have h' := covariantDerivative_smul T x v (hasDerivAt_amplitude hs) (T w) a
  rw [connectionCovariantDerivative_apply] at h'
  rw [connectionCurvature_apply_eq_fderiv_sub hA, ← fderiv_clm_apply_const_apply hA]
  simp only [spatiallyConstantConnection_apply] at h' ⊢
  rw [h, eq_sub_of_add_eq h']
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, zero_mul, zero_smul, zero_add, pow_two,
    smul_sub, smul_smul]
  abel

/-- Near `(s, x)` the curvature in space directions is `F_{vw} = f² [T_v, T_w]`. -/
private theorem curvature_eventuallyEq (hs : -1 / 16 < s) :
    (fun z ↦ connectionCurvature ℝ (spatiallyConstantConnection T) z (0, v) (0, w)) =ᶠ[𝓝 (s, x)]
      fun z ↦ amplitude z.1 ^ 2 • ⁅T v, T w⁆ := by
  filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hs, mem_univ x⟩ :
    (s, x) ∈ Ioi (-1 / 16 : ℝ) ×ˢ univ)] with z hz
  rw [curvature T z.2 v w hz.1, zero_mul, zero_smul, zero_add]

/-- `D_uF_{vw} = f³ [T_u, [T_v, T_w]]` in the space directions. -/
private theorem covariantDerivative_curvature (hs : -1 / 16 < s) :
    connectionCovariantDerivative ℝ (spatiallyConstantConnection T)
      (fun z ↦ connectionCurvature ℝ (spatiallyConstantConnection T) z (0, v) (0, w)) (s, x)
        (0, u) =
        amplitude s ^ 3 • ⁅T u, ⁅T v, T w⁆⁆ := by
  rw [connectionCovariantDerivative_congr rfl (curvature_eventuallyEq T x v w hs),
    covariantDerivative_smul (g := fun s ↦ amplitude s ^ 2) T x u
      ((hasDerivAt_amplitude hs).pow 2), zero_mul, zero_smul, zero_add, ← pow_succ']

/-- If `∑ ℓ, [T_ℓ, [T_ℓ, T_v]] = -8 T_v`, then `(1 + 16 s)^(-1/2) T` is a covariant Yang–Mills heat
flow on `(-1/16, ∞)`. -/
theorem isCovariantYangMillsHeatFlow_spatiallyConstantConnection
    (hT : ∀ v, ∑ i, ⁅T (𝐞 i), ⁅T (𝐞 i), T v⁆⁆ = (-8 : ℝ) • T v) :
    IsCovariantYangMillsHeatFlow (Ioi (-1 / 16)) (spatiallyConstantConnection T) := by
  rw [isCovariantYangMillsHeatFlow_iff_forall 𝐞]
  refine ⟨fun z hz ↦ (contDiffAt_spatiallyConstantConnection T z.2 hz.1).contDiffWithinAt, ?_⟩
  intro s hs x v
  rw [interior_Ioi, mem_Ioi] at hs
  rw [curvature T x 0 v hs, curvatureDivergence_def, Finset.sum_congr rfl fun i _ ↦
    covariantDerivative_curvature T x _ _ v hs, ← Finset.smul_sum, hT, smul_smul, map_zero,
    zero_lie, smul_zero, add_zero]
  ring_nf

/-- The curvature at `s = 0`. -/
private theorem curvature_zero :
    connectionCurvature ℝ (spatiallyConstantConnection T) (0, x) (0, v) (0, w) = ⁅T v, T w⁆ := by
  rw [curvature T x v w (by norm_num) 0, zero_mul, zero_smul, zero_add, amplitude_zero, one_pow,
    one_smul]

/-- `D_sF_{vw} = -16 [T_v, T_w]` at `s = 0`. -/
private theorem covariantDerivative_curvature_zero :
    connectionCovariantDerivative ℝ (spatiallyConstantConnection T)
      (fun z ↦ connectionCurvature ℝ (spatiallyConstantConnection T) z (0, v) (0, w)) (0, x)
        (1, 0) =
        (-16 : ℝ) • ⁅T v, T w⁆ := by
  have hs : (-1 / 16 : ℝ) < 0 := by norm_num
  rw [connectionCovariantDerivative_congr rfl (curvature_eventuallyEq T x v w hs),
    covariantDerivative_smul (g := fun s ↦ amplitude s ^ 2) T x 0
      ((hasDerivAt_amplitude hs).pow 2), amplitude_zero, map_zero, zero_lie, smul_zero, add_zero]
  norm_num

/-- `D^ℓD_ℓF_{vw} = ∑ ℓ, [T_ℓ, [T_ℓ, [T_v, T_w]]]` at `s = 0`. -/
private theorem laplacian_curvature_zero :
    connectionLaplacian (fun i ↦ (0, 𝐞 i)) (spatiallyConstantConnection T)
      (fun z ↦ connectionCurvature ℝ (spatiallyConstantConnection T) z (0, v) (0, w)) (0, x) =
        ∑ i, ⁅T (𝐞 i), ⁅T (𝐞 i), ⁅T v, T w⁆⁆⁆ := by
  have hs : (-1 / 16 : ℝ) < 0 := by norm_num
  rw [connectionLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun z ↦ connectionCovariantDerivative ℝ (spatiallyConstantConnection T)
      (fun z ↦ connectionCurvature ℝ (spatiallyConstantConnection T) z (0, v) (0, w)) z (0, 𝐞 i))
      =ᶠ[𝓝 (0, x)] fun z ↦ amplitude z.1 ^ 3 • ⁅T (𝐞 i), ⁅T v, T w⁆⁆ := by
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hs, mem_univ x⟩ :
      ((0 : ℝ), x) ∈ Ioi (-1 / 16 : ℝ) ×ˢ univ)] with z hz
    exact covariantDerivative_curvature T z.2 _ v w hz.1
  rw [connectionCovariantDerivative_congr rfl hev,
    covariantDerivative_smul (g := fun s ↦ amplitude s ^ 3) T x _
      ((hasDerivAt_amplitude hs).pow 3), amplitude_zero, zero_mul, zero_smul, zero_add, one_pow,
    one_mul, one_smul]

end Constant

/-! ### The quaternionic flow -/

/-- The constant one-form `i dx¹ + j dx² + k dx³` on `ℝ⁴`. -/
def quaternionForm : ℝ⁴ →L[ℝ] ℍ :=
  (EuclideanSpace.proj 0).smulRight (⟨0, 1, 0, 0⟩ : ℍ) +
    (EuclideanSpace.proj 1).smulRight (⟨0, 0, 1, 0⟩ : ℍ) +
      (EuclideanSpace.proj 2).smulRight (⟨0, 0, 0, 1⟩ : ℍ)

/-- The value of the one-form on a vector, as a quaternion. -/
@[simp]
theorem quaternionForm_apply (v : ℝ⁴) : quaternionForm v = ⟨0, v 0, v 1, v 2⟩ := by
  ext <;> simp [quaternionForm]

/-- **A spatially constant Yang–Mills heat flow**: the connection
`(1 + 16 s)^(-1/2) (i dx¹ + j dx² + k dx³)` is a covariant Yang–Mills heat flow on `(-1/16, ∞)`. -/
theorem isCovariantYangMillsHeatFlow_quaternionForm :
    IsCovariantYangMillsHeatFlow (Ioi (-1 / 16)) (spatiallyConstantConnection quaternionForm) := by
  refine isCovariantYangMillsHeatFlow_spatiallyConstantConnection _ fun v ↦ ?_
  ext <;> simp [quaternionForm_apply, Fin.sum_univ_four, Ring.lie_def] <;> ring

variable (x : ℝ⁴)

/-- The curvature of the quaternionic flow, as a function of its indices. -/
local notation "F" => fun z i j ↦
  connectionCurvature ℝ (spatiallyConstantConnection quaternionForm) z (0, 𝐞 i) (0, 𝐞 j)

/-- `F₁₂ = 2k` at `s = 0`. -/
example : F (0, x) 0 1 = ⟨0, 0, 0, 2⟩ := by
  simp only [curvature_zero]
  ext <;> norm_num [quaternionForm_apply, Ring.lie_def]

/-- `F₁₃ = -2j` at `s = 0`. -/
example : F (0, x) 0 2 = ⟨0, 0, -2, 0⟩ := by
  simp only [curvature_zero]
  ext <;> norm_num [quaternionForm_apply, Ring.lie_def]

/-- `F₂₃ = 2i` at `s = 0`. -/
example : F (0, x) 1 2 = ⟨0, 2, 0, 0⟩ := by
  simp only [curvature_zero]
  ext <;> norm_num [quaternionForm_apply, Ring.lie_def]

/-- `D_sF₁₂ = -32k` at `s = 0`. -/
example : connectionCovariantDerivative ℝ (spatiallyConstantConnection quaternionForm)
    (fun z ↦ F z 0 1) (0, x) (1, 0) = ⟨0, 0, 0, -32⟩ := by
  simp only [covariantDerivative_curvature_zero]
  ext <;> norm_num [quaternionForm_apply, Ring.lie_def]

/-- `D^ℓD_ℓF₁₂ = -16k` at `s = 0`. -/
example : connectionLaplacian (fun i ↦ (0, 𝐞 i)) (spatiallyConstantConnection quaternionForm)
    (fun z ↦ F z 0 1) (0, x) = ⟨0, 0, 0, -16⟩ := by
  simp only [laplacian_curvature_zero]
  ext <;> norm_num [quaternionForm_apply, Ring.lie_def, Fin.sum_univ_four]

/-- `2 ∑ ℓ, [F_{1ℓ}, F_{2ℓ}] = 16k` at `s = 0`. -/
example : 2 • ∑ i, ⁅F (0, x) 0 i, F (0, x) 1 i⁆ = ⟨0, 0, 0, 16⟩ := by
  simp only [curvature_zero]
  ext <;> norm_num [quaternionForm_apply, Ring.lie_def, Fin.sum_univ_four]

end TauCeti.QuaternionHeatFlow

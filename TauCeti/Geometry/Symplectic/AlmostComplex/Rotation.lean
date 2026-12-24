/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
public import TauCeti.Analysis.ODE.DysonSeries

/-!
# Rotations along the complex lines of an almost complex structure

An almost complex structure `J` on a real vector space `V` makes each plane spanned by a nonzero
vector `x` and `J x` a complex line, on which `cos θ • x + sin θ • J x` is the multiple of `x` by
`e^{iθ}`. This file treats the rotations `t ↦ cos (θ t) x + sin (θ t) J x` as the flow of the
linear vector field `θ J`:

* the rotation solves the linear differential equation `γ' = θ J γ`
  (`TauCeti.AlmostComplexStructure.hasDerivAt_cos_smul_add_sin_smul`), as do the rotation
  operators `cos (θ t) + sin (θ t) J` themselves
  (`TauCeti.AlmostComplexStructure.hasDerivAt_rotation_cos_sin`), so that they are the
  propagator (`TauCeti.dysonSeriesLeft`) of the constant generator `θ J`
  (`TauCeti.AlmostComplexStructure.dysonSeriesLeft_smul_eq_rotation`, and
  `TauCeti.AlmostComplexStructure.dysonSeriesLeft_neg_smul_eq_rotation_neg` for `-θ J`); the
  rotation carries `R_c⁻¹ L₀ ∩ L₁` onto `L₀ ∩ R_c L₁`
  (`TauCeti.AlmostComplexStructure.map_rotationEquiv_map_rotation_neg_inf`), so that `R_c⁻¹ L₀` is
  transverse to `L₁` exactly when `L₀` is transverse to `R_c L₁`
  (`TauCeti.AlmostComplexStructure.disjoint_map_rotation_neg_iff`); the path of rotations
  is smooth (`TauCeti.AlmostComplexStructure.contDiff_rotation_cos_sin`) with derivative bounded by
  `|θ| ‖J‖ (1 + ‖J‖)` (`TauCeti.AlmostComplexStructure.norm_deriv_rotation_cos_sin_le`), and on a
  finite-dimensional space every solution is the rotation of its initial value
  (`TauCeti.AlmostComplexStructure.eq_cos_smul_add_sin_smul_of_hasDerivAt`);
* for `x ≠ 0`, the rotation has period `T` exactly when `θ T` is an integer multiple of `2π`
  (`TauCeti.AlmostComplexStructure.periodic_cos_smul_add_sin_smul_iff`), since `x` and `J x` are
  linearly independent (`TauCeti.AlmostComplexStructure.linearIndependent_pair`).

These rotations are the Hamiltonian flows of the quadratic Hamiltonians `a ‖x‖²` on a symplectic
vector space with a compatible complex structure, and the Reeb flow of its unit sphere.
-/

public section

open Function Real

namespace TauCeti.AlmostComplexStructure

variable {V : Type*}

section Periodic

variable [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)

/-- **Periods of a rotation.** For `x ≠ 0`, the rotation `t ↦ cos (θ t) x + sin (θ t) J x` along
the complex line through `x` has period `T` exactly when `θ T` is an integer multiple of `2 π`:
the vectors `x` and `J x` are linearly independent, so the rotation returns to `x` only when
`cos (θ T) = 1`. -/
theorem periodic_cos_smul_add_sin_smul_iff {x : V} (hx : x ≠ 0) (θ T : ℝ) :
    Periodic (fun t ↦ cos (θ * t) • x + sin (θ * t) • J x) T ↔
      ∃ k : ℤ, θ * T = k * (2 * π) := by
  constructor
  · intro h
    -- At time `0` the period gives `(cos (θ T) - 1) x + sin (θ T) J x = 0`.
    have h0 := h 0
    simp only [zero_add, mul_zero, cos_zero, sin_zero, one_smul, zero_smul, add_zero] at h0
    have hlin : (cos (θ * T) - 1) • x + sin (θ * T) • J x = 0 :=
      calc (cos (θ * T) - 1) • x + sin (θ * T) • J x
          = (cos (θ * T) • x + sin (θ * T) • J x) - x := by module
        _ = 0 := by rw [h0, sub_self]
    have hc := LinearIndependent.pair_iff.1 (J.linearIndependent_pair hx) _ _ hlin
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 (sub_eq_zero.1 hc.1)
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩ t
    simp only [mul_add, hk, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

end Periodic

section Derivative

variable [NormedAddCommGroup V] [NormedSpace ℝ V] (J : AlmostComplexStructure V)

/-- **A rotation solves `γ' = θ J γ`.** The rotation `t ↦ cos (θ t) x + sin (θ t) J x` along the
complex line through `x` is a solution of the linear differential equation `γ' = θ J γ`. -/
theorem hasDerivAt_cos_smul_add_sin_smul (θ : ℝ) (x : V) (t : ℝ) :
    HasDerivAt (fun t ↦ cos (θ * t) • x + sin (θ * t) • J x)
      (θ • J (cos (θ * t) • x + sin (θ * t) • J x)) t := by
  have hθ : HasDerivAt (fun t ↦ θ * t) θ t := by simpa using (hasDerivAt_id t).const_mul θ
  have h := ((hθ.cos).smul_const x).add ((hθ.sin).smul_const (J x))
  convert h using 1
  rw [J.apply_add, J.apply_smul, J.apply_smul, J.apply_apply]
  module

/-- **The solutions of `γ' = θ J γ` are rotations.** On a finite-dimensional space, a curve
solving the linear differential equation `γ' = θ J γ` is the rotation
`t ↦ cos (θ t) γ(0) + sin (θ t) J γ(0)` of its initial value along the complex line through it. -/
theorem eq_cos_smul_add_sin_smul_of_hasDerivAt [FiniteDimensional ℝ V] {θ : ℝ} {γ : ℝ → V}
    (hγ : ∀ t, HasDerivAt γ (θ • J (γ t)) t) (t : ℝ) :
    γ t = cos (θ * t) • γ 0 + sin (θ * t) • J (γ 0) := by
  -- Both curves solve the equation of the Lipschitz linear field `θ J`.
  set L : V →L[ℝ] V := θ • LinearMap.toContinuousLinearMap J.toLinearMap
  have hL (y : V) : L y = θ • J y := by simp [L, LinearMap.coe_toContinuousLinearMap']
  have h := ODE_solution_unique_univ (v := fun _ ↦ ⇑L) (s := fun _ ↦ Set.univ) (t₀ := 0)
    (fun _ ↦ L.lipschitzWith.lipschitzOnWith) (fun t ↦ ⟨by simpa only [hL] using hγ t, trivial⟩)
    (fun t ↦ ⟨by simpa only [hL] using J.hasDerivAt_cos_smul_add_sin_smul θ (γ 0) t, trivial⟩)
    (by simp)
  exact congrFun h t

/-- **The rotation operators solve `Γ' = θ J Γ`.** On a finite-dimensional space, the path of
rotations `t ↦ cos (θ t) + sin (θ t) J` (`TauCeti.AlmostComplexStructure.rotation`) of `V` solves
the linear differential equation `Γ' = θ J Γ` in the bounded operators. -/
theorem hasDerivAt_rotation_cos_sin [FiniteDimensional ℝ V] (θ t : ℝ) :
    HasDerivAt (fun t ↦ J.rotation (cos (θ * t), sin (θ * t)))
      (θ • (LinearMap.toContinuousLinearMap J.toLinearMap).comp
        (J.rotation (cos (θ * t), sin (θ * t)))) t := by
  have hθ : HasDerivAt (fun t ↦ θ * t) θ t := by simpa using (hasDerivAt_id t).const_mul θ
  have h := ((hθ.cos).smul_const (ContinuousLinearMap.id ℝ V)).add
    ((hθ.sin).smul_const (LinearMap.toContinuousLinearMap J.toLinearMap))
  convert h using 1
  · exact funext fun t ↦ rotation_def J _
  ext v
  simp [J.apply_add, J.apply_smul, J.apply_apply]
  module

/-- The path of rotations `t ↦ cos (θ t) + sin (θ t) J` is smooth. -/
theorem contDiff_rotation_cos_sin [FiniteDimensional ℝ V] (θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun t ↦ J.rotation (cos (θ * t), sin (θ * t)) := by
  simp only [rotation_def]
  exact ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

/-- The derivative `θ J (cos (θ t) + sin (θ t) J)` of the path of rotations is bounded by
`|θ| ‖J‖ (1 + ‖J‖)`. -/
theorem norm_deriv_rotation_cos_sin_le [FiniteDimensional ℝ V] (θ t : ℝ) :
    ‖deriv (fun t ↦ J.rotation (cos (θ * t), sin (θ * t))) t‖ ≤
      |θ| * (‖LinearMap.toContinuousLinearMap J.toLinearMap‖ *
        (1 + ‖LinearMap.toContinuousLinearMap J.toLinearMap‖)) := by
  rw [(J.hasDerivAt_rotation_cos_sin θ t).deriv, norm_smul, Real.norm_eq_abs]
  gcongr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (J.norm_rotation_le (cos_sq_add_sin_sq _)) (norm_nonneg _))

/-- **The propagator of `Γ' = θ J Γ` is the path of rotations.** On a finite-dimensional space,
the Dyson series (`TauCeti.dysonSeriesLeft`) of the constant generator `θ J` is the path of
rotations `t ↦ cos (θ t) + sin (θ t) J`. -/
theorem dysonSeriesLeft_smul_eq_rotation [FiniteDimensional ℝ V] (θ t : ℝ) :
    dysonSeriesLeft (fun _ ↦ θ • LinearMap.toContinuousLinearMap J.toLinearMap) t =
      J.rotation (cos (θ * t), sin (θ * t)) := by
  have h := eq_dysonSeriesLeft_mul (p := fun _ ↦ θ • LinearMap.toContinuousLinearMap J.toLinearMap)
    continuous_const (f := fun t ↦ J.rotation (cos (θ * t), sin (θ * t)))
    (fun t ↦ J.hasDerivAt_rotation_cos_sin θ t) t
  have h0 : J.rotation (cos (θ * 0), sin (θ * 0)) = 1 := by
    ext v
    simp
  rw [h0, mul_one] at h
  exact h.symm

/-- **The propagator of `Γ' = -θ J Γ` is the path of inverse rotations.** On a finite-dimensional
space, the Dyson series of the constant generator `-θ J` is `t ↦ cos (θ t) - sin (θ t) J`, the
rotation of `-J`. -/
theorem dysonSeriesLeft_neg_smul_eq_rotation_neg [FiniteDimensional ℝ V] (θ t : ℝ) :
    dysonSeriesLeft (fun _ ↦ -θ • LinearMap.toContinuousLinearMap J.toLinearMap) t =
      (-J).rotation (cos (θ * t), sin (θ * t)) := by
  have h : (fun _ : ℝ ↦ -θ • LinearMap.toContinuousLinearMap J.toLinearMap) =
      fun _ ↦ θ • LinearMap.toContinuousLinearMap (-J).toLinearMap := by
    funext
    ext v
    simp
  rw [h, (-J).dysonSeriesLeft_smul_eq_rotation]

/-- **Rotating subspaces back.** For a unit vector `c`, the rotation `R_c` of `J` carries
`R_c⁻¹ L₀ ∩ L₁` onto `L₀ ∩ R_c L₁`, where `R_c⁻¹` is the rotation of `-J` by `c`. -/
theorem map_rotationEquiv_map_rotation_neg_inf [FiniteDimensional ℝ V] {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) (L₀ L₁ : Submodule ℝ V) :
    (L₀.map ((-J).rotation c : V →ₗ[ℝ] V) ⊓ L₁).map
        (J.rotationEquiv hc).toLinearEquiv.toLinearMap =
      L₀ ⊓ L₁.map (J.rotation c : V →ₗ[ℝ] V) := by
  set e := (J.rotationEquiv hc).toLinearEquiv
  have he : (J.rotation c : V →ₗ[ℝ] V) = e :=
    LinearMap.ext fun v ↦ (J.rotationEquiv_apply hc v).symm
  have he' : ((-J).rotation c : V →ₗ[ℝ] V) = e.symm :=
    LinearMap.ext fun v ↦ (J.rotationEquiv_symm_apply hc v).symm
  rw [he, he', Submodule.map_inf _ e.injective, ← Submodule.map_comp]
  simp

/-- **Rotating transversality back.** For a unit vector `c`, `R_c⁻¹ L₀` is transverse to `L₁`
exactly when `L₀` is transverse to `R_c L₁`, where `R_c⁻¹` is the rotation of `-J` by `c`. -/
theorem disjoint_map_rotation_neg_iff [FiniteDimensional ℝ V] {c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1) {L₀ L₁ : Submodule ℝ V} :
    Disjoint (L₀.map ((-J).rotation c : V →ₗ[ℝ] V)) L₁ ↔
      Disjoint L₀ (L₁.map (J.rotation c : V →ₗ[ℝ] V)) := by
  rw [disjoint_iff, disjoint_iff, ← J.map_rotationEquiv_map_rotation_neg_inf hc,
    Submodule.map_eq_bot_iff]

end Derivative

end TauCeti.AlmostComplexStructure

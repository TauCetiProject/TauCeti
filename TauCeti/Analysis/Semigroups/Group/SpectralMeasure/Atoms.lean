/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.Semigroups.Group.MeanErgodic
import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Spectral atomic-mass identity for unitary C₀-groups

When `U` is a unitary C₀-group on a complete complex Hilbert space `H` and `σ` is a finite Borel
measure on `ℝ` representing `t ↦ ⟪v, U t v⟫_ℂ` as `charFun σ`, combining the twisted mean ergodic
theorem (`IsUnitary.tendsto_twistedAverage_starProjection`) with atomic-mass inversion for
characteristic functions (`TauCeti.tendsto_average_cexp_mul_charFun`) identifies the squared
norm of the eigenprojection onto `U.eigenspace hU.isComplexLinear ω` as the spectral atomic mass
`σ.real {ω}`.

## Main results

* `IsUnitary.norm_starProjection_eigenspace_sq_eq_measureReal_singleton`:
  `‖(U.eigenspace hU.isComplexLinear ω).starProjection v‖ ^ 2 = σ.real {ω}`.
* `IsUnitary.nullSingletonClass_iff_forall_mem_orthogonal`: `σ` vanishes on singletons exactly when
  `v` is orthogonal to every common eigenspace.
* `IsUnitary.exists_nullSingletonClass_iff_forall_mem_orthogonal`: `v` has a spectral measure
  vanishing on singletons, in the normalization `⟪v, U (-t) v⟫ = ∫ exp (2πitξ) dσ(ξ)`, exactly when
  `v` is orthogonal to every common eigenspace.
* `IsUnitary.exists_eq_smul_of_mem_eigenspace`: if every vector orthogonal to a fixed vector `e` is
  orthogonal to every common eigenspace, then every common eigenvector is a multiple of `e`.
* `IsUnitary.exists_tendsto_twistedAverage`: existence of the twisted mean ergodic limit `w`
  at frequency `a` (`ω = 2πa`) together with its eigenfunction, orthogonality, and spectral
  atomic-mass properties.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace TauCeti.Semigroups.StronglyContinuousGroup

namespace IsUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : StronglyContinuousGroup H}

/-- **Spectral atomic-mass identity.** For a unitary C₀-group `U` on a complete complex Hilbert
space `H`, an angular frequency `ω : ℝ`, a vector `v : H`, and any finite Borel measure `σ` on `ℝ`
representing `t ↦ ⟪v, U t v⟫_ℂ` as `charFun σ`, the squared norm of the orthogonal projection of
`v` onto `U.eigenspace hU.isComplexLinear ω` equals `σ.real {ω}`. -/
theorem norm_starProjection_eigenspace_sq_eq_measureReal_singleton [CompleteSpace H]
    (hU : U.IsUnitary) (ω : ℝ) (v : H) {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hσ : ∀ t : ℝ, ⟪v, U t v⟫_ℂ = charFun σ t) :
    ‖(U.eigenspace hU.isComplexLinear ω).starProjection v‖ ^ 2 = σ.real {ω} := by
  set P := (U.eigenspace hU.isComplexLinear ω).starProjection
  have hlim₁ : Tendsto (fun T : ℝ ↦
      ⟪v, T⁻¹ • ∫ t in (0 : ℝ)..T, Complex.exp (-(ω * t * Complex.I)) • U t v⟫_ℂ)
      atTop (𝓝 ⟪v, P v⟫_ℂ) :=
    ((innerSL ℂ v).continuous.continuousAt.tendsto).comp
      (hU.tendsto_twistedAverage_starProjection ω v)
  have hlim₂ : Tendsto (fun T : ℝ ↦
      (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (-(ω * t * Complex.I)) * charFun σ t)
      atTop (𝓝 (σ.real {ω} : ℂ)) :=
    by simpa only [neg_mul] using TauCeti.tendsto_average_cexp_mul_charFun σ ω
  have hfun : (fun T : ℝ ↦
      ⟪v, T⁻¹ • ∫ t in (0 : ℝ)..T, Complex.exp (-(ω * t * Complex.I)) • U t v⟫_ℂ) =
      fun T : ℝ ↦
        (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (-(ω * t * Complex.I)) * charFun σ t := by
    funext T
    have horbit : (fun t : ℝ ↦ Complex.exp (-(ω * t * Complex.I)) • U t v) =
        fun t : ℝ ↦ U.phaseShift hU.isComplexLinear ω t v :=
      funext fun t ↦ by rw [U.phaseShift_apply_apply, neg_mul]
    rw [horbit, inner_smul_right_eq_smul, Complex.real_smul, Complex.ofReal_inv,
      (U.phaseShift hU.isComplexLinear ω).inner_intervalIntegral_orbit]
    congr 2
    ext t
    rw [phaseShift_apply_apply, neg_mul, inner_smul_right, hσ]
  rw [hfun] at hlim₁
  have heq : ⟪v, P v⟫_ℂ = (σ.real {ω} : ℂ) := tendsto_nhds_unique hlim₁ hlim₂
  have hre := congrArg RCLike.re heq
  simpa [P, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.re_inner_starProjection_eq_normSq] using hre

/-- **Spectral measures without atoms.** For a unitary C₀-group `U` on a complete complex Hilbert
space, a finite Borel measure `σ` on `ℝ` representing `t ↦ ⟪v, U t v⟫_ℂ` as `charFun σ` vanishes on
singletons exactly when `v` is orthogonal to every common eigenspace of `U`. -/
theorem nullSingletonClass_iff_forall_mem_orthogonal [CompleteSpace H] (hU : U.IsUnitary) (v : H)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hσ : ∀ t : ℝ, ⟪v, U t v⟫_ℂ = charFun σ t) :
    NullSingletonClass σ ↔ ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ := by
  have h (ω : ℝ) : v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ ↔ σ {ω} = 0 := by
    rw [← Submodule.starProjection_apply_eq_zero_iff, ← norm_eq_zero, ← sq_eq_zero_iff,
      hU.norm_starProjection_eigenspace_sq_eq_measureReal_singleton ω v hσ, measureReal_eq_zero_iff]
  simp_rw [h]
  exact ⟨fun h ↦ h.measure_singleton, fun h ↦ ⟨h⟩⟩

/-- **Existence of a spectral measure without atoms.** In the normalization
`⟪v, U_{-t} v⟫ = ∫ exp (2πitξ) dσ(ξ)`, the vector `v` has a spectral measure vanishing on singletons
exactly when it is orthogonal to every common eigenspace of the unitary group `U`. This rescales
`IsUnitary.nullSingletonClass_iff_forall_mem_orthogonal`. -/
theorem exists_nullSingletonClass_iff_forall_mem_orthogonal [CompleteSpace H]
    (hU : U.IsUnitary) (v : H) :
    (∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
      (∀ t : ℝ, ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ = ⟪v, U (-t) v⟫_ℂ) ∧
        NullSingletonClass σ) ↔
      ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ := by
  have hπ : -(2 * Real.pi) ≠ 0 := neg_ne_zero.2 (by positivity)
  -- Rescaling the frequencies by a nonzero factor preserves vanishing on singletons.
  have hmap (σ : Measure ℝ) [NullSingletonClass σ] {c : ℝ} (hc : c ≠ 0) :
      NullSingletonClass (σ.map (c * ·)) :=
    Measure.nullSingletonClass_map_of_injective (by fun_prop) (mul_right_injective₀ hc)
  -- The integral in the statement is a characteristic function.
  have hchar (σ : Measure ℝ) (t : ℝ) :
      ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ = charFun σ (2 * Real.pi * t) := by
    rw [charFun_apply_real]
    congr! 3 with ξ
    push_cast
    ring
  constructor
  · rintro ⟨σ, _, hσ, _⟩
    have := hmap σ hπ
    refine (hU.nullSingletonClass_iff_forall_mem_orthogonal v
      (σ := σ.map (-(2 * Real.pi) * ·)) fun t ↦ ?_).1 this
    rw [charFun_map_mul, neg_mul_comm, ← hchar, hσ, neg_neg]
  · intro hv
    obtain ⟨σ, ⟨_, hσ⟩, -⟩ := hU.existsUnique_spectralMeasure v
    have := (hU.nullSingletonClass_iff_forall_mem_orthogonal v hσ).2 hv
    refine ⟨σ.map ((-(2 * Real.pi))⁻¹ * ·), inferInstance, fun t ↦ ?_, hmap σ (inv_ne_zero hπ)⟩
    rw [hchar, charFun_map_mul, hσ]
    congr 3
    field_simp

/-- If a unitary group `U` fixes `e`, and every vector orthogonal to `e` is orthogonal to every
common eigenspace of `U`, then every common eigenvector of `U` is a multiple of `e`. -/
theorem exists_eq_smul_of_mem_eigenspace (hU : U.IsUnitary) {e : H} (he : ∀ t, U t e = e)
    (h : ∀ v : H, ⟪e, v⟫_ℂ = 0 → ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ) {ω : ℝ} {u : H}
    (hu : u ∈ U.eigenspace hU.isComplexLinear ω) : ∃ c : ℂ, u = c • e := by
  have hu' := (U.mem_eigenspace_iff hU.isComplexLinear ω u).1 hu
  -- A vector of an eigenspace that is orthogonal to `e` is orthogonal to itself.
  have hself {v : H} (hv : v ∈ U.eigenspace hU.isComplexLinear ω) (hev : ⟪e, v⟫_ℂ = 0) : v = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) hv (h v hev ω))
  rcases eq_or_ne ω 0 with rfl | hω
  · -- For `ω = 0` subtract from `u` its component along `e`.
    refine ⟨⟪e, u⟫_ℂ / ⟪e, e⟫_ℂ, sub_eq_zero.1 (hself ?_ ?_)⟩
    · refine (U.mem_eigenspace_iff hU.isComplexLinear 0 _).2 fun t ↦ ?_
      rw [map_sub, hU.map_smul, he, hu' t]
      simp
    · rw [inner_sub_right, inner_smul_right, div_mul_cancel_of_imp fun h0 ↦ ?_, sub_self]
      rw [inner_self_eq_zero.1 h0, inner_zero_left]
  · -- At the time `π / ω` the group acts on `u` by `-1`, and it fixes `e`.
    refine ⟨0, (hself hu ?_).trans (zero_smul ℂ e).symm⟩
    have hneg : U (Real.pi / ω) u = -u := by
      rw [hu', show (ω * (Real.pi / ω : ℝ) * Complex.I : ℂ) = Real.pi * Complex.I by
        push_cast; field_simp [Complex.ofReal_ne_zero.2 hω], Complex.exp_pi_mul_I, neg_one_smul]
    have hinv := hU.inner_map_map (Real.pi / ω) e u
    rw [he, hneg, inner_neg_right] at hinv
    linear_combination (-1 / 2 : ℂ) * hinv

/-- **Continuous-time twisted mean ergodic theorem with spectral atomic mass.** For a unitary
C₀-group `U` on a complete complex Hilbert space `H`, a frequency `a : ℝ`, and `v : H`, the
twisted time averages `(T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, exp (-(2 * π * a * t * I)) • U t v`
converge in norm as `T → ∞` to a vector `w` satisfying `U t w = exp (2 * π * a * t * I) • w` for
all `t`, orthogonal to `v - w` against every vector with the same eigenvalue behavior, and
satisfying `‖w‖ ^ 2 = σ.real {2 * π * a}` for every finite Borel measure `σ` with
`⟪v, U t v⟫_ℂ = charFun σ t`. -/
theorem exists_tendsto_twistedAverage [CompleteSpace H] (hU : U.IsUnitary) (a : ℝ) (v : H) :
    ∃ w : H, (∀ t : ℝ, U t w = Complex.exp (2 * Real.pi * a * t * Complex.I) • w) ∧
      (∀ u : H, (∀ t : ℝ, U t u = Complex.exp (2 * Real.pi * a * t * Complex.I) • u) →
        ⟪u, v - w⟫_ℂ = 0) ∧
      Tendsto (fun T : ℝ ↦ (T⁻¹ : ℂ) •
          ∫ t in (0 : ℝ)..T, Complex.exp (-(2 * Real.pi * a * t * Complex.I)) • U t v)
        atTop (𝓝 w) ∧
      ∀ σ : Measure ℝ, IsFiniteMeasure σ →
        (∀ t : ℝ, ⟪v, U t v⟫_ℂ = charFun σ t) →
        ‖w‖ ^ 2 = σ.real {2 * Real.pi * a} := by
  let ω : ℝ := 2 * Real.pi * a
  let E := U.eigenspace hU.isComplexLinear ω
  let w : H := E.starProjection v
  have hcast (t : ℝ) : (ω : ℂ) * (t : ℂ) * Complex.I = 2 * Real.pi * a * t * Complex.I := by
    dsimp only [ω]
    push_cast
    ring
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · have hw : w ∈ E := by
      dsimp only [w]
      rw [Submodule.starProjection_apply]
      exact Submodule.coe_mem _
    rw [U.mem_eigenspace_iff hU.isComplexLinear ω w] at hw
    simpa only [hcast] using hw
  · intro u hu
    have hu_mem : u ∈ E := by
      rw [U.mem_eigenspace_iff hU.isComplexLinear ω u]
      simpa only [hcast] using hu
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := E) v
    rw [Submodule.mem_orthogonal] at horth
    exact horth u hu_mem
  · have hlim := hU.tendsto_twistedAverage_starProjection ω v
    refine hlim.congr fun T ↦ ?_
    conv_rhs => rw [← Complex.ofReal_inv, Complex.coe_smul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hcast]
  · intro σ _ hσ
    exact hU.norm_starProjection_eigenspace_sq_eq_measureReal_singleton ω v hσ

end IsUnitary

end TauCeti.Semigroups.StronglyContinuousGroup

end

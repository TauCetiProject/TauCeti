/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Equations of state for compressible Euler

A barotropic pressure law is smooth on an open interval of positive densities. An
entropy-dependent law is smooth on an open set of density–entropy states. Positive
density derivative gives a smooth sound speed, strictly positive at admissible states. The
pressure vanishes outside the constitutive domain, so a law is determined by its domain and its
pressure there. Barotropic laws extend independently of entropy, and restricting a general law
to an admissible open density interval at fixed entropy gives a barotropic law.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*,
equation (1.24), and Leonardo Abbrescia and Jared Speck,
*The emergence of the singular boundary from the crease in 3D compressible Euler flow*,
equations (1.1)–(1.3).
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.CompressibleEuler

/-- A smooth pressure law on an open interval of positive densities, with positive derivative
at admissible densities. -/
structure BarotropicEquationOfState where
  /-- The admissible constitutive states. -/
  domain : Set ℝ
  /-- The constitutive domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The barotropic domain is an interval. -/
  ordConnected_domain : domain.OrdConnected
  /-- Admissible densities are positive. -/
  domain_subset : domain ⊆ Ioi 0
  /-- The pressure law. -/
  pressure : ℝ → ℝ
  /-- The pressure vanishes outside the constitutive domain. -/
  pressure_eq_zero_of_notMem : ∀ ρ ∉ domain, pressure ρ = 0
  /-- The pressure is smooth on the constitutive domain. -/
  contDiffOn_pressure : ContDiffOn ℝ ∞ pressure domain
  /-- The density derivative of pressure is strictly positive at admissible densities. -/
  deriv_pressure_pos : ∀ ρ ∈ domain, 0 < deriv pressure ρ

/-- A smooth pressure law on an open set of density–entropy pairs, with positive density
derivative at admissible states. The domain need not be a product or a connected set. -/
structure EquationOfState where
  /-- The admissible constitutive states. -/
  domain : Set (ℝ × ℝ)
  /-- The constitutive domain is open. -/
  isOpen_domain : IsOpen domain
  /-- Admissible densities are positive. -/
  domain_subset : domain ⊆ Ioi 0 ×ˢ univ
  /-- The pressure law. -/
  pressure : ℝ × ℝ → ℝ
  /-- The pressure vanishes outside the constitutive domain. -/
  pressure_eq_zero_of_notMem : ∀ z ∉ domain, pressure z = 0
  /-- The pressure is smooth on the constitutive domain. -/
  contDiffOn_pressure : ContDiffOn ℝ ∞ pressure domain
  /-- The density derivative of pressure at fixed entropy is strictly positive at admissible
  states. -/
  deriv_density_pos : ∀ z ∈ domain, 0 < deriv (fun ρ ↦ pressure (ρ, z.2)) z.1

namespace BarotropicEquationOfState

/-- Two barotropic laws are equal when they have the same domain and the same pressure on it. -/
@[ext (iff := false)]
theorem ext {e e' : BarotropicEquationOfState} (hdom : e.domain = e'.domain)
    (hp : EqOn e.pressure e'.pressure e.domain) : e = e' := by
  obtain ⟨d, _, _, _, p, hp₀, _, _⟩ := e
  obtain ⟨d', _, _, _, p', hp₀', _, _⟩ := e'
  obtain rfl : d = d' := hdom
  obtain rfl : p = p' := funext fun ρ ↦ by
    by_cases hρ : ρ ∈ d
    · exact hp hρ
    · rw [hp₀ ρ hρ, hp₀' ρ hρ]
  rfl

/-- Two barotropic laws are equal exactly when they have the same domain and the same pressure
on it. -/
theorem ext_iff {e e' : BarotropicEquationOfState} :
    e = e' ↔ e.domain = e'.domain ∧ EqOn e.pressure e'.pressure e.domain :=
  ⟨fun h ↦ h ▸ ⟨rfl, eqOn_refl _ _⟩, fun h ↦ ext h.1 h.2⟩

/-- The sound speed determined by the density derivative of pressure. -/
noncomputable def soundSpeed (e : BarotropicEquationOfState) (ρ : ℝ) : ℝ :=
  Real.sqrt (deriv e.pressure ρ)

/-- The sound speed is the square root of the density derivative. -/
theorem soundSpeed_def (e : BarotropicEquationOfState) (ρ : ℝ) :
    e.soundSpeed ρ = Real.sqrt (deriv e.pressure ρ) := (rfl)

/-- The sound speed is positive at every admissible state. -/
theorem soundSpeed_pos (e : BarotropicEquationOfState) {ρ : ℝ} (hρ : ρ ∈ e.domain) :
    0 < e.soundSpeed ρ :=
  Real.sqrt_pos.2 (e.deriv_pressure_pos ρ hρ)

/-- At every admissible state, the square of the sound speed is the density derivative. -/
theorem soundSpeed_sq (e : BarotropicEquationOfState) {ρ : ℝ} (hρ : ρ ∈ e.domain) :
    e.soundSpeed ρ ^ 2 = deriv e.pressure ρ :=
  Real.sq_sqrt (e.deriv_pressure_pos ρ hρ).le

/-- The sound speed is smooth on the constitutive domain. -/
theorem contDiffOn_soundSpeed (e : BarotropicEquationOfState) :
    ContDiffOn ℝ ∞ e.soundSpeed e.domain :=
  (e.contDiffOn_pressure.deriv_of_isOpen e.isOpen_domain (by simp)).sqrt
    fun ρ hρ ↦ (e.deriv_pressure_pos ρ hρ).ne'

/-- Extend a barotropic law to a pressure law independent of entropy. -/
def toEquationOfState (e : BarotropicEquationOfState) : EquationOfState where
  domain := e.domain ×ˢ univ
  isOpen_domain := e.isOpen_domain.prod isOpen_univ
  domain_subset := prod_mono_left e.domain_subset
  pressure z := e.pressure z.1
  pressure_eq_zero_of_notMem z hz := e.pressure_eq_zero_of_notMem z.1 fun h ↦ hz ⟨h, mem_univ _⟩
  contDiffOn_pressure := e.contDiffOn_pressure.comp contDiffOn_fst mapsTo_fst_prod
  deriv_density_pos z hz := e.deriv_pressure_pos z.1 hz.1

end BarotropicEquationOfState

namespace EquationOfState

/-- Two equations of state are equal when they have the same domain and the same pressure on
it. -/
@[ext (iff := false)]
theorem ext {e e' : EquationOfState} (hdom : e.domain = e'.domain)
    (hp : EqOn e.pressure e'.pressure e.domain) : e = e' := by
  obtain ⟨d, _, _, p, hp₀, _, _⟩ := e
  obtain ⟨d', _, _, p', hp₀', _, _⟩ := e'
  obtain rfl : d = d' := hdom
  obtain rfl : p = p' := funext fun z ↦ by
    by_cases hz : z ∈ d
    · exact hp hz
    · rw [hp₀ z hz, hp₀' z hz]
  rfl

/-- Two equations of state are equal exactly when they have the same domain and the same
pressure on it. -/
theorem ext_iff {e e' : EquationOfState} :
    e = e' ↔ e.domain = e'.domain ∧ EqOn e.pressure e'.pressure e.domain :=
  ⟨fun h ↦ h ▸ ⟨rfl, eqOn_refl _ _⟩, fun h ↦ ext h.1 h.2⟩

/-- The derivative of pressure in the density variable with entropy fixed. -/
noncomputable def densityDerivative (e : EquationOfState) (z : ℝ × ℝ) : ℝ :=
  deriv (fun ρ ↦ e.pressure (ρ, z.2)) z.1

/-- The density derivative is computed at fixed entropy. -/
theorem densityDerivative_def (e : EquationOfState) (z : ℝ × ℝ) :
    e.densityDerivative z = deriv (fun ρ ↦ e.pressure (ρ, z.2)) z.1 := (rfl)

/-- At every admissible state, the density derivative is the pressure differential applied to
the density direction. -/
theorem densityDerivative_eq_fderiv (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    e.densityDerivative z = fderiv ℝ e.pressure z (1, 0) :=
  (TauCeti.fderiv_apply_mk_one_zero ((e.contDiffOn_pressure.contDiffAt
    (e.isOpen_domain.mem_nhds hz)).differentiableAt (by simp))).symm

/-- The density derivative is smooth on the constitutive domain. -/
theorem contDiffOn_densityDerivative (e : EquationOfState) :
    ContDiffOn ℝ ∞ e.densityDerivative e.domain := fun z hz ↦
  ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds hz)).contDiffAt_deriv_fst
    (m := ∞) (by simp)).contDiffWithinAt

/-- The sound speed determined by the density derivative of pressure. -/
noncomputable def soundSpeed (e : EquationOfState) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (e.densityDerivative z)

/-- The sound speed is the square root of the density derivative. -/
theorem soundSpeed_def (e : EquationOfState) (z : ℝ × ℝ) :
    e.soundSpeed z = Real.sqrt (e.densityDerivative z) := (rfl)

/-- The sound speed is positive at every admissible state. -/
theorem soundSpeed_pos (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    0 < e.soundSpeed z :=
  Real.sqrt_pos.2 (e.deriv_density_pos z hz)

/-- At every admissible state, the square of the sound speed is the density derivative. -/
theorem soundSpeed_sq (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    e.soundSpeed z ^ 2 = e.densityDerivative z :=
  Real.sq_sqrt (e.deriv_density_pos z hz).le

/-- The sound speed is smooth on the constitutive domain. -/
theorem contDiffOn_soundSpeed (e : EquationOfState) :
    ContDiffOn ℝ ∞ e.soundSpeed e.domain :=
  e.contDiffOn_densityDerivative.sqrt fun z hz ↦ (e.deriv_density_pos z hz).ne'

/-- Restrict an equation of state to an admissible open density interval at fixed entropy.
The restricted pressure vanishes outside the interval. -/
noncomputable def entropySlice (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) :
    BarotropicEquationOfState where
  domain := I
  isOpen_domain := hI
  ordConnected_domain := hord
  domain_subset := fun x hx ↦ by
    have hx' : (x, s) ∈ e.domain := hsub ⟨hx, mem_singleton s⟩
    exact (e.domain_subset hx').1
  pressure := I.indicator fun ρ ↦ e.pressure (ρ, s)
  pressure_eq_zero_of_notMem _ h := indicator_of_notMem h _
  contDiffOn_pressure := (e.contDiffOn_pressure.comp (contDiff_prodMk_left s).contDiffOn
    fun _ hx ↦ hsub ⟨hx, mem_singleton _⟩).congr fun _ hρ ↦ indicator_of_mem hρ _
  deriv_pressure_pos ρ hρ := (e.deriv_density_pos (ρ, s) (hsub ⟨hρ, mem_singleton _⟩)).trans_eq
    (eqOn_indicator.deriv hI hρ).symm

/-- On its interval, the pressure derivative of an entropy slice is the original density
derivative. -/
@[simp]
theorem deriv_entropySlice_pressure (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) {ρ : ℝ} (hρ : ρ ∈ I) :
    deriv (e.entropySlice s I hI hord hsub).pressure ρ = e.densityDerivative (ρ, s) :=
  eqOn_indicator.deriv hI hρ

/-- On its interval, the sound speed of an entropy slice agrees with the original sound
speed. -/
@[simp]
theorem soundSpeed_entropySlice (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) {ρ : ℝ} (hρ : ρ ∈ I) :
    (e.entropySlice s I hI hord hsub).soundSpeed ρ = e.soundSpeed (ρ, s) :=
  congrArg Real.sqrt (e.deriv_entropySlice_pressure s I hI hord hsub hρ)

end EquationOfState

/-- An entropy-independent extension has the barotropic pressure derivative. -/
@[simp]
theorem BarotropicEquationOfState.densityDerivative_toEquationOfState
    (e : BarotropicEquationOfState) (z : ℝ × ℝ) :
    e.toEquationOfState.densityDerivative z = deriv e.pressure z.1 := (rfl)

/-- An entropy-independent extension keeps the barotropic sound speed. -/
@[simp]
theorem BarotropicEquationOfState.soundSpeed_toEquationOfState
    (e : BarotropicEquationOfState) (z : ℝ × ℝ) :
    e.toEquationOfState.soundSpeed z = e.soundSpeed z.1 := (rfl)

namespace BarotropicEquationOfState

/-- The polytropic law `k ρ ^ γ` on positive densities with positive coefficient and exponent.
The pressure vanishes at nonpositive densities. -/
noncomputable def polytropic (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) : BarotropicEquationOfState where
  domain := Ioi 0
  isOpen_domain := isOpen_Ioi
  ordConnected_domain := ordConnected_Ioi
  domain_subset := Subset.rfl
  pressure := (Ioi 0).indicator fun ρ ↦ k * ρ ^ γ
  pressure_eq_zero_of_notMem _ h := indicator_of_notMem h _
  contDiffOn_pressure := (contDiffOn_const.mul
    (contDiffOn_id.rpow_const_of_ne fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ h.ne')).congr
      fun _ hρ ↦ indicator_of_mem hρ _
  deriv_pressure_pos ρ hρ := by
    rw [eqOn_indicator.deriv isOpen_Ioi hρ, deriv_const_mul_field, Real.deriv_rpow_const,
      ← mul_assoc]
    exact mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos hρ _)

/-- The polytropic law is defined at every positive density. -/
@[simp] theorem polytropic_domain (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) :
    (polytropic k γ hk hγ).domain = Ioi 0 := (rfl)

/-- At a positive density, the polytropic pressure is the coefficient times the real power of
the density. -/
@[simp] theorem polytropic_pressure (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) {ρ : ℝ} (hρ : 0 < ρ) :
    (polytropic k γ hk hγ).pressure ρ = k * ρ ^ γ := by
  simp [polytropic, hρ]

/-- At a positive density, the squared polytropic sound speed is the derivative of the power
law. -/
theorem soundSpeed_polytropic_sq {k γ ρ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hρ : 0 < ρ) :
    (polytropic k γ hk hγ).soundSpeed ρ ^ 2 = k * γ * ρ ^ (γ - 1) := by
  have hp : EqOn (polytropic k γ hk hγ).pressure (fun r ↦ k * r ^ γ) (Ioi 0) :=
    fun _ hr ↦ polytropic_pressure k γ hk hγ hr
  rw [soundSpeed_sq _ hρ, hp.deriv isOpen_Ioi hρ, deriv_const_mul_field, Real.deriv_rpow_const,
    ← mul_assoc]

end BarotropicEquationOfState

namespace EquationOfState

/-- The ideal-gas law `k exp s ρ ^ γ` on positive densities: at entropy `s` it is the polytropic
law with coefficient `k exp s`. The pressure vanishes at nonpositive densities. -/
noncomputable def idealGas (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) : EquationOfState where
  domain := Ioi 0 ×ˢ univ
  isOpen_domain := isOpen_Ioi.prod isOpen_univ
  domain_subset := Subset.rfl
  pressure z := (BarotropicEquationOfState.polytropic (k * Real.exp z.2) γ
    (mul_pos hk (Real.exp_pos _)) hγ).pressure z.1
  pressure_eq_zero_of_notMem z hz := (BarotropicEquationOfState.polytropic (k * Real.exp z.2) γ
    (mul_pos hk (Real.exp_pos _)) hγ).pressure_eq_zero_of_notMem z.1 fun h ↦ hz ⟨h, mem_univ _⟩
  contDiffOn_pressure := ((contDiffOn_const.mul
    (Real.contDiff_exp.comp contDiff_snd).contDiffOn).mul
      (contDiff_fst.contDiffOn.rpow_const_of_ne fun _ (hz : _ ∈ Ioi (0 : ℝ) ×ˢ univ) ↦
        hz.1.ne')).congr fun _ hz ↦ BarotropicEquationOfState.polytropic_pressure _ γ
          (mul_pos hk (Real.exp_pos _)) hγ hz.1
  deriv_density_pos z hz :=
    (BarotropicEquationOfState.polytropic (k * Real.exp z.2) γ (mul_pos hk (Real.exp_pos _))
      hγ).deriv_pressure_pos z.1 hz.1

/-- At a positive density, the squared ideal-gas sound speed carries the exponential entropy
factor. -/
theorem soundSpeed_idealGas_sq {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    (idealGas k γ hk hγ).soundSpeed z ^ 2 = k * Real.exp z.2 * γ * z.1 ^ (γ - 1) :=
  -- Holding entropy fixed gives the polytrope with coefficient `k * exp s`.
  BarotropicEquationOfState.soundSpeed_polytropic_sq (mul_pos hk (Real.exp_pos _)) hγ hz

end EquationOfState

namespace BarotropicEquationOfState

/-- The entropy-independent extension admits every entropy at an admissible density. -/
@[simp] theorem toEquationOfState_domain (e : BarotropicEquationOfState) :
    e.toEquationOfState.domain = e.domain ×ˢ univ := (rfl)

/-- The extended pressure is the original pressure of the density. -/
@[simp] theorem toEquationOfState_pressure (e : BarotropicEquationOfState) (z : ℝ × ℝ) :
    e.toEquationOfState.pressure z = e.pressure z.1 := (rfl)

end BarotropicEquationOfState

namespace EquationOfState

/-- The entropy slice has the prescribed density interval as its domain. -/
@[simp] theorem entropySlice_domain (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) :
    (e.entropySlice s I hI hord hsub).domain = I := (rfl)

/-- On its interval, the slice evaluates the original pressure at the fixed entropy. -/
@[simp] theorem entropySlice_pressure (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) {ρ : ℝ} (hρ : ρ ∈ I) :
    (e.entropySlice s I hI hord hsub).pressure ρ = e.pressure (ρ, s) := by
  simp [entropySlice, hρ]

/-- The ideal-gas law admits every entropy at a positive density. -/
@[simp] theorem idealGas_domain (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) :
    (idealGas k γ hk hγ).domain = Ioi 0 ×ˢ univ := (rfl)

/-- At a positive density, the ideal-gas pressure is a power of density times an exponential in
entropy. -/
@[simp] theorem idealGas_pressure (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) {z : ℝ × ℝ}
    (hz : 0 < z.1) :
    (idealGas k γ hk hγ).pressure z = k * Real.exp z.2 * z.1 ^ γ :=
  BarotropicEquationOfState.polytropic_pressure _ γ (mul_pos hk (Real.exp_pos _)) hγ hz

end EquationOfState

end TauCeti.CompressibleEuler

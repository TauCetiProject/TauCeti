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

/-!
# Equations of state for compressible Euler

A barotropic pressure law is smooth on an open interval of positive densities. An
entropy-dependent law is smooth on an open set of density–entropy states. Positive
density derivative gives a smooth, strictly positive sound speed. Barotropic laws
extend independently of entropy, and constant-entropy sections of general laws
give barotropic laws.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*,
equation (1.24), and Leonardo Abbrescia and Jared Speck,
*The emergence of the singular boundary from the crease in 3D compressible Euler flow*,
equations (1.1)–(1.3).
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.CompressibleEuler

/-- A smooth pressure law on an open interval of positive densities, with positive derivative. -/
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
  /-- The pressure is smooth on the constitutive domain. -/
  contDiffOn_pressure : ContDiffOn ℝ ∞ pressure domain
  /-- The density derivative of pressure is strictly positive. -/
  deriv_pressure_pos : ∀ ρ ∈ domain, 0 < deriv pressure ρ

/-- A smooth pressure law on an open set of density–entropy pairs, with positive density
derivative. The domain need not be a product or a connected set. -/
structure EquationOfState where
  /-- The admissible constitutive states. -/
  domain : Set (ℝ × ℝ)
  /-- The constitutive domain is open. -/
  isOpen_domain : IsOpen domain
  /-- Admissible densities are positive. -/
  domain_subset : domain ⊆ Ioi 0 ×ˢ univ
  /-- The pressure law. -/
  pressure : ℝ × ℝ → ℝ
  /-- The pressure is smooth on the constitutive domain. -/
  contDiffOn_pressure : ContDiffOn ℝ ∞ pressure domain
  /-- The density derivative of pressure at fixed entropy is strictly positive. -/
  deriv_density_pos : ∀ z ∈ domain, 0 < deriv (fun ρ ↦ pressure (ρ, z.2)) z.1

namespace BarotropicEquationOfState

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

/-- The square of the sound speed is the density derivative. -/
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
  domain_subset := prod_mono e.domain_subset Subset.rfl
  pressure z := e.pressure z.1
  contDiffOn_pressure := e.contDiffOn_pressure.comp contDiff_fst.contDiffOn fun _ hz ↦ hz.1
  deriv_density_pos z hz := e.deriv_pressure_pos z.1 hz.1

end BarotropicEquationOfState

namespace EquationOfState

/-- The derivative of pressure in the density variable with entropy fixed. -/
noncomputable def densityDerivative (e : EquationOfState) (z : ℝ × ℝ) : ℝ :=
  deriv (fun ρ ↦ e.pressure (ρ, z.2)) z.1

/-- The density derivative is computed at fixed entropy. -/
theorem densityDerivative_def (e : EquationOfState) (z : ℝ × ℝ) :
    e.densityDerivative z = deriv (fun ρ ↦ e.pressure (ρ, z.2)) z.1 := (rfl)

/-- The density derivative is the pressure differential applied to the density direction. -/
theorem densityDerivative_eq_fderiv (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    e.densityDerivative z = fderiv ℝ e.pressure z (1, 0) := by
  have hs := e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds hz)
  have h := hs.differentiableAt (by simp)
  exact (h.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

/-- The density derivative is smooth on the constitutive domain. -/
theorem contDiffOn_densityDerivative (e : EquationOfState) :
    ContDiffOn ℝ ∞ e.densityDerivative e.domain := by
  refine ((e.contDiffOn_pressure.fderiv_of_isOpen e.isOpen_domain (by simp)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).congr ?_
  exact fun _ hz ↦ e.densityDerivative_eq_fderiv hz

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

/-- The square of the sound speed is the density derivative. -/
theorem soundSpeed_sq (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    e.soundSpeed z ^ 2 = e.densityDerivative z :=
  Real.sq_sqrt (e.deriv_density_pos z hz).le

/-- The sound speed is smooth on the constitutive domain. -/
theorem contDiffOn_soundSpeed (e : EquationOfState) :
    ContDiffOn ℝ ∞ e.soundSpeed e.domain :=
  e.contDiffOn_densityDerivative.sqrt fun z hz ↦ (e.deriv_density_pos z hz).ne'

/-- Restrict an equation of state to an admissible interval at fixed entropy. -/
def entropySlice (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) :
    BarotropicEquationOfState where
  domain := I
  isOpen_domain := hI
  ordConnected_domain := hord
  domain_subset := fun x hx ↦ (e.domain_subset (hsub (show (x, s) ∈ I ×ˢ {s} from
    ⟨hx, mem_singleton _⟩))).1
  pressure ρ := e.pressure (ρ, s)
  contDiffOn_pressure := e.contDiffOn_pressure.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hsub ⟨hx, mem_singleton _⟩
  deriv_pressure_pos ρ hρ := e.deriv_density_pos (ρ, s) (hsub ⟨hρ, mem_singleton _⟩)

/-- The sound speed on an entropy slice agrees with the original sound speed. -/
theorem soundSpeed_entropySlice (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) (ρ : ℝ) :
    (e.entropySlice s I hI hord hsub).soundSpeed ρ = e.soundSpeed (ρ, s) := (rfl)

end EquationOfState

/-- An entropy-independent extension keeps the barotropic sound speed. -/
theorem BarotropicEquationOfState.soundSpeed_toEquationOfState
    (e : BarotropicEquationOfState) (z : ℝ × ℝ) :
    e.toEquationOfState.soundSpeed z = e.soundSpeed z.1 := (rfl)

private theorem deriv_pressure_rpow (k γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (fun p ↦ k * p ^ γ) ρ = k * γ * ρ ^ (γ - 1) := by
  rw [mul_assoc]
  exact ((Real.hasDerivAt_rpow_const (.inl hρ.ne')).const_mul k).deriv

namespace BarotropicEquationOfState

/-- The polytropic law on positive densities with positive coefficient and exponent. -/
noncomputable def polytropic (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) : BarotropicEquationOfState where
  domain := Ioi 0
  isOpen_domain := isOpen_Ioi
  ordConnected_domain := ordConnected_Ioi
  domain_subset := Subset.rfl
  pressure ρ := k * ρ ^ γ
  contDiffOn_pressure := contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ h ↦ h.ne')
  deriv_pressure_pos ρ hρ := by
    rw [deriv_pressure_rpow k γ hρ]
    exact mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos hρ _)

/-- The squared polytropic sound speed is the derivative of the power law. -/
theorem soundSpeed_polytropic_sq {k γ ρ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hρ : 0 < ρ) :
    (polytropic k γ hk hγ).soundSpeed ρ ^ 2 = k * γ * ρ ^ (γ - 1) := by
  rw [soundSpeed_sq _ hρ]
  exact deriv_pressure_rpow k γ hρ

end BarotropicEquationOfState

namespace EquationOfState

/-- The ideal-gas law with its exponential entropy factor and power-law density factor. -/
noncomputable def idealGas (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) : EquationOfState where
  domain := Ioi 0 ×ˢ univ
  isOpen_domain := isOpen_Ioi.prod isOpen_univ
  domain_subset := Subset.rfl
  pressure z := k * Real.exp z.2 * z.1 ^ γ
  contDiffOn_pressure := (contDiffOn_const.mul
    (Real.contDiff_exp.comp contDiff_snd).contDiffOn).mul
      (contDiff_fst.contDiffOn.rpow_const_of_ne fun _ hz ↦ hz.1.ne')
  deriv_density_pos z hz := by
    rw [deriv_pressure_rpow (k * Real.exp z.2) γ hz.1]
    exact mul_pos (mul_pos (mul_pos hk (Real.exp_pos _)) hγ) (Real.rpow_pos_of_pos hz.1 _)

/-- The squared ideal-gas sound speed carries the exponential entropy factor. -/
theorem soundSpeed_idealGas_sq {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    (idealGas k γ hk hγ).soundSpeed z ^ 2 = k * Real.exp z.2 * γ * z.1 ^ (γ - 1) := by
  have hmem : z ∈ (idealGas k γ hk hγ).domain := ⟨hz, mem_univ _⟩
  rw [soundSpeed_sq _ hmem]
  exact deriv_pressure_rpow (k * Real.exp z.2) γ hz

end EquationOfState

namespace BarotropicEquationOfState

@[simp] theorem toEquationOfState_domain (e : BarotropicEquationOfState) :
    e.toEquationOfState.domain = e.domain ×ˢ univ := (rfl)

@[simp] theorem toEquationOfState_pressure (e : BarotropicEquationOfState) (z : ℝ × ℝ) :
    e.toEquationOfState.pressure z = e.pressure z.1 := (rfl)

@[simp] theorem polytropic_domain (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) :
    (polytropic k γ hk hγ).domain = Ioi 0 := (rfl)

@[simp] theorem polytropic_pressure (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) (ρ : ℝ) :
    (polytropic k γ hk hγ).pressure ρ = k * ρ ^ γ := (rfl)

end BarotropicEquationOfState

namespace EquationOfState

@[simp] theorem entropySlice_domain (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) :
    (e.entropySlice s I hI hord hsub).domain = I := (rfl)

@[simp] theorem entropySlice_pressure (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) (ρ : ℝ) :
    (e.entropySlice s I hI hord hsub).pressure ρ = e.pressure (ρ, s) := (rfl)

@[simp] theorem idealGas_domain (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) :
    (idealGas k γ hk hγ).domain = Ioi 0 ×ˢ univ := (rfl)

@[simp] theorem idealGas_pressure (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) (z : ℝ × ℝ) :
    (idealGas k γ hk hγ).pressure z = k * Real.exp z.2 * z.1 ^ γ := (rfl)

end EquationOfState

end TauCeti.CompressibleEuler

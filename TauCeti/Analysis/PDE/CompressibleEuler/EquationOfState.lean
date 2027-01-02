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
pressure there; conversely, a pressure formula on a domain gives a law by extending it by zero.
Barotropic laws extend independently of entropy, and restricting a general law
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
  obtain rfl : p = p' := (indicator_eq_self.2 (Function.support_subset_iff'.2 hp₀)).symm.trans
    ((indicator_congr hp).trans (indicator_eq_self.2 (Function.support_subset_iff'.2 hp₀')))
  rfl

/-- Two barotropic laws are equal exactly when they have the same domain and the same pressure
on it. -/
theorem ext_iff {e e' : BarotropicEquationOfState} :
    e = e' ↔ e.domain = e'.domain ∧ EqOn e.pressure e'.pressure e.domain :=
  ⟨fun h ↦ h ▸ ⟨rfl, eqOn_refl _ _⟩, fun h ↦ ext h.1 h.2⟩

attribute [simp] pressure_eq_zero_of_notMem

/-- The barotropic law of a pressure formula that is smooth with positive derivative on an open
interval of positive densities. The pressure is extended by zero outside the interval. -/
noncomputable def ofPressureOn (d : Set ℝ) (hd : IsOpen d) (hord : d.OrdConnected)
    (hsub : d ⊆ Ioi 0) (p : ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d) (hderiv : ∀ ρ ∈ d, 0 < deriv p ρ) :
    BarotropicEquationOfState where
  domain := d
  isOpen_domain := hd
  ordConnected_domain := hord
  domain_subset := hsub
  pressure := d.indicator p
  pressure_eq_zero_of_notMem _ h := indicator_of_notMem h _
  contDiffOn_pressure := hp.congr fun _ hρ ↦ indicator_of_mem hρ _
  deriv_pressure_pos ρ hρ := (hderiv ρ hρ).trans_eq (eqOn_indicator.deriv hd hρ).symm

/-- The law built from a pressure formula on an interval has that interval as its domain. -/
@[simp] theorem ofPressureOn_domain (d : Set ℝ) (hd : IsOpen d) (hord : d.OrdConnected)
    (hsub : d ⊆ Ioi 0) (p : ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d) (hderiv : ∀ ρ ∈ d, 0 < deriv p ρ) :
    (ofPressureOn d hd hord hsub p hp hderiv).domain = d := (rfl)

/-- On its interval, the law built from a pressure formula has that pressure. -/
@[simp] theorem ofPressureOn_pressure (d : Set ℝ) (hd : IsOpen d) (hord : d.OrdConnected)
    (hsub : d ⊆ Ioi 0) (p : ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d) (hderiv : ∀ ρ ∈ d, 0 < deriv p ρ)
    {ρ : ℝ} (hρ : ρ ∈ d) : (ofPressureOn d hd hord hsub p hp hderiv).pressure ρ = p ρ :=
  indicator_of_mem hρ _

/-- On its interval, the law built from a pressure formula has the derivative of that formula. -/
@[simp] theorem deriv_ofPressureOn_pressure (d : Set ℝ) (hd : IsOpen d) (hord : d.OrdConnected)
    (hsub : d ⊆ Ioi 0) (p : ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d) (hderiv : ∀ ρ ∈ d, 0 < deriv p ρ)
    {ρ : ℝ} (hρ : ρ ∈ d) : deriv (ofPressureOn d hd hord hsub p hp hderiv).pressure ρ = deriv p ρ :=
  eqOn_indicator.deriv hd hρ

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
  obtain rfl : p = p' := (indicator_eq_self.2 (Function.support_subset_iff'.2 hp₀)).symm.trans
    ((indicator_congr hp).trans (indicator_eq_self.2 (Function.support_subset_iff'.2 hp₀')))
  rfl

/-- Two equations of state are equal exactly when they have the same domain and the same
pressure on it. -/
theorem ext_iff {e e' : EquationOfState} :
    e = e' ↔ e.domain = e'.domain ∧ EqOn e.pressure e'.pressure e.domain :=
  ⟨fun h ↦ h ▸ ⟨rfl, eqOn_refl _ _⟩, fun h ↦ ext h.1 h.2⟩

attribute [simp] pressure_eq_zero_of_notMem

/-- The derivative of pressure in the density variable with entropy fixed. -/
noncomputable def densityDerivative (e : EquationOfState) (z : ℝ × ℝ) : ℝ :=
  deriv (fun ρ ↦ e.pressure (ρ, z.2)) z.1

/-- The density derivative is computed at fixed entropy. -/
theorem densityDerivative_def (e : EquationOfState) (z : ℝ × ℝ) :
    e.densityDerivative z = deriv (fun ρ ↦ e.pressure (ρ, z.2)) z.1 := (rfl)

/-- The density derivative is strictly positive at admissible states. -/
theorem densityDerivative_pos (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    0 < e.densityDerivative z :=
  e.deriv_density_pos z hz

/-- Extending a pressure by zero outside an open set keeps its density derivative on the set. -/
private theorem deriv_indicator_density {d : Set (ℝ × ℝ)} (hd : IsOpen d) (p : ℝ × ℝ → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ d) :
    deriv (fun ρ ↦ d.indicator p (ρ, z.2)) z.1 = deriv (fun ρ ↦ p (ρ, z.2)) z.1 :=
  EqOn.deriv (s := (·, z.2) ⁻¹' d) (fun _ hρ ↦ indicator_of_mem (s := d) hρ p)
    (hd.preimage (Continuous.prodMk_left z.2)) hz

/-- The equation of state of a pressure formula that is smooth with positive density derivative
on an open set of states with positive density. The pressure is extended by zero outside the
set. -/
noncomputable def ofPressureOn (d : Set (ℝ × ℝ)) (hd : IsOpen d) (hsub : d ⊆ Ioi 0 ×ˢ univ)
    (p : ℝ × ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d)
    (hderiv : ∀ z ∈ d, 0 < deriv (fun ρ ↦ p (ρ, z.2)) z.1) : EquationOfState where
  domain := d
  isOpen_domain := hd
  domain_subset := hsub
  pressure := d.indicator p
  pressure_eq_zero_of_notMem _ h := indicator_of_notMem h _
  contDiffOn_pressure := hp.congr fun _ hz ↦ indicator_of_mem hz _
  deriv_density_pos z hz := (hderiv z hz).trans_eq (deriv_indicator_density hd p hz).symm

/-- The law built from a pressure formula on a set has that set as its domain. -/
@[simp] theorem ofPressureOn_domain (d : Set (ℝ × ℝ)) (hd : IsOpen d) (hsub : d ⊆ Ioi 0 ×ˢ univ)
    (p : ℝ × ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d)
    (hderiv : ∀ z ∈ d, 0 < deriv (fun ρ ↦ p (ρ, z.2)) z.1) :
    (ofPressureOn d hd hsub p hp hderiv).domain = d := (rfl)

/-- On its set, the law built from a pressure formula has that pressure. -/
@[simp] theorem ofPressureOn_pressure (d : Set (ℝ × ℝ)) (hd : IsOpen d)
    (hsub : d ⊆ Ioi 0 ×ˢ univ) (p : ℝ × ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d)
    (hderiv : ∀ z ∈ d, 0 < deriv (fun ρ ↦ p (ρ, z.2)) z.1) {z : ℝ × ℝ} (hz : z ∈ d) :
    (ofPressureOn d hd hsub p hp hderiv).pressure z = p z :=
  indicator_of_mem hz _

/-- On its set, the law built from a pressure formula has the density derivative of that
formula. -/
@[simp] theorem densityDerivative_ofPressureOn (d : Set (ℝ × ℝ)) (hd : IsOpen d)
    (hsub : d ⊆ Ioi 0 ×ˢ univ) (p : ℝ × ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d)
    (hderiv : ∀ z ∈ d, 0 < deriv (fun ρ ↦ p (ρ, z.2)) z.1) {z : ℝ × ℝ} (hz : z ∈ d) :
    (ofPressureOn d hd hsub p hp hderiv).densityDerivative z = deriv (fun ρ ↦ p (ρ, z.2)) z.1 :=
  deriv_indicator_density hd p hz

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

/-- The derivative of pressure in the entropy variable with density fixed. -/
noncomputable def entropyDerivative (e : EquationOfState) (z : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ e.pressure (z.1, s)) z.2

/-- The entropy derivative is computed at fixed density. -/
theorem entropyDerivative_def (e : EquationOfState) (z : ℝ × ℝ) :
    e.entropyDerivative z = deriv (fun s ↦ e.pressure (z.1, s)) z.2 := (rfl)

/-- Extending a pressure by zero outside an open set keeps its entropy derivative on the set. -/
private theorem deriv_indicator_entropy {d : Set (ℝ × ℝ)} (hd : IsOpen d) (p : ℝ × ℝ → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ d) :
    deriv (fun s ↦ d.indicator p (z.1, s)) z.2 = deriv (fun s ↦ p (z.1, s)) z.2 :=
  EqOn.deriv (s := (z.1, ·) ⁻¹' d) (fun _ hs ↦ indicator_of_mem (s := d) hs p)
    (hd.preimage (Continuous.prodMk_right z.1)) hz

/-- On its set, the law built from a pressure formula has the entropy derivative of that
formula. -/
@[simp] theorem entropyDerivative_ofPressureOn (d : Set (ℝ × ℝ)) (hd : IsOpen d)
    (hsub : d ⊆ Ioi 0 ×ˢ univ) (p : ℝ × ℝ → ℝ) (hp : ContDiffOn ℝ ∞ p d)
    (hderiv : ∀ z ∈ d, 0 < deriv (fun ρ ↦ p (ρ, z.2)) z.1) {z : ℝ × ℝ} (hz : z ∈ d) :
    (ofPressureOn d hd hsub p hp hderiv).entropyDerivative z = deriv (fun s ↦ p (z.1, s)) z.2 :=
  deriv_indicator_entropy hd p hz

/-- At an admissible state, the entropy derivative is the pressure differential applied to
`(0, 1)`. -/
theorem entropyDerivative_eq_fderiv (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    e.entropyDerivative z = fderiv ℝ e.pressure z (0, 1) :=
  (TauCeti.hasDerivAt_slice_right (a := z.1) (t := z.2) ((e.contDiffOn_pressure.contDiffAt
    (e.isOpen_domain.mem_nhds hz)).differentiableAt (by simp))).deriv

/-- The entropy derivative is smooth on the constitutive domain. -/
theorem contDiffOn_entropyDerivative (e : EquationOfState) :
    ContDiffOn ℝ ∞ e.entropyDerivative e.domain := fun z hz ↦
  ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds hz)).contDiffAt_deriv_snd
    (m := ∞) (by simp)).contDiffWithinAt

/-- At every admissible state, the pressure differential applied to a variation `y = (r, σ)` of
density and entropy is `∂_ρP r + ∂_sP σ`. -/
theorem fderiv_pressure_apply (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain)
    (y : ℝ × ℝ) :
    fderiv ℝ e.pressure z y = e.densityDerivative z * y.1 + e.entropyDerivative z * y.2 := by
  obtain ⟨ρ, s⟩ := z
  rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
    ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds hz)).differentiableAt (by simp)),
    ← toSpanSingleton_deriv, ← toSpanSingleton_deriv]
  simp [densityDerivative_def, entropyDerivative_def, mul_comm]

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

/-- The sound speed is differentiable at the points of the constitutive domain. -/
theorem differentiableAt_soundSpeed (e : EquationOfState) {z : ℝ × ℝ} (hz : z ∈ e.domain) :
    DifferentiableAt ℝ e.soundSpeed z :=
  (e.contDiffOn_soundSpeed.contDiffAt (e.isOpen_domain.mem_nhds hz)).differentiableAt (by simp)

/-- Restrict an equation of state to an admissible open density interval at fixed entropy.
The restricted pressure vanishes outside the interval. -/
noncomputable def entropySlice (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) :
    BarotropicEquationOfState :=
  .ofPressureOn I hI hord (fun _ hρ ↦ (e.domain_subset (hsub (mk_mem_prod hρ (mem_singleton s)))).1)
    (fun ρ ↦ e.pressure (ρ, s))
    (e.contDiffOn_pressure.comp (contDiff_prodMk_left s).contDiffOn
      fun _ hρ ↦ hsub ⟨hρ, mem_singleton _⟩)
    fun ρ hρ ↦ e.deriv_density_pos (ρ, s) (hsub ⟨hρ, mem_singleton _⟩)

/-- On its interval, the pressure derivative of an entropy slice is the original density
derivative. -/
@[simp]
theorem deriv_entropySlice_pressure (e : EquationOfState) (s : ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hord : I.OrdConnected) (hsub : I ×ˢ {s} ⊆ e.domain) {ρ : ℝ} (hρ : ρ ∈ I) :
    deriv (e.entropySlice s I hI hord hsub).pressure ρ = e.densityDerivative (ρ, s) :=
  BarotropicEquationOfState.deriv_ofPressureOn_pressure _ hI _ _ _ _ _ hρ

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

/-- The pressure of an entropy-independent extension has zero entropy derivative. -/
@[simp]
theorem BarotropicEquationOfState.entropyDerivative_toEquationOfState
    (e : BarotropicEquationOfState) (z : ℝ × ℝ) : e.toEquationOfState.entropyDerivative z = 0 :=
  deriv_const z.2 (e.pressure z.1)

/-- An entropy-independent extension keeps the barotropic sound speed. -/
@[simp]
theorem BarotropicEquationOfState.soundSpeed_toEquationOfState
    (e : BarotropicEquationOfState) (z : ℝ × ℝ) :
    e.toEquationOfState.soundSpeed z = e.soundSpeed z.1 := (rfl)

namespace BarotropicEquationOfState

/-- The derivative of the power law `k ρ ^ γ`. -/
private theorem deriv_const_mul_rpow (k γ ρ : ℝ) :
    deriv (fun r ↦ k * r ^ γ) ρ = k * γ * ρ ^ (γ - 1) := by
  rw [deriv_const_mul_field, Real.deriv_rpow_const, ← mul_assoc]

/-- The polytropic law `k ρ ^ γ` on positive densities with positive coefficient and exponent.
The pressure vanishes at nonpositive densities. -/
noncomputable def polytropic (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) : BarotropicEquationOfState :=
  .ofPressureOn (Ioi 0) isOpen_Ioi ordConnected_Ioi Subset.rfl (fun ρ ↦ k * ρ ^ γ)
    (contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ h.ne'))
    fun ρ hρ ↦ (mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos hρ _)).trans_eq
      (deriv_const_mul_rpow k γ ρ).symm

/-- The polytropic law is defined at every positive density. -/
@[simp] theorem polytropic_domain (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) :
    (polytropic k γ hk hγ).domain = Ioi 0 := (rfl)

/-- At a positive density, the polytropic pressure is the coefficient times the real power of
the density. -/
@[simp] theorem polytropic_pressure (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) {ρ : ℝ} (hρ : 0 < ρ) :
    (polytropic k γ hk hγ).pressure ρ = k * ρ ^ γ :=
  ofPressureOn_pressure _ _ _ _ _ _ _ hρ

/-- At a positive density, the squared polytropic sound speed is the derivative of the power
law. -/
theorem soundSpeed_polytropic_sq {k γ ρ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hρ : 0 < ρ) :
    (polytropic k γ hk hγ).soundSpeed ρ ^ 2 = k * γ * ρ ^ (γ - 1) := by
  rw [soundSpeed_sq _ hρ, polytropic, deriv_ofPressureOn_pressure _ _ _ _ _ _ _ hρ,
    deriv_const_mul_rpow]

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

/-- Where the pressure at entropy `s` is `k ρ ^ γ` for every positive density, the density
derivative at a positive density `ρ` is `k γ ρ ^ (γ - 1)`. -/
theorem densityDerivative_of_pressure_eq (e : EquationOfState) {k γ s : ℝ}
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s) = k * ρ ^ γ) {ρ : ℝ} (hρ : 0 < ρ) :
    e.densityDerivative (ρ, s) = k * γ * ρ ^ (γ - 1) := by
  rw [densityDerivative_def, Filter.EventuallyEq.deriv_eq (f := fun r ↦ k * r ^ γ)
    (by filter_upwards [Ioi_mem_nhds hρ] with r hr using hP r hr),
    BarotropicEquationOfState.deriv_const_mul_rpow]

/-- A pressure law `k ρ ^ γ` at entropy `s` with every positive density admissible has
`k γ > 0`. -/
theorem mul_pos_of_pressure_eq (e : EquationOfState) {k γ s : ℝ}
    (hdom : ∀ ρ, 0 < ρ → (ρ, s) ∈ e.domain) (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s) = k * ρ ^ γ) :
    0 < k * γ := by
  have h := e.densityDerivative_pos (hdom 1 one_pos)
  rwa [e.densityDerivative_of_pressure_eq hP one_pos, Real.one_rpow, mul_one] at h

/-- For a pressure law `k ρ ^ γ`, `γ ≠ 1`, at entropy `s` with every positive density admissible,
the density derivative at the density `(c ^ 2 / (k γ)) ^ (1 / (γ - 1))`, `c ≠ 0`, is `c ^ 2`. -/
theorem densityDerivative_eq_sq_of_pressure_eq (e : EquationOfState) {k γ s c : ℝ}
    (hdom : ∀ ρ, 0 < ρ → (ρ, s) ∈ e.domain) (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s) = k * ρ ^ γ)
    (hγ : γ ≠ 1) (hc : c ≠ 0) :
    e.densityDerivative ((c ^ 2 / (k * γ)) ^ (γ - 1)⁻¹, s) = c ^ 2 := by
  have hkγ := e.mul_pos_of_pressure_eq hdom hP
  have hρ : 0 < c ^ 2 / (k * γ) := div_pos (by positivity) hkγ
  rw [e.densityDerivative_of_pressure_eq hP (Real.rpow_pos_of_pos hρ _),
    Real.rpow_inv_rpow hρ.le (sub_ne_zero.2 hγ), mul_div_cancel₀ _ hkγ.ne']

/-- For a pressure law `k ρ ^ γ`, `γ ≠ 1`, at entropy `s` with every positive density admissible,
the sound speed at the density `(c ^ 2 / (k γ)) ^ (1 / (γ - 1))`, `c ≠ 0`, is `|c|`. -/
theorem soundSpeed_eq_abs_of_pressure_eq (e : EquationOfState) {k γ s c : ℝ}
    (hdom : ∀ ρ, 0 < ρ → (ρ, s) ∈ e.domain) (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s) = k * ρ ^ γ)
    (hγ : γ ≠ 1) (hc : c ≠ 0) :
    e.soundSpeed ((c ^ 2 / (k * γ)) ^ (γ - 1)⁻¹, s) = |c| := by
  rw [soundSpeed_def, e.densityDerivative_eq_sq_of_pressure_eq hdom hP hγ hc, Real.sqrt_sq_eq_abs]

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
    (e.entropySlice s I hI hord hsub).pressure ρ = e.pressure (ρ, s) :=
  BarotropicEquationOfState.ofPressureOn_pressure _ _ _ _ _ _ _ hρ

/-- The ideal-gas law admits every entropy at a positive density. -/
@[simp] theorem idealGas_domain (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) :
    (idealGas k γ hk hγ).domain = Ioi 0 ×ˢ univ := (rfl)

/-- At a positive density, the ideal-gas pressure is a power of density times an exponential in
entropy. -/
@[simp] theorem idealGas_pressure (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) {z : ℝ × ℝ}
    (hz : 0 < z.1) :
    (idealGas k γ hk hγ).pressure z = k * Real.exp z.2 * z.1 ^ γ :=
  BarotropicEquationOfState.polytropic_pressure _ γ (mul_pos hk (Real.exp_pos _)) hγ hz

/-- At a positive density, the entropy derivative of the ideal-gas pressure is the pressure. -/
@[simp] theorem entropyDerivative_idealGas (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) {z : ℝ × ℝ}
    (hz : 0 < z.1) :
    (idealGas k γ hk hγ).entropyDerivative z = k * Real.exp z.2 * z.1 ^ γ := by
  rw [entropyDerivative_def, funext fun s ↦ idealGas_pressure k γ hk hγ (z := (z.1, s)) hz]
  exact (((Real.hasDerivAt_exp z.2).const_mul k).mul_const (z.1 ^ γ)).deriv

/-- On positive densities, the ideal-gas law at entropy `s` is the polytropic law with
coefficient `k exp s`. -/
@[simp] theorem entropySlice_idealGas (k γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) (s : ℝ)
    (hsub : Ioi 0 ×ˢ {s} ⊆ (idealGas k γ hk hγ).domain) :
    (idealGas k γ hk hγ).entropySlice s (Ioi 0) isOpen_Ioi ordConnected_Ioi hsub =
      BarotropicEquationOfState.polytropic (k * Real.exp s) γ (mul_pos hk (Real.exp_pos s)) hγ :=
  BarotropicEquationOfState.ext rfl fun _ hρ ↦ entropySlice_pressure _ _ _ _ _ _ hρ

end EquationOfState

/-- On its full domain, the entropy slice of an entropy-independent extension is the original
barotropic law. -/
@[simp] theorem BarotropicEquationOfState.entropySlice_toEquationOfState
    (e : BarotropicEquationOfState) (s : ℝ) (hsub : e.domain ×ˢ {s} ⊆ e.toEquationOfState.domain) :
    e.toEquationOfState.entropySlice s e.domain e.isOpen_domain e.ordConnected_domain hsub = e :=
  BarotropicEquationOfState.ext rfl fun _ hρ ↦ EquationOfState.entropySlice_pressure _ _ _ _ _ _ hρ

end TauCeti.CompressibleEuler

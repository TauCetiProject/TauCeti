/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Legendre
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The singular scalar–Maxwell Legendre map

At a spatial first jet, write the field as `(φ, a, A)` where `a = A₀` and
`A` consists of the **lower** spatial components. The Maxwell density is
`‖∂₀ A − ∇a‖²/2 − ∑ᵢⱼ (∂ᵢ Aⱼ − ∂ⱼ Aᵢ)²/4`. Differentiating in the full
velocity leaves the scalar momentum unchanged and gives the electric field
as spatial momentum. The time component has zero momentum.

The image is exactly the primary constraint surface. The inverse velocity
there is unique up to the arbitrary time derivative of `a`. Evaluating the
energy on any such velocity gives a density with a spatial derivative of
`a` still present, before integration by parts.
-/

public section

noncomputable section

open scoped RealInnerProductSpace
open InnerProductSpace

namespace TauCeti.ScalarElectrodynamics

variable {ι : Type*}

local notation "V" => EuclideanSpace ℝ ι
local notation "Q" => ℂ × ℝ × V

/-- The scalar part of the real canonical covector. -/
def scalarPart : StrongDual ℝ Q →L[ℝ] StrongDual ℝ ℂ :=
  (ContinuousLinearMap.inl ℝ ℂ (ℝ × V)).precomp ℝ

@[simp]
theorem scalarPart_apply (p : StrongDual ℝ Q) (h : ℂ) :
    scalarPart p h = p (h, 0, 0) :=
  (rfl)

variable [Fintype ι]

/-- The vector representing the spatial part of the Maxwell momentum. -/
def electricPart : StrongDual ℝ Q →L[ℝ] V :=
  (toDual ℝ V).symm.toLinearIsometry.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.inr ℝ ℂ (ℝ × V)).comp (ContinuousLinearMap.inr ℝ ℝ V)).precomp ℝ

@[simp]
theorem inner_electricPart (p : StrongDual ℝ Q) (h : V) :
    ⟪electricPart p, h⟫ = p (0, 0, h) := by
  simp only [electricPart, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, toDual_symm_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.inr_apply]

/-- The three canonical pairings. The coefficient of the middle velocity is
the momentum conjugate to the temporal potential. -/
theorem apply_eq_parts (p : StrongDual ℝ Q) (v : Q) :
    p v = scalarPart p v.1 + v.2.1 * p (0, 1, 0) + ⟪electricPart p, v.2.2⟫ := by
  rw [scalarPart_apply, inner_electricPart, ← smul_eq_mul, ← map_smul, ← map_add, ← map_add]
  simp

/-- On the primary constraint surface the scalar and electric parts give independent
coordinates. Their prescribed values determine a unique covector. -/
theorem existsUnique_scalarPart_electricPart (p : StrongDual ℝ ℂ) (P : V) :
    ∃! q : StrongDual ℝ Q, q (0, 1, 0) = 0 ∧ scalarPart q = p ∧ electricPart q = P := by
  let q := p.coprod ((0 : StrongDual ℝ ℝ).coprod (toDual ℝ V P))
  have hs : scalarPart q = p := by
    ext h
    simp [q]
  have he : electricPart q = P := by
    apply ext_inner_right ℝ
    intro h
    simp [q]
  have ht : q (0, 1, 0) = 0 := by simp [q]
  refine ⟨q, ⟨ht, hs, he⟩, ?_⟩
  rintro q' ⟨ht', hs', he'⟩
  apply ContinuousLinearMap.ext
  intro h
  rw [apply_eq_parts q', apply_eq_parts q, ht, ht', hs, hs', he, he']

/-- Magnetic energy at a spatial jet `dA i j = ∂ᵢ Aⱼ`. -/
def magneticEnergy (dA : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, (dA i j - dA j i) ^ 2) / 4

theorem magneticEnergy_def (dA : ι → ι → ℝ) :
    magneticEnergy dA = (∑ i, ∑ j, (dA i j - dA j i) ^ 2) / 4 :=
  (rfl)

variable (e m : ℝ) (u : ι → ℂ) (da : EuclideanSpace ℝ ι) (dA : ι → ι → ℝ)

/-- The dynamical scalar–Maxwell density with the spatial derivatives fixed. -/
def coupledLagrangian (x : Q × Q) : ℝ :=
  lagrangian e m x.1.2.1 x.1.2.2 u (x.1.1, x.2.1) +
    (1 / 2 : ℝ) * ‖(x.2.2.2 - da : V)‖ ^ 2 - magneticEnergy dA

theorem coupledLagrangian_apply (q v : Q) :
    coupledLagrangian e m u da dA (q, v) =
      lagrangian e m q.2.1 q.2.2 u (q.1, v.1) +
        (1 / 2 : ℝ) * ‖v.2.2 - da‖ ^ 2 - magneticEnergy dA :=
  (rfl)

/-- Derivative in an arbitrary joint velocity direction. -/
theorem linearLegendreMap_coupledLagrangian_snd_apply (q v h : Q) :
    (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 h =
      (linearLegendreMap (lagrangian e m q.2.1 q.2.2 u) (q.1, v.1)).2 h.1 +
        ⟪v.2.2 - da, h.2.2⟫ := by
  have hs := hasFDerivAt_lagrangian e m q.2.1 q.2.2 u q.1 v.1
  have hi := hasFDerivAt_id (𝕜 := ℝ) v
  have he := ((hi.snd.snd.sub_const da).norm_sq.const_mul (1 / 2 : ℝ))
  have hd := ((hs.comp v hi.fst).add he).sub_const (magneticEnergy dA)
  rw [linearLegendreMap_snd, linearLegendreMap_snd, hs.fderiv]
  dsimp only [Pi.add_apply, Function.comp_apply, id_eq] at hd
  dsimp only [coupledLagrangian]
  rw [hd.fderiv]
  simp [two_smul, inner_sub_left]
  ring

/-- The primary constraint holds before imposing any equations of motion. -/
@[simp↓] theorem linearLegendreMap_coupledLagrangian_snd_apply_temporal_eq_zero (q v : Q) :
    (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 (0, 1, 0) = 0 := by
  rw [linearLegendreMap_coupledLagrangian_snd_apply]
  simp

/-- The scalar part of the coupled momentum is twice the real Riesz covector of the
covariant time derivative. -/
@[simp↓] theorem scalarPart_linearLegendreMap_coupledLagrangian_snd (q v : Q) :
    scalarPart (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 =
      2 • innerSL ℝ (covariantDeriv e q.2.1 q.1 v.1) := by
  ext h
  rw [scalarPart_apply, linearLegendreMap_coupledLagrangian_snd_apply,
    linearLegendreMap_snd, (hasFDerivAt_lagrangian e m q.2.1 q.2.2 u q.1 v.1).fderiv]
  simp

/-- The electric component is the spatial velocity minus the temporal gradient. -/
@[simp↓] theorem electricPart_linearLegendreMap_coupledLagrangian_snd (q v : Q) :
    electricPart (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 = v.2.2 - da := by
  apply ext_inner_right ℝ
  intro h
  rw [inner_electricPart, linearLegendreMap_coupledLagrangian_snd_apply]
  simp

/-- A full description of each fibre. There is no condition on `v.2.1`. -/
theorem linearLegendreMap_coupledLagrangian_snd_eq_iff (q v : Q) (p : StrongDual ℝ Q) :
    (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 = p ↔
      p (0, 1, 0) = 0 ∧ v.1 = velocity e q.2.1 (q.1, scalarPart p) ∧
        v.2.2 = electricPart p + da := by
  constructor
  · intro hp
    have hs : (linearLegendreMap (lagrangian e m q.2.1 q.2.2 u) (q.1, v.1)).2 =
        scalarPart p := by
      rw [← hp, scalarPart_linearLegendreMap_coupledLagrangian_snd, linearLegendreMap_snd,
        (hasFDerivAt_lagrangian e m q.2.1 q.2.2 u q.1 v.1).fderiv]
    have he : v.2.2 - da = electricPart p := by
      rw [← hp, electricPart_linearLegendreMap_coupledLagrangian_snd]
    refine ⟨hp ▸ linearLegendreMap_coupledLagrangian_snd_apply_temporal_eq_zero e m u da dA q v,
      ?_, sub_eq_iff_eq_add.mp he⟩
    have hq : linearLegendreMap (lagrangian e m q.2.1 q.2.2 u) (q.1, v.1) =
        (q.1, scalarPart p) := Prod.ext (linearLegendreMap_fst ..) hs
    rw [← hq, velocity_linearLegendreMap]
  · rintro ⟨hp, hs, he⟩
    apply ContinuousLinearMap.ext
    intro h
    rw [linearLegendreMap_coupledLagrangian_snd_apply, hs, he, linearLegendreMap_velocity,
      add_sub_cancel_right,
      apply_eq_parts p h, hp, mul_zero, add_zero]

/-- Every covector satisfying the primary constraint occurs at every prescribed
value of the temporal velocity. -/
theorem exists_linearLegendreMap_coupledLagrangian_eq_iff
    (q : Q) (p : StrongDual ℝ Q) (r : ℝ) :
    (∃ v : Q, v.2.1 = r ∧
      linearLegendreMap (coupledLagrangian e m u da dA) (q, v) = (q, p)) ↔
      p (0, 1, 0) = 0 := by
  constructor
  · rintro ⟨v, _, hv⟩
    exact ((linearLegendreMap_coupledLagrangian_snd_eq_iff e m u da dA q v p).mp
      (congrArg Prod.snd hv)).1
  · intro hp
    exact ⟨(velocity e q.2.1 (q.1, scalarPart p), r, electricPart p + da), rfl,
      Prod.ext (linearLegendreMap_fst ..)
        ((linearLegendreMap_coupledLagrangian_snd_eq_iff e m u da dA q _ p).mpr ⟨hp, rfl, rfl⟩)⟩

/-- The coupled Legendre map is singular. Velocities that differ only in the time
derivative of the temporal potential have the same image. -/
theorem not_injective_linearLegendreMap_coupledLagrangian :
    ¬Function.Injective (linearLegendreMap (coupledLagrangian e m u da dA)) := by
  intro hinj
  obtain ⟨v, hv, h⟩ :=
    (exists_linearLegendreMap_coupledLagrangian_eq_iff e m u da dA 0 0 0).mpr (zero_apply _)
  obtain ⟨w, hw, h'⟩ :=
    (exists_linearLegendreMap_coupledLagrangian_eq_iff e m u da dA 0 0 1).mpr (zero_apply _)
  have : v = w := congrArg Prod.snd (hinj (h.trans h'.symm))
  exact zero_ne_one (hv.symm.trans ((congrArg (fun x : Q ↦ x.2.1) this).trans hw))

/-- Canonical density on the primary surface, written in independent momenta. -/
def hamiltonianDensity (q : Q) (p : StrongDual ℝ ℂ) (P : V) : ℝ :=
  legendreHamiltonian (lagrangian e m q.2.1 q.2.2 u) (velocity e q.2.1) (q.1, p) +
    ‖P‖ ^ 2 / 2 + magneticEnergy dA + ⟪P, da⟫

theorem hamiltonianDensity_apply (φ : ℂ) (a : ℝ) (A : V) (p : StrongDual ℝ ℂ) (P : V) :
    hamiltonianDensity e m u da dA (φ, a, A) p P =
      legendreHamiltonian (lagrangian e m a A u) (velocity e a) (φ, p) +
        ‖P‖ ^ 2 / 2 + magneticEnergy dA + ⟪P, da⟫ :=
  (rfl)

/-- The energy descends to the primary surface. The arbitrary velocity
of the temporal potential drops out of the pairing. -/
theorem energy_eq_hamiltonianDensity (q v : Q) (p : StrongDual ℝ Q)
    (hp : (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 = p) :
    p v - coupledLagrangian e m u da dA (q, v) =
      hamiltonianDensity e m u da dA q (scalarPart p) (electricPart p) := by
  obtain ⟨h₀, hs, he⟩ := (linearLegendreMap_coupledLagrangian_snd_eq_iff e m u da dA q v p).mp hp
  rw [coupledLagrangian_apply, apply_eq_parts, h₀, hs, he, add_sub_cancel_right, inner_add_right,
    real_inner_self_eq_norm_sq, hamiltonianDensity, legendreHamiltonian_apply]
  dsimp only
  ring

end TauCeti.ScalarElectrodynamics

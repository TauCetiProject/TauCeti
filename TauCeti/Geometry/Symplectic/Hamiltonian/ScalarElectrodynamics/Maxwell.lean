/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Legendre
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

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
def scalarPart (p : StrongDual ℝ Q) : StrongDual ℝ ℂ :=
  p.comp (ContinuousLinearMap.inl ℝ ℂ (ℝ × V))

theorem scalarPart_apply (p : StrongDual ℝ Q) (h : ℂ) :
    scalarPart p h = p (h, 0, 0) :=
  (rfl)

variable [Fintype ι]

/-- The vector representing the spatial part of the Maxwell momentum. -/
def electricPart (p : StrongDual ℝ Q) : V :=
  (toDual ℝ V).symm (p.comp ((ContinuousLinearMap.inr ℝ ℂ (ℝ × V)).comp
    (ContinuousLinearMap.inr ℝ ℝ V)))

theorem inner_electricPart (p : StrongDual ℝ Q) (h : V) :
    ⟪electricPart p, h⟫ = p (0, 0, h) := by
  rw [electricPart, toDual_symm_apply]
  rfl

/-- The three canonical pairings. The coefficient of the middle velocity is
the momentum conjugate to the temporal potential. -/
theorem apply_eq_parts (p : StrongDual ℝ Q) (v : Q) :
    p v = scalarPart p v.1 + v.2.1 * p (0, 1, 0) + ⟪electricPart p, v.2.2⟫ := by
  rw [scalarPart_apply, inner_electricPart, ← smul_eq_mul, ← map_smul, ← map_add, ← map_add]
  simp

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
theorem coupled_momentum_apply (q v h : Q) :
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
theorem primary_constraint (q v : Q) :
    (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 (0, 1, 0) = 0 := by
  rw [coupled_momentum_apply]
  simp

/-- A full description of each fibre. There is no condition on `v.2.1`. -/
theorem coupled_momentum_eq_iff (q v : Q) (p : StrongDual ℝ Q) :
    (linearLegendreMap (coupledLagrangian e m u da dA) (q, v)).2 = p ↔
      p (0, 1, 0) = 0 ∧ v.1 = velocity e q.2.1 (q.1, scalarPart p) ∧
        v.2.2 = electricPart p + da := by
  constructor
  · intro hp
    have hs : (linearLegendreMap (lagrangian e m q.2.1 q.2.2 u) (q.1, v.1)).2 =
        scalarPart p := by
      ext h
      rw [scalarPart_apply, ← hp, coupled_momentum_apply]
      simp
    have he : v.2.2 - da = electricPart p := by
      apply ext_inner_right ℝ
      intro h
      rw [inner_electricPart, ← hp, coupled_momentum_apply]
      simp
    refine ⟨hp ▸ primary_constraint e m u da dA q v, ?_, sub_eq_iff_eq_add.mp he⟩
    have hq : linearLegendreMap (lagrangian e m q.2.1 q.2.2 u) (q.1, v.1) =
        (q.1, scalarPart p) := Prod.ext (linearLegendreMap_fst ..) hs
    rw [← hq, velocity_linearLegendreMap]
  · rintro ⟨hp, hs, he⟩
    apply ContinuousLinearMap.ext
    intro h
    rw [coupled_momentum_apply, hs, he, linearLegendreMap_velocity, add_sub_cancel_right,
      apply_eq_parts p h, hp, mul_zero, add_zero]

/-- Every covector satisfying the primary constraint occurs at every prescribed
value of the temporal velocity. -/
theorem exists_velocity_iff (q : Q) (p : StrongDual ℝ Q) (r : ℝ) :
    (∃ v : Q, v.2.1 = r ∧
      linearLegendreMap (coupledLagrangian e m u da dA) (q, v) = (q, p)) ↔
      p (0, 1, 0) = 0 := by
  constructor
  · rintro ⟨v, _, hv⟩
    exact ((coupled_momentum_eq_iff e m u da dA q v p).mp (congrArg Prod.snd hv)).1
  · intro hp
    exact ⟨(velocity e q.2.1 (q.1, scalarPart p), r, electricPart p + da), rfl,
      Prod.ext (linearLegendreMap_fst ..)
        ((coupled_momentum_eq_iff e m u da dA q _ p).mpr ⟨hp, rfl, rfl⟩)⟩

theorem not_injective_coupledLegendreMap :
    ¬Function.Injective (linearLegendreMap (coupledLagrangian e m u da dA)) := by
  intro hinj
  obtain ⟨v, hv, h⟩ := (exists_velocity_iff e m u da dA 0 0 0).mpr rfl
  obtain ⟨w, hw, h'⟩ := (exists_velocity_iff e m u da dA 0 0 1).mpr rfl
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
  obtain ⟨h₀, hs, he⟩ := (coupled_momentum_eq_iff e m u da dA q v p).mp hp
  rw [coupledLagrangian_apply, apply_eq_parts, h₀, hs, he, add_sub_cancel_right, inner_add_right,
    real_inner_self_eq_norm_sq, hamiltonianDensity, legendreHamiltonian_apply]
  dsimp only
  ring

end TauCeti.ScalarElectrodynamics

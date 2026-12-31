/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-!
# The Yang–Mills equation on a second jet

Write `A l` for the connection components, `P k l` for ∂ₖAₗ and `H i k l` for ∂ᵢ∂ₖAₗ.
The background data are the inverse metric `g`, the density `ρ` and their first derivatives.
The equation is the covariant divergence of the raised curvature density, in a fixed local
trivialization. The fibre pairing has already been used to identify dual coefficients.
The sign is that of the action density `-ρ κ(Fᵢⱼ,Fⁱʲ)/4`.

The bracket enters only at lower order. For the algebra of the highest derivatives we do
not even need its Lie identities, or the symmetry of the arrays of second derivatives.
-/

public section

namespace TauCeti.YangMillsJet

variable {ι R V : Type*} [AddCommGroup V]
variable (β : V → V → V) (A : ι → V) (P : ι → ι → V)

/-- Curvature in a trivialization and commuting coordinates. -/
def curvature (k l : ι) : V :=
  P k l - P l k + β (A k) (A l)

theorem curvature_def (k l : ι) :
    curvature β A P k l = P k l - P l k + β (A k) (A l) :=
  (rfl)

variable [Fintype ι] [Semiring R] [Module R V]
variable (ρ : R) (g : Matrix ι ι R) (dρ : ι → R) (dg : ι → Matrix ι ι R)

/-- The raised curvature density in slots `i, j`. -/
def flux (i j : ι) : V :=
  ∑ k, ∑ l, (ρ * g i k * g j l) • curvature β A P k l

theorem flux_def (i j : ι) :
    flux β A P ρ g i j = ∑ k, ∑ l, (ρ * g i k * g j l) • curvature β A P k l :=
  (rfl)

variable (H : ι → ι → ι → V)

/-- Derivative along `i` of the flux in slots `i, j`, without summing over `i`.
The first term differentiates the curvature and the second differentiates its weight. -/
def fluxDeriv (i j : ι) : V :=
  ∑ k, ∑ l,
    ((ρ * g i k * g j l) •
      (H i k l - H i l k + (β (P i k) (A l) + β (A k) (P i l))) +
    ((dρ i * g i k + ρ * dg i i k) * g j l + ρ * g i k * dg i j l) • curvature β A P k l)

theorem fluxDeriv_def (i j : ι) :
    fluxDeriv β A P ρ g dρ dg H i j =
      ∑ k, ∑ l,
        ((ρ * g i k * g j l) •
          (H i k l - H i l k + (β (P i k) (A l) + β (A k) (P i l))) +
        ((dρ i * g i k + ρ * dg i i k) * g j l + ρ * g i k * dg i j l) •
          curvature β A P k l) :=
  (rfl)

/-- The density coefficients of the Yang–Mills equation, including the connection term. -/
def equation (j : ι) : V :=
  ∑ i, (fluxDeriv β A P ρ g dρ dg H i j + β (A i) (flux β A P ρ g i j))

theorem equation_def (j : ι) :
    equation β A P ρ g dρ dg H j =
      ∑ i, (fluxDeriv β A P ρ g dρ dg H i j + β (A i) (flux β A P ρ g i j)) :=
  (rfl)

/-- The second-order part with the density factored out. -/
def principalPart (j : ι) : V :=
  ∑ i, ∑ k, ∑ l, (g i k * g j l) • (H i k l - H i l k)

theorem principalPart_def (j : ι) :
    principalPart g H j = ∑ i, ∑ k, ∑ l, (g i k * g j l) • (H i k l - H i l k) :=
  (rfl)

/-- The change in the equation when only the second derivatives change.
All metric derivatives and nonlinear terms cancel. -/
theorem equation_add (K : ι → ι → ι → V) :
    equation β A P ρ g dρ dg (H + K) =
      equation β A P ρ g dρ dg H + ρ • principalPart g K := by
  funext j
  simp only [equation, fluxDeriv, principalPart, Pi.add_apply, Pi.smul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_right_comm _ (β _ _), ← Finset.sum_add_distrib]
  refine congrArg (· + β _ _) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [smul_add, smul_sub, mul_smul]
  abel

end TauCeti.YangMillsJet

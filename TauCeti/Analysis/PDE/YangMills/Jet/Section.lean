/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Equation
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Evaluating the Yang–Mills equation on sections

The algebraic jet equation computes the covariant divergence of the flux built from
the family `P`. For the Yang–Mills divergence of `A`, take `P y k l` to be the derivative
of the component `A l` in direction `X k` for every `y` near the point in question.
The product rule itself needs derivative data only at that point.
-/

public section

namespace TauCeti.YangMillsJet

variable {ι 𝕜 E V : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
variable (β : V →L[𝕜] V →L[𝕜] V)
variable {A : E → ι → V} {P : E → ι → ι → V} {ρ : E → 𝕜} {g : E → Matrix ι ι 𝕜}
  {dρ : ι → 𝕜} {dg : ι → Matrix ι ι 𝕜} {H : ι → ι → ι → V} {x : E}

/-- Product rule for one flux component, including both inverse metric factors. -/
theorem hasLineDerivAt_flux (i j : ι) {v : E}
    (hA : ∀ k, HasLineDerivAt 𝕜 (fun y ↦ A y k) (P x i k) x v)
    (hP : ∀ k l, HasLineDerivAt 𝕜 (fun y ↦ P y k l) (H i k l) x v)
    (hρ : HasLineDerivAt 𝕜 ρ (dρ i) x v)
    (hg₁ : ∀ k, HasLineDerivAt 𝕜 (fun y ↦ g y i k) (dg i i k) x v)
    (hg₂ : ∀ l, HasLineDerivAt 𝕜 (fun y ↦ g y j l) (dg i j l) x v) :
    HasLineDerivAt 𝕜 (fun y ↦ flux (fun a b ↦ β a b) (A y) (P y) (ρ y) (g y) i j)
      (fluxDeriv (fun a b ↦ β a b) (A x) (P x) (ρ x) (g x) dρ dg H i j) x v := by
  unfold HasLineDerivAt at *
  simp only [flux_def, fluxDeriv_def, curvature_def]
  refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
  have hb := (β.hasFDerivAt.comp_hasDerivAt 0 (hA k)).clm_apply (hA l)
  have hf := ((hP k l).fun_sub (hP l k)).fun_add hb
  simpa only [zero_smul, add_zero, Function.comp_apply] using
    ((hρ.fun_mul (hg₁ k)).fun_mul (hg₂ l)).fun_smul hf

/-- Covariant divergence of the flux formed with `P`. When `P y k l` is the derivative
of `A l` along `X k` for `y` near `x`, this is the Yang–Mills divergence `Dᵢ(ρ Fⁱʲ)` of `A`.
The hypothesis `hA` only specifies `P` at `x`. -/
theorem equation_eq_covariantDivergence (X : ι → E)
    (hA : ∀ i k, HasLineDerivAt 𝕜 (fun y ↦ A y k) (P x i k) x (X i))
    (hP : ∀ i k l, HasLineDerivAt 𝕜 (fun y ↦ P y k l) (H i k l) x (X i))
    (hρ : ∀ i, HasLineDerivAt 𝕜 ρ (dρ i) x (X i))
    (hg : ∀ i j k, HasLineDerivAt 𝕜 (fun y ↦ g y j k) (dg i j k) x (X i)) (j : ι) :
    equation (fun a b ↦ β a b) (A x) (P x) (ρ x) (g x) dρ dg H j =
      ∑ i, (lineDeriv 𝕜
        (fun y ↦ flux (fun a b ↦ β a b) (A y) (P y) (ρ y) (g y) i j) x (X i) +
        β (A x i) (flux (fun a b ↦ β a b) (A x) (P x) (ρ x) (g x) i j)) := by
  rw [equation_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hasLineDerivAt_flux β i j (hA i) (hP i) (hρ i) (hg i i) (hg i j)).lineDeriv]

end TauCeti.YangMillsJet

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# The commutator of an iterated derivative with multiplication by a scalar function

For a scalar function `V : W → ℝ` and a function `g : W → G`, the commutator

`Cₖ = Dᵏ (V • g) - V • Dᵏ g`

of the derivative of order `k` with multiplication by `V` involves only the derivatives of `g` of
order below `k`. It satisfies the recursion `Cₖ₊₁ = D Cₖ + D V ⊗ Dᵏ g`, up to the currying
isometry, so along any filter its derivatives are `O(ρ)` once those of `g` are `O(ρ)` and those of
`V` are bounded. This is the commutator met when differentiating a screened equation
`Δ g = V • g + Φ`: the derivative `Dᵏ g` solves the same equation with forcing `Cₖ + Dᵏ Φ`.

## Main results

* `TauCeti.iteratedFDerivSmulCommutator`: the commutator `Dᵏ (V • g) - V • Dᵏ g`.
* `TauCeti.iteratedFDerivSmulCommutator_succ`: the recursion `Cₖ₊₁ = D Cₖ + D V ⊗ Dᵏ g`.
* `TauCeti.isBigO_iteratedFDeriv_iteratedFDerivSmulCommutator`: the derivatives of the
  commutators are `O(ρ)` along any filter when those of `g` are `O(ρ)` and those of `V` bounded.
-/

public section

noncomputable section

namespace TauCeti

open Asymptotics Filter
open scoped ContDiff

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The commutator `Dᵏ (V • g) - V • Dᵏ g` of the derivative of order `k` with multiplication by
a scalar function `V`. It involves only derivatives of `g` of order below `k`
(`TauCeti.isBigO_iteratedFDeriv_iteratedFDerivSmulCommutator`). -/
def iteratedFDerivSmulCommutator (V : W → ℝ) (g : W → G) (k : ℕ) (x : W) :
    W [×k]→L[ℝ] G :=
  iteratedFDeriv ℝ k (fun y ↦ V y • g y) x - V x • iteratedFDeriv ℝ k g x

/-- The value of the commutator `Dᵏ (V • g) - V • Dᵏ g` at a point. -/
theorem iteratedFDerivSmulCommutator_apply (V : W → ℝ) (g : W → G) (k : ℕ) (x : W) :
    iteratedFDerivSmulCommutator V g k x =
      iteratedFDeriv ℝ k (fun y ↦ V y • g y) x - V x • iteratedFDeriv ℝ k g x :=
  (rfl)

/-- The commutators of smooth functions are smooth. -/
theorem contDiff_iteratedFDerivSmulCommutator {V : W → ℝ} {g : W → G} (hV : ContDiff ℝ ∞ V)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) : ContDiff ℝ ∞ (iteratedFDerivSmulCommutator V g k) :=
  ((hV.smul hg).iteratedFDeriv_right (by simp)).sub (hV.smul (hg.iteratedFDeriv_right (by simp)))

/-- The commutator of order zero vanishes. -/
@[simp] theorem iteratedFDerivSmulCommutator_zero (V : W → ℝ) (g : W → G) :
    iteratedFDerivSmulCommutator V g 0 = 0 := by
  funext x
  ext m
  simp [iteratedFDerivSmulCommutator]

/-- The recursion `Cₖ₊₁ = D Cₖ + D V ⊗ Dᵏ g`, up to the currying isometry. -/
theorem iteratedFDerivSmulCommutator_succ {V : W → ℝ} {g : W → G}
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    iteratedFDerivSmulCommutator V g (k + 1) = (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ W) G).symm ∘ fun y ↦
        fderiv ℝ (iteratedFDerivSmulCommutator V g k) y +
          (fderiv ℝ V y).smulRight (iteratedFDeriv ℝ k g y) := by
  funext y
  have hdC : DifferentiableAt ℝ (iteratedFDerivSmulCommutator V g k) y :=
    (contDiff_iteratedFDerivSmulCommutator hV hg k).differentiable (by simp) y
  have hdg : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) y :=
    (hg.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by simp) y
  have hdV : DifferentiableAt ℝ V y := hV.differentiable (by simp) y
  -- Differentiate `Dᵏ (V • g) = Cₖ + V • Dᵏ g`.
  have hD : fderiv ℝ (iteratedFDeriv ℝ k fun y ↦ V y • g y) y =
      fderiv ℝ (iteratedFDerivSmulCommutator V g k) y +
        (V y • fderiv ℝ (iteratedFDeriv ℝ k g) y +
          (fderiv ℝ V y).smulRight (iteratedFDeriv ℝ k g y)) := by
    have hsplit : (iteratedFDeriv ℝ k fun y ↦ V y • g y) =
        fun x ↦ iteratedFDerivSmulCommutator V g k x + V x • iteratedFDeriv ℝ k g x := by
      funext x
      simp [iteratedFDerivSmulCommutator]
    rw [hsplit]
    exact (hdC.hasFDerivAt.add (hdV.hasFDerivAt.smul hdg.hasFDerivAt)).fderiv
  simp only [iteratedFDerivSmulCommutator, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
    hD, map_add, map_smul]
  abel

/-- Along any filter, the commutators `Cₖ` are `O(ρ)` with their derivatives, as long as the
derivatives of `g` of order at most `n` are `O(ρ)` and those of `V` of order at most `n + 1` are
bounded, where `j + k ≤ n + 1`. -/
theorem isBigO_iteratedFDeriv_iteratedFDerivSmulCommutator {V : W → ℝ} {g : W → G}
    {l : Filter W} {ρ : W → ℝ} (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) {n : ℕ}
    (hgn : ∀ i ≤ n, iteratedFDeriv ℝ i g =O[l] ρ)
    (hVn : ∀ i ≤ n + 1, iteratedFDeriv ℝ i V =O[l] fun _ ↦ (1 : ℝ)) {k j : ℕ}
    (hjk : j + k ≤ n + 1) :
    iteratedFDeriv ℝ j (iteratedFDerivSmulCommutator V g k) =O[l] ρ := by
  induction k generalizing j with
  | zero =>
    rw [iteratedFDerivSmulCommutator_zero, iteratedFDeriv_zero]
    exact isBigO_zero _ _
  | succ k ih =>
    -- The term `D V ⊗ Dᵏ g`.
    have hT := (hV.fderiv_right (m := ∞) le_rfl).isBigO_iteratedFDeriv_smulRight
      (hg.iteratedFDeriv_right (m := ∞) (i := k) le_rfl) (n := j) (mod_cast le_top)
      (fun i hi ↦ (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_fderiv.le).trans
        (hVn (i + 1) (by omega)))
      (fun i hi ↦ (isBigO_of_le _ fun y ↦ (norm_iteratedFDeriv_iteratedFDeriv g i k y).le).trans
        (hgn (i + k) (by omega)))
    simp only [one_mul] at hT
    have hF : iteratedFDeriv ℝ j (fderiv ℝ (iteratedFDerivSmulCommutator V g k)) =O[l] ρ :=
      (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_fderiv.le).trans (ih (j := j + 1) (by omega))
    have hsum : iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (iteratedFDerivSmulCommutator V g k) y +
        (fderiv ℝ V y).smulRight (iteratedFDeriv ℝ k g y)) =O[l] ρ :=
      ((contDiff_iteratedFDerivSmulCommutator hV hg k).fderiv_right (m := ∞)
        le_rfl).isBigO_iteratedFDeriv_add
        ((hV.fderiv_right (m := ∞) le_rfl).smulRight
          (hg.iteratedFDeriv_right (m := ∞) (i := k) le_rfl)) (mod_cast le_top) hF hT
    -- The spaces are given explicitly: unifying them against the instances carried by the
    -- currying isometry otherwise fails.
    have hiso : ∀ (f : W → W →L[ℝ] W [×k]→L[ℝ] G) (y : W),
        ‖iteratedFDeriv ℝ j ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ W)
          G).symm ∘ f) y‖ = ‖iteratedFDeriv ℝ j f y‖ := fun f y ↦
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := W)
        (F := W →L[ℝ] W [×k]→L[ℝ] G) (G := W [×k + 1]→L[ℝ] G) _ f y j
    rw [iteratedFDerivSmulCommutator_succ hV hg k]
    exact (isBigO_of_le _ fun y ↦ (hiso _ y).le).trans hsum

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Examples: continuous partial derivatives give `C¹`

The two Checks of §1.1 of the SymmetricHyperbolicSystems roadmap, on `ℝ²`:

* `f(x) = x₁ x₂` has the partial derivatives `g₁ = x₂`, `g₂ = x₁`, so
  `fderiv ℝ f x v = x₂ v₁ + x₁ v₂`.
* Continuity of the partial derivatives is needed: `f(x) = x₁ x₂ / (x₁² + x₂²)`, `f(0) = 0` has
  both partial derivatives at every point, but `f` is not continuous at `0`. By the point version
  `TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_basis`, the partial derivatives are therefore
  discontinuous at `0`.

Coordinates are indexed by `Fin 2`, so `x₁, x₂` are `x 0, x 1`. Division by zero is zero in
Lean, so the formulas below need no case split at `0`.
-/

open Filter Topology

@[expose] public section

namespace TauCeti.PartialDerivExample

/-- The product `f(x) = x₁ x₂` on `ℝ²` is `C¹`, with `fderiv ℝ f x v = x₂ v₁ + x₁ v₂`. -/
example : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) => x 0 * x 1) ∧
    ∀ x v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x 0 * x 1) x v = x 1 * v 0 + x 0 * v 1 := by
  have hf (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : HasLineDerivAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) => x 0 * x 1) (![fun x => x 1, fun x => x 0] i x) x
      (EuclideanSpace.single i 1) := by
    fin_cases i
    · simpa [HasLineDerivAt] using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).mul_const (x 1)
    · simpa [HasLineDerivAt] using ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul (x 0)
  obtain ⟨h₁, h₂⟩ := contDiffOn_one_of_hasLineDerivAt_single isOpen_univ (fun x _ => hf x)
    fun i => by
      fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, continuousOn_univ] <;> fun_prop
  refine ⟨contDiffOn_univ.1 h₁, fun x v => ?_⟩
  simpa [Fin.sum_univ_two, mul_comm] using h₂ x trivial v

/-- The function `x₁ x₂ / (x₁² + x₂²)`, extended by `0` at the origin. -/
noncomputable abbrev f (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)

/-- Its partial derivatives, extended by `0` at the origin. -/
noncomputable abbrev g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x => x 1 * (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2,
    fun x => x 0 * (x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2]

/-- The derivative of `t ↦ (a + t) b / ((a + t)² + b²)` at `0`, also for `a = b = 0`. -/
theorem hasDerivAt_aux (a b : ℝ) :
    HasDerivAt (fun t => (a + t) * b / ((a + t) ^ 2 + b ^ 2))
      (b * (b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2) ^ 2) 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hd : (a + 0) ^ 2 + b ^ 2 ≠ 0 := by positivity
  refine ((((hasDerivAt_id (0 : ℝ)).const_add a).mul_const b).div
    ((((hasDerivAt_id (0 : ℝ)).const_add a).pow 2).add_const (b ^ 2)) hd).congr_deriv ?_
  simp
  field_simp
  ring

/-- Both partial derivatives of `f` exist at every point of `ℝ²`, the origin included. -/
theorem hasLineDerivAt (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasLineDerivAt ℝ f (g i x) x (EuclideanSpace.single i 1) := by
  fin_cases i
  · simpa [HasLineDerivAt, f] using hasDerivAt_aux (x 0) (x 1)
  · simpa [HasLineDerivAt, f, mul_comm, add_comm] using hasDerivAt_aux (x 1) (x 0)

/-- On the diagonal `f(t, t) = 1/2` for `t ≠ 0`, so `f` is not continuous at the origin. -/
theorem not_continuousAt : ¬ ContinuousAt f 0 := fun hf => by
  set c : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t => t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have h₀ : ContinuousAt (f ∘ c) 0 := hf.comp_of_eq (by fun_prop) (by simp [c])
  have h₁ : Tendsto (f ∘ c) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) =>
      (by simp [c, f]; field_simp; ring : (1 / 2 : ℝ) = f (c t)))
  simpa [c, f] using tendsto_nhds_unique h₁ (h₀.tendsto.mono_left nhdsWithin_le_nhds)

/-- The partial derivatives of `f` are not both continuous at the origin: otherwise `f` would be
differentiable there, hence continuous. -/
theorem not_forall_continuousAt_g : ¬ ∀ i, ContinuousAt (g i) 0 := fun hg =>
  not_continuousAt <| (hasStrictFDerivAt_of_hasLineDerivAt_basis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Eventually.of_forall fun x i => by
      simpa using hasLineDerivAt x i) hg).continuousAt

/-- Each partial derivative of `f` is discontinuous at the origin: swapping the coordinates
exchanges `g₁` and `g₂`. -/
theorem not_continuousAt_g (i : Fin 2) : ¬ ContinuousAt (g i) 0 := fun hi => by
  set σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x 1, x 0]
  have hσ (j : Fin 2) : g j = g (1 - j) ∘ σ := by
    fin_cases j <;> ext x <;> simp [σ, add_comm]
  refine not_forall_continuousAt_g fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · exact hi
  · rw [hσ j, show 1 - j = i by omega]
    exact hi.comp_of_eq (by fun_prop) (by simp [σ])

end TauCeti.PartialDerivExample

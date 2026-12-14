/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.Basic
import TauCeti.Data.Real.Supremum
import Mathlib.Topology.Order.Compact

/-!
# The Hamiltonian of a control problem

The Hamiltonian of a control problem `P` is `H(x, p) = sup_{u ∈ U} (-p(f(x, u)) - L(x, u))` for a
state `x ∈ ℝⁿ` and a continuous linear form `p` on `ℝⁿ`. We prove the Hamiltonian estimates: the
supremum is attained when `U` is compact and nonempty and `f(x, ·)` and `L(x, ·)` are continuous
on `U`; `|H(x, p) - H(x, q)| ≤ M_f ‖p - q‖` when `U` is nonempty and `‖f(x, ·)‖ ≤ M_f` on `U`; and
`|H(x, p) - H(y, p)| ≤ (K_f ‖p‖ + K_L) ‖x - y‖ ≤ max(K_f, K_L) ‖x - y‖ (1 + ‖p‖)` when `f(·, u)`
and `L(·, u)` are `K_f`- and `K_L`-Lipschitz for every `u ∈ U`.

The two estimates hold without any boundedness of the set whose supremum is taken: the sets for
`p` and `q`, or for `x` and `y`, are then unbounded above together, and both suprema are `0`.

## Main definitions

* `TauCeti.ControlProblem.hamiltonian`: the Hamiltonian `H(x, p)`.

## Main results

* `TauCeti.ControlProblem.isGreatest_hamiltonian`: the supremum is attained.
* `TauCeti.ControlProblem.abs_hamiltonian_sub_hamiltonian_le_mul_norm_sub`:
  `|H(x, p) - H(x, q)| ≤ M_f ‖p - q‖` if `U` is nonempty and `‖f(x, ·)‖ ≤ M_f` on `U`.
* `TauCeti.ControlProblem.abs_hamiltonian_sub_hamiltonian_le` and
  `TauCeti.ControlProblem.abs_hamiltonian_sub_hamiltonian_le_max_mul`:
  `|H(x, p) - H(y, p)| ≤ (K_f ‖p‖ + K_L) ‖x - y‖ ≤ max(K_f, K_L) ‖x - y‖ (1 + ‖p‖)`.
* `TauCeti.ControlProblem.abs_apply_f_add_L_sub_le`: the pointwise form of the last estimate,
  `|p(f(x, u)) + L(x, u) - (p(f(y, u)) + L(y, u))| ≤ (K_f ‖p‖ + K_L) ‖x - y‖`.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `69b65dd`, `PDE/Hyperbolic/HamiltonJacobi/Control/Hamiltonian.lean`,
Apache-2.0.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.1.3.
-/

public section

open Set Function
open scoped NNReal

namespace TauCeti.ControlProblem

variable {n m : ℕ} (P : ControlProblem n m)

/-- The Hamiltonian of a control problem, `H(x, p) = sup_{u ∈ U} (-p(f(x, u)) - L(x, u))`. -/
noncomputable def hamiltonian (x : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : ℝ :=
  sSup ((fun u ↦ -p (P.f x u) - P.L x u) '' P.U)

variable {P} {x : EuclideanSpace ℝ (Fin n)} {Mf : ℝ} {Kf KL : ℝ≥0}

/-- `H(x, p)` is the supremum of `-p(f(x, u)) - L(x, u)` over `u ∈ U`. -/
theorem hamiltonian_def (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    P.hamiltonian x p = sSup ((fun u ↦ -p (P.f x u) - P.L x u) '' P.U) := (rfl)

/-- If `U` is nonempty and `-p(f(x, u)) - L(x, u) ≤ c` for every `u ∈ U`, then `H(x, p) ≤ c`. -/
theorem hamiltonian_le {p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {c : ℝ} (hne : P.U.Nonempty)
    (hc : ∀ u ∈ P.U, -p (P.f x u) - P.L x u ≤ c) : P.hamiltonian x p ≤ c :=
  csSup_le (hne.image _) (forall_mem_image.2 hc)

/-- If the quantities `-p(f(x, u)) - L(x, u)` for `u ∈ U` are bounded above, each is at most
`H(x, p)`. -/
theorem le_hamiltonian {p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hb : BddAbove ((fun u ↦ -p (P.f x u) - P.L x u) '' P.U))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P.U) : -p (P.f x u) - P.L x u ≤ P.hamiltonian x p :=
  le_csSup hb ⟨u, hu, rfl⟩

/-- If `U` is compact and nonempty and `f(x, ·)` and `L(x, ·)` are continuous on `U`, the
supremum defining the Hamiltonian at `x` is attained. -/
theorem isGreatest_hamiltonian (hU : IsCompact P.U) (hne : P.U.Nonempty)
    (hf : ContinuousOn (P.f x) P.U) (hL : ContinuousOn (P.L x) P.U)
    (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    IsGreatest ((fun u ↦ -p (P.f x u) - P.L x u) '' P.U) (P.hamiltonian x p) :=
  (hU.image_of_continuousOn ((p.continuous.comp_continuousOn hf).neg.sub hL)).isGreatest_sSup
    (hne.image _)

/-- If `U` is nonempty and `‖f(x, u)‖ ≤ M_f` for `u ∈ U`, then
`|H(x, p) - H(x, q)| ≤ M_f ‖p - q‖`. -/
theorem abs_hamiltonian_sub_hamiltonian_le_mul_norm_sub (hne : P.U.Nonempty)
    (hMf : ∀ u ∈ P.U, ‖P.f x u‖ ≤ Mf) (p q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    |P.hamiltonian x p - P.hamiltonian x q| ≤ Mf * ‖p - q‖ := by
  obtain ⟨u, hu⟩ := hne
  have hpq {u} (hu : u ∈ P.U) : |p (P.f x u) - q (P.f x u)| ≤ Mf * ‖p - q‖ := by
    rw [← sub_apply, ← Real.norm_eq_abs, mul_comm]
    exact ((p - q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMf _ hu) (norm_nonneg _))
  exact Real.abs_sSup_image_sub_sSup_image_le (mul_nonneg ((norm_nonneg _).trans (hMf u hu))
    (norm_nonneg _)) (fun u hu ↦ by linarith [(abs_le.1 (hpq hu)).1])
    fun u hu ↦ by linarith [(abs_le.1 (hpq hu)).2]

/-- If `f(·, u)` and `L(·, u)` are `K_f`- and `K_L`-Lipschitz, then
`|p(f(x, u)) + L(x, u) - (p(f(y, u)) + L(y, u))| ≤ (K_f ‖p‖ + K_L) ‖x - y‖`. -/
theorem abs_apply_f_add_L_sub_le (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P.U) (x y : EuclideanSpace ℝ (Fin n)) :
    |p (P.f x u) + P.L x u - (p (P.f y u) + P.L y u)| ≤ (Kf * ‖p‖ + KL) * ‖x - y‖ := by
  have h₁ : |p (P.f x u) - p (P.f y u)| ≤ ‖p‖ * (Kf * ‖x - y‖) := by
    rw [← map_sub, ← Real.norm_eq_abs]
    refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [dist_eq_norm] using (hKf u hu).dist_le_mul x y
  have h₂ : |P.L x u - P.L y u| ≤ KL * ‖x - y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using (hKL u hu).dist_le_mul x y
  calc _ = |(p (P.f x u) - p (P.f y u)) + (P.L x u - P.L y u)| := by congr 1; ring
    _ ≤ ‖p‖ * (Kf * ‖x - y‖) + KL * ‖x - y‖ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

/-- If `f(·, u)` and `L(·, u)` are `K_f`- and `K_L`-Lipschitz for every `u ∈ U`, then
`|H(x, p) - H(y, p)| ≤ (K_f ‖p‖ + K_L) ‖x - y‖`. -/
theorem abs_hamiltonian_sub_hamiltonian_le (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |P.hamiltonian x p - P.hamiltonian y p| ≤ (Kf * ‖p‖ + KL) * ‖x - y‖ :=
  Real.abs_sSup_image_sub_sSup_image_le (by positivity)
    (fun _ hu ↦ by linarith [(abs_le.1 (abs_apply_f_add_L_sub_le hKf hKL p hu x y)).1])
    fun _ hu ↦ by linarith [(abs_le.1 (abs_apply_f_add_L_sub_le hKf hKL p hu x y)).2]

/-- If `f(·, u)` and `L(·, u)` are `K_f`- and `K_L`-Lipschitz for every `u ∈ U`, then
`|H(x, p) - H(y, p)| ≤ max(K_f, K_L) ‖x - y‖ (1 + ‖p‖)`. -/
theorem abs_hamiltonian_sub_hamiltonian_le_max_mul
    (hKf : ∀ u ∈ P.U, LipschitzWith Kf (fun x ↦ P.f x u))
    (hKL : ∀ u ∈ P.U, LipschitzWith KL (fun x ↦ P.L x u)) (p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |P.hamiltonian x p - P.hamiltonian y p| ≤ max (Kf : ℝ) KL * ‖x - y‖ * (1 + ‖p‖) :=
  calc _ ≤ (Kf * ‖p‖ + KL) * ‖x - y‖ := abs_hamiltonian_sub_hamiltonian_le hKf hKL p x y
    _ ≤ (max (Kf : ℝ) KL * ‖p‖ + max (Kf : ℝ) KL) * ‖x - y‖ := by
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

end TauCeti.ControlProblem

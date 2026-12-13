/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic

/-!
# Checks: the VMO `W^{2,p}` estimates for constant coefficients

The interior and whole-space Calderón–Zygmund estimates for coefficients of vanishing mean
oscillation (`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le` and
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`) hold on balls
of radius `R`, respectively with the lower-order term `r₀⁻² ‖u‖`, as soon as the VMO modulus of the
coefficients at the scale `16 R`, respectively `16 r₀`, is below a threshold `δ` that depends only
on `n`, `p`, `λ` and `Λ`. In the representation-formula proof of Chiarenza, Frasca and Longo, the
VMO hypothesis controls the commutator of the coefficients with the Riesz transforms; in the proof
used here it controls the mean deviation of the coefficients from their averages on balls. Both
vanish for constant coefficients, in particular for `a = I`, where the equation is `Δu = f`. These
checks confirm that the estimates then reduce to the constant-coefficient ones, with the small
radius `r₀` arbitrary.

* A constant coefficient field has VMO modulus `0` at every scale (`TauCeti.vmoModulus_const`), so
  it is below every threshold.
* **The interior estimate at every radius.** For constant `A`, uniformly elliptic with constants
  `λ, Λ`, every ball `B(x₀, 2 r) ⊆ Ω` of any radius `r > 0` and every `u ∈ W^{2,p}(Ω)` with
  `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` on `B(x₀, 2 r)`,
  `‖D²u‖_{Lᵖ(B_r)} ≤ C (‖f‖_{Lᵖ(B_{2r})} + r⁻² ‖u‖_{Lᵖ(B_{2r})})`,
  with `C` depending only on `n`, `p`, `λ` and `Λ`. For a general coefficient field of vanishing
  mean oscillation this needs `r ≤ r₀`
  (`TauCeti.PDE.exists_lpNorm_iteratedGradient_ball_le_of_memVMO`).
* **The whole-space estimate at every radius.** For the same `A`, every `r₀ > 0` and every
  `u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f`, `‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} + r₀⁻² ‖u‖_{Lᵖ})`.
* **The constant-coefficient estimate.** Since `C` does not depend on `r₀`, letting `r₀ → ∞`
  removes the lower-order term: `‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`. This is the scale-invariant
  constant-coefficient estimate, proved independently through the singular-integral estimate for
  the Hessian in `TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq` (with the
  sharper dependence `C / λ` on the coefficients). A constant `C` depending on `r₀`, or a
  lower-order term not scaling like `r₀⁻²`, would fail this check.
* **The Laplacian.** For `a = I`, uniformly elliptic with `λ = Λ = 1`, the equation is
  `∑ᵢ ∂ᵢ∂ᵢu = f`, and the estimate is the Calderón–Zygmund estimate `‖D²u‖_{Lᵖ} ≤ C ‖Δu‖_{Lᵖ}`
  (`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq`).

## References

* F. Chiarenza, M. Frasca, P. Longo, *Interior `W^{2,p}` estimates for non divergence elliptic
  equations with discontinuous coefficients*, Ricerche Mat. 40 (1991), 149–168.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.9 (the constant-coefficient estimate).
-/

namespace TauCeti.Examples.ConstantCoefficientVMO

open MeasureTheory TopologicalSpace Metric Set Filter PDE
open scoped ENNReal NNReal InnerProductSpace Topology

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The VMO modulus of a constant field -/

/-- A constant coefficient field has VMO modulus `0` at every scale. -/
example (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ) :
    vmoModulus (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      volume r = 0 :=
  vmoModulus_const _ r

/-! ### The interior estimate at every radius -/

/-- **The interior VMO estimate for constant coefficients, on balls of every radius.** The VMO
threshold holds at every scale, so the estimate needs no small radius `r₀`:
`‖D²u‖_{Lᵖ(B_r)} ≤ C (‖f‖_{Lᵖ(B_{2r})} + r⁻² ‖u‖_{Lᵖ(B_{2r})})` for every `r > 0`. -/
example (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => A) lam Lam →
      ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 < r →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ (2 * r) ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ (2 * r))),
          ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (lpNorm f p (volume.restrict (ball x₀ (2 * r))) +
            (r ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ (2 * r)))) := by
  obtain ⟨C, δ, -, h⟩ :=
    exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨4 * C, fun {A} hell {x₀ r} hr {Omega} hR u f heq => ?_⟩
  -- The threshold `η_A(16 · 2r) ≤ δ` holds because the VMO modulus of `A` vanishes.
  have hmain := h (a := fun _ => A) (locallyIntegrable_const _) (hell.mono_set (subset_univ _))
    (by simp) hR u f heq (show r < 2 * r by linarith)
  rw [show 2 * r - r = r by ring] at hmain
  have hU := lpNorm_nonneg (f := Wkp.value 2 u) (p := p)
    (μ := volume.restrict (ball x₀ (2 * r)))
  -- Divide the estimate at the radii `r < 2 r` by `r²`.
  calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r))
      = (r ^ 2)⁻¹ * (r ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict (ball x₀ r))) := by
        field_simp
    _ ≤ (r ^ 2)⁻¹ * (C * ((2 * r) ^ 2 * lpNorm f p (volume.restrict (ball x₀ (2 * r))) +
          lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ (2 * r))))) := by gcongr
    _ = C * (4 * lpNorm f p (volume.restrict (ball x₀ (2 * r))) +
          (r ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ (2 * r)))) := by
        field_simp
        ring
    _ ≤ (4 * C : ℝ≥0) * (lpNorm f p (volume.restrict (ball x₀ (2 * r))) +
          (r ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ (2 * r)))) := by
        push_cast
        have hC := C.coe_nonneg
        have hrU : 0 ≤ (r ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
            (volume.restrict (ball x₀ (2 * r))) := by positivity
        nlinarith

/-! ### The whole-space estimate at every radius, and its limit -/

/-- **The whole-space VMO estimate for constant coefficients, at every radius.** The estimate
`‖D²u‖_{Lᵖ} ≤ C (‖f‖_{Lᵖ} + r₀⁻² ‖u‖_{Lᵖ})` holds for every `r₀ > 0`, with one constant `C`. -/
example (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => A) lam Lam →
      ∀ {r₀ : ℝ}, 0 < r₀ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, -, h⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  exact ⟨C, fun {A} hell {r₀} hr₀ u f heq =>
    h (a := fun _ => A) (locallyIntegrable_const _) hell hr₀ (by simp) u f heq⟩

/-- **The constant-coefficient estimate as the limit `r₀ → ∞`.** The constant of the whole-space
VMO estimate does not depend on `r₀`, so for constant coefficients the term `r₀⁻² ‖u‖_{Lᵖ}` can be
sent to zero, leaving the scale-invariant estimate `‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`, with `C` depending
only on `n`, `p`, `λ` and `Λ`. -/
example (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => A) lam Lam →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, δ, -, h⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {A} hell u f heq => ?_⟩
  have hlim : Tendsto (fun r₀ : ℝ => (C : ℝ) * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖)) atTop
      (𝓝 (C * ‖f‖)) := by
    have h0 : Tendsto (fun r₀ : ℝ => (r₀ ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add (h0.mul_const ‖Wkp.value 2 u‖))
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun r₀ hr₀ =>
    h (a := fun _ => A) (locallyIntegrable_const _) hell hr₀ (by simp) u f heq)

/-! ### The Laplacian -/

/-- **`a = I`.** The identity coefficient field is uniformly elliptic with `λ = Λ = 1`, and
contracting an array `tᵢⱼ`, such as the Hessian `⟪D²u eᵢ, eⱼ⟫`, with it keeps the diagonal, so
its equation is `∑ᵢ ∂ᵢ∂ᵢu = Δu = f`. The checks above therefore give, for `a = I`, the interior
estimate on balls of every radius and, in the limit `r₀ → ∞`, the Calderón–Zygmund estimate
`‖D²u‖_{Lᵖ} ≤ C ‖Δu‖_{Lᵖ}`. -/
example (t : Fin (n + 1) → Fin (n + 1) → ℝ) :
    UniformlyEllipticOn univ
        (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
        1 1 ∧
      ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j * t i j = ∑ i, t i i :=
  ⟨uniformlyEllipticOn_const_one_one univ, by simp [Matrix.one_apply]⟩

end TauCeti.Examples.ConstantCoefficientVMO

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Operator
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski.Boost
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski.Orthochronous

/-!
# Lorentz invariance of the wave operator

The wave operator `P = ∂ₜ² - Δ` on Minkowski space `ℝ × E` commutes with the linear isometries of
the Minkowski form `-t² + ‖x‖²`, the Lorentz transformations: for such an isometry `g` and a
function `φ` on `ℝ × E` of class `C²` at `g p`,

`P(φ ∘ g)(p) = (Pφ)(g p)`.

The reason is that `Pφ(p)` is the negative of the trace of the second derivative `∂²φ(p)` against
the Minkowski form: in an orthonormal frame `e₀ = (1, 0)`, `fᵢ = (0, bᵢ)` it is
`∂²φ(p)(e₀, e₀) - ∑ᵢ ∂²φ(p)(fᵢ, fᵢ)` (`TauCeti.dAlembertian_eq_sub_sum`), while the trace is
`-∂²φ(p)(e₀, e₀) + ∑ᵢ ∂²φ(p)(fᵢ, fᵢ)`. Moreover `∂²(φ ∘ g)(p)(v, w) = ∂²φ(g p)(g v, g w)` since
`g` is linear, and an isometry preserves the trace
(`TauCeti.apply_sub_sum_apply_map_of_mem_isometryGroup`).

Since the lower-order terms of a semilinear wave equation `Pu = G(u)` act pointwise, composing a
solution with a Lorentz transformation gives a solution: if `u` is `C²` near every point of a set
`Ω ⊆ ℝ × E` and solves `Pu = G(u)` on `Ω`, then `u ∘ g` solves it on `g⁻¹(Ω)`. With
`G(z) = -m²z - μ|z|^{p-1}z` this is the Lorentz invariance of the semilinear wave and Klein–Gordon
equations `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0`, for every mass `m` and power `p`. The equation is
needed on all of `Ω`, including at negative times: a Lorentz boost mixes past and future, so a
function solving the equation only for `t ≥ 0` need not have a boost solving it there.

The Lorentz boosts are `TauCeti.minkowskiBoost σ ξ`, for timelike `(σ, ξ)`, `‖ξ‖ < |σ|`; for
`‖v‖ < 1` the boost `TauCeti.minkowskiBoost 1 v` carries the time axis onto the worldline
`x = v t` of velocity `v`.

## Main results

* `TauCeti.waveOp_curry_comp_of_mem_isometryGroup`: `P(φ ∘ g)(p) = (Pφ)(g p)` for an isometry `g`
  of the Minkowski form and `φ` of class `C²` at `g p`.
* `TauCeti.waveOp_curry_comp_minkowskiBoost`: the same for a Lorentz boost.
* `TauCeti.eqOn_waveOp_curry_comp_of_mem_isometryGroup`: composing a solution of `Pu = G(u)` on
  `Ω` with an isometry `g` of the Minkowski form gives a solution on `g⁻¹(Ω)`.
* `TauCeti.eqOn_waveOp_curry_comp_minkowskiBoost`: the boost of a solution of `Pu = G(u)` on `Ω`
  solves `Pu = G(u)` on the preimage of `Ω`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Exercise 2.6 and (3.13): the Lorentz invariance of the
  linear and nonlinear wave and Klein–Gordon equations.
* J. Shatah and M. Struwe, *Geometric Wave Equations*, Courant Lecture Notes in Mathematics 2,
  AMS, 1998, §5.2–§5.3: the symmetries of the semilinear wave equation.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Lorentz invariance of the wave operator.** For a linear isometry `g` of the Minkowski form
`-t² + ‖x‖²` on `ℝ × E` and a function `φ` on `ℝ × E` of class `C²` at `g p`, the wave operator
`P = ∂ₜ² - Δ` satisfies `P(φ ∘ g)(p) = (Pφ)(g p)`. -/
theorem waveOp_curry_comp_of_mem_isometryGroup (g : (minkowskiForm E).isometryGroup)
    {φ : ℝ × E → F} {p : ℝ × E} (hφ : ContDiffAt ℝ 2 φ ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) p)) :
    waveOp (Function.curry (φ ∘ (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E))) p.1 p.2 =
      waveOp (Function.curry φ) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) p).1
        ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) p).2 := by
  set L : (ℝ × E) ≃L[ℝ] ℝ × E := (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E).toContinuousLinearEquiv
  have hL : ⇑L = ⇑(g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) := LinearEquiv.coe_toContinuousLinearEquiv' _
  rw [← hL] at hφ ⊢
  let b := stdOrthonormalBasis ℝ E
  rw [← dAlembertian_apply, ← dAlembertian_apply,
    dAlembertian_eq_sub_sum b (hφ.comp p L.contDiff.contDiffAt), dAlembertian_eq_sub_sum b hφ]
  simp only [L.fderiv_fderiv_comp_right_apply_apply]
  rw [hL]
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
    apply_sub_sum_apply_map_of_mem_isometryGroup g b
      (fderiv ℝ (fderiv ℝ φ) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) p)).toLinearMap₁₂

/-- **Lorentz invariance of the wave operator under boosts.** For timelike `(σ, ξ)`, `‖ξ‖ < |σ|`,
and a function `φ` on `ℝ × E` of class `C²` at `Λ p`, where `Λ = TauCeti.minkowskiBoost σ ξ` is
the Lorentz boost carrying `(√(σ² - ‖ξ‖²), 0)` to `(σ, ξ)`, the wave operator `P = ∂ₜ² - Δ`
satisfies `P(φ ∘ Λ)(p) = (Pφ)(Λ p)`. For `‖v‖ < 1`, `TauCeti.minkowskiBoost 1 v` is the boost of
velocity `v`. -/
theorem waveOp_curry_comp_minkowskiBoost {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < |σ|) {φ : ℝ × E → F}
    {p : ℝ × E} (hφ : ContDiffAt ℝ 2 φ (minkowskiBoost σ ξ p)) :
    waveOp (Function.curry (φ ∘ minkowskiBoost σ ξ)) p.1 p.2 =
      waveOp (Function.curry φ) (minkowskiBoost σ ξ p).1 (minkowskiBoost σ ξ p).2 := by
  set g := (isIsometry_minkowskiBoost hσ).toIsometryGroup
    (LinearMap.separatingLeft_iff_ker_eq_bot.2 ker_minkowskiForm)
  have hg : ⇑(g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) = ⇑(minkowskiBoost σ ξ) :=
    funext (TauCeti.BilinForm.IsIsometry.toIsometryGroup_apply _ _)
  rw [← hg] at hφ ⊢
  exact waveOp_curry_comp_of_mem_isometryGroup g hφ

/-- **Lorentz invariance of semilinear wave equations.** Let `G : F → F`, and let `u` be of class
`C²` at every point of a set `Ω ⊆ ℝ × E` and solve `Pu = G(u)` on `Ω`, where `P = ∂ₜ² - Δ`. For a
linear isometry `g` of the Minkowski form `-t² + ‖x‖²`, `u ∘ g` solves `P(u ∘ g) = G(u ∘ g)` on
`g⁻¹(Ω)`. With `G(z) = -m²z - μ|z|^{p-1}z` this is the Lorentz invariance of
`∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0`. -/
theorem eqOn_waveOp_curry_comp_of_mem_isometryGroup (g : (minkowskiForm E).isometryGroup)
    {u : ℝ × E → F} {G : F → F} {Ω : Set (ℝ × E)} (hu : ∀ q ∈ Ω, ContDiffAt ℝ 2 u q)
    (h : EqOn (fun q ↦ waveOp (Function.curry u) q.1 q.2) (G ∘ u) Ω) :
    EqOn (fun p ↦ waveOp (Function.curry (u ∘ (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E))) p.1 p.2)
      (G ∘ u ∘ (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E)) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) ⁻¹' Ω) := fun _ hp ↦
  (waveOp_curry_comp_of_mem_isometryGroup g (hu _ hp)).trans (h hp)

/-- **Lorentz invariance of semilinear wave equations under boosts.** Let `G : F → F`, and let `u`
be of class `C²` at every point of a set `Ω ⊆ ℝ × E` and solve `Pu = G(u)` on `Ω`, where
`P = ∂ₜ² - Δ`. For timelike `(σ, ξ)`, `‖ξ‖ < |σ|`, the boost `u ∘ Λ`,
`Λ = TauCeti.minkowskiBoost σ ξ`, solves `P(u ∘ Λ) = G(u ∘ Λ)` on `Λ⁻¹(Ω)`. This is the special
case of `TauCeti.eqOn_waveOp_curry_comp_of_mem_isometryGroup` for a boost. -/
theorem eqOn_waveOp_curry_comp_minkowskiBoost {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < |σ|)
    {u : ℝ × E → F} {G : F → F} {Ω : Set (ℝ × E)} (hu : ∀ q ∈ Ω, ContDiffAt ℝ 2 u q)
    (h : EqOn (fun q ↦ waveOp (Function.curry u) q.1 q.2) (G ∘ u) Ω) :
    EqOn (fun p ↦ waveOp (Function.curry (u ∘ minkowskiBoost σ ξ)) p.1 p.2)
      (G ∘ u ∘ minkowskiBoost σ ξ) (minkowskiBoost σ ξ ⁻¹' Ω) := fun _ hp ↦
  (waveOp_curry_comp_minkowskiBoost hσ (hu _ hp)).trans (h hp)

end TauCeti

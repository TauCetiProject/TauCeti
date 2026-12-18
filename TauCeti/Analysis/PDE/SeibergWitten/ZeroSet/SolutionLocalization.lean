/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.FlatChart
public import TauCeti.Analysis.PDE.SeibergWitten.NormSqGradient
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DarbouxChart
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.SpinorDecay
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Zero localization and decay for solutions of the large-parameter equations in a flat chart

Taubes's zero localization
(`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`) and his off-zero
bound (`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`) are proved in
a flat chart `V` for a family of fields `(b i, α i 0 u₀ + α i 1 u₁)` solving the large-parameter
equations, but they also take as hypotheses three pointwise inequalities for the canonical-line
coefficient `α = α i 0`, stated with auxiliary functions `da`, `db` and `q`: the projected
Weitzenböck inequality for `|α|²`, the gradient inequality for `|α|²` against `∂bar_a α`, and a
bound on `∂bar_a α`. This file derives all three from the equations when `u₀` is a unit spinor of
the canonical line and `u₁` a unit spinor of the complementary line, with
`da = (∑ₖ |∇_{eₖ} α|²)^(1/2)`, `db = (∑ₖ |∇_{eₖ} β|²)^(1/2)` for `β = α i 1`, and
`q = (∑ₖ |∂bar_a α (eₖ)|²)^(1/2)`.

* **The Weitzenböck inequality.** The field `χ = α u₀ + β u₁` has the components `P_α χ = α u₀`
  and `P_β χ = β u₁`, and the Dirac and curvature equations give Taubes's projected inequality
  for `|P_α χ|²` (`TauCeti.SeibergWitten.abs_neg_laplacian_norm_sq_div_two_add_le_canonical`),
  which in the coefficients reads

  `|-Δ |α|² / 2 + ∑ₖ |∇_{eₖ} α|² + (r / 4) (|α|² + |β|² - 1) |α|²|`
  `  ≤ (√2 / 2) |η| |α| (|α| + |β|)`

  (`TauCeti.SeibergWitten.`
  `abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero`).
* **The gradient inequality** needs no equation
  (`TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`).
* **The bound on `∂bar_a α`.** Clifford multiplication on the canonical line sees only the
  antilinear part of `∇_a α`, so the Dirac equation `D (α u₀) = -D (β u₁)` gives
  `|∂bar_a α| ≤ (∑ₖ |∇_{eₖ} β|²)^(1/2)`
  (`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero`, with `u₀` constant).
  Hence `q² ≤ 4 ∑ₖ |∇_{eₖ} β|²`
  (`TauCeti.SeibergWitten.sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero`), and Taubes's
  coarse gradient bound `|∇_a α|² + r |∇β|² ≤ C r max (1 - |α|²) 0 + C` makes `q² ≤ 8 C` once
  `r ≥ 1`.

With these, Taubes's zero localization holds for every family of solutions of the large-parameter
equations with bounded forcing, bounds in every order on the fields blown up about every centre,
Taubes's coarse bounds and his quadratic bound on the defect energy of balls, with constants
uniform over the family (`TauCeti.SeibergWitten.`
`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero`), and so
does his off-zero bound (`TauCeti.SeibergWitten.`
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_cliffordProjection_eq_zero`). The
members of the family with `r i < 1` play no role, since the conclusions concern large `r i` only.

**The quadratic bound on the defect energy.** That bound is itself a consequence of the curvature
equation. The curvature `F = -d b` of a solution is a closed two-form solving
`F + ⋆F = (r / 4) ω - q(√r (α u₀ + β u₁)) - η`, and the flat chart is a Darboux chart whose
unitary coframe is the identity, so Taubes's monotonicity inequality integrates to the quadratic
bound (`TauCeti.SeibergWitten.exists_forall_measure_closedBall_le_of_frame`). It needs
Taubes's coarse bound `|F⁻| ≤ (r / (4 √2)) (1 + C / √r) max (1 - |α|²) 0 + C` on the anti-self-dual
part of the curvature, and a bound `M` on the defect energy of the balls of radius `σ₀`, the local
form of his `L¹` bound `r ∫ |1 - |χ|²| ≤ C`. With these, `E_(r i)(B_σ(x)) ≤ C' σ²` for
`c₀ / √(r i) ≤ σ ≤ σ₀`, uniformly over the family
(`TauCeti.SeibergWitten.exists_forall_defectMeasure_closedBall_le_of_cliffordProjection_eq_zero`),
and the zero localization and the off-zero bound hold with the quadratic bound replaced by these
two hypotheses
(`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_defectMeasure_le`,
`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le`).

**Decay away from the zeros.** Substituting the off-zero bound
`max (1 - |α|²) 0 ≤ D / r + D exp (-c R / h)` into Taubes's coarse bounds gives the remaining
estimates of his Proposition 4.4 for the same families, with constants uniform over the family:
at distance at least `R ≥ 2 h` from the zeros of `α`,

* `|β|² ≤ D' / r² + (D' / r) exp (-c R / h)`
  (`TauCeti.SeibergWitten.exists_forall_norm_sq_le_div_sq_add_div_mul_exp_of_defectMeasure_le`);
* `∑ₖ |∇_{eₖ} α|² + r ∑ₖ |∇_{eₖ} β|² ≤ D' + D' r exp (-c R / h)`
  (`TauCeti.SeibergWitten.`
  `exists_forall_sum_norm_covariantDeriv_sq_add_mul_le_add_mul_mul_exp_of_defectMeasure_le`);
* `|F| ≤ D' + D' r exp (-c R / h)` for the curvature `F = -d b`
  (`TauCeti.SeibergWitten.exists_forall_norm_le_add_mul_mul_exp_of_defectMeasure_le`), since the
  curvature equation and the coarse anti-self-dual bound bound `|F|` by the defect density
  `(r / 4) |1 - |α|² - |β|²|` up to a constant
  (`TauCeti.SeibergWitten.norm_le_of_add_hodgeStar_eq_of_norm_smul_sub_hodgeStar_le`).

**Comparison with the canonical connection.** Away from its zeros, `α` defines the canonical
connection, with connection form `b - τ`, where `τ = Im (α⁻¹ dα) + b` is the covariant phase form
(`TauCeti.SeibergWitten.covariantPhaseForm`): it makes `α / |α|` parallel and is flat
(`TauCeti.SeibergWitten.extDeriv_sub_covariantPhaseForm`). Since `|τ| ≤ |∇_a α| / |α|`
(`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_norm_covariantDeriv_div`) and the zero
localization at the threshold `1 / 2` gives `|α|² > 1 / 2` at distance at least `K h` from the
zeros, the decay of the covariant derivatives and of the curvature compares the connection with
the canonical one: at distance at least `R ≥ K' h` from the zeros,

* `|τ| ≤ D' + D' r exp (-c R / h)`
  (`TauCeti.SeibergWitten.`
  `exists_forall_norm_covariantPhaseForm_le_add_mul_mul_exp_of_defectMeasure_le`);
* `|τ| + |F_b - F_(b - τ)| ≤ D' + D' r exp (-c R / h)`
  (`TauCeti.SeibergWitten.`
  `exists_forall_norm_covariantPhaseForm_add_norm_sub_le_add_mul_mul_exp_of_defectMeasure_le`).

This is Taubes's comparison of the connection with the canonical connection of `α`, in a flat
chart, with the floor of the coarse bounds in place of his floor `C / r`.

With `h = (2 r)^(-1/2)` the rate `exp (-c R / h)` is `exp (-c √(2 r) R)`. The floors `D' / r²`
and `D'` are those of the coarse bounds; sharper floors are not proved here. The estimates for
functions standing for `|α|`, `|β|`, `|∇_a α|`, `|∇β|`, with the equations as hypotheses, are in
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.SpinorDecay`.

## Main results

* `TauCeti.SeibergWitten.abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero`:
  Taubes's projected Weitzenböck inequality for the canonical-line coefficient.
* `TauCeti.SeibergWitten.sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero`: the bound
  on `∂bar_a α` by the covariant derivative of the complementary coefficient.
* `TauCeti.SeibergWitten.`
  `exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero`:
  Taubes's zero localization at every threshold `σ < 1`, uniformly over a family of solutions.
* `TauCeti.SeibergWitten.`
  `exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_cliffordProjection_eq_zero`:
  Taubes's off-zero bound, uniformly over a family of solutions.
* `TauCeti.SeibergWitten.exists_forall_defectMeasure_closedBall_le_of_cliffordProjection_eq_zero`:
  Taubes's quadratic bound on the defect energy of balls, uniformly over a family of solutions.
* `TauCeti.SeibergWitten.`
  `exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_defectMeasure_le`: the zero
  localization from the coarse bounds and a local bound on the defect energy.
* `TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le`:
  the off-zero bound from the coarse bounds and a local bound on the defect energy.
* `TauCeti.SeibergWitten.exists_forall_norm_sq_le_div_sq_add_div_mul_exp_of_defectMeasure_le`,
  `TauCeti.SeibergWitten.`
  `exists_forall_sum_norm_covariantDeriv_sq_add_mul_le_add_mul_mul_exp_of_defectMeasure_le` and
  `TauCeti.SeibergWitten.exists_forall_norm_le_add_mul_mul_exp_of_defectMeasure_le`: the decay of
  `β`, of the covariant derivatives and of the curvature away from the zeros.
* `TauCeti.SeibergWitten.`
  `exists_forall_norm_covariantPhaseForm_add_norm_sub_le_add_mul_mul_exp_of_defectMeasure_le`:
  the comparison of the connection with the canonical connection of `α` away from the zeros.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 2–4 (Propositions 3.1–3.2 for the quadratic
  bound on the defect energy, Proposition 4.4 for the decay away from the zeros).
-/

public section

open CliffordAlgebra Filter InnerProductSpace Laplacian Metric Module MeasureTheory Set
open scoped Gradient Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalSolutionLocalization : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {w : Fin 2 → positiveHalfSpinors o ρ}
  (hw : cliffordProjection o ρ J.kahlerForm (w 0) = w 0) (hw₁ : ‖w 0‖ = 1)
  (hw' : cliffordProjection o ρ J.kahlerForm (w 1) = 0) (hw₁' : ‖w 1‖ = 1)

/-! ### The pointwise inequalities -/

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' in
/-- **Taubes's projected Weitzenböck inequality for the canonical-line coefficient.** Let `e` be a
positively oriented unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `u₀ = w 0` and
`u₁ = w 1` be unit spinors of the canonical line and of its complement. If `(b, α 0 u₀ + α 1 u₁)`
solves the Dirac equation near `x` and the large-parameter curvature equation with symplectic form
`J.kahlerForm` and forcing `η` at `x`, at a parameter `r ≥ 0`, then at `x`

`|-Δ |α 0|² / 2 + ∑ₖ |∇_{eₖ} α 0|² + (r / 4) (|α 0|² + |α 1|² - 1) |α 0|²|
  ≤ (√2 / 2) |η| |α 0| (|α 0| + |α 1|)`. -/
theorem abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ} {x : V} {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hα : ∀ j, ContDiffAt ℝ 2 (α j) x) (hb : DifferentiableAt ℝ b x) (hr : 0 ≤ r)
    (hD : ∀ᶠ y in 𝓝 x,
      ∑ k, ∑ j, covariantDeriv b (α j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
        (((√r : ℝ) : ℂ) • ∑ j, α j x • w j) : ⋀[ℝ]^2 V) - η) :
    |-Δ (fun y ↦ ‖α 0 y‖ ^ 2) x / 2 + ∑ k, ‖covariantDeriv b (α 0) x (e k)‖ ^ 2 +
        r / 4 * (‖α 0 x‖ ^ 2 + ‖α 1 x‖ ^ 2 - 1) * ‖α 0 x‖ ^ 2| ≤
      √2 / 2 * ‖η‖ * ‖α 0 x‖ * (‖α 0 x‖ + ‖α 1 x‖) := by
  set χ : V → positiveHalfSpinors o ρ := fun y ↦ ∑ j, α j y • w j with hχ_def
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  have hω₂ : ‖J.kahlerForm‖ ^ 2 = 2 := AlmostComplexStructure.norm_kahlerForm_sq_eq_two
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)
  -- The two components of `χ` are `α 0 u₀` and `α 1 u₁`.
  have hPα (y : V) : cliffordProjection o ρ J.kahlerForm (χ y) = α 0 y • w 0 := by
    simp [hχ_def, Fin.sum_univ_two, hw, hw']
  have hPβ (y : V) : cliffordProjection o ρ (-J.kahlerForm) (χ y) = α 1 y • w 1 := by
    rw [cliffordProjection_neg_apply, hPα]
    simp [hχ_def, Fin.sum_univ_two]
  have hχ : ContDiffAt ℝ 2 χ x := ContDiffAt.sum fun j _ ↦ (hα j).smul contDiffAt_const
  -- The coefficients are differentiable near `x`, where the Dirac equation holds.
  have hαx : ∀ᶠ y in 𝓝 x, ∀ j, DifferentiableAt ℝ (α j) y := Filter.eventually_all.2 fun j ↦
    ((hα j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hD' : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0 :=
    (hD.and hαx).mono fun y hy ↦ by
      simpa [hχ_def] using (flatDirac_sum_smul_const ρ hy.2 (fun j ↦ (w j : W)) e).trans hy.1
  have hF' : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
      o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • J.kahlerForm - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η := by
    rw [hF, quadraticTwoForm_smul, Submodule.coe_smul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hr]
  have H := abs_neg_laplacian_norm_sq_div_two_add_le_canonical o hQ hkl hρ h₂ hω hω₂ hχ hb hD'
    hF' e
  have hnorm₀ (y : V) : ‖cliffordProjection o ρ J.kahlerForm (χ y)‖ = ‖α 0 y‖ := by
    rw [hPα, norm_smul, hw₁, mul_one]
  have hnorm₁ : ‖cliffordProjection o ρ (-J.kahlerForm) (χ x)‖ = ‖α 1 x‖ := by
    rw [hPβ, norm_smul, hw₁', mul_one]
  have hcov (k : Fin 4) : ‖covariantDeriv b (fun y ↦ cliffordProjection o ρ J.kahlerForm (χ y)) x
      (e k)‖ = ‖covariantDeriv b (α 0) x (e k)‖ := by
    simp_rw [hPα]
    rw [covariantDeriv_smul_const ((hα 0).differentiableAt (by norm_num)),
      norm_smul, hw₁, mul_one]
  simp_rw [hnorm₀, hnorm₁, hcov] at H
  exact H

include h₀ h₂₃ hQ hρ hw hw₁ hw₁' in
/-- **The Dirac equation bounds `∂bar_a α` by the covariant derivative of the complementary
coefficient.** Let `e` be a unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `u₀ = w 0`
be a unit spinor of the canonical line and `u₁ = w 1` a unit spinor. If `(b, α 0 u₀ + α 1 u₁)`
solves the Dirac equation at `x`, written in the frame, then the `J`-antilinear part of
`∇_a (α 0)` satisfies `∑ₖ |∂bar_a (α 0) (eₖ)|² ≤ 4 ∑ₖ |∇_{eₖ} (α 1)|²` at `x`. -/
theorem sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ} {x : V}
    (hD : ∑ k, ∑ j, covariantDeriv b (α j) x (e k) • ρ (ι Q (e k)) (w j : W) = 0) :
    ∑ k, ‖covariantDBar J b (α 0) x (e k)‖ ^ 2 ≤
      4 * ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 := by
  set L := covariantDeriv b (α 0) x
  set S := ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2
  have hdirac : ∑ k, ρ (ι Q (e k)) (L (e k) • ((w 0 : positiveHalfSpinors o ρ) : W) +
      ((0 : ℂ) • ((0 : V → positiveHalfSpinors o ρ) (e k) : W) +
        covariantDeriv b (α 1) x (e k) • (w 1 : W))) = 0 := by
    simp only [Fin.sum_univ_two] at hD
    simp only [zero_smul, zero_add, map_add, map_smul]
    exact hD
  -- The Dirac equation `∑ₖ c(eₖ) (∇_{eₖ} (α 0) u₀ + ∇_{eₖ} (α 1) u₁) = 0` bounds the antilinear
  -- part of `∇_a (α 0)` by `(∑ₖ |∇_{eₖ} (α 1) u₁|²)^(1/2)`, with no derivative of `u₀`.
  have H := norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero hQ h₀ h₂₃
    (g₁ := (InnerProductSpace.toDual ℝ V).symm (Complex.reCLM.comp L))
    (p := (InnerProductSpace.toDual ℝ V).symm (Complex.imCLM.comp L))
    (fun v ↦ by rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply])
    (fun v ↦ by rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      Complex.imCLM_apply])
    hρ hw (by rw [Submodule.norm_coe, hw₁]) (θ := 0) (by simp)
    (by simp [twoVectorAlternatingSum_def]) (u := 0) (by simp) (by simp)
    (covariantDBar_apply J b (α 0) x) 0 hdirac
  have hy (k : Fin 4) : ‖covariantDeriv b (α 1) x (e k) • (w 1 : W)‖ =
      ‖covariantDeriv b (α 1) x (e k)‖ := by
    rw [norm_smul, Submodule.norm_coe, hw₁', mul_one]
  simp_rw [hy] at H
  have hS : 0 ≤ S := by positivity
  calc ∑ k, ‖covariantDBar J b (α 0) x (e k)‖ ^ 2
      ≤ ∑ _k : Fin 4, ‖covariantDBar J b (α 0) x‖ ^ 2 := by
        gcongr with k
        simpa [e.orthonormal.1 k] using (covariantDBar J b (α 0) x).le_opNorm (e k)
    _ = 4 * ‖covariantDBar J b (α 0) x‖ ^ 2 := by simp
    _ ≤ 4 * S := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans (Real.sq_sqrt hS).le

include h₀ h₂₃ hQ hρ hw hw₁ hw₁' in
/-- With Taubes's coarse gradient bound
`∑ₖ |∇_{eₖ} (α 0)|² + r ∑ₖ |∇_{eₖ} (α 1)|² ≤ C r max (1 - |α 0|²) 0 + C` at a parameter
`r ≥ 1`, the Dirac equation gives `∑ₖ |∂bar_a (α 0) (eₖ)|² ≤ 8 C`. -/
private theorem sum_norm_covariantDBar_sq_le_eight_mul
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ} {x : V} {r C : ℝ} (hr : 1 ≤ r)
    (hD : ∑ k, ∑ j, covariantDeriv b (α j) x (e k) • ρ (ι Q (e k)) (w j : W) = 0)
    (hgrad : ∑ k, ‖covariantDeriv b (α 0) x (e k)‖ ^ 2 +
        r * ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 ≤ C * r * max (1 - ‖α 0 x‖ ^ 2) 0 + C) :
    ∑ k, ‖covariantDBar J b (α 0) x (e k)‖ ^ 2 ≤ 8 * C := by
  have H := sum_norm_covariantDBar_sq_le_of_sum_smul_ι_apply_eq_zero h₀ h₂₃ hQ hρ hw hw₁ hw₁' hD
  have hmax : max (1 - ‖α 0 x‖ ^ 2) 0 ≤ 1 :=
    max_le (by linarith [sq_nonneg ‖α 0 x‖]) zero_le_one
  have hwp : 0 ≤ max (1 - ‖α 0 x‖ ^ 2) 0 := le_max_right _ _
  have hS₀ : 0 ≤ ∑ k, ‖covariantDeriv b (α 0) x (e k)‖ ^ 2 := by positivity
  have hS₁ : 0 ≤ ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 := by positivity
  -- The coarse gradient bound forces `C ≥ 0`, and then `∑ₖ |∇_{eₖ} (α 1)|² ≤ 2 C`.
  have hC : 0 ≤ C := by
    have hpos : 0 < r * max (1 - ‖α 0 x‖ ^ 2) 0 + 1 := by nlinarith
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [mul_nonneg (zero_le_one.trans hr) hS₁]
  have hdb : r * ∑ k, ‖covariantDeriv b (α 1) x (e k)‖ ^ 2 ≤ r * (2 * C) := by
    have hCr : 0 ≤ C * r := mul_nonneg hC (zero_le_one.trans hr)
    linarith [mul_le_mul_of_nonneg_left hmax hCr, mul_le_mul_of_nonneg_left hr hC]
  have := le_of_mul_le_mul_left hdb (zero_lt_one.trans_le hr)
  linarith

/-! ### Uniform localization for families of solutions -/

section Uniform

variable [MeasurableSpace V] {μ : Measure V} {I : Type*}
  {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : I → Fin 2 → V → ℂ}
  {η : I → V → ⋀[ℝ]^2 V} {C c₀ σ₀ : ℝ}
  (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2)
  (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (α i j))
  (hD : ∀ i y, ∑ k, ∑ j, covariantDeriv (b i) (α i j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
  (hF : ∀ i y,
    (alternatingFormEquiv V 2).symm (-extDeriv (b i) y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)) =
      (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
        (((√(r i) : ℝ) : ℂ) • ∑ j, α i j y • w j) : ⋀[ℝ]^2 V) - η i y)
  (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
  (hFb : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h i • b i (x + h i • z)) z‖ ≤ A)
  (hcov : ∀ m R, ∃ C, ∀ i j x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
      (fun z ↦ α i j (x + h i • z)) m z‖ ≤ C)
  (hβ : ∀ i y, ‖α i 1 y‖ ^ 2 ≤ C / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C / r i ^ 2)
  (hgrad : ∀ i y, ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 +
      r i * ∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2 ≤
    C * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C)
  (hup : ∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C / r i)
  (hσ₀ : 0 < σ₀)
  (hbound : ∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
    defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C * σ ^ 2))

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hr hb hα hD hF hβ hgrad hup hbound in
/-- The hypotheses of the uniform localization theorems of
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization`, for the members of a family of
solutions at parameters `r i ≥ 1`, with the auxiliary functions
`da = (∑ₖ |∇_{eₖ} α 0|²)^(1/2)`, `db = (∑ₖ |∇_{eₖ} α 1|²)^(1/2)` and
`q = (∑ₖ |∂bar_a (α 0) (eₖ)|²)^(1/2)` and the constant `C' = max (max (8 C) (√2 K / 2)) 1`. -/
private theorem uniformLocalization_hypotheses
    (hηK : ∀ i y, ‖η i y‖ ≤ K) :
    let da : I → V → ℝ := fun i y ↦ √(∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2)
    let db : I → V → ℝ := fun i y ↦ √(∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2)
    let q : I → V → ℝ := fun i y ↦ √(∑ k, ‖covariantDBar J (b i) (α i 0) y (e k)‖ ^ 2)
    let C' := max (max (8 * C) (√2 / 2 * K)) 1
    (∀ i y, -(C' * ‖α i 0 y‖ * (db i y + ‖α i 0 y‖ + ‖α i 1 y‖)) ≤
      -Δ (fun y ↦ ‖α i 0 y‖ ^ 2) y / 2 + da i y ^ 2 +
        r i / 4 * (‖α i 0 y‖ ^ 2 + ‖α i 1 y‖ ^ 2 - 1) * ‖α i 0 y‖ ^ 2) ∧
    (∀ i y, ∀ ε > 0, 2 * ‖α i 0 y‖ ^ 2 * ((1 - ε) * da i y ^ 2 -
      (2 + 18 / ε) * q i y ^ 2) ≤ ‖∇ (fun y ↦ ‖α i 0 y‖ ^ 2) y‖ ^ 2) ∧
    (∀ i y, ‖α i 1 y‖ ^ 2 ≤ C' / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C' / r i ^ 2) ∧
    (∀ i y, da i y ^ 2 + r i * db i y ^ 2 ≤ C' * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C') ∧
    (∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C' / r i) ∧
    (∀ i, 1 ≤ r i → ∀ y, q i y ^ 2 ≤ C') ∧ 1 ≤ C' ∧
    (∀ i x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C' * σ ^ 2)) := by
  intro da db q C'
  have h8C : 8 * C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hKC : √2 / 2 * K ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  have h1C : 1 ≤ C' := le_max_right _ _
  have hCC' : C ≤ C' := by
    rcases le_total 0 C with _ | _ <;> linarith
  have hr₀ (i : I) : 0 < r i := pos_of_sq_mul_eq (hr i)
  have hsq {S : ℝ} (hS : 0 ≤ S) : √S ^ 2 = S := Real.sq_sqrt hS
  have hda (i y) : da i y ^ 2 = ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 :=
    hsq (by positivity)
  have hdb (i y) : db i y ^ 2 = ∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2 :=
    hsq (by positivity)
  have hq (i y) : q i y ^ 2 = ∑ k, ‖covariantDBar J (b i) (α i 0) y (e k)‖ ^ 2 :=
    hsq (by positivity)
  refine ⟨fun i y ↦ ?_, fun i y ε hε ↦ ?_, fun i y ↦ ?_, fun i y ↦ ?_, fun i y ↦ ?_,
    fun i hi y ↦ ?_, h1C, ?_⟩
  · -- The projected Weitzenböck inequality, from the equations.
    have H := abs_neg_laplacian_norm_sq_div_two_add_le_of_cliffordProjection_eq_zero hkl he h₀ h₂₃
      hQ h₂ hρ hw hw₁ hw' hw₁' (fun j ↦ (hα i j).contDiffAt.of_le (by norm_num))
      ((hb i).differentiable (by norm_num)).differentiableAt (hr₀ i).le
      (.of_forall fun y ↦ hD i y) (hF i y)
    rw [hda]
    have hK : √2 / 2 * ‖η i y‖ ≤ C' :=
      (mul_le_mul_of_nonneg_left (hηK i y) (by positivity)).trans hKC
    have h₁ : 0 ≤ ‖α i 0 y‖ * (‖α i 0 y‖ + ‖α i 1 y‖) := by positivity
    have h₂' : 0 ≤ C' * ‖α i 0 y‖ * db i y :=
      mul_nonneg (mul_nonneg (zero_le_one.trans h1C) (norm_nonneg _))
        (Real.sqrt_nonneg _)
    nlinarith [neg_abs_le (-Δ (fun y ↦ ‖α i 0 y‖ ^ 2) y / 2 +
      ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 +
        r i / 4 * (‖α i 0 y‖ ^ 2 + ‖α i 1 y‖ ^ 2 - 1) * ‖α i 0 y‖ ^ 2),
      mul_le_mul_of_nonneg_right hK h₁]
  · -- The gradient inequality, which needs no equation.
    rw [hda, hq]
    exact two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq J
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃) e (b i)
      (((hα i 0).differentiable (by simp)).differentiableAt) hε
  · have := (hr₀ i).le
    exact (hβ i y).trans (by gcongr)
  · have := (hr₀ i).le
    rw [hda, hdb]
    exact (hgrad i y).trans (by gcongr)
  · have := (hr₀ i).le
    exact (hup i y).trans (by gcongr)
  · rw [hq]
    exact (sum_norm_covariantDBar_sq_le_eight_mul h₀ h₂₃ hQ hρ hw hw₁ hw₁' hi (hD i y)
      (hgrad i y)).trans h8C
  · exact fun i x σ h₁ h₂ ↦ (hbound i x σ h₁ h₂).trans (ENNReal.ofReal_le_ofReal (by gcongr))

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hσ₀
  hbound

/-- **Taubes's zero localization for solutions, uniformly over a family.** Let `e` be a positively
oriented unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `u₀ = w 0` and `u₁ = w 1` be
unit spinors of the canonical line and of its complement. Let `(b i, ∑ⱼ αᵢⱼ wⱼ)`, `i ∈ I`, be smooth
fields on `V` at parameters `r i`, with `h i > 0` and `h i ^ 2 * r i = 1 / 2`. Suppose that every
member

* solves the Dirac equation and the large-parameter curvature equation with symplectic form
  `ω = J.kahlerForm` and forcing `η i` everywhere, the forcings being bounded by one constant;
* has its fields blown up by `h i` about every centre bounded in every order on every ball, with
  bounds depending only on the order and the radius;
* satisfies Taubes's coarse bounds `|α i 1|² ≤ (C / r) max (1 - |α i 0|²) 0 + C / r²`,
  `∑ₖ |∇_{eₖ} α i 0|² + r ∑ₖ |∇_{eₖ} α i 1|² ≤ C r max (1 - |α i 0|²) 0 + C` and
  `|α i 0|² ≤ 1 + C / r`;
* satisfies Taubes's quadratic bound `E_(r i)(B_σ(x)) ≤ C σ²` on the defect energy for
  `c₀ / √(r i) ≤ σ ≤ σ₀`, about every centre `x`.

Then for every `σ < 1` there are `K > 0` and `r₀` such that, whenever `r i ≥ r₀`, every point `x`
with `|α i 0 (x)|² ≤ σ` lies within distance `K h i` of a zero of `α i 0`. Unlike
`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le`, no Weitzenböck,
gradient or `∂bar` inequality is assumed: they follow from the equations. -/
theorem exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero
    [BorelSpace V] [μ.IsAddHaarMeasure] {σ : ℝ} (hσ : σ < 1) :
    ∃ K r₀, 0 < K ∧ ∀ i, r₀ ≤ r i → ∀ x, ‖α i 0 x‖ ^ 2 ≤ σ →
      ∃ z, α i 0 z = 0 ∧ dist x z ≤ K * h i := by
  obtain ⟨K, hK⟩ := hη
  obtain ⟨hW, hG, hβ', hgrad', hup', hq, hC', hbound'⟩ := uniformLocalization_hypotheses hkl he h₀
    h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' (μ := μ) hr hb hα hD hF hβ hgrad hup hbound hK
  -- The members with `r i ≥ 1` satisfy all the hypotheses of the uniform localization.
  obtain ⟨L, r₀, hL, hloc⟩ := exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le hkl he h₀ h₂₃
    hQ h₂ hρ hw hw₁ (μ := μ) (I := {i // 1 ≤ r i}) (r := fun i ↦ r i) (h := fun i ↦ h i)
    (b := fun i ↦ b i) (α := fun i ↦ α i) (η := fun i ↦ η i) (fun i ↦ hh i) (fun i ↦ hr i)
    (fun i ↦ hb i) (fun i ↦ hα i) (fun i ↦ hD i) (fun i ↦ hF i) ⟨K, fun i ↦ hK i⟩
    (fun m R ↦ (hFb m R).imp fun _ hA i ↦ hA i) (fun m R ↦ (hcov m R).imp fun _ hA i ↦ hA i)
    (fun i ↦ hW i) (fun i ↦ hG i) (fun i ↦ hβ' i) (fun i ↦ hgrad' i) (fun i ↦ hup' i)
    (fun i ↦ hq i i.property) hC' hσ₀ (fun i ↦ hbound' i) hσ
  exact ⟨L, max r₀ 1, hL, fun i hi ↦ hloc ⟨i, le_of_max_le_right hi⟩ (le_of_max_le_left hi)⟩

/-- **Taubes's off-zero bound for solutions, uniformly over a family.** Under the hypotheses of
`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero`, there are
constants `D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x`
and every radius `R ≥ 2 h i` such that `α i 0` has no zero within distance less than `R` of `x`,

`max (1 - |α i 0 (x)|²) 0 ≤ D / r i + D exp (-c R / h i)`. -/
theorem exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_cliffordProjection_eq_zero
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, 2 * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      max (1 - ‖α i 0 x‖ ^ 2) 0 ≤ D / r i + D * Real.exp (-(c * R / h i)) := by
  obtain ⟨K, hK⟩ := hη
  obtain ⟨hW, hG, hβ', hgrad', hup', hq, hC', hbound'⟩ := uniformLocalization_hypotheses hkl he h₀
    h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' (μ := μ) hr hb hα hD hF hβ hgrad hup hbound hK
  -- The members with `r i ≥ 1` satisfy all the hypotheses of the uniform off-zero bound.
  obtain ⟨D, c, r₀, hD₀, hc, hoff⟩ := exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp hkl he
    h₀ h₂₃ hQ h₂ hρ hw hw₁ (μ := μ) (I := {i // 1 ≤ r i}) (r := fun i ↦ r i) (h := fun i ↦ h i)
    (b := fun i ↦ b i) (α := fun i ↦ α i) (η := fun i ↦ η i) (fun i ↦ hh i) (fun i ↦ hr i)
    (fun i ↦ hb i) (fun i ↦ hα i) (fun i ↦ hD i) (fun i ↦ hF i) ⟨K, fun i ↦ hK i⟩
    (fun m R ↦ (hFb m R).imp fun _ hA i ↦ hA i) (fun m R ↦ (hcov m R).imp fun _ hA i ↦ hA i)
    (fun i ↦ hW i) (fun i ↦ hG i) (fun i ↦ hβ' i) (fun i ↦ hgrad' i) (fun i ↦ hup' i)
    (fun i ↦ hq i i.property) hC' hσ₀ (fun i ↦ hbound' i)
  exact ⟨D, c, max r₀ 1, hD₀, hc,
    fun i hi ↦ hoff ⟨i, le_of_max_le_right hi⟩ (le_of_max_le_left hi)⟩

end Uniform

/-! ### The quadratic bound on the defect energy -/

section Density

variable [MeasurableSpace V] {μ : Measure V} {I : Type*}
  {h r : I → ℝ} {b : I → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : I → Fin 2 → V → ℂ}
  {η : I → V → ⋀[ℝ]^2 V} {C σ₀ : ℝ}
  (hh : ∀ i, 0 < h i) (hr : ∀ i, h i ^ 2 * r i = 1 / 2)
  (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (α i j))
  (hD : ∀ i y, ∑ k, ∑ j, covariantDeriv (b i) (α i j) y (e k) • ρ (ι Q (e k)) (w j : W) = 0)
  (hF : ∀ i y,
    (alternatingFormEquiv V 2).symm (-extDeriv (b i) y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)) =
      (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
        (((√(r i) : ℝ) : ℂ) • ∑ j, α i j y • w j) : ⋀[ℝ]^2 V) - η i y)
  (hη : ∃ K, ∀ i y, ‖η i y‖ ≤ K)
  (hFb : ∀ m R, ∃ A, ∀ i x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h i • b i (x + h i • z)) z‖ ≤ A)
  (hcov : ∀ m R, ∃ C, ∀ i j x, ∀ z ∈ ball (0 : V) R,
    ‖iteratedCovariantDeriv (fun z ↦ h i • b i (x + h i • z))
      (fun z ↦ α i j (x + h i • z)) m z‖ ≤ C)
  (hβ : ∀ i y, ‖α i 1 y‖ ^ 2 ≤ C / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C / r i ^ 2)
  (hgrad : ∀ i y, ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 +
      r i * ∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2 ≤
    C * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C)
  (hup : ∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C / r i)
  (hasd : ∀ i y, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y) -
      o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b i) y)))‖ ≤
    r i / (4 * √2) * (1 + C / √(r i)) * max (1 - ‖α i 0 y‖ ^ 2) 0 + C)
  (hσ₀ : 0 < σ₀)
  (hmass : ∃ M, ∀ i x,
    defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ₀) ≤ ENNReal.ofReal M)

/-- Taubes's coarse bounds `a ≤ 1 + C / r` and `b ≤ (C / r) max (1 - a) 0 + C / r²`, for
`a = |α|² ≥ 0`, `b = |β|²` and `r ≥ 1`, imply the bounds `a + b ≤ 1 + K / r` and
`b ≤ (K / r) max (1 - a) 0 + K / r²` with the nonnegative constant `K = 3 max C 0`. -/
private theorem add_le_one_add_three_mul_max_div_and_le {a b C r : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hup : a ≤ 1 + C / r) (hb : b ≤ C / r * max (1 - a) 0 + C / r ^ 2) :
    a + b ≤ 1 + 3 * max C 0 / r ∧ b ≤ 3 * max C 0 / r * max (1 - a) 0 + 3 * max C 0 / r ^ 2 := by
  have : 0 ≤ max (1 - a) 0 := le_max_right _ _
  refine ⟨add_le_one_add_three_mul_div ha hr (le_max_left C 0) (le_max_right C 0) hup hb,
    hb.trans ?_⟩
  have : 0 ≤ max C 0 := le_max_right _ _
  gcongr <;> linarith [le_max_left C 0]

/-- Under the coarse bound `a + b ≤ 1 + K / r`, with `b ≥ 0`, `K ≥ 0` and `r > 0`, the defect
density `(r / 4) |1 - a - b|` is at most `(r / 4) max (1 - a) 0 + K / 4`. -/
private theorem div_four_mul_abs_one_sub_sub_le {a b K r : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hab : a + b ≤ 1 + K / r) :
    r / 4 * |1 - a - b| ≤ r / 4 * max (1 - a) 0 + K / 4 := by
  have hKr : 0 ≤ K / r := by positivity
  have habs : |1 - a - b| ≤ max (1 - a) 0 + K / r :=
    abs_le.2 ⟨by linarith [le_max_right (1 - a) 0], by linarith [le_max_left (1 - a) 0]⟩
  calc r / 4 * |1 - a - b| ≤ r / 4 * (max (1 - a) 0 + K / r) := by gcongr
    _ = r / 4 * max (1 - a) 0 + K / 4 := by field_simp

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hF hη hβ hup hasd hσ₀ hmass in
/-- **Taubes's quadratic bound on the defect energy for solutions, uniformly over a family.** Let
`e` be a positively oriented unitary frame of `V`, `J e₀ = e₁` and `J e₂ = e₃`, and let `u₀ = w 0`
and `u₁ = w 1` be unit spinors of the canonical line and of its complement. Let `(b i, ∑ⱼ αᵢⱼ wⱼ)`,
`i ∈ I`, be fields on `V` at parameters `r i`, with `b i` of class `C²` and `α i j` continuous.
Suppose that every member

* solves the large-parameter curvature equation with symplectic form `ω = J.kahlerForm` and
  forcing `η i` everywhere, the forcings being bounded by one constant;
* satisfies Taubes's coarse bounds `|α i 1|² ≤ (C / r) max (1 - |α i 0|²) 0 + C / r²`,
  `|α i 0|² ≤ 1 + C / r` and, for the anti-self-dual part `F⁻` of the curvature `F = -d b i`,
  `|F⁻| ≤ (r / (4 √2)) (1 + C / √r) max (1 - |α i 0|²) 0 + C`;
* has defect energy at most `M` on every ball of radius `σ₀`, for one constant `M`.

Then for every `c₀ > 0` there is `C' > 0` such that every member with `r i ≥ 1` satisfies
Taubes's quadratic bound `E_(r i)(B_σ(x)) ≤ C' σ²` for `c₀ / √(r i) ≤ σ ≤ σ₀`, about every centre
`x`. The constant depends on neither the member nor the centre. -/
theorem exists_forall_defectMeasure_closedBall_le_of_cliffordProjection_eq_zero
    [BorelSpace V] [μ.IsAddHaarMeasure] (hb : ∀ i, ContDiff ℝ 2 (b i))
    (hα : ∀ i j, Continuous (α i j)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C' > 0, ∀ i, 1 ≤ r i → ∀ x σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤ ENNReal.ofReal (C' * σ ^ 2) := by
  obtain ⟨H, hH⟩ := hη
  obtain ⟨M, hM⟩ := hmass
  have hC₀ : 0 ≤ max C 0 := le_max_right _ _
  -- The flat chart is a Darboux chart whose unitary coframe is the identity.
  obtain ⟨C', hC', hbound⟩ := exists_forall_measure_closedBall_le_of_frame (μ := μ) h₀ h₂₃ hQ hkl
    he hρ h₂ (K := 3 * max C 0) (by positivity) hC₀ (le_max_right H 0) le_rfl
    (by positivity : 0 < 2 * σ₀) (le_max_right M 0) hc₀
  refine ⟨C', hC', fun i hi x σ hσ hσσ₀ ↦ ?_⟩
  have hR : 2 * σ₀ / 2 = σ₀ := by ring
  have hn₀ (y : V) : ‖α i 0 y • w 0‖ = ‖α i 0 y‖ := by rw [norm_smul, hw₁, mul_one]
  have hn₁ (y : V) : ‖α i 1 y • w 1‖ = ‖α i 1 y‖ := by rw [norm_smul, hw₁', mul_one]
  -- Taubes's coarse bounds with the constant `3 max C 0`.
  have hφβ (y : V) := add_le_one_add_three_mul_max_div_and_le hi (sq_nonneg ‖α i 0 y‖) (hup i y)
    (hβ i y)
  have key := hbound (r i) hi (-extDeriv (b i)) (-extDeriv (b i)) (fun _ ↦ 1)
    (fun y ↦ α i 0 y • w 0) (fun y ↦ α i 1 y • w 1) (η i) x
    (fun y _ ↦ (contDiff_extDeriv (hb i) (r := 1) (by norm_num)).neg.contDiffAt)
    (fun y _ ↦ by
      rw [extDeriv_neg, extDeriv_extDeriv_apply (hb i).contDiffAt (by simp), neg_zero])
    (fun y _ ↦ by
      rw [ContinuousLinearMap.one_def, ContinuousAlternatingMap.compContinuousLinearMap_id])
    (fun y _ u v ↦ by simp) (fun y _ ↦ by simp)
    (((hα i 0).smul continuous_const).continuousOn)
    (((hα i 1).smul continuous_const).continuousOn)
    (fun y _ ↦ by simp [hw]) (fun y _ ↦ by simp [hw'])
    (fun y _ ↦ by simpa only [hn₀, hn₁] using (hφβ y).1)
    (fun y _ ↦ by simpa only [hn₀, hn₁] using (hφβ y).2)
    (fun y _ ↦ (hH i y).trans (le_max_left _ _))
    (fun y _ ↦ by simpa [Fin.sum_univ_two] using hF i y)
    (fun y _ ↦ by
      rw [hn₀, Pi.neg_apply]
      refine (hasd i y).trans ?_
      have : 0 ≤ max (1 - ‖α i 0 y‖ ^ 2) 0 := le_max_right _ _
      gcongr <;> exact le_max_left _ _)
    (by
      simpa only [hR, defectMeasure_def, hn₀, hn₁] using
        (hM i x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    σ hσ (by rwa [hR])
  simpa only [defectMeasure_def, hn₀, hn₁] using key

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hr hb hα hF hη hβ hgrad hup hasd hσ₀ hmass in
/-- Taubes's coarse bounds and the quadratic bound on the defect energy, for the members at
parameters `r i ≥ 1` and with one enlarged constant `C'`: the hypotheses of
`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero` at the
scale `c₀ = 1`. -/
private theorem exists_coarse_bounds_and_defectMeasure_closedBall_le
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ C', (∀ i y, ‖α i 1 y‖ ^ 2 ≤ C' / r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C' / r i ^ 2) ∧
      (∀ i y, ∑ k, ‖covariantDeriv (b i) (α i 0) y (e k)‖ ^ 2 +
        r i * ∑ k, ‖covariantDeriv (b i) (α i 1) y (e k)‖ ^ 2 ≤
          C' * r i * max (1 - ‖α i 0 y‖ ^ 2) 0 + C') ∧
      (∀ i y, ‖α i 0 y‖ ^ 2 ≤ 1 + C' / r i) ∧
      (∀ i, 1 ≤ r i → ∀ x σ, 1 / √(r i) ≤ σ → σ ≤ σ₀ →
        defectMeasure μ (r i) (α i 0) (α i 1) (closedBall x σ) ≤
          ENNReal.ofReal (C' * σ ^ 2)) := by
  obtain ⟨C'', -, hdef⟩ := exists_forall_defectMeasure_closedBall_le_of_cliffordProjection_eq_zero
    hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hF hη hβ hup hasd hσ₀ hmass
    (fun i ↦ (hb i).of_le (by simp)) (fun i j ↦ (hα i j).continuous) one_pos
  have hC : C ≤ max C C'' := le_max_left _ _
  have hr₀ (i : I) : 0 < r i := pos_of_sq_mul_eq (hr i)
  refine ⟨max C C'', fun i y ↦ (hβ i y).trans ?_, fun i y ↦ (hgrad i y).trans ?_,
    fun i y ↦ (hup i y).trans ?_, fun i hi x σ hσ hσσ₀ ↦ (hdef i hi x σ hσ hσσ₀).trans ?_⟩
  · have := hr₀ i
    have : 0 ≤ max (1 - ‖α i 0 y‖ ^ 2) 0 := le_max_right _ _
    gcongr
  · have := hr₀ i
    have : 0 ≤ max (1 - ‖α i 0 y‖ ^ 2) 0 := le_max_right _ _
    gcongr
  · have := hr₀ i
    gcongr
  · exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀
  hmass

/-- **Taubes's zero localization for solutions, from the coarse bounds.** Under the hypotheses of
`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero`, with its
quadratic bound on the defect energy replaced by Taubes's coarse bound on the anti-self-dual part
of the curvature and a bound `M` on the defect energy of the balls of radius `σ₀`: for every
`σ < 1` there are `K > 0` and `r₀` such that, whenever `r i ≥ r₀`, every point `x` with
`|α i 0 (x)|² ≤ σ` lies within distance `K h i` of a zero of `α i 0`. The quadratic bound on the
defect energy follows from the curvature equation
(`exists_forall_defectMeasure_closedBall_le_of_cliffordProjection_eq_zero`). -/
theorem exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_defectMeasure_le
    [BorelSpace V] [μ.IsAddHaarMeasure] {σ : ℝ} (hσ : σ < 1) :
    ∃ K r₀, 0 < K ∧ ∀ i, r₀ ≤ r i → ∀ x, ‖α i 0 x‖ ^ 2 ≤ σ →
      ∃ z, α i 0 z = 0 ∧ dist x z ≤ K * h i := by
  obtain ⟨C', hβ', hgrad', hup', hdef⟩ := exists_coarse_bounds_and_defectMeasure_closedBall_le
    hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hr hb hα hF hη hβ hgrad hup hasd hσ₀ hmass
  -- The members with `r i ≥ 1` satisfy the quadratic bound on the defect energy.
  obtain ⟨K, r₀, hK, hloc⟩ :=
    exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_cliffordProjection_eq_zero hkl he h₀
      h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' (μ := μ) (I := {i // 1 ≤ r i}) (h := fun i ↦ h i)
      (r := fun i ↦ r i) (b := fun i ↦ b i) (α := fun i ↦ α i) (η := fun i ↦ η i) (C := C')
      (c₀ := 1) (fun i ↦ hh i) (fun i ↦ hr i) (fun i ↦ hb i) (fun i ↦ hα i) (fun i ↦ hD i)
      (fun i ↦ hF i) (hη.imp fun _ hK i ↦ hK i) (fun m R ↦ (hFb m R).imp fun _ hA i ↦ hA i)
      (fun m R ↦ (hcov m R).imp fun _ hA i ↦ hA i) (fun i ↦ hβ' i) (fun i ↦ hgrad' i)
      (fun i ↦ hup' i) hσ₀ (fun i ↦ hdef i i.property) hσ
  exact ⟨K, max r₀ 1, hK, fun i hi ↦ hloc ⟨i, le_of_max_le_right hi⟩ (le_of_max_le_left hi)⟩

/-- **Taubes's off-zero bound for solutions, from the coarse bounds.** Under the hypotheses of
`exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_defectMeasure_le`, there are constants
`D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x` and every
radius `R ≥ 2 h i` such that `α i 0` has no zero within distance less than `R` of `x`,

`max (1 - |α i 0 (x)|²) 0 ≤ D / r i + D exp (-c R / h i)`. -/
theorem exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, 2 * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      max (1 - ‖α i 0 x‖ ^ 2) 0 ≤ D / r i + D * Real.exp (-(c * R / h i)) := by
  obtain ⟨C', hβ', hgrad', hup', hdef⟩ := exists_coarse_bounds_and_defectMeasure_closedBall_le
    hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hr hb hα hF hη hβ hgrad hup hasd hσ₀ hmass
  -- The members with `r i ≥ 1` satisfy the quadratic bound on the defect energy.
  obtain ⟨D, c, r₀, hD₀, hc, hoff⟩ :=
    exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_cliffordProjection_eq_zero hkl he h₀
      h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' (μ := μ) (I := {i // 1 ≤ r i}) (h := fun i ↦ h i)
      (r := fun i ↦ r i) (b := fun i ↦ b i) (α := fun i ↦ α i) (η := fun i ↦ η i) (C := C')
      (c₀ := 1) (fun i ↦ hh i) (fun i ↦ hr i) (fun i ↦ hb i) (fun i ↦ hα i) (fun i ↦ hD i)
      (fun i ↦ hF i) (hη.imp fun _ hK i ↦ hK i) (fun m R ↦ (hFb m R).imp fun _ hA i ↦ hA i)
      (fun m R ↦ (hcov m R).imp fun _ hA i ↦ hA i) (fun i ↦ hβ' i) (fun i ↦ hgrad' i)
      (fun i ↦ hup' i) hσ₀ (fun i ↦ hdef i i.property)
  exact ⟨D, c, max r₀ 1, hD₀, hc,
    fun i hi ↦ hoff ⟨i, le_of_max_le_right hi⟩ (le_of_max_le_left hi)⟩

/-! ### Decay away from the zeros -/

/-- **Decay of `β` away from the zeros, for solutions.** Under the hypotheses of
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le`, there are constants
`D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x` and every
radius `R ≥ 2 h i` such that `α i 0` has no zero within distance less than `R` of `x`, the
coefficient `β = α i 1` of the complementary line satisfies

`|β(x)|² ≤ D / (r i)² + (D / r i) exp (-c R / h i)`. -/
theorem exists_forall_norm_sq_le_div_sq_add_div_mul_exp_of_defectMeasure_le
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, 2 * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      ‖α i 1 x‖ ^ 2 ≤ D / r i ^ 2 + D / r i * Real.exp (-(c * R / h i)) := by
  obtain ⟨D, c, r₀, hD₀, hc, hoff⟩ :=
    exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le hkl he h₀ h₂₃ hQ h₂
      hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀ hmass
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hCC : C ≤ C' := le_max_left _ _
  refine ⟨C' * D + C', c, max r₀ 1, by positivity, hc, fun i hi x R hR hZ ↦ ?_⟩
  have hr₀ : 0 < r i := by linarith [le_of_max_le_right hi]
  set E := Real.exp (-(c * R / h i))
  have hE : 0 < E := Real.exp_pos _
  have : 0 ≤ max (1 - ‖α i 0 x‖ ^ 2) 0 := le_max_right _ _
  have hβ' : ‖α i 1 x‖ ^ 2 ≤ C' / r i * max (1 - ‖α i 0 x‖ ^ 2) 0 + C' / r i ^ 2 :=
    (hβ i x).trans (by gcongr)
  refine (le_div_sq_add_div_of_one_sub_le hr₀ hC' hD₀ (by positivity)
    ((le_max_left _ _).trans (hoff i (le_of_max_le_left hi) x R hR hZ)) hβ').trans ?_
  -- The exponential term `C' D E / r` is at most `(C' D + C') E / r`.
  have key : C' * (D * E) / r i ≤ (C' * D + C') / r i * E := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hC' hE.le]) hr₀.le
  linarith

/-- **Decay of the covariant derivatives away from the zeros, for solutions.** Under the
hypotheses of `exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le`, there
are constants `D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point
`x` and every radius `R ≥ 2 h i` such that `α i 0` has no zero within distance less than `R` of
`x`, the covariant derivatives of the coefficients `α = α i 0` and `β = α i 1` satisfy

`∑ₖ |∇_{eₖ} α(x)|² + r i ∑ₖ |∇_{eₖ} β(x)|² ≤ D + D r i exp (-c R / h i)`. -/
theorem exists_forall_sum_norm_covariantDeriv_sq_add_mul_le_add_mul_mul_exp_of_defectMeasure_le
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, 2 * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      ∑ k, ‖covariantDeriv (b i) (α i 0) x (e k)‖ ^ 2 +
          r i * ∑ k, ‖covariantDeriv (b i) (α i 1) x (e k)‖ ^ 2 ≤
        D + D * r i * Real.exp (-(c * R / h i)) := by
  obtain ⟨D, c, r₀, hD₀, hc, hoff⟩ :=
    exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le hkl he h₀ h₂₃ hQ h₂
      hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀ hmass
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hCC : C ≤ C' := le_max_left _ _
  refine ⟨C' * D + C', c, max r₀ 1, by positivity, hc, fun i hi x R hR hZ ↦ ?_⟩
  have hr₀ : 0 < r i := by linarith [le_of_max_le_right hi]
  set E := Real.exp (-(c * R / h i))
  have hE : 0 < E := Real.exp_pos _
  have hgrad' : ∑ k, ‖covariantDeriv (b i) (α i 0) x (e k)‖ ^ 2 +
      r i * ∑ k, ‖covariantDeriv (b i) (α i 1) x (e k)‖ ^ 2 ≤
        C' * r i * max (1 - ‖α i 0 x‖ ^ 2) 0 + C' :=
    (hgrad i x).trans (by gcongr)
  refine (le_add_mul_of_one_sub_le hr₀ hC' hD₀ (by positivity)
    ((le_max_left _ _).trans (hoff i (le_of_max_le_left hi) x R hR hZ)) hgrad').trans ?_
  -- The exponential term `C' D E r` is at most `(C' D + C') r E`.
  nlinarith [mul_nonneg (mul_nonneg hC' hr₀.le) hE.le]

/-- **Decay of the curvature away from the zeros, for solutions.** Under the hypotheses of
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le`, there are constants
`D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x` and every
radius `R ≥ 2 h i` such that `α i 0` has no zero within distance less than `R` of `x`, the
curvature `F = -d (b i)` satisfies

`|F(x)| ≤ D + D r i exp (-c R / h i)`.

The curvature is bounded by the defect density `δ = (r i / 4) |1 - |α i 0|² - |α i 1|²|` up to a
constant (`norm_le_of_add_hodgeStar_eq_of_norm_smul_sub_hodgeStar_le`, from the curvature equation
and Taubes's coarse anti-self-dual bound), and the coarse bounds give
`δ ≤ (r i / 4) max (1 - |α i 0|²) 0 + const`. -/
theorem exists_forall_norm_le_add_mul_mul_exp_of_defectMeasure_le
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, 2 * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      ‖(alternatingFormEquiv V 2).symm (-extDeriv (b i) x)‖ ≤
        D + D * r i * Real.exp (-(c * R / h i)) := by
  obtain ⟨D, c, r₀, hD₀, hc, hoff⟩ :=
    exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le hkl he h₀ h₂₃ hQ h₂
      hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀ hmass
  obtain ⟨H, hH⟩ := hη
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hCC : C ≤ C' := le_max_left _ _
  set K₀ := (2 + C') * (3 * C' / 4 + 3 * C' + 1) + max H 0
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨(2 + C') * D + K₀, c, max r₀ 1, by positivity, hc, fun i hi x R hR hZ ↦ ?_⟩
  have hr₁ : 1 ≤ r i := le_of_max_le_right hi
  have hr₀ : 0 < r i := by linarith
  set E := Real.exp (-(c * R / h i))
  have hE : 0 < E := Real.exp_pos _
  set m := max (1 - ‖α i 0 x‖ ^ 2) 0
  have hm : 0 ≤ m := le_max_right _ _
  have hn₀ : ‖α i 0 x • w 0‖ = ‖α i 0 x‖ := by rw [norm_smul, hw₁, mul_one]
  have hn₁ : ‖α i 1 x • w 1‖ = ‖α i 1 x‖ := by rw [norm_smul, hw₁', mul_one]
  obtain ⟨hφβ, hβK⟩ := add_le_one_add_three_mul_max_div_and_le hr₁ (sq_nonneg ‖α i 0 x‖)
    (hup i x) (hβ i x)
  -- The curvature is bounded by the defect density, with the coarse constant `C'`.
  have hFδ := norm_le_of_add_hodgeStar_eq_of_norm_smul_sub_hodgeStar_le h₀ h₂₃ hQ hkl he
    (φ := α i 0 x • w 0) (β := α i 1 x • w 1) (η := η i x) (by simp [hw]) (by simp [hw']) hρ h₂
    hr₁ (by simpa only [hn₀, hn₁] using hβK) (by simpa only [hn₀, hn₁] using hφβ)
    (by simpa only [Fin.sum_univ_two] using hF i x) hC'
    ((hasd i x).trans (by rw [hn₀]; gcongr))
  rw [hn₀, hn₁] at hFδ
  -- The defect density is at most `(r i / 4) m + 3 C' / 4`, and `r i m ≤ D + D r i E`.
  have hδ := div_four_mul_abs_one_sub_sub_le hr₀ (sq_nonneg ‖α i 1 x‖) (by positivity : 0 ≤ 3 * C')
    hφβ
  have hrm : r i * m ≤ D + D * r i * E := by
    calc r i * m ≤ r i * (D / r i + D * E) := by
          gcongr
          exact hoff i (le_of_max_le_left hi) x R hR hZ
      _ = D + D * r i * E := by rw [mul_add, mul_div_cancel₀ _ hr₀.ne']; ring
  have hη' : ‖η i x‖ ≤ max H 0 := (hH i x).trans (le_max_left _ _)
  have hm4 : r i / 4 * m ≤ r i * m := by nlinarith
  calc _ ≤ (2 + C') * (r i / 4 * |1 - ‖α i 0 x‖ ^ 2 - ‖α i 1 x‖ ^ 2|) +
        (2 + C') * (3 * C' + 1) + ‖η i x‖ := hFδ
    _ ≤ (2 + C') * (r i / 4 * m + 3 * C' / 4) + (2 + C') * (3 * C' + 1) + max H 0 := by gcongr
    _ ≤ (2 + C') * (D + D * r i * E) + K₀ := by
        have : (2 + C') * (r i / 4 * m) ≤ (2 + C') * (D + D * r i * E) := by
          gcongr
          exact hm4.trans hrm
        simp only [K₀]
        linarith
    _ ≤ (2 + C') * D + K₀ + ((2 + C') * D + K₀) * r i * E := by
        nlinarith [mul_nonneg (mul_nonneg hK₀ hr₀.le) hE.le]

/-! ### Comparison with the canonical connection -/

/-- **Decay of the phase form away from the zeros, for solutions.** Under the hypotheses of
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le`, there are constants
`K`, `D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x` and
every radius `R ≥ K h i` such that `α = α i 0` has no zero within distance less than `R` of `x`,
the covariant phase form `τ = Im (α⁻¹ dα) + b i`, the difference of the connection form `b i` and
the connection form `b i - τ` of the canonical connection of `α`, satisfies

`|τ(x)| ≤ D + D r i exp (-c R / h i)`.

Indeed `|τ| ≤ |∇_a α| / |α|`, the zero localization gives `|α(x)|² > 1 / 2` at such points, and
the covariant derivative decays away from the zeros. -/
theorem exists_forall_norm_covariantPhaseForm_le_add_mul_mul_exp_of_defectMeasure_le
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ K D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, K * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      ‖covariantPhaseForm (b i) (α i 0) x‖ ≤ D + D * r i * Real.exp (-(c * R / h i)) := by
  obtain ⟨K, r₁, hK, hloc⟩ :=
    exists_forall_exists_eq_zero_dist_le_mul_of_norm_sq_le_of_defectMeasure_le hkl he h₀ h₂₃ hQ h₂
      hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀ hmass
      (σ := 1 / 2) (by norm_num)
  obtain ⟨D, c, r₂, hD₀, hc, hdec⟩ :=
    exists_forall_sum_norm_covariantDeriv_sq_add_mul_le_add_mul_mul_exp_of_defectMeasure_le hkl he
      h₀ h₂₃ hQ h₂ hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀ hmass
  refine ⟨K + 2, √(2 * D), c / 2, max (max r₁ r₂) 1, by positivity, by positivity,
    fun i hi x R hR hZ ↦ ?_⟩
  have hr₁ : r₁ ≤ r i := (le_max_left _ _).trans ((le_max_left _ _).trans hi)
  have hr₂ : r₂ ≤ r i := (le_max_right _ _).trans ((le_max_left _ _).trans hi)
  have hr1 : 1 ≤ r i := (le_max_right _ _).trans hi
  have hhi := hh i
  -- At distance at least `(K + 2) h` from the zeros, `|α(x)|² > 1 / 2`.
  have hα₂ : 1 / 2 < ‖α i 0 x‖ ^ 2 := by
    by_contra hle
    obtain ⟨z, hz, hdist⟩ := hloc i hr₁ x (not_lt.1 hle)
    nlinarith [hZ z hz]
  have hne : α i 0 x ≠ 0 := fun h0 ↦ by norm_num [h0] at hα₂
  set E := Real.exp (-(c / 2 * R / h i))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE₂ : Real.exp (-(c * R / h i)) = E ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  -- `|τ|² ≤ |∇_a α|² / |α|² ≤ 2 (D + D r E²)`.
  have hgrad' : ‖covariantDeriv (b i) (α i 0) x‖ ^ 2 ≤ D + D * r i * E ^ 2 := by
    rw [← hE₂]
    refine ((covariantDeriv (b i) (α i 0) x).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis
      e).trans ?_
    have := hdec i hr₂ x R (by nlinarith) hZ
    have : 0 ≤ r i * ∑ k, ‖covariantDeriv (b i) (α i 1) x (e k)‖ ^ 2 := by positivity
    linarith
  have hτ : ‖covariantPhaseForm (b i) (α i 0) x‖ ^ 2 ≤ 2 * (D + D * r i * E ^ 2) := by
    have : 0 < ‖α i 0 x‖ ^ 2 := by positivity
    calc ‖covariantPhaseForm (b i) (α i 0) x‖ ^ 2
        ≤ (‖covariantDeriv (b i) (α i 0) x‖ / ‖α i 0 x‖) ^ 2 := by
          gcongr
          exact norm_covariantPhaseForm_le_norm_covariantDeriv_div hne
      _ = ‖covariantDeriv (b i) (α i 0) x‖ ^ 2 / ‖α i 0 x‖ ^ 2 := div_pow _ _ _
      _ ≤ (D + D * r i * E ^ 2) / (1 / 2) := by gcongr
      _ = 2 * (D + D * r i * E ^ 2) := by ring
  -- Taking square roots, with `√r ≤ r` for `r ≥ 1`.
  have hs : √(2 * D) ^ 2 = 2 * D := Real.sq_sqrt (by positivity)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (hτ.trans ?_)
  have hsq : (√(2 * D) + √(2 * D) * r i * E) ^ 2 = 2 * D * (1 + r i * E) ^ 2 := by
    linear_combination (1 + r i * E) ^ 2 * hs
  rw [hsq]
  nlinarith [mul_nonneg (mul_nonneg hD₀ (zero_le_one.trans hr1)) hE,
    mul_nonneg (mul_nonneg hD₀ (sq_nonneg E)) (mul_nonneg (zero_le_one.trans hr1)
      (sub_nonneg.2 hr1))]

/-- **Comparison with the canonical connection, for solutions.** Under the hypotheses of
`exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_defectMeasure_le`, there are constants
`K`, `D ≥ 0`, `c > 0` and `r₀` such that for every member with `r i ≥ r₀`, every point `x` and
every radius `R ≥ K h i` such that `α = α i 0` has no zero within distance less than `R` of `x`,
the connection form `b i` and the connection form `b i - τ` of the canonical connection of `α`,
for which `α / |α|` is parallel, satisfy

`|τ(x)| + |F_(b i)(x) - F_(b i - τ)(x)| ≤ D + D r i exp (-c R / h i)`,

where `τ` is the covariant phase form and `F_b = -d b` is the curvature. The canonical connection
is flat away from the zeros (`extDeriv_sub_covariantPhaseForm`), so the curvature term is the
curvature of `b i`, which decays by
`exists_forall_norm_le_add_mul_mul_exp_of_defectMeasure_le`; the phase form decays by
`exists_forall_norm_covariantPhaseForm_le_add_mul_mul_exp_of_defectMeasure_le`. -/
theorem exists_forall_norm_covariantPhaseForm_add_norm_sub_le_add_mul_mul_exp_of_defectMeasure_le
    [BorelSpace V] [μ.IsAddHaarMeasure] :
    ∃ K D c r₀, 0 ≤ D ∧ 0 < c ∧ ∀ i, r₀ ≤ r i → ∀ x R, K * h i ≤ R →
      (∀ z, α i 0 z = 0 → R ≤ dist x z) →
      ‖covariantPhaseForm (b i) (α i 0) x‖ +
          ‖(alternatingFormEquiv V 2).symm (-extDeriv (b i) x -
            -extDeriv (b i - covariantPhaseForm (b i) (α i 0)) x)‖ ≤
        D + D * r i * Real.exp (-(c * R / h i)) := by
  obtain ⟨K, D₁, c₁, r₁, hD₁, hc₁, hτ⟩ :=
    exists_forall_norm_covariantPhaseForm_le_add_mul_mul_exp_of_defectMeasure_le hkl he h₀ h₂₃ hQ
      h₂ hρ hw hw₁ hw' hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀ hmass
  obtain ⟨D₂, c₂, r₂, hD₂, hc₂, hF₂⟩ :=
    exists_forall_norm_le_add_mul_mul_exp_of_defectMeasure_le hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ hw'
      hw₁' hh hr hb hα hD hF hη hFb hcov hβ hgrad hup hasd hσ₀ hmass
  refine ⟨max K 2, D₁ + D₂, min c₁ c₂, max (max r₁ r₂) 0, by positivity, lt_min hc₁ hc₂,
    fun i hi x R hR hZ ↦ ?_⟩
  have hr₁ : r₁ ≤ r i := (le_max_left _ _).trans ((le_max_left _ _).trans hi)
  have hr₂ : r₂ ≤ r i := (le_max_right _ _).trans ((le_max_left _ _).trans hi)
  have hr₀ : 0 ≤ r i := (le_max_right _ _).trans hi
  have hhi := hh i
  have hKR : K * h i ≤ R := (mul_le_mul_of_nonneg_right (le_max_left _ _) hhi.le).trans hR
  have h2R : 2 * h i ≤ R := (mul_le_mul_of_nonneg_right (le_max_right _ _) hhi.le).trans hR
  -- `x` is not a zero of `α`, and the canonical connection is flat there.
  have hne : α i 0 x ≠ 0 := fun h0 ↦ by
    have := hZ x h0
    rw [dist_self] at this
    linarith
  rw [extDeriv_sub_covariantPhaseForm ((hα i 0).contDiffAt.of_le (by simp)) hne, neg_zero,
    sub_zero]
  -- Both exponentials are at most the one with the smaller rate.
  have hexp (c' : ℝ) (hc' : min c₁ c₂ ≤ c') :
      Real.exp (-(c' * R / h i)) ≤ Real.exp (-(min c₁ c₂ * R / h i)) := by
    gcongr
    linarith
  have h₁ := hτ i hr₁ x R hKR hZ
  have h₂ := hF₂ i hr₂ x R h2R hZ
  have hE₁ := mul_le_mul_of_nonneg_left (hexp c₁ (min_le_left _ _)) (mul_nonneg hD₁ hr₀)
  have hE₂ := mul_le_mul_of_nonneg_left (hexp c₂ (min_le_right _ _)) (mul_nonneg hD₂ hr₀)
  nlinarith

end Density

end TauCeti.SeibergWitten

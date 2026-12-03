/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.HermitianBarrier
public import TauCeti.Analysis.PDE.SeibergWitten.LogModulusRatio
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay

/-!
# Exponential decay of flat limits away from the zeros of the spinor

Let `V = ℂ_base × ℂ_normal` be flat four-space with a constant orthogonal complex structure `J`
and Kähler form `ω`, and let `(b, α u₀)` solve the flat large-parameter Seiberg–Witten equations
of `TauCeti.Analysis.PDE.SeibergWitten.FlatLimit` at a parameter `r ≥ 0`, with `u₀` a constant
unit spinor on the canonical line and real curvature `F = -db`:

`∑ₖ c(eₖ) ∇_{eₖ}(α u₀) = 0`,  `F + ⋆F = (r / 4) ω - q(√r α u₀)`.

These are the equations satisfied by the blown-up limits of Taubes's large-parameter solutions.
This file proves that such a solution is exponentially close to the vacuum `(0, 1)`, curvature
included, deep inside a region where `|α|` is bounded below: on a closed ball of radius `R` about
`z` on which `θ ≤ |α|² ≤ 1`, for every rate `0 ≤ k < c` with `c² ≤ r θ / 2`,

`1 - |α(z)|² ≤ 2 log θ⁻¹ E`,  `‖F(z)‖ ≤ √2 (r log θ⁻¹ / 2 + 2 M) E`,

where `E = exp (-k (R - 4 c / (c² - k²)))` and `M` bounds `‖F‖` on the boundary sphere
(`TauCeti.SeibergWitten.one_sub_norm_sq_le_two_mul_mul_exp_of_add_hodgeStar_eq`,
`TauCeti.SeibergWitten.norm_le_mul_exp_of_add_hodgeStar_eq`). The rate `c` is of order `√r`, so
these are bounds by `exp (-c' √r R)`, on balls where `|α|²` stays above `θ`: the mechanism of the
exponential decay of `F_a` and `1 - |α|²` away from `α⁻¹(0)` in Taubes, *SW ⇒ Gr*,
Proposition 4.4. The vacuum-defect constant `2 log θ⁻¹` depends only on `θ`; the curvature
constant grows linearly in `r` and in `M`, so the curvature bound has the form
`C (r + M) exp (-c' √r R)`, with `C` depending only on `θ`.

**The vacuum defect.** For a section with `∂bar_a α = 0`, the function `u = -log |α|²` has
Laplacian `-∑ᵢ db(eᵢ, J eᵢ)` (`TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_sum_extDeriv`), so
the flat vortex equations with coupling `κ`, `∑ᵢ db(eᵢ, J eᵢ) = κ (|α|² - 1)`, give
`Δ u = κ (1 - |α|²)`. Where `θ ≤ |α|² ≤ 1`, the inequality `s log s⁻¹ ≤ 1 - s` turns this into
`κ θ u ≤ Δ u`, and the interior decay estimate for subsolutions of `-Δ + c²`
(`TauCeti.le_two_mul_mul_exp_of_mul_le_laplacian`) bounds `u`, hence `1 - |α|² ≤ u`, at the
centre (`TauCeti.SeibergWitten.neg_log_norm_sq_le_two_mul_mul_exp`,
`TauCeti.SeibergWitten.one_sub_norm_sq_le_two_mul_mul_exp`). This holds for the flat vortex
equations on any finite-dimensional space; a flat limit solves them with `κ = r / 2`
(`TauCeti.SeibergWitten.sum_extDeriv_apply_eq_of_add_hodgeStar_eq_sub_quadraticTwoForm`).

**The curvature.** The curvature equation makes the self-dual part of `F` equal to
`(r (1 - |α|²) / 8) ω`, so it decays with the vacuum defect, but the anti-self-dual part `F⁻` is
not determined by `|α|`. It is controlled by the Hermitian part `B(v, v) = F(v, J v)` of `F`: a
lower bound `B ≥ -C g` gives `‖F‖ ≤ √2 (r (1 - |α|²) / 4 + C)`, by
`TauCeti.AlmostComplexStructure.`
`norm_le_of_add_hodgeStar_eq_smul_of_forall_le_hermitianForm_apply_self`.
By the barrier identity `Δ B(v, v) = (r / 2) |α|² B(v, v) - r |∇_v α|²`
(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq`), for every fixed vector `v` the
function `-B(v, v)` is a subsolution of `-Δ + (r / 2) |α|²`, a potential at least `c²` on the
ball, so it decays in the same way
(`TauCeti.SeibergWitten.neg_two_mul_mul_exp_mul_norm_sq_le_hermitianForm_apply_self`). A bound
`‖F‖ ≤ M` on the boundary sphere gives `B ≥ -M g` there
(`TauCeti.AlmostComplexStructure.abs_hermitianForm_apply_self_le`).

The lower bound `θ ≤ |α|²` on the ball is a hypothesis. For limits of large-parameter solutions it
holds on balls at a fixed multiple of `r^(-1/2)` from `α⁻¹(0)`, which is a separate statement.

## Main results

* `TauCeti.SeibergWitten.neg_log_norm_sq_le_two_mul_mul_exp`,
  `TauCeti.SeibergWitten.one_sub_norm_sq_le_two_mul_mul_exp`: exponential decay of the vacuum
  defect of the flat vortex equations inside a ball where `θ ≤ |α|² ≤ 1`.
* `TauCeti.SeibergWitten.neg_two_mul_mul_exp_mul_norm_sq_le_hermitianForm_apply_self`: the lower
  bound on the Hermitian part of the curvature of a flat limit decays into a ball where
  `θ ≤ |α|²`.
* `TauCeti.SeibergWitten.one_sub_norm_sq_le_two_mul_mul_exp_of_add_hodgeStar_eq`: exponential
  decay of the vacuum defect of a flat limit.
* `TauCeti.SeibergWitten.norm_le_mul_exp_of_add_hodgeStar_eq`: exponential decay of the curvature
  of a flat limit.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Propositions 4.2 and 4.4).
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III (exponential decay of vortices through `log |α|²`).
-/

public section

open CliffordAlgebra Module Complex Filter Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

/-! ### The vacuum defect of the flat vortex equations -/

section FlatVortex

/-- Where `θ ≤ s ≤ 1` and `c² ≤ κ θ`, `c² log s⁻¹ ≤ κ (1 - s)`, since `s log s⁻¹ ≤ 1 - s`. -/
private theorem sq_mul_neg_log_le_mul_one_sub {s θ κ c : ℝ} (hθ : 0 < θ) (hθs : θ ≤ s)
    (hs1 : s ≤ 1) (hc : c ^ 2 ≤ κ * θ) : c ^ 2 * -Real.log s ≤ κ * (1 - s) := by
  have hs : 0 < s := hθ.trans_le hθs
  have hl : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.le hs1)
  have hκ : 0 ≤ κ := (mul_nonneg_iff_of_pos_right hθ).1 ((sq_nonneg c).trans hc)
  have hsl : s * -Real.log s ≤ 1 - s := by
    linarith [Real.self_sub_one_le_mul_log hs.le, mul_neg s (Real.log s)]
  calc c ^ 2 * -Real.log s ≤ κ * θ * -Real.log s := mul_le_mul_of_nonneg_right hc hl
    _ ≤ κ * (s * -Real.log s) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθs hl) hκ
    _ ≤ κ * (1 - s) := mul_le_mul_of_nonneg_left hsl hκ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {J : AlmostComplexStructure E} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ}
  {ι : Type*} [Fintype ι]

/-- **Exponential decay of the logarithmic vacuum defect of the flat vortex equations.** Let `J`
be orthogonal, `(eᵢ)` an orthonormal basis, and let `(b, α)` solve the flat vortex equations
`∂bar_a α = 0`, `∑ᵢ db(eᵢ, J eᵢ) = κ (|α|² - 1)` on the open ball of radius `R ≥ 0` about `z`,
with `α` continuous on the closed ball and `C²` on the open ball. If `θ ≤ |α|² ≤ 1` on the closed
ball, with `θ > 0`, then for all `0 ≤ k < c` with `c² ≤ κ θ`, at the centre

`-log |α(z)|² ≤ 2 log θ⁻¹ exp (-k (R - n c / (c² - k²)))`,  `n = dim E`. -/
theorem neg_log_norm_sq_le_two_mul_mul_exp (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ θ c k R : ℝ} {z : E} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hk : 0 ≤ k) (hkc : k < c) (hcθ : c ^ 2 ≤ κ * θ)
    (hcont : ContinuousOn α (closedBall z R)) (hα : ∀ y ∈ ball z R, ContDiffAt ℝ 2 α y)
    (hdbar : ∀ y ∈ ball z R, covariantDBar J b α y = 0)
    (hF : ∀ y ∈ ball z R, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hθα : ∀ y ∈ closedBall z R, θ ≤ ‖α y‖ ^ 2) (hα₁ : ∀ y ∈ closedBall z R, ‖α y‖ ≤ 1) :
    -Real.log (‖α z‖ ^ 2) ≤
      2 * -Real.log θ * Real.exp (-(k * (R - finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  have hpos : ∀ y ∈ closedBall z R, 0 < ‖α y‖ ^ 2 := fun y hy ↦ hθ.trans_le (hθα y hy)
  have hs₁ : ∀ y ∈ closedBall z R, ‖α y‖ ^ 2 ≤ 1 := fun y hy ↦
    pow_le_one₀ (norm_nonneg _) (hα₁ y hy)
  have hz : z ∈ closedBall z R := mem_closedBall_self hR
  have hM : 0 ≤ -Real.log θ :=
    neg_nonneg.mpr (Real.log_nonpos hθ.le ((hθα z hz).trans (hs₁ z hz)))
  refine le_two_mul_mul_exp_of_mul_le_laplacian (u := fun y ↦ -Real.log (‖α y‖ ^ 2))
    (V := fun _ ↦ c ^ 2) hR hk hkc hM
    (((hcont.norm.pow 2).log fun y hy ↦ (hpos y hy).ne').neg)
    (fun y hy ↦ (((hα y hy).norm_sq ℝ).log (hpos y (ball_subset_closedBall hy)).ne').neg)
    (fun _ _ ↦ le_rfl) (fun y hy ↦ ?_)
    (fun y hy ↦ neg_le_neg (Real.log_le_log hθ (hθα y (sphere_subset_closedBall hy))))
  -- `Δ (-log |α|²) = -∑ᵢ db(eᵢ, J eᵢ) = κ (1 - |α|²)`.
  have hy' := ball_subset_closedBall hy
  have hy₀ : α y ≠ 0 := fun h ↦ by simpa [h] using hpos y hy'
  have hΔ := laplacian_log_norm_sq_eq_sum_extDeriv hJ (hα y hy) hy₀
    (eventually_of_mem (isOpen_ball.mem_nhds hy) hdbar) e
  rw [← Pi.neg_def, congrFun laplacian_neg y, Pi.neg_apply, hΔ, hF y hy]
  linarith [sq_mul_neg_log_le_mul_one_sub hθ (hθα y hy') (hs₁ y hy') hcθ]

/-- **Exponential decay of the vacuum defect of the flat vortex equations.** Under the hypotheses
of `neg_log_norm_sq_le_two_mul_mul_exp`, at the centre

`1 - |α(z)|² ≤ 2 log θ⁻¹ exp (-k (R - n c / (c² - k²)))`,  `n = dim E`. -/
theorem one_sub_norm_sq_le_two_mul_mul_exp (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ θ c k R : ℝ} {z : E} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hk : 0 ≤ k) (hkc : k < c) (hcθ : c ^ 2 ≤ κ * θ)
    (hcont : ContinuousOn α (closedBall z R)) (hα : ∀ y ∈ ball z R, ContDiffAt ℝ 2 α y)
    (hdbar : ∀ y ∈ ball z R, covariantDBar J b α y = 0)
    (hF : ∀ y ∈ ball z R, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hθα : ∀ y ∈ closedBall z R, θ ≤ ‖α y‖ ^ 2) (hα₁ : ∀ y ∈ closedBall z R, ‖α y‖ ≤ 1) :
    1 - ‖α z‖ ^ 2 ≤
      2 * -Real.log θ * Real.exp (-(k * (R - finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  have hz : z ∈ closedBall z R := mem_closedBall_self hR
  -- `1 - s ≤ -log s`.
  have h := Real.log_le_sub_one_of_pos (hθ.trans_le (hθα z hz))
  linarith [neg_log_norm_sq_le_two_mul_mul_exp hJ e hR hθ hk hkc hcθ hcont hα hdbar hF hθα hα₁]

end FlatVortex

/-! ### Flat limits of the large-parameter equations -/

section FourDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {r : ℝ}

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The lower bound on the Hermitian part of the curvature of a flat limit decays into a
ball.** Let `0 ≤ r` and let `(b, α u₀)` solve the flat large-parameter Dirac and curvature
equations on an open set `U`, for a unit spinor `u₀` of the canonical line, with `b` of class
`C³` and `α` of class `C²` on `U`. Let the closed ball of radius `R ≥ 0` about `z` lie in `U`,
with `θ ≤ |α|²` on it, and suppose that the Hermitian part `B` of the real curvature `F = -db`
satisfies `B ≥ -M g` over the boundary sphere, `M ≥ 0`. Then for all `0 ≤ k < c` with
`c² ≤ r θ / 2`, at the centre

`B ≥ -2 M exp (-k (R - 4 c / (c² - k²))) g`. -/
theorem neg_two_mul_mul_exp_mul_norm_sq_le_hermitianForm_apply_self (hr : 0 ≤ r) {U : Set V}
    (hU : IsOpen U) (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {z : V} {R θ c k M : ℝ} (hR : 0 ≤ R) (hzU : closedBall z R ⊆ U) (hk : 0 ≤ k) (hkc : k < c)
    (hcθ : c ^ 2 ≤ r / 2 * θ) (hθα : ∀ y ∈ closedBall z R, θ ≤ ‖α y‖ ^ 2) (hM : 0 ≤ M)
    (hbdry : ∀ y ∈ sphere z R, ∀ v,
      -M * ‖v‖ ^ 2 ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v)
    (v : V) :
    -(2 * M * Real.exp (-(k * (R - 4 * c / (c ^ 2 - k ^ 2))))) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b z)) v v := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  set L := ((alternatingFormEquiv V 2).symm : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ⋀[ℝ]^2 V)
    |>.toContinuousLinearMap
  have hF₂ : ContDiffOn ℝ 2 (fun y ↦ (alternatingFormEquiv V 2).symm (-extDeriv b y)) U :=
    L.contDiff.comp_contDiffOn (contDiffOn_extDeriv hb hU (by norm_num)).neg
  -- The function `u = -B(v, v)`, with `B(v, v) = ⟪F, v ∧ J v⟫`.
  have hB₂ : ContDiffOn ℝ 2
      (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) U := by
    simp only [AlmostComplexStructure.hermitianForm_apply_self]
    exact hF₂.inner ℝ contDiffOn_const
  have hball : ∀ y ∈ ball z R, y ∈ U := fun y hy ↦ hzU (ball_subset_closedBall hy)
  have hle := le_two_mul_mul_exp_of_mul_le_laplacian
    (u := fun y ↦ -J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v)
    (V := fun y ↦ r / 2 * ‖α y‖ ^ 2) (M := M * ‖v‖ ^ 2) hR hk hkc (by positivity)
    (hB₂.continuousOn.mono hzU).neg
    (fun y hy ↦ (hB₂.contDiffAt (hU.mem_nhds (hball y hy))).neg)
    (fun y hy ↦ hcθ.trans (mul_le_mul_of_nonneg_left (hθα y (ball_subset_closedBall hy))
      (by positivity)))
    (fun y hy ↦ ?_) (fun y hy ↦ by linarith [hbdry y hy v])
  · rw [Fact.out (p := finrank ℝ V = 4)] at hle
    push_cast at hle
    linarith
  -- The barrier identity: `Δ (-B(v, v)) = (r / 2) |α|² (-B(v, v)) + r |∇_v α|²`.
  have hyU := hball y hy
  have hid := laplacian_hermitianForm_apply_self_eq hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ hr
    (hb.contDiffAt (hU.mem_nhds hyU)) (hα.contDiffAt (hU.mem_nhds hyU))
    (eventually_of_mem (hU.mem_nhds hyU) hD) (eventually_of_mem (hU.mem_nhds hyU) hF) v
  rw [← Pi.neg_def, congrFun laplacian_neg y, Pi.neg_apply, hid]
  nlinarith [mul_nonneg hr (sq_nonneg ‖covariantDeriv b α y v‖)]

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **Exponential decay of the vacuum defect of a flat limit.** Let `0 ≤ r` and let `(b, α u₀)`
solve the flat large-parameter Dirac and curvature equations on an open set `U`, for a unit spinor
`u₀` of the canonical line, with `α` of class `C²` on `U`. If the closed ball of radius `R ≥ 0`
about `z` lies in `U`, with `θ ≤ |α|² ≤ 1` on it and `θ > 0`, then for all `0 ≤ k < c` with
`c² ≤ r θ / 2`, at the centre

`1 - |α(z)|² ≤ 2 log θ⁻¹ exp (-k (R - 4 c / (c² - k²)))`. -/
theorem one_sub_norm_sq_le_two_mul_mul_exp_of_add_hodgeStar_eq (hr : 0 ≤ r) {U : Set V}
    (hU : IsOpen U) (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {z : V} {R θ c k : ℝ} (hR : 0 ≤ R) (hzU : closedBall z R ⊆ U) (hθ : 0 < θ) (hk : 0 ≤ k)
    (hkc : k < c) (hcθ : c ^ 2 ≤ r / 2 * θ) (hθα : ∀ y ∈ closedBall z R, θ ≤ ‖α y‖ ^ 2)
    (hα₁ : ∀ y ∈ closedBall z R, ‖α y‖ ≤ 1) :
    1 - ‖α z‖ ^ 2 ≤ 2 * -Real.log θ * Real.exp (-(k * (R - 4 * c / (c ^ 2 - k ^ 2)))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have hu₀' : (u₀ : W) ≠ 0 := by
    have hu : u₀ ≠ 0 := by
      rintro rfl
      simp at hu₀₁
    simpa using hu
  have hball : ∀ y ∈ ball z R, y ∈ U := fun y hy ↦ hzU (ball_subset_closedBall hy)
  have h := one_sub_norm_sq_le_two_mul_mul_exp hJ e hR hθ hk hkc hcθ
    (hα.continuousOn.mono hzU) (fun y hy ↦ hα.contDiffAt (hU.mem_nhds (hball y hy)))
    (fun y hy ↦ (sum_covariantDeriv_smul_ι_apply_eq_zero_iff hQ hJ hu₀ hu₀' b α y).1
      (hD y (hball y hy)))
    (fun y hy ↦ sum_extDeriv_apply_eq_of_add_hodgeStar_eq_sub_quadraticTwoForm hkl he h₀ h₂₃ hQ
      h₂ hρ hu₀ hu₀₁ e hr (hF y (hball y hy))) hθα hα₁
  rw [Fact.out (p := finrank ℝ V = 4)] at h
  exact_mod_cast h

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **Exponential decay of the curvature of a flat limit.** Let `0 ≤ r` and let `(b, α u₀)` solve
the flat large-parameter Dirac and curvature equations on an open set `U`, for a unit spinor `u₀`
of the canonical line, with `b` of class `C³` and `α` of class `C²` on `U`. Let the closed ball of
radius `R ≥ 0` about `z` lie in `U`, with `θ ≤ |α|² ≤ 1` on it and `θ > 0`, and let the real
curvature `F = -db` satisfy `‖F‖ ≤ M` on the boundary sphere. Then for all `0 ≤ k < c` with
`c² ≤ r θ / 2`, at the centre

`‖F(z)‖ ≤ √2 (r log θ⁻¹ / 2 + 2 M) exp (-k (R - 4 c / (c² - k²)))`. -/
theorem norm_le_mul_exp_of_add_hodgeStar_eq (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {z : V} {R θ c k M : ℝ} (hR : 0 ≤ R) (hzU : closedBall z R ⊆ U) (hθ : 0 < θ) (hk : 0 ≤ k)
    (hkc : k < c) (hcθ : c ^ 2 ≤ r / 2 * θ) (hθα : ∀ y ∈ closedBall z R, θ ≤ ‖α y‖ ^ 2)
    (hα₁ : ∀ y ∈ closedBall z R, ‖α y‖ ≤ 1)
    (hbdry : ∀ y ∈ sphere z R, ‖(alternatingFormEquiv V 2).symm (-extDeriv b y)‖ ≤ M) :
    ‖(alternatingFormEquiv V 2).symm (-extDeriv b z)‖ ≤
      √2 * (r / 2 * -Real.log θ + 2 * M) * Real.exp (-(k * (R - 4 * c / (c ^ 2 - k ^ 2)))) := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have hz : z ∈ closedBall z R := mem_closedBall_self hR
  set X := Real.exp (-(k * (R - 4 * c / (c ^ 2 - k ^ 2))))
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  have hM : 0 ≤ M := by
    obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := z)).2 hR
    exact (norm_nonneg _).trans (hbdry y hy)
  -- The vacuum defect at the centre decays.
  have hdef := one_sub_norm_sq_le_two_mul_mul_exp_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃ h₂ hρ hu₀
    hu₀₁ hr hU hα hD hF hR hzU hθ hk hkc hcθ hθα hα₁
  -- So does the lower bound `B ≥ -2 M X g` on the Hermitian part, from `B ≥ -M g` on the sphere.
  have hB := neg_two_mul_mul_exp_mul_norm_sq_le_hermitianForm_apply_self hQ hkl he h₀ h₂₃ h₂ hρ
    hu₀ hu₀₁ hr hU hb hα hD hF hR hzU hk hkc hcθ hθα hM (fun y hy v ↦ by
      have h := AlmostComplexStructure.abs_hermitianForm_apply_self_le hJ
        ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v
      nlinarith [abs_le.1 h, mul_le_mul_of_nonneg_right (hbdry y hy) (sq_nonneg ‖v‖)])
  -- The curvature equation at the centre: `F + ⋆F = (r (1 - |α|²) / 4) ω`.
  have hP : cliffordProjection o ρ J.kahlerForm (α z • u₀) = α z • u₀ := by
    rw [map_smul, hu₀]
  have hFz := (add_hodgeStar_eq_sub_quadraticTwoForm_iff hQ hkl
    (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he) h₂ hρ hr hP _).1
    (hF z (hzU hz))
  rw [norm_smul, hu₀₁, mul_one] at hFz
  have hnorm :=
    AlmostComplexStructure.norm_le_of_add_hodgeStar_eq_smul_of_forall_le_hermitianForm_apply_self
      h₀ h₂₃ hkl he hFz hB
  have hc0 : 0 ≤ r * (1 - ‖α z‖ ^ 2) / 4 :=
    div_nonneg (mul_nonneg hr (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hα₁ z hz))))
      zero_le_four
  rw [abs_of_nonneg hc0] at hnorm
  have hcX : r * (1 - ‖α z‖ ^ 2) / 4 ≤ r / 2 * -Real.log θ * X := by
    have := mul_le_mul_of_nonneg_left hdef hr
    linarith
  calc ‖(alternatingFormEquiv V 2).symm (-extDeriv b z)‖
      ≤ √2 * (r * (1 - ‖α z‖ ^ 2) / 4 + 2 * M * X) := hnorm
    _ ≤ √2 * (r / 2 * -Real.log θ * X + 2 * M * X) := by gcongr
    _ = √2 * (r / 2 * -Real.log θ + 2 * M) * X := by ring

end FourDimensional

end TauCeti.SeibergWitten

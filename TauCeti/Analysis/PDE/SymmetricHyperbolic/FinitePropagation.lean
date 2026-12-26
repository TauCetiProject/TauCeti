/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.ConeWeight
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Energy
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.PDE.SymmetricHyperbolic.Weighted

/-!
# Finite propagation speed for linear symmetric hyperbolic systems

Let `c` be a propagation speed of a symmetric hyperbolic system with `A⁰`, `Aʲ` of class `C¹` and
`B` continuous. This file proves:

* `LinearSystem.IsClassicalSolution.integral_coneWeight_mul_dotProduct_A0_le`, the **local energy
  inequality**: with the cone weight `φ(t, x) = coneWeight ε c R x₀ t x`, positive exactly where
  `√(ε² + ‖x − x₀‖²) + c t < R`, the local energy `E(t) = ∫ φ⟪A⁰u, u⟫ dx` of a classical solution
  satisfies `E(t) ≤ e^{(κ+1)t/λ} (E(0) + ∫₀ᵗ ∫ φ|F|² dx ds)`, where `κ ≥ -1` bounds the quadratic
  form of the energy matrix `K` on the cone;
* `LinearSystem.IsClassicalSolution.eq_zero_of_dist_lt`, **finite propagation speed**: if the
  initial value vanishes on the open ball `B(x₀, R)` and the source vanishes on the open cone
  `‖x − x₀‖ < R − c t`, then the solution vanishes on that cone;
* `LinearSystem.IsClassicalSolution.eq_of_dist_lt`, the **domain of dependence**: two classical
  solutions whose initial values agree on `B(x₀, R)` and whose sources agree on the cone agree on
  the cone.

The lower bound `⟪A⁰ξ, ξ⟫ ≥ λ|ξ|²` and the speed bound `|⟪Σⱼ wⱼAʲξ, ξ⟫| ≤ c⟪A⁰ξ, ξ⟫` for `‖w‖ ≤ 1`
are assumed at every `(t, x)`. Beyond these, no bound on the coefficients or their derivatives is
assumed outside the cone, and no integrability of `u` is assumed.

The local energy inequality is the weighted energy inequality of
`TauCeti.Analysis.PDE.SymmetricHyperbolic.Weighted` for the cone weight, whose flux term is
nonpositive because `c` is a speed. A bound `κ` exists because `K` is continuous and the cone is
bounded; then `E(0) = 0` and `φF = 0` give `E = 0`, and `ε → 0` exhausts the cone.

## References

* P. D. Lax, *Hyperbolic Partial Differential Equations* (2006), Theorem 4.5, p. 43, and
  Theorem 4.6, p. 44: uniqueness in lens-shaped domains and the domain of influence. The cone here
  uses a single speed `c`.
* F. John, *Partial Differential Equations* (1982), Ch. 5, §3(a), for the energy identity.
-/

public section

open Function Matrix MeasureTheory Metric Set

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ} {S : LinearSystem n N}
  {F G u v : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T c R lam : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)}

/-- **The local energy inequality** on a propagation cone. Let `S` be symmetric hyperbolic with
constant `λ` and propagation speed `c`, with `A⁰` and `Aʲ` of class `C¹` and `B` continuous, let
`ε ≠ 0`, and let `φ = coneWeight ε c R x₀`. If `κ ≥ -1` and `⟪K ξ, ξ⟫ ≤ κ|ξ|²` on the cone
`‖x − x₀‖ < R − c t`, `0 < t < T`, with `K = S.energyMatrix`, then the local energy
`E(t) = ∫ φ⟪A⁰u, u⟫(t)` of a classical solution `u` on `[0, T]` satisfies, for `t ∈ [0, T]`,
`E(t) ≤ e^{(κ+1)t/λ} (E(0) + ∫₀ᵗ ∫ φ|F|² dx ds)`. -/
theorem LinearSystem.IsClassicalSolution.integral_coneWeight_mul_dotProduct_A0_le {ε κ t : ℝ}
    (hu : S.IsClassicalSolution F T u) (hS : S.IsSymmetricHyperbolic lam)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hc : S.IsPropagationSpeed c) (hε : ε ≠ 0) (hκ0 : -1 ≤ κ)
    (hκ : ∀ s ∈ Ioo 0 T, ∀ x, dist x x₀ < R - c * s → ∀ ξ : Fin N → ℝ,
      ξ ⬝ᵥ (S.energyMatrix s x *ᵥ ξ) ≤ κ * (ξ ⬝ᵥ ξ))
    (ht : t ∈ Icc 0 T) :
    ∫ x, coneWeight ε c R x₀ t x * (u t x ⬝ᵥ (S.A0 t x *ᵥ u t x)) ≤
      Real.exp ((κ + 1) / lam * t) *
        ((∫ x, coneWeight ε c R x₀ 0 x * (u 0 x ⬝ᵥ (S.A0 0 x *ᵥ u 0 x))) +
          ∫ s in 0..t, ∫ x, coneWeight ε c R x₀ s x * (F s x ⬝ᵥ F s x)) :=
  hu.integral_weight_mul_dotProduct_A0_le hS hA0 hA hB (contDiff_coneWeight hε (k := 1))
    (fun s _ ↦ coneWeight_nonneg s) (isCompact_closedBall x₀ R)
    (fun s hs x hx ↦ coneWeight_eq_zero_of_le <| by
      rw [mem_closedBall, dist_eq_norm, not_le] at hx
      have := mul_nonneg hc.nonneg hs.1
      linarith)
    (fun s _ ↦ hc.coneWeight_flux_nonpos hε R x₀ s) hκ0
    (fun s hs x hx ↦ hκ s hs x (support_coneWeight_subset s hx)) ht

/-- If the initial value vanishes on the ball and the source on the cone, every local energy is
nonpositive. -/
private theorem integral_coneWeight_mul_dotProduct_A0_nonpos {ε t : ℝ}
    (hu : S.IsClassicalSolution F T u) (hS : S.IsSymmetricHyperbolic lam)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hc : S.IsPropagationSpeed c) (hε : ε ≠ 0) (h0 : ∀ x, dist x x₀ < R → u 0 x = 0)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, dist x x₀ < R - c * t → F t x = 0) (ht : t ∈ Icc 0 T) :
    ∫ x, coneWeight ε c R x₀ t x * (u t x ⬝ᵥ (S.A0 t x *ᵥ u t x)) ≤ 0 := by
  -- The energy matrix is bounded on the bounded cone.
  obtain ⟨κ, hκ0, hκ⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ R)
    ).exists_forall_dotProduct_mulVec_le (S.continuous_energyMatrix hA0 hA hB).continuousOn
  have hE := hu.integral_coneWeight_mul_dotProduct_A0_le (R := R) (x₀ := x₀) hS hA0 hA hB hc hε
    (κ := κ) (by linarith) (fun s hs y hy ↦ hκ (s, y) ⟨Ioo_subset_Icc_self hs, mem_closedBall.2 (by
      have := mul_nonneg hc.nonneg hs.1.le
      linarith)⟩) ht
  have hE0 (y) : coneWeight ε c R x₀ 0 y * (u 0 y ⬝ᵥ (S.A0 0 y *ᵥ u 0 y)) = 0 := by
    by_cases hy : dist y x₀ < R
    · simp [h0 y hy]
    · rw [coneWeight_eq_zero_of_le (by simpa [dist_eq_norm] using hy), zero_mul]
  have hEF : ∫ s in 0..t, ∫ y, coneWeight ε c R x₀ s y * (F s y ⬝ᵥ F s y) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ integral_eq_zero_of_ae
      (.of_forall fun y ↦ ?_)
    by_cases hy : dist y x₀ < R - c * s
    · simp [hF s ⟨hs.1, hs.2.trans_le ht.2⟩ y hy]
    · have h0 : coneWeight ε c R x₀ s y = 0 :=
        coneWeight_eq_zero_of_le (by rw [← dist_eq_norm]; linarith)
      simp [h0]
  simpa only [hE0, integral_zero, hEF, add_zero, mul_zero] using hE

/-- **Finite propagation speed.** Let `S` be symmetric hyperbolic with propagation speed `c`, with
`A⁰` and `Aʲ` of class `C¹` and `B` continuous. A classical solution on `[0, T]` whose initial value
vanishes on the open ball `B(x₀, R)`, and whose source vanishes on the open cone
`‖x − x₀‖ < R − c t` for `0 < t < T`, vanishes on the cone `‖x − x₀‖ < R − c t` for
`0 ≤ t ≤ T`. -/
theorem LinearSystem.IsClassicalSolution.eq_zero_of_dist_lt
    (hu : S.IsClassicalSolution F T u) (hS : S.IsSymmetricHyperbolic lam)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hc : S.IsPropagationSpeed c) (h0 : ∀ x, dist x x₀ < R → u 0 x = 0)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, dist x x₀ < R - c * t → F t x = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : EuclideanSpace ℝ (Fin n)} (hx : dist x x₀ < R - c * t) :
    u t x = 0 := by
  -- Choose `ε` so small that `(t, x)` lies in the regularized cone.
  obtain ⟨ε, hε0, hε⟩ := exists_between (sub_pos.2 hx)
  have hpos : 0 < coneWeight ε c R x₀ t x := by
    have := smoothRadius_le_norm_sub_add_abs ε x₀ x
    rw [abs_of_pos hε0, ← dist_eq_norm] at this
    exact coneWeight_pos_iff.2 (by linarith)
  -- The integrand of the local energy is continuous and nonnegative; were `u t x ≠ 0`, it would be
  -- positive at `x`, and so would the local energy.
  have hu' : Continuous (u t) := hu.contDiffOn.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hcont : Continuous fun y ↦ coneWeight ε c R x₀ t y * (u t y ⬝ᵥ (S.A0 t y *ᵥ u t y)) :=
    ((contDiff_coneWeight hε0.ne' (k := 1)).continuous.comp
      (continuous_const.prodMk continuous_id)).mul (hu'.dotProduct
        ((hA0.continuous.comp (continuous_const.prodMk continuous_id)).matrix_mulVec hu'))
  by_contra hne
  refine (integral_coneWeight_mul_dotProduct_A0_nonpos hu hS hA0 hA hB hc hε0.ne' h0 hF ht).not_gt
    (hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
      (hasCompactSupport_coneWeight t).mul_right
      (fun y ↦ mul_nonneg (coneWeight_nonneg t y) (hS.dotProduct_A0_nonneg t y _)) ?_)
  exact (mul_pos hpos (by simpa using (hS.posDef_A0 t x).dotProduct_mulVec_pos hne)).ne'

/-- **Domain of dependence.** Let `S` be symmetric hyperbolic with propagation speed `c`, with `A⁰`
and `Aʲ` of class `C¹` and `B` continuous. Two classical solutions on `[0, T]` whose initial values
agree on the open ball `B(x₀, R)`, and whose sources agree on the open cone `‖x − x₀‖ < R − c t`
for `0 < t < T`, agree on the cone `‖x − x₀‖ < R − c t` for `0 ≤ t ≤ T`. -/
theorem LinearSystem.IsClassicalSolution.eq_of_dist_lt
    (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution G T v)
    (hS : S.IsSymmetricHyperbolic lam)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hc : S.IsPropagationSpeed c) (h0 : ∀ x, dist x x₀ < R → u 0 x = v 0 x)
    (hFG : ∀ t ∈ Ioo 0 T, ∀ x, dist x x₀ < R - c * t → F t x = G t x)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : EuclideanSpace ℝ (Fin n)} (hx : dist x x₀ < R - c * t) :
    u t x = v t x :=
  sub_eq_zero.1 <| (hu.sub hv).eq_zero_of_dist_lt hS hA0 hA hB hc
    (fun y hy ↦ sub_eq_zero.2 (h0 y hy)) (fun s hs y hy ↦ sub_eq_zero.2 (hFG s hs y hy)) ht hx

end TauCeti.SymmetricHyperbolic

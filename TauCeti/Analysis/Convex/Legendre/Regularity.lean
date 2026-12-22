/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Superlinear
public import TauCeti.Analysis.Convex.Hessian
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Legendre.Basic

/-!
# Smoothness of the real Legendre transform

Write `L = legendreTransformToReal H` for the real Legendre transform of a superlinear
Hamiltonian on a finite-dimensional real inner product space. Differentiability of `H`
forces strict convexity of `L`. For convex `H` the converse holds as well.

For differentiable, strictly convex `H`, the inverse gradient identities of
`TauCeti.Analysis.Convex.Superlinear` give a homeomorphism with forward map `∇ H` and
inverse `∇ L`. At a dual pair `p = ∇ L q` where `H` is `C^n` for `n ≥ 2`, the transform
`L` is `C^n` at `q` exactly when the Hessian of `H` at `p` is invertible. The Hessians are
then inverse operators. In particular a positive strong convexity modulus suffices everywhere,
as needed for the inverse flux derivative in the Lax–Oleinik formula.

## References

* R. T. Rockafellar, *Convex Analysis*, §26 (duality of gradient mappings).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §§3.3.2 and 3.4.2.
-/

public section

noncomputable section

open Filter Set TauCeti
open scoped Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : E → ℝ}

/-- The real Legendre transform of a differentiable superlinear function is strictly convex.
Even without convexity, a point maximizing the tilted objective determines its tilt uniquely. -/
theorem Differentiable.strictConvexOn_legendreTransformToReal_of_superlinear
    (hd : Differentiable ℝ H) (hs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) :
    StrictConvexOn ℝ univ (legendreTransformToReal H) := by
  have hmax := hd.continuous.lowerSemicontinuous.isGreatest_legendreTransformToReal hs
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hmax (a • x + b • y)).1
  have hle (q : E) : ⟪p, q⟫_ℝ - H p ≤ legendreTransformToReal H q :=
    (hmax q).2 (mem_range_self p)
  have hfin := hd.continuous.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hs
  have hsupport (q : E) (he : ⟪p, q⟫_ℝ - H p = legendreTransformToReal H q) :
      q ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) p :=
    (add_legendreTransformToReal_eq_inner_iff_mem_subdifferential (hfin q)).1
      (sub_eq_iff_eq_add'.1 he).symm
  -- Equality in the convexity bound forces both endpoint tilts to support H at p.
  simp only [← hp, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have hne : ⟪p, x⟫_ℝ - H p ≠ legendreTransformToReal H x ∨
      ⟪p, y⟫_ℝ - H p ≠ legendreTransformToReal H y := by
    by_contra! h
    have hsub := subsingleton_subdifferential_of_differentiableAt
      (f := fun z ↦ (H z : EReal)) (x := p) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa only [EReal.toReal_coe] using hd p)
    exact hxy (hsub (hsupport x h.1) (hsupport y h.2))
  calc
    _ = a * (⟪p, x⟫_ℝ - H p) + b * (⟪p, y⟫_ℝ - H p) := by
      linear_combination H p * hab
    _ < _ := by
      rcases hne with hx | hy
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ((hle x).lt_of_ne hx) ha)
          (mul_le_mul_of_nonneg_left (hle y) hb.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle x) ha.le)
          (mul_lt_mul_of_pos_left ((hle y).lt_of_ne hy) hb)

/-- For a convex superlinear Hamiltonian, strict convexity of its real Legendre transform
is equivalent to differentiability of the Hamiltonian. -/
theorem ConvexOn.strictConvexOn_legendreTransformToReal_iff_of_superlinear
    (hc : ConvexOn ℝ univ H) (hs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) :
    StrictConvexOn ℝ univ (legendreTransformToReal H) ↔ Differentiable ℝ H := by
  refine ⟨fun hL ↦ ?_, fun hd ↦ hd.strictConvexOn_legendreTransformToReal_of_superlinear hs⟩
  have hcont := continuousOn_univ.1 (hc.continuousOn isOpen_univ)
  have hfin := hcont.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hs
  have hdual := hcont.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop
    hfin
  have h := hL.contDiff_legendreTransformToReal_of_superlinear hdual
  rw [hc.legendreTransformToReal_legendreTransformToReal hcont.lowerSemicontinuous hfin] at h
  exact h.differentiable one_ne_zero

namespace StrictConvexOn

/-- On the line, the inverse flux derivative is the gradient of the real Legendre
transform, the velocity-to-state map in the Lax–Oleinik formula. -/
theorem invFun_deriv_eq_gradient_legendreTransformToReal {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ univ f) (hs : Tendsto (fun p ↦ f p / ‖p‖) (cocompact ℝ) atTop)
    (hd : Differentiable ℝ f) :
    Function.invFun (deriv f) = gradient (legendreTransformToReal f) := by
  have he : ∇ f = deriv f := funext fun _ ↦ gradient_eq_deriv'
  rw [← he]
  exact Function.invFun_eq_of_injective_of_rightInverse
    (hf.leftInverse_gradient_legendreTransformToReal_of_superlinear hs hd).injective
    (hf.rightInverse_gradient_legendreTransformToReal_of_superlinear hs hd)

/-- The gradient homeomorphism of a differentiable strictly convex superlinear function.
Its inverse is the gradient of the real Legendre transform. -/
def gradientHomeomorph (hc : StrictConvexOn ℝ univ H)
    (hs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (hd : Differentiable ℝ H) :
    E ≃ₜ E where
  toFun := ∇ H
  invFun := ∇ (legendreTransformToReal H)
  left_inv := hc.leftInverse_gradient_legendreTransformToReal_of_superlinear hs hd
  right_inv := hc.rightInverse_gradient_legendreTransformToReal_of_superlinear hs hd
  continuous_toFun := by
    rw [gradient_eq_toDual_symm_comp_fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (continuousOn_univ.1
      (hc.convexOn.continuousOn_fderiv isOpen_univ hd.differentiableOn))
  continuous_invFun :=
    (hc.contDiff_legendreTransformToReal_of_superlinear hs).continuous_gradient one_ne_zero

variable (hc : StrictConvexOn ℝ univ H)
  (hs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (hd : Differentiable ℝ H)

/-- The forward map is the gradient of the Hamiltonian. -/
@[simp]
theorem coe_gradientHomeomorph : ⇑(hc.gradientHomeomorph hs hd) = ∇ H := (rfl)

/-- The inverse map is the gradient of the Lagrangian. -/
@[simp]
theorem coe_gradientHomeomorph_symm :
    ⇑(hc.gradientHomeomorph hs hd).symm = ∇ (legendreTransformToReal H) := (rfl)

include hc hs

/-- At a dual point with invertible primal Hessian, the derivative of the inverse gradient
is the inverse Hessian. No continuity of the Hessian is required. -/
theorem hasFDerivAt_gradient_legendreTransformToReal_of_superlinear {q : E}
    (hlocal : ∀ᶠ p in 𝓝 (∇ (legendreTransformToReal H) q), DifferentiableAt ℝ H p)
    (hi : (hessianOperator H (∇ (legendreTransformToReal H) q)).IsInvertible) :
    HasFDerivAt (∇ (legendreTransformToReal H))
      (hessianOperator H (∇ (legendreTransformToReal H) q)).inverse q := by
  rw [← fderiv_gradient] at hi ⊢
  have h := (differentiableAt_of_isInvertible_fderiv hi).hasFDerivAt
  obtain ⟨A, hA⟩ := hi
  rw [← hA] at h
  rw [← hA, ContinuousLinearMap.inverse_equiv]
  have hcont := (hc.contDiff_legendreTransformToReal_of_superlinear hs).continuous_gradient
    one_ne_zero
  refine HasFDerivAt.of_local_left_inverse hcont.continuousAt h ?_
  filter_upwards [(hcont.tendsto q).eventually hlocal] with y hy
  exact ((hc.eq_gradient_iff_eq_gradient_legendreTransformToReal_of_superlinear hs hy y).2 rfl).symm

include hd

/-- For a differentiable strictly convex superlinear Hamiltonian which is `C^n` at the primal
point with `n ≥ 2`, its transform is `C^n` at the dual point exactly when the primal Hessian
is invertible. -/
theorem contDiffAt_legendreTransformToReal_iff_of_superlinear {q : E} {n : WithTop ℕ∞}
    (hn : 2 ≤ n) (hH : ContDiffAt ℝ n H (∇ (legendreTransformToReal H) q)) :
    ContDiffAt ℝ n (legendreTransformToReal H) q ↔
      (hessianOperator H (∇ (legendreTransformToReal H) q)).IsInvertible := by
  let e := (hc.gradientHomeomorph hs hd).toOpenPartialHomeomorph
  have hq : q ∈ e.target := mem_univ _
  constructor
  · intro hL
    have hdiff : DifferentiableAt ℝ e.symm (e (e.symm q)) := by
      rw [e.right_inv hq]
      exact (hL.of_le hn).hasFDerivAt_gradient.differentiableAt
    rw [← fderiv_gradient]
    exact e.isInvertible_fderiv (e.map_target hq)
      (hH.of_le hn).hasFDerivAt_gradient.differentiableAt hdiff
  · rintro ⟨A, hA⟩
    have hder := (hH.of_le hn).hasFDerivAt_gradient
    rw [← hA] at hder
    have hg {m : WithTop ℕ∞} (hm : m + 1 ≤ n) :
        ContDiffAt ℝ m (∇ (legendreTransformToReal H)) q :=
      e.contDiffAt_symm hq hder (hH.gradient_right hm)
    have horder : n + 1 ≤ n ∨ ∃ m : ℕ, n = (m : WithTop ℕ∞) + 1 := by
      match n with
      | ⊤ | (⊤ : ℕ∞) => exact Or.inl le_rfl
      | (m : ℕ) =>
        cases m with
        | zero => exact absurd hn (by decide)
        | succ m => exact Or.inr ⟨m, Nat.cast_succ m⟩
    rcases horder with hinf | ⟨m, rfl⟩
    · -- At smooth and analytic orders the gradient retains the full order.
      have hg' := hg hinf
      refine ((hg'.inner ℝ contDiffAt_id).sub (hH.comp q hg')).congr_of_eventuallyEq ?_
      refine Eventually.of_forall fun y ↦ eq_sub_iff_add_eq'.2 ?_
      have hfin := hd.continuous.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hs
      exact (add_legendreTransformToReal_eq_inner_iff_mem_subdifferential (hfin y)).2
        ((hc.mem_subdifferential_iff_eq_gradient_legendreTransformToReal_of_superlinear
          hs _ y).2 rfl)
    have hL := hc.contDiff_legendreTransformToReal_of_superlinear hs
    refine (contDiffAt_succ_iff_hasFDerivAt (n := m)).2
      ⟨_, ⟨univ, univ_mem, fun y _ ↦ ((hL.differentiable one_ne_zero) y).hasGradientAt.hasFDerivAt⟩,
        ?_⟩
    exact (InnerProductSpace.toDual ℝ E).contDiff.contDiffAt.comp q (hg le_rfl)

end StrictConvexOn

namespace StrongConvexOn

variable {θ : ℝ} (hc : StrongConvexOn univ θ H) (hθ : 0 < θ)
include hc hθ

/-- The real Legendre transform of a `C^n` strongly convex Hamiltonian with positive modulus
is `C^n` for every `n ≥ 2`. -/
theorem contDiff_legendreTransformToReal {n : WithTop ℕ∞} (hn : 2 ≤ n) (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (legendreTransformToReal H) := by
  have hd := hH.differentiable (zero_lt_two.trans_le hn).ne'
  refine contDiff_iff_contDiffAt.2 fun q ↦ ?_
  exact ((hc.strictConvexOn hθ).contDiffAt_legendreTransformToReal_iff_of_superlinear
    (hc.tendsto_div_norm_cocompact_atTop hθ) hd hn hH.contDiffAt).2
    (hc.isInvertible_hessianOperator hθ univ_mem (Eventually.of_forall hd)
      ((hH.fderiv_right (m := 1) hn).differentiable one_ne_zero _))

/-- At dual points the Hessians of a strongly convex Hamiltonian and its Legendre transform
are inverse operators. Only twice differentiability at the primal point is needed. -/
theorem hessianOperator_legendreTransformToReal {q : E}
    (hd : ∀ᶠ p in 𝓝 (∇ (legendreTransformToReal H) q), DifferentiableAt ℝ H p)
    (hd' : DifferentiableAt ℝ (fderiv ℝ H) (∇ (legendreTransformToReal H) q)) :
    hessianOperator (legendreTransformToReal H) q =
      (hessianOperator H (∇ (legendreTransformToReal H) q)).inverse := by
  rw [← fderiv_gradient]
  exact ((hc.strictConvexOn hθ).hasFDerivAt_gradient_legendreTransformToReal_of_superlinear
    (hc.tendsto_div_norm_cocompact_atTop hθ) hd
    (hc.isInvertible_hessianOperator hθ univ_mem hd hd')).fderiv

end StrongConvexOn

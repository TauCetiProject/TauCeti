/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.HermitianBarrier
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature

/-!
# The gradient term of the Hermitian barrier at solutions of the Dirac equation

Let `V` be flat four-space with a constant orthogonal complex structure `J` and Kähler form `ω`,
let `u₀` be a constant unit spinor in the canonical eigenspace, `P_α u₀ = u₀`, and let the real
curvature `F = -db` of a connection `d + i b` satisfy Taubes's curvature equation
`F + ⋆F = (r / 4) ω - q(Ψ) - η` for the spinor `Ψ = √r (α u₀ + β)`, with `β` in the
complementary eigenspace, `P_α β = 0`. If `Ψ` solves the flat Dirac equation, the Hermitian part
`B(v, v) = F(v, J v)` of the curvature satisfies the barrier identity

`Δ (B(v, v)) = (|Ψ|² / 2) B(v, v) + Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ + (d δ η)(v, J v)`

(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_of_flatDirac_eq_zero`), and the
minimum principle bounds `B` from below as soon as the gradient term and the forcing term are
bounded above (`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero`, in the
namespace `TauCeti.SeibergWitten`). This file bounds the gradient term by the covariant derivative
of `β`.

**The splitting.** The covariant derivative of `Ψ` is `√r ((∇_w α) u₀ + ∇_w β)`, and `∇_w β`
stays in the complementary eigenspace, which is orthogonal to `u₀`. So the cross terms drop out, and
with `θ = ∂bar_a α (v)` and `∂_a α (v) = ∇_v α - θ`,

`Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ = r (|θ|² - |∂_a α (v)|²) + r Im ⟪∇_{J v} β, ∇_v β⟫`

(`TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_eq`). No Dirac equation is used
here. On the canonical line, `β = 0` and `θ = 0`, this is the gradient term `-r |∇_v α|²` of the
barrier identity for flat limits.

**The bound.** The Dirac equation bounds `∂bar_a α` by the covariant derivative of `β`,
`‖∂bar_a α‖ ≤ |∇β|` with `|∇β|² = ∑ₖ |∇_{eₖ} β|²`
(`TauCeti.SeibergWitten.norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero`). Since `u₀` is
constant, this estimate applies in any orthonormal basis, with no rank assumption on the positive
half-spinors. As `J` is an isometry, both `|θ|²` and `Im ⟪∇_{J v} β, ∇_v β⟫` are bounded above by
`|∇β|² |v|²`. Hence

`Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ ≤ -r |∂_a α (v)|² + 2 r |∇β|² |v|²`

(`TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero`): the
gradient term is negative up to a multiple of `r |∇β|²`, the quantity that Taubes's coarse
gradient bound `|∇_a α|² + r |∇β|² ≤ C r w₊ + C` controls.

**The lower bound.** Consequently, over a compact set `K` in a ball of radius `R₀`, if
`2 r |∇β|² + (d δ η)(v, J v) ≤ k` for unit vectors `v` and `B ≥ m` on the frontier of `K`, then
`B(v, v) ≥ (min m 0 - k R₀² / 8) |v|²` on `K`, the zeros of `α` included
(`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le`, in the
namespace `TauCeti.SeibergWitten`). Through the least eigenvalue `⟪ω, F⟫ / 2 - |F⁻| / √2` of `B`
this gives Taubes's refined bound on the anti-self-dual curvature,
`|F⁻| ≤ (r / (4 √2)) (w₊ + |β|²) + |η| / 2 + √2 (k R₀² / 8 - min m 0)`, `w₊ = max (1 - |α|²) 0`
(`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_sum_norm_covariantDeriv_sq_le`).

As in `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.HermitianBarrier`, the model is flat: `J`
and `u₀` are constant and there is no background curvature.

## Main results

* `TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_eq`: the splitting of the gradient
  term along the canonical line and its complement.
* `TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero`: the bound
  `Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ ≤ -r |∂_a α (v)|² + 2 r |∇β|² |v|²` at solutions of the Dirac equation.
* `min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le`, in
  `TauCeti.SeibergWitten`: the lower bound on the Hermitian part of the curvature from a bound on
  `2 r |∇β|²` and the forcing.
* `TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_sum_norm_covariantDeriv_sq_le`: the
  resulting refined bound on the anti-self-dual curvature.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4, the refined curvature
  estimate).
-/

public section

open CliffordAlgebra Module Complex Filter Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [hV : Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {u₀ : positiveHalfSpinors o ρ}
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {β : V → positiveHalfSpinors o ρ} {r : ℝ}

/-! ### The splitting of the gradient term -/

/-- The covariant derivative of `Ψ = √r (α u₀ + β)` is `√r ((∇_w α) u₀ + ∇_w β)`. -/
private theorem covariantDeriv_sqrt_smul_add_apply {x : V} (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) (w : V) :
    covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x w =
      ((√r : ℝ) : ℂ) • (covariantDeriv b α x w • u₀ + covariantDeriv b β x w) := by
  rw [covariantDeriv_const_smul, covariantDeriv_add (hα.smul_const u₀) hβ, _root_.smul_apply,
    _root_.add_apply, covariantDeriv_smul_const hα]

variable [FiniteDimensional ℂ W]
  {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)

include hρ hu₀ hu₀₁ in
/-- **The gradient term of the Hermitian barrier, split along the canonical line.** Let `u₀` be a
unit spinor in the canonical eigenspace, `P_α u₀ = u₀`, and suppose `P_α β = 0` near `x`.
Put `Ψ = √r (α u₀ + β)` with `r ≥ 0`. With `θ = ∂bar_a α (v)` and
`∂_a α (v) = ∇_v α - θ`,

`Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ = r (|θ|² - |∂_a α (v)|²) + r Im ⟪∇_{J v} β, ∇_v β⟫`

at `x`, for every vector `v`. -/
theorem im_inner_covariantDeriv_sqrt_smul_add_eq (hr : 0 ≤ r) {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0) (v : V) :
    (⟪covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x (J v),
        covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x v⟫_ℂ).im =
      r * (‖covariantDBar J b α x v‖ ^ 2 -
          ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2) +
        r * (⟪covariantDeriv b β x (J v), covariantDeriv b β x v⟫_ℂ).im := by
  -- The covariant derivative of `β` stays orthogonal to `u₀`.
  have hP (w : V) : cliffordProjection o ρ J.kahlerForm (covariantDeriv b β x w) = 0 := by
    rw [← covariantDeriv_continuousLinearMap_comp _ hβ,
      covariantDeriv_eq_zero_of_eventuallyEq hβP, zero_apply]
  have h₁ (w : V) : ⟪u₀, covariantDeriv b β x w⟫_ℂ = 0 :=
    inner_eq_zero_of_cliffordProjection o hρ hu₀ (hP w)
  have h₂ (w : V) : ⟪covariantDeriv b β x w, u₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h₁, map_zero]
  have hu : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₀₁]
    simp
  have hs : starRingEnd ℂ ((√r : ℝ) : ℂ) * ((√r : ℝ) : ℂ) = r := by
    rw [conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt hr]
  -- `Im (∇_v α conj (∇_{J v} α)) = |θ|² - |∂_a α (v)|²`.
  have hα' : (covariantDeriv b α x v * starRingEnd ℂ (covariantDeriv b α x (J v))).im =
      ‖covariantDBar J b α x v‖ ^ 2 -
        ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2 := by
    have h := im_conj_covariantDeriv_mul_covariantDeriv_apply J b α x v
    rw [← conj_conj (covariantDeriv b α x v), ← map_mul, conj_im, conj_conj]
    linarith
  rw [covariantDeriv_sqrt_smul_add_apply hα hβ, covariantDeriv_sqrt_smul_add_apply hα hβ,
    inner_smul_left, inner_smul_right, ← mul_assoc, hs]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h₁, h₂, hu,
    mul_zero, mul_one, add_zero, zero_add, im_ofReal_mul, add_im]
  rw [hα']
  ring

/-! ### The bound at solutions of the Dirac equation -/

variable (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {κ : Type*} [Fintype κ]
  (e : OrthonormalBasis κ ℝ V)

include hQ hρ hu₀ hu₀₁ hJ

/-- The flat Dirac equation for `α u₀ + β`, with `u₀` constant, bounds `∂bar_a α` on a vector by
the covariant derivative of `β`: `|∂bar_a α (v)|² ≤ |∇β|² |v|²`. -/
private theorem norm_covariantDBar_apply_sq_le_of_flatDirac_eq_zero {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (hD : flatDirac ρ b (fun y ↦ α y • (u₀ : W) + (β y : W)) x = 0) (v : V) :
    ‖covariantDBar J b α x v‖ ^ 2 ≤ (∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) * ‖v‖ ^ 2 := by
  have hS : 0 ≤ ∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2 := by positivity
  have hcoe (w : V) : covariantDeriv b (fun y ↦ (β y : W)) x w = covariantDeriv b β x w :=
    covariantDeriv_continuousLinearMap_comp (positiveHalfSpinors o ρ).subtypeL hβ w
  have hβ' : DifferentiableAt ℝ (fun y ↦ (β y : W)) x :=
    ((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).differentiableAt.comp x hβ
  rw [flatDirac_eq_sum ρ e, covariantDeriv_add (hα.smul_const (u₀ : W)) hβ'] at hD
  simp only [_root_.add_apply, covariantDeriv_smul_const hα, hcoe] at hD
  have hθ := norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero hQ hJ e hρ hu₀
    (covariantDeriv b α x) (covariantDBar_apply J b α x) hD
  simp only [hu₀₁, mul_one, Submodule.norm_coe] at hθ
  calc ‖covariantDBar J b α x v‖ ^ 2 ≤ (‖covariantDBar J b α x‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((covariantDBar J b α x).le_opNorm v) 2
    _ ≤ √(∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by
        rw [mul_pow]
        gcongr
    _ = (∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) * ‖v‖ ^ 2 := by rw [Real.sq_sqrt hS]

/-- **The gradient term of the Hermitian barrier at solutions of the Dirac equation.** Let `u₀` be a
unit spinor in the canonical eigenspace. Suppose `P_α β = 0` near `x` and let
`Ψ = √r (α u₀ + β)`, `r ≥ 0`, solve the flat Dirac equation at `x`. With `∂_a α = ∇_a α - ∂bar_a α`
and `|∇β|² = ∑ₖ |∇_{eₖ} β|²`,

`Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ ≤ -r |∂_a α (v)|² + 2 r |∇β|² |v|²`

at `x`, for every vector `v`. -/
theorem im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero (hr : 0 ≤ r) {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0)
    (hD : flatDirac ρ b
      (fun y ↦ (((((√r : ℝ) : ℂ) • (α y • u₀ + β y) : positiveHalfSpinors o ρ)) : W)) x = 0)
    (v : V) :
    (⟪covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x (J v),
        covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x v⟫_ℂ).im ≤
      -r * ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2 +
        2 * r * (∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [im_inner_covariantDeriv_sqrt_smul_add_eq hρ hu₀ hu₀₁ hr hα hβ hβP v]
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  set S := ∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2
  -- Read in `W`, `α u₀ + β` solves the Dirac equation at `x`.
  have hD' : flatDirac ρ b (fun y ↦ α y • (u₀ : W) + (β y : W)) x = 0 := by
    have hfun : (fun y ↦ (((((√r : ℝ) : ℂ) • (α y • u₀ + β y) : positiveHalfSpinors o ρ)) : W)) =
        ((√r : ℝ) : ℂ) • fun y ↦ α y • (u₀ : W) + (β y : W) := by
      funext y
      simp
    rw [hfun, flatDirac_smul] at hD
    exact (smul_eq_zero.1 hD).resolve_left (by simpa using (Real.sqrt_pos.2 hr').ne')
  have hθv := norm_covariantDBar_apply_sq_le_of_flatDirac_eq_zero hQ hρ hu₀ hu₀₁ hJ e
    hα hβ hD' v
  -- `J` is an isometry, and the operator norm of `∇β` is at most `|∇β|`.
  have hJv := AlmostComplexStructure.norm_apply hJ v
  have hop : ‖covariantDeriv b β x‖ ^ 2 ≤ S :=
    ContinuousLinearMap.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis _ e
  have hββ : (⟪covariantDeriv b β x (J v), covariantDeriv b β x v⟫_ℂ).im ≤ S * ‖v‖ ^ 2 := by
    calc (⟪covariantDeriv b β x (J v), covariantDeriv b β x v⟫_ℂ).im
        ≤ ‖covariantDeriv b β x (J v)‖ * ‖covariantDeriv b β x v‖ :=
          (im_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (‖covariantDeriv b β x‖ * ‖J v‖) * (‖covariantDeriv b β x‖ * ‖v‖) :=
          mul_le_mul ((covariantDeriv b β x).le_opNorm _) ((covariantDeriv b β x).le_opNorm _)
            (norm_nonneg _) (by positivity)
      _ = ‖covariantDeriv b β x‖ ^ 2 * ‖v‖ ^ 2 := by rw [hJv]; ring
      _ ≤ S * ‖v‖ ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left hθv hr'.le, mul_le_mul_of_nonneg_left hββ hr'.le]

/-! ### The lower bound on the Hermitian part of the curvature -/

/-- **The lower bound on the Hermitian part of the curvature from a bound on `r |∇β|²`.** Let
`0 ≤ r`, and on an open set `U` let `Ψ = √r (α u₀ + β)` solve the flat Dirac equation, for a unit
spinor `u₀` in the canonical eigenspace and a field `β` in its complement. Let the
real curvature `F = -db` satisfy `F + ⋆F = (r / 4) ω - q(Ψ) - η`, with `b` of class `C³` and `α`,
`β` of class `C²` on `U`. Let `K ⊆ U` be compact and contained in the closed ball of radius `R₀`
about `y₀`, and suppose that `2 r |∇β|² + (d δ η)(v, J v) ≤ k` for unit vectors `v` over `K`,
where `|∇β|² = ∑ₖ |∇_{eₖ} β|²` and `k ≥ 0`. If the Hermitian part `B` of `F` satisfies
`B(v, v) ≥ m` for unit vectors `v` over the frontier of `K`, then
`B(v, v) ≥ (min m 0 - k R₀² / 8) ‖v‖²` for every `v` over all of `K`, the zeros of `α`
included. -/
theorem min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le
    (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, flatDirac ρ b
      (fun z ↦ (((((√r : ℝ) : ℂ) • (α z • u₀ + β z) : positiveHalfSpinors o ρ)) : W)) y = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hV.out.symm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hV.out.symm (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      2 * r * ∑ i, ‖covariantDeriv b β y (e i)‖ ^ 2 +
        extDeriv (o.codifferential (l := 2) hV.out.symm fun z ↦ alternatingFormEquiv V 2 (η z)) y
          ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, (min m 0 - k * R₀ ^ 2 / 8) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  have hΨ : ContDiffOn ℝ 2 (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) U :=
    ((hα.smul contDiffOn_const).add hβ).const_smul _
  refine min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero hQ hV.out.symm hρ
    hV.out.symm hU hb hΨ hD hF hK hKU hKR hk (fun y hy v hv ↦ ?_) hbdry
  -- The gradient term is at most `2 r |∇β|²` on unit vectors.
  have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU hy)
  have h := im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero hQ hρ hu₀ hu₀₁ hJ e
    hr ((hα.differentiableOn (by norm_num)).differentiableAt hyU)
    ((hβ.differentiableOn (by norm_num)).differentiableAt hyU) (eventually_of_mem hyU hβP)
    (hD y (hKU hy)) v
  rw [mem_sphere_zero_iff_norm.1 hv, one_pow, mul_one] at h
  have : 0 ≤ r * ‖covariantDeriv b α y v - covariantDBar J b α y v‖ ^ 2 := by positivity
  linarith [hRK y hy v hv]

/-- **The refined anti-self-dual curvature bound from a bound on `r |∇β|²`.** Under the hypotheses
of `min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le`, the
anti-self-dual part `F⁻ = (F - ⋆F) / 2` of the real curvature `F = -db` satisfies

`‖F⁻‖ ≤ (r / (4 √2)) (w₊ + |β|²) + ‖η‖ / 2 + √2 (k R₀² / 8 - min m 0)`,  `w₊ = max (1 - |α|²) 0`,

at every point of `K`, the zeros of `α` included. -/
theorem norm_smul_sub_hodgeStar_le_of_sum_norm_covariantDeriv_sq_le
    (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, flatDirac ρ b
      (fun z ↦ (((((√r : ℝ) : ℂ) • (α z • u₀ + β z) : positiveHalfSpinors o ρ)) : W)) y = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hV.out.symm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hV.out.symm (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      2 * r * ∑ i, ‖covariantDeriv b β y (e i)‖ ^ 2 +
        extDeriv (o.codifferential (l := 2) hV.out.symm fun z ↦ alternatingFormEquiv V 2 (η z)) y
          ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (-extDeriv b y) -
        o.hodgeStar hV.out.symm ((alternatingFormEquiv V 2).symm (-extDeriv b y)))‖ ≤
      r / (4 * √2) * (max (1 - ‖α y‖ ^ 2) 0 + ‖β y‖ ^ 2) + ‖η y‖ / 2 +
        √2 * (k * R₀ ^ 2 / 8 - min m 0) := by
  intro y hy
  have hB := min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le hQ hρ
    hu₀ hu₀₁ hJ e hr hU hb hα hβ hβP hD hF hK hKU hKR hk hRK hbdry hy
  -- A nonzero canonical spinor forces every unitary frame to have orientation `o`.
  obtain ⟨f, hf⟩ := J.exists_adapted_orthonormalBasis (J.norm_apply hJ) 2 hV.out
  have h₀ : J (f 0) = f 1 := (hf 0).symm
  have h₂₃ : J (f 2) = f 3 := (hf 1).symm
  have he : f.toBasis.orientation = o := by
    rcases f.toBasis.orientation_eq_or_eq_neg o with h | h
    · exact h.symm
    · have hu : u₀ = 0 := Subtype.ext
        (AlmostComplexStructure.eq_zero_of_bivectorExterior_apply_of_orientation_eq_neg
          hQ h₀ h₂₃ h (ρ := ρ) (μ := -2 * I) (by simp)
          (ψ := ⟨(u₀ : W), by rw [← positiveHalfSpinors_eq_eigenspace]; exact u₀.property⟩)
          (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀))
      simp [hu] at hu₀₁
  -- The lower bound `B ≥ -C g` with `C = k R₀² / 8 - min m 0` feeds the pointwise bound.
  have h := norm_smul_sub_hodgeStar_le_mul_max_add h₀ h₂₃ hQ hV.out.symm he
    (φ := α y • u₀) (β := β y) (F := (alternatingFormEquiv V 2).symm (-extDeriv b y))
    (η := η y) (by rw [map_smul, hu₀]) (hβP y (hKU hy)) hr (hF y (hKU hy))
    (C := k * R₀ ^ 2 / 8 - min m 0) fun v ↦ by convert hB v using 1; ring
  rwa [norm_smul (α y), hu₀₁, mul_one] at h

end TauCeti.SeibergWitten

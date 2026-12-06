/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.D1p0.W1p
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.RealEuclidean
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Closed
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-!
# Meyers' `W^{1,p}` theory on domains where the Laplacian is `W^{1,q}`-regular

Let `Ω ⊆ ℝⁿ` be open of finite measure and let `2 ≤ q`. Suppose that the Laplacian is
`W^{1,q}`-regular on `Ω` with constant `K`: every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against test
functions, with `H ∈ L^q(Ω; ℝⁿ)`, has `‖∇w‖_q ≤ K ‖H‖_q`. On a bounded `C¹` domain this holds for
every finite `q > 2` (the case `a = 1` of
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`). Let `a`
be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ`, not necessarily symmetric or
continuous. This file proves Meyers' Theorem 1 in this setting: the Dirichlet problem for
`-div (a ∇u) = div F` is well posed in `W^{1,p}_0(Ω)` for exponents `p` near `2` on both sides,
with an explicit range and constant.

For `0 < θ < 1` put `1 / p = (1 - θ) / 2 + θ / q`, `κ = (2 K) ^ θ` and `ρ = √(1 - (λ / Λ)²)`, and
suppose `κ ρ < 1`. Then:

* **Above `2`.** Every `v ∈ H¹₀(Ω)` with `-div (a ∇v) = -div G` and `G ∈ Lᵖ(Ω)` has
  `‖∇v‖_p ≤ κ (λ / Λ²) ‖G‖_p / (1 - κ ρ)`
  (`TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacian`).
* **Below `2`.** For the Hölder conjugate `p'` of `p`, every weak solution `u ∈ W^{1,p'}_0(Ω)`
  satisfies the same bound in `L^{p'}`
  (`TauCeti.PDE.eLpNorm_gradient_le_of_laplacian_of_holderConjugate`), and for every
  `F ∈ L^{p'}(Ω)` there is exactly one such solution
  (`TauCeti.PDE.existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_laplacian`).
  Here a weak solution is tested against every `v ∈ H¹₀(Ω)` with `∇v ∈ Lᵖ(Ω)`, as in
  `existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_eLpNorm_gradient_le`.

As the ellipticity ratio `Λ / λ` grows, `ρ → 1` and the admissible `θ`, hence `p` and `p'`, shrink
to `2`. Some such degeneration is unavoidable: by Meyers' planar example, the range of exponents in
Meyers' local estimate shrinks to `2` as the ratio grows
(`TauCeti.PDE.tendsto_atTop_nhds_zero_of_forall_memLp_gradient_ball`).

## The argument

This is Meyers' perturbation argument. Uniform ellipticity makes `ξ ↦ ξ - (λ / Λ²) a ξ` a
contraction with constant `ρ`
(`TauCeti.PDE.UniformlyEllipticOn.norm_sub_smul_toEuclideanCLM_apply_le`), so
`-div (a ∇v) = -div G` is the fixed-point equation

`∇v = P (∇v - (λ / Λ²) a ∇v + (λ / Λ²) G)`,

where `P` is the orthogonal projection of `L²(Ω; ℝⁿ)` onto `D^{1,2}_0(Ω)`
(`TauCeti.d1p0Submodule`), the closure of the gradients of test functions: `P H = ∇w` for the
solution `w ∈ H¹₀(Ω)` of `-Δw = -div H`. The map on the right is a contraction of `L²`, since
`‖P‖ ≤ 1`. The projection has norm at most `1` on `L²` and at most `K` on `L^q` by hypothesis, so
by the Riesz–Thorin theorem for real operators
(`TauCeti.eLpNorm_apply_le_rpow_mul_two_mul_rpow_mul_eLpNorm`) it has norm at most `κ = (2 K) ^ θ`
on `Lᵖ`. When `κ ρ < 1`, the ball `‖f‖_p ≤ κ (λ / Λ²) ‖G‖_p / (1 - κ ρ)` is mapped into itself,
and it is closed in `L²` (`TauCeti.isClosed_setOf_eLpNorm_le`), so it contains the fixed point
`∇v`. The range below `2` follows by duality from the range above `2` for the adjoint coefficient
`aᵀ` (`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`).

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206, Theorem 1.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Distributions Gradient

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-! ### The projection onto gradients -/

section Projection

/-- Pairing with the gradient of an embedded test function is pairing with its classical
gradient. -/
private theorem setIntegral_inner_gradient_ofTestFunctionₗ
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (φ : 𝓓(Omega, ℝ)) :
    ∫ x in Omega, ⟪g x, W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪g x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- The orthogonal projection onto `D^{1,2}_0(Ω)`, the closure of the gradients of test functions,
sends `h` to `∇v` for `v ∈ H¹₀(Ω)` as soon as `h - ∇v` is orthogonal to the gradients of test
functions. -/
private theorem starProjection_d1p0Submodule_eq
    {h : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)} {v : W1p mu Omega 2}
    (hv : v ∈ w1p0Submodule mu Omega 2)
    (heq : ∀ φ : 𝓓(Omega, ℝ), ⟪W1p.gradient v, W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ)⟫_ℝ =
      ⟪h, W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ)⟫_ℝ) :
    (d1p0Submodule mu Omega 2).toSubmodule.starProjection h = W1p.gradient v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (W1p.gradient_mem_d1p0Submodule hv) fun w hw => ?_
  have hs : IsClosed {w : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) |
      ⟪h - W1p.gradient v, w⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  rw [← SetLike.mem_coe, ClosedSubmodule.coe_toSubmodule, coe_d1p0Submodule] at hw
  refine closure_minimal ?_ hs hw
  rintro _ ⟨φ, rfl⟩
  rw [Set.mem_ofPred_eq, inner_sub_left, ← W1p.gradient_ofTestFunctionₗ (mu := mu), heq, sub_self]

end Projection

variable [DecidableEq ι]

/-- **Uniformly elliptic coefficients are close to a multiple of the identity.** If `a` is
uniformly elliptic with constants `0 < λ ≤ Λ` at `x`, then `ξ ↦ ξ - (λ / Λ²) a(x) ξ` is a
contraction: `‖ξ - (λ / Λ²) a(x) ξ‖ ≤ √(1 - (λ / Λ)²) ‖ξ‖`. So `-div (a ∇u)` is a perturbation of
the Laplacian `-(Λ² / λ) Δ` of relative size `√(1 - (λ / Λ)²) < 1`. -/
theorem UniformlyEllipticOn.norm_sub_smul_toEuclideanCLM_apply_le {X : Type*} {Ω : Set X}
    {a : X → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) ξ‖ ≤
      √(1 - (lam / Lam) ^ 2) * ‖ξ‖ := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)
  have hlam := h.pos
  have hLam : 0 < Lam := hlam.trans_le h.le
  have hq : lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A ξ⟫_ℝ := by
    simpa only [A, Matrix.inner_toEuclideanCLM, Matrix.toQuadraticForm'_apply] using
      h.lower_bound hx ξ
  have hA : ‖A ξ‖ ≤ Lam * ‖ξ‖ := by
    refine (A.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]
    exact h.opNorm_matrixBilinearForm_le hx
  have hsq : ‖ξ - (lam / Lam ^ 2) • A ξ‖ ^ 2 ≤ (1 - (lam / Lam) ^ 2) * ‖ξ‖ ^ 2 := by
    rw [@norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hA2 : ‖A ξ‖ ^ 2 ≤ Lam ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hA 2
    calc ‖ξ‖ ^ 2 - 2 * (lam / Lam ^ 2 * ⟪ξ, A ξ⟫_ℝ) + (lam / Lam ^ 2 * ‖A ξ‖) ^ 2
        ≤ ‖ξ‖ ^ 2 - 2 * (lam / Lam ^ 2 * (lam * ‖ξ‖ ^ 2)) +
            (lam / Lam ^ 2) ^ 2 * (Lam ^ 2 * ‖ξ‖ ^ 2) := by
          rw [mul_pow]
          gcongr
      _ = (1 - (lam / Lam) ^ 2) * ‖ξ‖ ^ 2 := by
          field_simp
          ring
  have h1 : 0 ≤ 1 - (lam / Lam) ^ 2 := by
    rw [sub_nonneg, div_pow, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hlam.le h.le 2
  calc ‖ξ - (lam / Lam ^ 2) • A ξ‖ = √(‖ξ - (lam / Lam ^ 2) • A ξ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((1 - (lam / Lam) ^ 2) * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(1 - (lam / Lam) ^ 2) * ‖ξ‖ := by
        rw [Real.sqrt_mul h1, Real.sqrt_sq (norm_nonneg _)]


/-- The energy form without lower-order terms as the integral of `⟪a ∇v, ∇w⟫`. -/
private theorem energyFormH1_zero_zero_eq_setIntegral_inner (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v w : W1p mu Omega 2) :
    energyFormH1 a 0 0 v w = ∫ x in Omega,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (W1p.gradient v x), W1p.gradient w x⟫_ℝ ∂mu := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, matrixBilinearForm_apply]

/-! ### The gradient projection on `L^q` -/

section Laplacian

variable {q : ℝ≥0∞} {K : ℝ≥0}

/-- If the Laplacian is `W^{1,q}`-regular on `Ω` with constant `K`, the projection onto gradients
is bounded by `K` on `L² ∩ L^q`: it sends `f` to the gradient of the solution `v ∈ H¹₀(Ω)` of
`-Δv = -div f`. -/
private theorem memLp_starProjection_and_eLpNorm_le_of_laplacian (hfin : mu Omega ≠ ∞)
    (hlap : ∀ (v : W1p mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      v ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 v
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp G q (mu.restrict Omega) →
      MemLp (W1p.gradient v) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient v) q (mu.restrict Omega) ≤ K * eLpNorm G q (mu.restrict Omega))
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f q (mu.restrict Omega)) :
    MemLp ((d1p0Submodule mu Omega 2).toSubmodule.starProjection f) q (mu.restrict Omega) ∧
      eLpNorm ((d1p0Submodule mu Omega 2).toSubmodule.starProjection f) q (mu.restrict Omega) ≤
        K * eLpNorm f q (mu.restrict Omega) := by
  -- In dimension zero every field vanishes.
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : g = 0 :=
      funext fun _ => Subsingleton.elim _ _
    rw [h0 ⇑((d1p0Submodule mu Omega 2).toSubmodule.starProjection f), eLpNorm_zero]
    exact ⟨MemLp.zero, zero_le⟩
  -- The solution `v ∈ H¹₀(Ω)` of `-Δv = -div f`.
  obtain ⟨v, hv⟩ := (uniformlyEllipticOn_const_one_one (n := ι)
    (Omega : Set (EuclideanSpace ℝ ι))).exists_forall_energyFormH1_eq_divergence_of_measure_ne_top
      aestronglyMeasurable_const hfin (Lp.memLp f).neg
  have htest (φ : 𝓓(Omega, ℝ)) : energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0
      (v : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪f x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    rw [hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, ← integral_neg]
    simp only [Pi.neg_apply, inner_neg_left, neg_neg]
    exact setIntegral_inner_gradient_ofTestFunctionₗ _ φ
  have hP : (d1p0Submodule mu Omega 2).toSubmodule.starProjection f =
      W1p.gradient (v : W1p mu Omega 2) :=
    starProjection_d1p0Submodule_eq v.property fun φ => by
      rw [L2.inner_def, L2.inner_def, setIntegral_inner_gradient_ofTestFunctionₗ,
        setIntegral_inner_gradient_ofTestFunctionₗ, ← htest,
        energyFormH1_zero_zero_eq_setIntegral_inner, ← setIntegral_inner_gradient_ofTestFunctionₗ]
      simp
  rw [hP]
  exact hlap v f v.property htest hf

/-- If the Laplacian is `W^{1,q}`-regular on `Ω` with constant `K`, the projection onto gradients
restricts to an operator on `L^q` of norm at most `K`. -/
private theorem exists_opNorm_le_and_ae_eq_starProjection_of_laplacian
    [IsFiniteMeasure (mu.restrict Omega)] (hq : 2 ≤ q) [Fact (1 ≤ q)]
    (hlap : ∀ (v : W1p mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      v ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 v
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp G q (mu.restrict Omega) →
      MemLp (W1p.gradient v) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient v) q (mu.restrict Omega) ≤ K * eLpNorm G q (mu.restrict Omega)) :
    ∃ S₁ : Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega) →L[ℝ]
        Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega), ‖S₁‖ ≤ K ∧
      ∀ g, ⇑(S₁ g) =ᵐ[mu.restrict Omega] ⇑((d1p0Submodule mu Omega 2).toSubmodule.starProjection
        (Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hq g)) := by
  have hfin : mu Omega ≠ ∞ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (mu.restrict Omega) univ
  set P := (d1p0Submodule mu Omega 2).toSubmodule.starProjection
  have hPq (g : Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega)) :=
    memLp_starProjection_and_eLpNorm_le_of_laplacian hfin hlap
      (Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hq g)
      (by rw [Lp.coeFn_ofExponentLEL]; exact Lp.memLp g)
  have hPq_ae (g : Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega)) :
      ⇑((hPq g).1.toLp _) =ᵐ[mu.restrict Omega]
        ⇑(P (Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hq g)) :=
    (hPq g).1.coeFn_toLp
  let S₁ : Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega) →L[ℝ]
      Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega) :=
    LinearMap.mkContinuous
      { toFun g := (hPq g).1.toLp _
        map_add' g g' := by
          refine Lp.ext ?_
          filter_upwards [hPq_ae (g + g'), hPq_ae g, hPq_ae g',
            Lp.coeFn_add ((hPq g).1.toLp _) ((hPq g').1.toLp _),
            Lp.coeFn_add (P (Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hq g))
              (P (Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hq g'))] with x h₁ h₂ h₃ h₄ h₅
          rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add, map_add, h₅, Pi.add_apply]
        map_smul' c g := by
          refine Lp.ext ?_
          filter_upwards [hPq_ae (c • g), hPq_ae g, Lp.coeFn_smul c ((hPq g).1.toLp _),
            Lp.coeFn_smul c (P (Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hq g))]
            with x h₁ h₂ h₃ h₄
          rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂, map_smul, map_smul, h₄,
            Pi.smul_apply] }
      K fun g => by
        have hle := (hPq g).2
        rw [Lp.coeFn_ofExponentLEL] at hle
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def]
        rw [eLpNorm_congr_ae (hPq_ae g), ← ENNReal.coe_toReal K, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top g))
          hle
  exact ⟨S₁, LinearMap.mkContinuous_norm_le _ K.coe_nonneg _, hPq_ae⟩

/-- **Interpolation.** If the Laplacian is `W^{1,q}`-regular on `Ω` with constant `K`, then for
`1 / p = (1 - θ) / 2 + θ / q`, `0 < θ < 1`, the projection onto gradients is bounded by
`(2 K) ^ θ` on `L² ∩ Lᵖ`. -/
private theorem eLpNorm_starProjection_le_of_laplacian (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : ∀ (v : W1p mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      v ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 v
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp G q (mu.restrict Omega) →
      MemLp (W1p.gradient v) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient v) q (mu.restrict Omega) ≤ K * eLpNorm G q (mu.restrict Omega))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {p : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f p (mu.restrict Omega)) :
    eLpNorm ((d1p0Submodule mu Omega 2).toSubmodule.starProjection f) p (mu.restrict Omega) ≤
      ((2 * K) ^ θ : ℝ≥0) * eLpNorm f p (mu.restrict Omega) := by
  have : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  set P := (d1p0Submodule mu Omega 2).toSubmodule.starProjection
  obtain ⟨S₁, hS₁, hS₁P⟩ := exists_opNorm_le_and_ae_eq_starProjection_of_laplacian hq hlap
  -- The projection on `L²` and its restriction to `L^q` agree on common elements.
  have hcompat (f₀ : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
      (f₁ : Lp (EuclideanSpace ℝ ι) q (mu.restrict Omega)) (h : ⇑f₀ =ᵐ[mu.restrict Omega] ⇑f₁) :
      ⇑(P f₀) =ᵐ[mu.restrict Omega] ⇑(S₁ f₁) := by
    have h₀ : Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hq f₁ = f₀ :=
      Lp.ext (by rw [Lp.coeFn_ofExponentLEL]; exact h.symm)
    rw [← h₀]
    exact (hS₁P f₁).symm
  have h := eLpNorm_apply_le_rpow_mul_two_mul_rpow_mul_eLpNorm P S₁ hcompat hθ hp hp
    (M₀ := 1) (Submodule.starProjection_norm_le _) hS₁ f hf
  rwa [NNReal.one_rpow, one_mul] at h

end Laplacian

/-! ### Perturbation of the Laplacian -/

section Perturbation

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

omit [mu.IsAddHaarMeasure] in
/-- The field `ξ ↦ ξ - (λ / Λ²) a ξ` applied to an `Lʳ` field `g` is a.e. strongly measurable and
has `Lʳ` norm at most `√(1 - (λ / Λ)²) ‖g‖_r`. -/
private theorem aestronglyMeasurable_and_eLpNorm_sub_smul_toEuclideanCLM_le
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (r : ℝ≥0∞)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : AEStronglyMeasurable g (mu.restrict Omega)) :
    AEStronglyMeasurable
        (fun x => g x - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x))
        (mu.restrict Omega) ∧
      eLpNorm (fun x => g x - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x)) r
          (mu.restrict Omega) ≤
        ENNReal.ofReal √(1 - (lam / Lam) ^ 2) * eLpNorm g r (mu.restrict Omega) := by
  have hm : AEStronglyMeasurable
      (fun x => g x - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x))
      (mu.restrict Omega) :=
    hg.sub (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable ha).prodMk hg)).fun_const_smul _)
  refine ⟨hm, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm ?_ r⟩
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  exact h.norm_sub_smul_toEuclideanCLM_apply_le hx (g x)

omit [mu.IsAddHaarMeasure] in
/-- The flux `a ∇v` of an `L²` field is an `L²` field. -/
private theorem memLp_toEuclideanCLM_apply
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {r : ℝ≥0∞}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : MemLp g r (mu.restrict Omega)) :
    MemLp (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x)) r (mu.restrict Omega) := by
  refine hg.of_le_mul (c := Lam)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable ha).prodMk
        hg.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)).le_opNorm (g x)).trans ?_
  rw [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]
  exact mul_le_mul_of_nonneg_right (h.opNorm_matrixBilinearForm_le hx) (norm_nonneg _)

omit [mu.IsAddHaarMeasure] in
/-- The datum `f - (λ / Λ²) a f + (λ / Λ²) G` of the fixed-point equation is an `L²` field. -/
private theorem memLp_sub_smul_add_smul
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    MemLp (fun x => f x - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (f x) +
      (lam / Lam ^ 2) • G x) 2 (mu.restrict Omega) := by
  have h₁ : MemLp (fun x => (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (f x)) 2
      (mu.restrict Omega) :=
    (memLp_toEuclideanCLM_apply h ha (Lp.memLp f)).const_smul (lam / Lam ^ 2)
  have h₂ : MemLp (fun x => (lam / Lam ^ 2) • G x) 2 (mu.restrict Omega) :=
    hG.const_smul (lam / Lam ^ 2)
  exact ((Lp.memLp f).sub h₁).add h₂

/-- The datum `f - (λ / Λ²) a f + (λ / Λ²) G` of the fixed-point equation, as an element of
`L²`. -/
private def perturbedDatum (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) :=
  (memLp_sub_smul_add_smul h ha hG f).toLp _

omit [mu.IsAddHaarMeasure] in
private theorem coeFn_perturbedDatum
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ⇑(perturbedDatum h ha hG f) =ᵐ[mu.restrict Omega] fun x =>
      f x - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (f x) + (lam / Lam ^ 2) • G x :=
  (memLp_sub_smul_add_smul h ha hG f).coeFn_toLp

omit [mu.IsAddHaarMeasure] in
/-- The perturbed datum is a contraction of `L²` with constant `√(1 - (λ / Λ)²)`. -/
private theorem norm_perturbedDatum_sub_le
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f f' : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ‖perturbedDatum h ha hG f - perturbedDatum h ha hG f'‖ ≤ √(1 - (lam / Lam) ^ 2) * ‖f - f'‖ := by
  have hae : ⇑(perturbedDatum h ha hG f - perturbedDatum h ha hG f') =ᵐ[mu.restrict Omega]
      fun x =>
        (f - f') x - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) ((f - f') x) := by
    filter_upwards [Lp.coeFn_sub (perturbedDatum h ha hG f) (perturbedDatum h ha hG f'),
      coeFn_perturbedDatum h ha hG f, coeFn_perturbedDatum h ha hG f', Lp.coeFn_sub f f']
      with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, Pi.sub_apply, map_sub, smul_sub]
    abel
  have hle := (aestronglyMeasurable_and_eLpNorm_sub_smul_toEuclideanCLM_le h ha 2
    (Lp.aestronglyMeasurable (f - f'))).2
  rw [← eLpNorm_congr_ae hae] at hle
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle

omit [mu.IsAddHaarMeasure] in
/-- The `Lᵖ` norm of the perturbed datum: `‖f - (λ / Λ²) a f + (λ / Λ²) G‖_p` is at most
`√(1 - (λ / Λ)²) ‖f‖_p + (λ / Λ²) ‖G‖_p`. -/
private theorem eLpNorm_perturbedDatum_le
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    eLpNorm (perturbedDatum h ha hG f) p (mu.restrict Omega) ≤
      ENNReal.ofReal √(1 - (lam / Lam) ^ 2) * eLpNorm f p (mu.restrict Omega) +
        ENNReal.ofReal (lam / Lam ^ 2) * eLpNorm G p (mu.restrict Omega) := by
  obtain ⟨-, hle⟩ := aestronglyMeasurable_and_eLpNorm_sub_smul_toEuclideanCLM_le h ha p
    (Lp.aestronglyMeasurable f)
  rw [eLpNorm_congr_ae (coeFn_perturbedDatum h ha hG f)]
  refine (eLpNorm_add_le hp).trans (add_le_add hle ?_)
  rw [← Pi.smul_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (by have := h.pos; positivity)]

/-- **The fixed-point equation.** A solution `v ∈ H¹₀(Ω)` of `-div (a ∇v) = -div G` satisfies
`∇v = P (∇v - (λ / Λ²) a ∇v + (λ / Λ²) G)`, where `P` is the projection onto gradients: it solves
`-Δv = -div (∇v - (λ / Λ²) a ∇v + (λ / Λ²) G)`. -/
private theorem starProjection_perturbedDatum_gradient
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) {v : W1p mu Omega 2} (hv : v ∈ w1p0Submodule mu Omega 2)
    (hvG : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) :
    (d1p0Submodule mu Omega 2).toSubmodule.starProjection
      (perturbedDatum h ha hG (W1p.gradient v)) = W1p.gradient v := by
  refine starProjection_d1p0Submodule_eq hv fun φ => ?_
  set ψ := W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ)
  have h₁ := Lp.memLp (W1p.gradient v)
  have h₂ := memLp_toEuclideanCLM_apply h ha h₁
  have hψ := Lp.memLp ψ
  -- Testing the equation of `v` with `φ`: `∫ ⟪a ∇v, ∇φ⟫ = ∫ ⟪G, ∇φ⟫`.
  have hflux : ∫ x in Omega, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (W1p.gradient v x), ψ x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪G x, ψ x⟫_ℝ ∂mu := by
    rw [← energyFormH1_zero_zero_eq_setIntegral_inner, hvG,
      setIntegral_inner_gradient_ofTestFunctionₗ]
  have hrhs : ∫ x in Omega, ⟪perturbedDatum h ha hG (W1p.gradient v) x, ψ x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪W1p.gradient v x - (lam / Lam ^ 2) •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (W1p.gradient v x) + (lam / Lam ^ 2) • G x,
          ψ x⟫_ℝ ∂mu :=
    integral_congr_ae ((coeFn_perturbedDatum h ha hG (W1p.gradient v)).mono fun x hx => by
      simp only [hx])
  rw [L2.inner_def, L2.inner_def, hrhs]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have i₁ : Integrable (fun x => ⟪W1p.gradient v x, ψ x⟫_ℝ) (mu.restrict Omega) :=
    h₁.integrable_inner_of_holderConjugate hψ
  have i₂ : Integrable (fun x => (lam / Lam ^ 2) *
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (W1p.gradient v x), ψ x⟫_ℝ) (mu.restrict Omega) :=
    (h₂.integrable_inner_of_holderConjugate hψ).const_mul _
  have i₃ : Integrable (fun x => (lam / Lam ^ 2) * ⟪G x, ψ x⟫_ℝ) (mu.restrict Omega) :=
    (hG.integrable_inner_of_holderConjugate hψ).const_mul _
  rw [integral_add (i₁.sub' i₂) i₃, integral_sub i₁ i₂, integral_const_mul, integral_const_mul,
    hflux]
  ring

variable {q : ℝ≥0∞} {K : ℝ≥0}

/-- **The invariant `Lᵖ` ball.** With `κ = (2 K) ^ θ` the bound of the projection onto gradients on
`Lᵖ` and `ρ = √(1 - (λ / Λ)²)`, if `κ ρ < 1` then `f ↦ P (f - (λ / Λ²) a f + (λ / Λ²) G)` maps the
ball `‖f‖_p ≤ R`, `R = κ (λ / Λ²) ‖G‖_p / (1 - κ ρ)`, of `L²` into itself. -/
private theorem eLpNorm_starProjection_perturbedDatum_le (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : ∀ (v : W1p mu Omega 2) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      v ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 v
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp G q (mu.restrict Omega) →
      MemLp (W1p.gradient v) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient v) q (mu.restrict Omega) ≤ K * eLpNorm G q (mu.restrict Omega))
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹) (hp2 : 2 ≤ p)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2) < 1)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hGp : MemLp G p (mu.restrict Omega))
    (hG : MemLp G 2 (mu.restrict Omega)) {f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)}
    (hf : eLpNorm f p (mu.restrict Omega) ≤ ENNReal.ofReal ((2 * K : ℝ) ^ θ * (lam / Lam ^ 2) /
      (1 - (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm G p (mu.restrict Omega)) :
    eLpNorm ((d1p0Submodule mu Omega 2).toSubmodule.starProjection (perturbedDatum h ha hG f)) p
        (mu.restrict Omega) ≤
      ENNReal.ofReal ((2 * K : ℝ) ^ θ * (lam / Lam ^ 2) /
        (1 - (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm G p (mu.restrict Omega) := by
  set κ : ℝ := (2 * K : ℝ) ^ θ
  set ρ := √(1 - (lam / Lam) ^ 2)
  set c := lam / Lam ^ 2
  have hκ : 0 ≤ κ := by positivity
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hc : 0 ≤ c := by have := h.pos; positivity
  have hpd := eLpNorm_perturbedDatum_le h ha hG (one_le_two.trans hp2) f
  have hmem : MemLp (perturbedDatum h ha hG f) p (mu.restrict Omega) :=
    memLp_iff.2 (hpd.trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf.trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top hGp.eLpNorm_lt_top)),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGp.eLpNorm_lt_top⟩))
  have hκ' : ((((2 : ℝ≥0) * K) ^ θ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal κ := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_ofNat]
  refine (eLpNorm_starProjection_le_of_laplacian hfin hq hlap hθ hp _ hmem).trans ?_
  rw [hκ']
  calc ENNReal.ofReal κ * eLpNorm (perturbedDatum h ha hG f) p (mu.restrict Omega)
      ≤ ENNReal.ofReal κ * (ENNReal.ofReal ρ * (ENNReal.ofReal (κ * c / (1 - κ * ρ)) *
          eLpNorm G p (mu.restrict Omega)) + ENNReal.ofReal c * eLpNorm G p (mu.restrict Omega)) :=
        by gcongr; exact hpd.trans (by gcongr)
    _ = ENNReal.ofReal (κ * c / (1 - κ * ρ)) * eLpNorm G p (mu.restrict Omega) := by
        rw [← mul_assoc (ENNReal.ofReal ρ), ← ENNReal.ofReal_mul hρ, ← add_mul,
          ← ENNReal.ofReal_add (by have := sub_pos.2 hsmall; positivity) hc, ← mul_assoc,
          ← ENNReal.ofReal_mul hκ]
        congr 2
        field_simp [(sub_pos.2 hsmall).ne']
        ring

end Perturbation

/-! ### Meyers' theorem -/

section Meyers

variable {q : ℝ≥0∞} {K : ℝ≥0} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

/-- **Meyers' estimate above `2` on a domain where the Laplacian is `W^{1,q}`-regular.** Let `Ω`
have finite measure and let `2 ≤ q`. Suppose the Laplacian is `W^{1,q}`-regular on `Ω` with
constant `K`: every `w ∈ H¹₀(Ω)` with `-Δw = -div H` against test functions, `H ∈ L^q(Ω)`, has
`‖∇w‖_q ≤ K ‖H‖_q`. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ`, not
necessarily symmetric, and let `1 / p = (1 - θ) / 2 + θ / q` with `0 < θ < 1` small enough that

`κ ρ < 1`, where `κ = (2 K) ^ θ` and `ρ = √(1 - (λ / Λ)²)`.

Then every `v ∈ H¹₀(Ω)` with `-div (a ∇v) = -div G` against test functions and `G ∈ Lᵖ(Ω)` has
`∇v ∈ Lᵖ(Ω)` and

`‖∇v‖_p ≤ κ (λ / Λ²) ‖G‖_p / (1 - κ ρ)`.

The admissible exponents `p > 2` shrink to `2` as the ellipticity ratio `Λ / λ` grows, since then
`ρ → 1`. This is the range above `2` of Meyers' Theorem 1. -/
theorem memLp_gradient_and_eLpNorm_gradient_le_of_laplacian (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : ∀ (w : W1p mu Omega 2) (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      w ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp H q (mu.restrict Omega) →
      MemLp (W1p.gradient w) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient w) q (mu.restrict Omega) ≤ K * eLpNorm H q (mu.restrict Omega))
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2) < 1) {v : W1p mu Omega 2}
    (hv : v ∈ w1p0Submodule mu Omega 2) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hvG : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hG : MemLp G p (mu.restrict Omega)) :
    MemLp (W1p.gradient v) p (mu.restrict Omega) ∧
      eLpNorm (W1p.gradient v) p (mu.restrict Omega) ≤
        ENNReal.ofReal ((2 * K : ℝ) ^ θ * (lam / Lam ^ 2) /
          (1 - (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm G p (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  have hp2 : 2 ≤ p := by
    have hmem := mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hp
    rw [uIcc_of_le hq] at hmem
    exact hmem.1
  have hG2 : MemLp G 2 (mu.restrict Omega) := hG.mono_exponent hp2
  set R := ENNReal.ofReal ((2 * K : ℝ) ^ θ * (lam / Lam ^ 2) /
    (1 - (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm G p (mu.restrict Omega)
  -- `∇v` is the fixed point of the contraction `f ↦ P (f - (λ / Λ²) a f + (λ / Λ²) G)` of `L²`.
  have hρ1 : √(1 - (lam / Lam) ^ 2) < 1 := by
    have : 0 < (lam / Lam) ^ 2 := by have := h.pos; have := h.pos.trans_le h.le; positivity
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hΦ : ContractingWith ⟨_, Real.sqrt_nonneg (1 - (lam / Lam) ^ 2)⟩
      fun f => (d1p0Submodule mu Omega 2).toSubmodule.starProjection (perturbedDatum h ha hG2 f) :=
    ⟨hρ1, LipschitzWith.of_dist_le_mul fun f f' => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (Submodule.norm_starProjection_apply_le _ _).trans
        (norm_perturbedDatum_sub_le h ha hG2 f f')⟩
  have hfix := starProjection_perturbedDatum_gradient h ha hG2 hv hvG
  -- Its iterates from `0` stay in the closed `Lᵖ` ball of radius `R`, and converge to `∇v`.
  have hlim := hΦ.tendsto_iterate_fixedPoint 0
  rw [← hΦ.fixedPoint_unique hfix] at hlim
  have hle : eLpNorm (W1p.gradient v) p (mu.restrict Omega) ≤ R := by
    refine (isClosed_setOf_eLpNorm_le 2 p R).mem_of_tendsto hlim (.of_forall fun n => ?_)
    induction n with
    | zero =>
      rw [Set.mem_ofPred_eq, Function.iterate_zero_apply, eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),
        eLpNorm_zero]
      exact zero_le
    | succ n ih =>
      rw [Set.mem_ofPred_eq, Function.iterate_succ_apply']
      exact eLpNorm_starProjection_perturbedDatum_le hfin hq hlap h ha hθ hp hp2 hsmall hG hG2 ih
  exact ⟨memLp_iff.2 (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top)),
    hle⟩

/-- **Meyers' estimate below `2` on a domain where the Laplacian is `W^{1,q}`-regular.** In the
setting of `TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacian`, let `p'` be the
Hölder conjugate of `p`, so `q' ≤ p' ≤ 2`. Every `u ∈ W^{1,p'}_0(Ω)` with
`∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ Lᵖ(Ω)` satisfies

`‖∇u‖_{p'} ≤ κ (λ / Λ²) ‖F‖_{p'} / (1 - κ ρ)`,

with `κ = (2 K) ^ θ` and `ρ = √(1 - (λ / Λ)²)`. The test functions include `C_c^∞(Ω)`, and every
`u ∈ H¹₀(Ω)` solving the equation against all of `H¹₀(Ω)` is such a solution
(`TauCeti.W1p0.ofExponentLEL`). This is the range below `2` of Meyers' Theorem 1: by duality, it is
the estimate above `2` for the adjoint coefficient `aᵀ`. -/
theorem eLpNorm_gradient_le_of_laplacian_of_holderConjugate [Nonempty ι] (hfin : mu Omega ≠ ∞)
    (hq : 2 ≤ q)
    (hlap : ∀ (w : W1p mu Omega 2) (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      w ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp H q (mu.restrict Omega) →
      MemLp (W1p.gradient w) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient w) q (mu.restrict Omega) ≤ K * eLpNorm H q (mu.restrict Omega))
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2) < 1) {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    [p'.HolderConjugate p] {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p'}
    (hu : ∀ v : W1p0 mu Omega 2,
      MemLp (W1p.gradient (v : W1p mu Omega 2)) p (mu.restrict Omega) →
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient (u : W1p mu Omega p') x) ∂mu =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    eLpNorm (W1p.gradient (u : W1p mu Omega p')) p' (mu.restrict Omega) ≤
      ENNReal.ofReal ((2 * K : ℝ) ^ θ * (lam / Lam ^ 2) /
        (1 - (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2))) * eLpNorm F p' (mu.restrict Omega) := by
  refine eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose h ha hfin
    (fun v g _ hgp hv => ?_) hu
  -- The adjoint solution `v` solves `-div (aᵀ ∇v) = -div (-g)` against test functions.
  have htest (φ : 𝓓(Omega, ℝ)) : energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p mu Omega 2)
      (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪(-g) x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    simpa using energyFormH1_ofTestFunctionₗ_eq_of_forall_w1p0 (f := 0)
      (fun w => by simpa using hv w) φ
  have hadj := memLp_gradient_and_eLpNorm_gradient_le_of_laplacian hfin hq hlap h.transpose
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha) hθ hp hsmall v.property htest
    hgp.neg
  rwa [eLpNorm_neg] at hadj

/-- **Meyers' well-posedness below `2` on a domain where the Laplacian is `W^{1,q}`-regular.** In
the setting of `TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacian`, let `p'` be the
Hölder conjugate of `p`. For every `F ∈ L^{p'}(Ω; ℝⁿ)`, which need not be square integrable, the
Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly one solution
`u ∈ W^{1,p'}_0(Ω)` in the sense that `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with
`∇v ∈ Lᵖ(Ω)`; it obeys the estimate of
`TauCeti.PDE.eLpNorm_gradient_le_of_laplacian_of_holderConjugate`. -/
theorem existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_laplacian
    [Nonempty ι] (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : ∀ (w : W1p mu Omega 2) (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      w ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp H q (mu.restrict Omega) →
      MemLp (W1p.gradient w) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient w) q (mu.restrict Omega) ≤ K * eLpNorm H q (mu.restrict Omega))
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - (lam / Lam) ^ 2) < 1) {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    [p'.HolderConjugate p] {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F p' (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega p', ∀ v : W1p0 mu Omega 2,
      MemLp (W1p.gradient (v : W1p mu Omega 2)) p (mu.restrict Omega) →
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient (u : W1p mu Omega p') x) ∂mu =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have hp2 : 2 ≤ p := by
    have hmem := mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hp
    rw [uIcc_of_le hq] at hmem
    exact hmem.1
  exact existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_eLpNorm_gradient_le
    ((ENNReal.HolderConjugate.ne_top_iff_ne_one p' p).2 (ENNReal.one_lt_two.trans_le hp2).ne')
    (ENNReal.HolderConjugate.le_two hp2) hfin h ha ENNReal.ofReal_ne_top
    (fun _ _ hu => eLpNorm_gradient_le_of_laplacian_of_holderConjugate hfin hq hlap h ha hθ hp
      hsmall hu) hF

end Meyers

end PDE

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
public import TauCeti.Analysis.Sobolev.D1p0.W1p
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.DirichletProblem.HomogeneousSobolev
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.PDE.Ellipticity.OperatorNorm
import TauCeti.Analysis.PDE.EnergyForm.HolderConjugate
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.RieszThorin.RealEuclidean
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-!
# Meyers' `W^{1,p}` theory on domains where the Laplacian is `W^{1,q}`-regular

Let `Ω ⊆ ℝⁿ` be open of finite measure and let `2 ≤ q`. Suppose that the Laplacian is
`W^{1,q}`-regular on `Ω` with constant `K` (`TauCeti.PDE.LaplacianW1qRegular`): every `w ∈ H¹₀(Ω)`
solving `-Δw = -div H` against test functions, with `H ∈ L^q(Ω; ℝⁿ)`, has `‖∇w‖_q ≤ K ‖H‖_q`. On a
bounded `C¹` domain this holds for every finite `q > 2`
(`TauCeti.PDE.exists_laplacianW1qRegular_of_hasC1GraphBoundary`). Let `a` be measurable and
uniformly elliptic on `Ω` in the almost-everywhere inverse-coercive sense
(`TauCeti.PDE.IsUniformlyEllipticAE`) with constants `0 < λ ≤ Λ`: for almost every `x ∈ Ω` and
every `ξ`, `ξ · a(x)ξ ≥ λ ‖ξ‖²` and `ξ · a(x)⁻¹ξ ≥ Λ⁻¹ ‖ξ‖²`. It need not be symmetric or
continuous. This file proves Meyers' Theorem 1 in this setting, for exponents near `2` with an
explicit range and constant: above `2`, an `Lᵖ` estimate for the gradients of the `H¹₀(Ω)`
solutions of `-div (a ∇v) = -div G`; below `2`, well-posedness of the Dirichlet problem for
`-div (a ∇u) = div F` in `W^{1,p'}_0(Ω)`.

For `0 < θ < 1` put `1 / p = (1 - θ) / 2 + θ / q`, `κ = (2 K) ^ θ` and `ρ = √(1 - λ / Λ)`, and
suppose `κ ρ < 1`. Then:

* **Above `2`.** Every `v ∈ H¹₀(Ω)` with `-div (a ∇v) = -div G` and `G ∈ Lᵖ(Ω)` has
  `‖∇v‖_p ≤ κ Λ⁻¹ ‖G‖_p / (1 - κ ρ)`
  (`TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular`).
* **Below `2`.** For the Hölder conjugate `p'` of `p`, every weak solution `u ∈ W^{1,p'}_0(Ω)`
  satisfies the same bound in `L^{p'}`
  (`TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1qRegular_of_holderConjugate`), and for every
  `F ∈ L^{p'}(Ω)` there is exactly one such solution
  (`existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_laplacianW1qRegular`).
  Here a weak solution is tested against every `v ∈ H¹₀(Ω)` with `∇v ∈ Lᵖ(Ω)`, as in
  `existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_eLpNorm_gradient_le`.
* **The usual weak solutions.** If the Laplacian is moreover `W^{1,q}_0`-regular
  (`TauCeti.PDE.LaplacianW1q0Regular`), so that the `H¹₀(Ω)` solutions above lie in
  `W^{1,q}_0(Ω)`, then the `v ∈ H¹₀(Ω)` with `∇v ∈ Lᵖ(Ω)` are, up to their gradients, the elements
  of `W^{1,p}_0(Ω)` (`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_laplacianW1q0Regular`). So
  the estimate and well-posedness below `2` hold for the solutions `u ∈ W^{1,p'}_0(Ω)` of
  `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,p}_0(Ω)`
  (`TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1q0Regular_of_holderConjugate` and
  `existsUnique_forall_energyFormIntegral_eq_divergence_of_laplacianW1q0Regular`). For this,
  the projection `P` below sends indicator functions to gradients of `W^{1,q}_0(Ω) ⊆ W^{1,p}_0(Ω)`
  functions, is bounded in `Lᵖ`, and the gradients of `W^{1,p}_0(Ω)` are closed in `Lᵖ(Ω)`
  (`TauCeti.W1p.isClosed_gradient_w1p0Submodule`), so `P ∇v = ∇v` is such a gradient.

These hypotheses hold for all `p` and `p'` in a neighbourhood of `2` depending only on `q`, `K`, `λ`
and `Λ`, with a uniform constant: this is
`TauCeti.PDE.exists_forall_memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular` above `2`
and `TauCeti.PDE.exists_forall_existsUnique_and_eLpNorm_gradient_le_of_laplacianW1q0Regular` below
`2`.

A field with the pointwise operator bounds `ξ · a ξ ≥ λ ‖ξ‖²` and `|η · a ξ| ≤ M ‖η‖ ‖ξ‖`
(`TauCeti.PDE.UniformlyEllipticOn`) is inverse-coercive with `Λ = M² / λ`
(`TauCeti.PDE.UniformlyEllipticOn.isUniformlyEllipticAE`). For it `ρ = √(1 - (λ / M)²)` and
`Λ⁻¹ = λ / M²`.

As the ellipticity ratio `Λ / λ` grows, `ρ → 1` and the admissible `θ`, hence `p` and `p'`, shrink
to `2`. Some such degeneration is unavoidable: by Meyers' planar example, the range of exponents in
Meyers' local estimate shrinks to `2` as the ratio grows
(`TauCeti.PDE.tendsto_atTop_nhds_zero_of_forall_memLp_gradient_ball`).

## The argument

This is Meyers' perturbation argument. Inverse coercivity gives `‖a ξ‖² ≤ Λ ξ · a ξ`, which makes
`ξ ↦ ξ - Λ⁻¹ a ξ` a contraction with constant `ρ`
(`TauCeti.PDE.norm_sub_inv_smul_toEuclideanCLM_apply_le`), so
`-div (a ∇v) = -div G` is the fixed-point equation

`∇v = P (∇v - Λ⁻¹ a ∇v + Λ⁻¹ G)`,

where `P` is the orthogonal projection of `L²(Ω; ℝⁿ)` onto `D^{1,2}_0(Ω)`
(`TauCeti.d1p0Submodule`), the closure of the gradients of test functions: `P H = ∇w` for the
solution `w ∈ H¹₀(Ω)` of `-Δw = -div H`
(`TauCeti.PDE.starProjection_d1p0Submodule_eq_of_forall_energyFormH1_eq`). The map on the right
is a contraction of `L²`, since `‖P‖ ≤ 1`. The projection has norm at most `1` on `L²` and at
most `K` on `L^q` by hypothesis, so by the Riesz–Thorin theorem for real operators
(`TauCeti.eLpNorm_apply_le_rpow_mul_two_mul_rpow_mul_eLpNorm`) it has norm at most `κ = (2 K) ^ θ`
on `Lᵖ`. When `κ ρ < 1`, the ball `‖f‖_p ≤ κ Λ⁻¹ ‖G‖_p / (1 - κ ρ)` is mapped into itself,
and it is closed in `L²`, since the `Lᵖ` norm is lower semicontinuous on `L²`
(`TauCeti.lowerSemicontinuous_eLpNorm_Lp`), so it contains the fixed point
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

variable [DecidableEq ι]

/-! ### `W^{1,q}`-regularity of the Laplacian -/

variable (mu Omega) in
/-- **`W^{1,q}`-regularity of the Laplacian.** The Laplacian is `W^{1,q}`-regular on `Ω` with
constant `K` if every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against test functions, with
`H ∈ L^q(Ω; ℝⁿ)`, has `‖∇w‖_q ≤ K ‖H‖_q`. On a bounded `C¹` domain this holds for every finite
`q > 2`, with some constant `K` (`TauCeti.PDE.exists_laplacianW1qRegular_of_hasC1GraphBoundary`). -/
def LaplacianW1qRegular (q : ℝ≥0∞) (K : ℝ≥0) : Prop :=
  ∀ w : W1p mu Omega 2, w ∈ w1p0Submodule mu Omega 2 →
    ∀ H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
          (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp H q (mu.restrict Omega) →
      eLpNorm (W1p.gradient w) q (mu.restrict Omega) ≤ K * eLpNorm H q (mu.restrict Omega)

variable {q : ℝ≥0∞} {K : ℝ≥0}

/-- The defining property of `TauCeti.PDE.LaplacianW1qRegular`. -/
theorem laplacianW1qRegular_iff : LaplacianW1qRegular mu Omega q K ↔
    ∀ w : W1p mu Omega 2, w ∈ w1p0Submodule mu Omega 2 →
      ∀ H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
            (W1p.ofTestFunctionₗ mu Omega 2 φ) =
          ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
        MemLp H q (mu.restrict Omega) →
        eLpNorm (W1p.gradient w) q (mu.restrict Omega) ≤ K * eLpNorm H q (mu.restrict Omega) :=
  Iff.rfl

/-- If the Laplacian is `W^{1,q}`-regular with constant `K`, every `w ∈ H¹₀(Ω)` solving
`-Δw = -div H` against test functions, with `H ∈ L^q(Ω; ℝⁿ)`, has `‖∇w‖_q ≤ K ‖H‖_q`. -/
theorem LaplacianW1qRegular.eLpNorm_gradient_le (hlap : LaplacianW1qRegular mu Omega q K)
    {w : W1p mu Omega 2} (hw : w ∈ w1p0Submodule mu Omega 2)
    {H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hwH : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
        (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hH : MemLp H q (mu.restrict Omega)) :
    eLpNorm (W1p.gradient w) q (mu.restrict Omega) ≤ K * eLpNorm H q (mu.restrict Omega) :=
  hlap w hw H hwH hH

variable (mu Omega) in
/-- **`W^{1,q}_0`-regularity of the Laplacian.** The Laplacian is `W^{1,q}_0`-regular on `Ω` with
constant `K` if it is `W^{1,q}`-regular with constant `K` (`TauCeti.PDE.LaplacianW1qRegular`) and
moreover every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against test functions, with
`H ∈ L^q(Ω; ℝⁿ)`, has the gradient of an element of `W^{1,q}_0(Ω)`. On a bounded `C¹` domain this
holds for every finite `q > 2`, with some constant `K`
(`TauCeti.PDE.exists_laplacianW1q0Regular_of_hasC1GraphBoundary`). -/
def LaplacianW1q0Regular (q : ℝ≥0∞) [Fact (1 ≤ q)] (K : ℝ≥0) : Prop :=
  LaplacianW1qRegular mu Omega q K ∧
    ∀ w : W1p mu Omega 2, w ∈ w1p0Submodule mu Omega 2 →
      ∀ H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
            (W1p.ofTestFunctionₗ mu Omega 2 φ) =
          ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
        MemLp H q (mu.restrict Omega) →
        ∃ w' : W1p0 mu Omega q,
          W1p.gradient (w' : W1p mu Omega q) =ᵐ[mu.restrict Omega] W1p.gradient w

/-- The defining property of `TauCeti.PDE.LaplacianW1q0Regular`. -/
theorem laplacianW1q0Regular_iff [Fact (1 ≤ q)] : LaplacianW1q0Regular mu Omega q K ↔
    LaplacianW1qRegular mu Omega q K ∧
      ∀ w : W1p mu Omega 2, w ∈ w1p0Submodule mu Omega 2 →
        ∀ H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
          (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
              (W1p.ofTestFunctionₗ mu Omega 2 φ) =
            ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
          MemLp H q (mu.restrict Omega) →
          ∃ w' : W1p0 mu Omega q,
            W1p.gradient (w' : W1p mu Omega q) =ᵐ[mu.restrict Omega] W1p.gradient w :=
  Iff.rfl

/-- A `W^{1,q}_0`-regular Laplacian is `W^{1,q}`-regular. -/
theorem LaplacianW1q0Regular.laplacianW1qRegular [Fact (1 ≤ q)]
    (hlap : LaplacianW1q0Regular mu Omega q K) : LaplacianW1qRegular mu Omega q K :=
  hlap.1

/-- If the Laplacian is `W^{1,q}_0`-regular, every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against
test functions, with `H ∈ L^q(Ω; ℝⁿ)`, has the gradient of an element of `W^{1,q}_0(Ω)`. -/
theorem LaplacianW1q0Regular.exists_gradient_ae_eq [Fact (1 ≤ q)]
    (hlap : LaplacianW1q0Regular mu Omega q K)
    {w : W1p mu Omega 2} (hw : w ∈ w1p0Submodule mu Omega 2)
    {H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hwH : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 w
        (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hH : MemLp H q (mu.restrict Omega)) :
    ∃ w' : W1p0 mu Omega q,
      W1p.gradient (w' : W1p mu Omega q) =ᵐ[mu.restrict Omega] W1p.gradient w :=
  hlap.2 w hw H hwH hH

/-! ### The gradient projection on `L^q` -/

section Laplacian

/-- The projection onto gradients sends `f ∈ L²(Ω; ℝⁿ)` to the gradient of the solution
`v ∈ H¹₀(Ω)` of `-Δv = -div f`. -/
private theorem exists_forall_energyFormH1_eq_and_starProjection_eq [Nonempty ι]
    (hfin : mu Omega ≠ ∞) (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ∃ v : W1p0 mu Omega 2, (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0
        (v : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ) =
          ∫ x in Omega, ⟪f x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) ∧
      (d1p0Submodule mu Omega 2).toSubmodule.starProjection f =
        W1p.gradient (v : W1p mu Omega 2) := by
  obtain ⟨v, hv⟩ := (uniformlyEllipticOn_const_one_one (n := ι)
    (Omega : Set (EuclideanSpace ℝ ι))).exists_forall_energyFormH1_eq_divergence_of_measure_ne_top
      aestronglyMeasurable_const hfin (Lp.memLp f).neg
  have htest (φ : 𝓓(Omega, ℝ)) : energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0
      (v : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪f x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    rw [hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, ← integral_neg]
    simp only [Pi.neg_apply, inner_neg_left, neg_neg]
    exact W1p.setIntegral_inner_gradient_ofTestFunctionₗ _ φ
  exact ⟨v, htest, starProjection_d1p0Submodule_eq_of_forall_energyFormH1_eq v.property htest⟩

/-- If the Laplacian is `W^{1,q}`-regular on `Ω` with constant `K`, the projection onto gradients
is bounded by `K` on `L² ∩ L^q`: it sends `f` to the gradient of the solution `v ∈ H¹₀(Ω)` of
`-Δv = -div f`. -/
private theorem memLp_starProjection_and_eLpNorm_le_of_laplacianW1qRegular (hfin : mu Omega ≠ ∞)
    (hlap : LaplacianW1qRegular mu Omega q K)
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
  obtain ⟨v, htest, hPv⟩ := exists_forall_energyFormH1_eq_and_starProjection_eq hfin f
  rw [hPv]
  have hle := hlap.eLpNorm_gradient_le v.property htest hf
  refine ⟨?_, hle⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
    exact memLp_zero_iff.2 ⟨Lp.aestronglyMeasurable _, measure_lt_top _ _⟩
  exact (memLp_iff_eLpNorm_of_ne_zero hq0).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top))

/-- **Interpolation.** If the Laplacian is `W^{1,q}`-regular on `Ω` with constant `K`, then for
`1 / p = (1 - θ) / 2 + θ / q`, `0 < θ < 1`, the projection onto gradients is bounded by
`(2 K) ^ θ` on `L² ∩ Lᵖ`. -/
private theorem eLpNorm_starProjection_le_of_laplacianW1qRegular (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : LaplacianW1qRegular mu Omega q K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {p : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f p (mu.restrict Omega)) :
    eLpNorm ((d1p0Submodule mu Omega 2).toSubmodule.starProjection f) p (mu.restrict Omega) ≤
      ((2 * K) ^ θ : ℝ≥0) * eLpNorm f p (mu.restrict Omega) := by
  have : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  set P := (d1p0Submodule mu Omega 2).toSubmodule.starProjection
  -- The projection restricts to an operator on `L^q` of norm at most `K`.
  obtain ⟨S₁, hS₁, hS₁P⟩ := Lp.exists_opNorm_le_and_ae_eq_of_eLpNorm_le hq P.toLinearMap
    fun f hf => (memLp_starProjection_and_eLpNorm_le_of_laplacianW1qRegular hfin hlap f hf).2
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
/-- The field `ξ ↦ ξ - Λ⁻¹ a ξ` applied to an `Lʳ` field `g` is a.e. strongly measurable and
has `Lʳ` norm at most `√(1 - λ / Λ) ‖g‖_r`. -/
private theorem aestronglyMeasurable_and_eLpNorm_sub_smul_toEuclideanCLM_le
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (r : ℝ≥0∞)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : AEStronglyMeasurable g (mu.restrict Omega)) :
    AEStronglyMeasurable
        (fun x => g x - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x))
        (mu.restrict Omega) ∧
      eLpNorm (fun x => g x - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x)) r
          (mu.restrict Omega) ≤
        ENNReal.ofReal √(1 - lam / Lam) * eLpNorm g r (mu.restrict Omega) := by
  have hm : AEStronglyMeasurable
      (fun x => g x - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (g x))
      (mu.restrict Omega) :=
    hg.sub (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable ha).prodMk hg)).fun_const_smul _)
  refine ⟨hm, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm ?_ r⟩
  filter_upwards [h.ae_bounds] with x hx
  exact norm_sub_inv_smul_toEuclideanCLM_apply_le h.pos h.le hx.1 hx.2 (g x)

omit [mu.IsAddHaarMeasure] in
/-- The datum `f - Λ⁻¹ a f + Λ⁻¹ G` of the fixed-point equation is an `L²` field. -/
private theorem memLp_sub_smul_add_smul
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    MemLp (fun x => f x - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (f x) +
      Lam⁻¹ • G x) 2 (mu.restrict Omega) := by
  have h₁ : MemLp (fun x => Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (f x)) 2
      (mu.restrict Omega) :=
    (h.memLp_toEuclideanCLM_apply ha (Lp.memLp f)).const_smul Lam⁻¹
  have h₂ : MemLp (fun x => Lam⁻¹ • G x) 2 (mu.restrict Omega) :=
    hG.const_smul Lam⁻¹
  exact ((Lp.memLp f).sub h₁).add h₂

/-- The datum `f - Λ⁻¹ a f + Λ⁻¹ G` of the fixed-point equation, as an element of
`L²`. -/
private def perturbedDatum
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) :=
  (memLp_sub_smul_add_smul h ha hG f).toLp _

omit [mu.IsAddHaarMeasure] in
private theorem coeFn_perturbedDatum
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ⇑(perturbedDatum h ha hG f) =ᵐ[mu.restrict Omega] fun x =>
      f x - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (f x) + Lam⁻¹ • G x :=
  (memLp_sub_smul_add_smul h ha hG f).coeFn_toLp

omit [mu.IsAddHaarMeasure] in
/-- The perturbed datum is a contraction of `L²` with constant `√(1 - λ / Λ)`. -/
private theorem norm_perturbedDatum_sub_le
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) (f f' : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ‖perturbedDatum h ha hG f - perturbedDatum h ha hG f'‖ ≤ √(1 - lam / Lam) * ‖f - f'‖ := by
  have hae : ⇑(perturbedDatum h ha hG f - perturbedDatum h ha hG f') =ᵐ[mu.restrict Omega]
      fun x =>
        (f - f') x - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) ((f - f') x) := by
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
/-- The `Lᵖ` norm of the perturbed datum: `‖f - Λ⁻¹ a f + Λ⁻¹ G‖_p` is at most
`√(1 - λ / Λ) ‖f‖_p + Λ⁻¹ ‖G‖_p`. -/
private theorem eLpNorm_perturbedDatum_le
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    eLpNorm (perturbedDatum h ha hG f) p (mu.restrict Omega) ≤
      ENNReal.ofReal √(1 - lam / Lam) * eLpNorm f p (mu.restrict Omega) +
        ENNReal.ofReal Lam⁻¹ * eLpNorm G p (mu.restrict Omega) := by
  obtain ⟨-, hle⟩ := aestronglyMeasurable_and_eLpNorm_sub_smul_toEuclideanCLM_le h ha p
    (Lp.aestronglyMeasurable f)
  rw [eLpNorm_congr_ae (coeFn_perturbedDatum h ha hG f)]
  refine (eLpNorm_add_le hp).trans (add_le_add hle ?_)
  rw [← Pi.smul_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.2 (h.pos.le.trans h.le))]

/-- **The fixed-point equation.** A solution `v ∈ H¹₀(Ω)` of `-div (a ∇v) = -div G` satisfies
`∇v = P (∇v - Λ⁻¹ a ∇v + Λ⁻¹ G)`, where `P` is the projection onto gradients: it solves
`-Δv = -div (∇v - Λ⁻¹ a ∇v + Λ⁻¹ G)`. -/
private theorem starProjection_perturbedDatum_gradient
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (mu.restrict Omega)) {v : W1p mu Omega 2} (hv : v ∈ w1p0Submodule mu Omega 2)
    (hvG : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) :
    (d1p0Submodule mu Omega 2).toSubmodule.starProjection
      (perturbedDatum h ha hG (W1p.gradient v)) = W1p.gradient v := by
  refine starProjection_d1p0Submodule_eq hv fun φ => ?_
  set ψ := W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ)
  have h₁ := Lp.memLp (W1p.gradient v)
  have h₂ := h.memLp_toEuclideanCLM_apply ha h₁
  have hψ := Lp.memLp ψ
  -- Testing the equation of `v` with `φ`: `∫ ⟪a ∇v, ∇φ⟫ = ∫ ⟪G, ∇φ⟫`.
  have hflux : ∫ x in Omega, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (W1p.gradient v x), ψ x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪G x, ψ x⟫_ℝ ∂mu := by
    rw [← energyFormH1_zero_zero_eq_setIntegral_inner, hvG,
      W1p.setIntegral_inner_gradient_ofTestFunctionₗ]
  have hrhs : ∫ x in Omega, ⟪perturbedDatum h ha hG (W1p.gradient v) x, ψ x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪W1p.gradient v x - Lam⁻¹ •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (W1p.gradient v x) + Lam⁻¹ • G x,
          ψ x⟫_ℝ ∂mu :=
    integral_congr_ae ((coeFn_perturbedDatum h ha hG (W1p.gradient v)).mono fun x hx => by
      simp only [hx])
  rw [L2.inner_def, L2.inner_def, hrhs]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have i₁ : Integrable (fun x => ⟪W1p.gradient v x, ψ x⟫_ℝ) (mu.restrict Omega) :=
    h₁.integrable_inner_of_holderConjugate hψ
  have i₂ : Integrable (fun x => Lam⁻¹ *
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) (W1p.gradient v x), ψ x⟫_ℝ) (mu.restrict Omega) :=
    (h₂.integrable_inner_of_holderConjugate hψ).const_mul _
  have i₃ : Integrable (fun x => Lam⁻¹ * ⟪G x, ψ x⟫_ℝ) (mu.restrict Omega) :=
    (hG.integrable_inner_of_holderConjugate hψ).const_mul _
  rw [integral_add (i₁.sub' i₂) i₃, integral_sub i₁ i₂, integral_const_mul, integral_const_mul,
    hflux]
  ring

variable {q : ℝ≥0∞} {K : ℝ≥0}

/-- **The invariant `Lᵖ` ball.** With `κ = (2 K) ^ θ` the bound of the projection onto gradients on
`Lᵖ` and `ρ = √(1 - λ / Λ)`, if `κ ρ < 1` then `f ↦ P (f - Λ⁻¹ a f + Λ⁻¹ G)` maps the
ball `‖f‖_p ≤ R`, `R = κ Λ⁻¹ ‖G‖_p / (1 - κ ρ)`, of `L²` into itself. -/
private theorem eLpNorm_starProjection_perturbedDatum_le (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : LaplacianW1qRegular mu Omega q K)
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹) (hp2 : 2 ≤ p)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - lam / Lam) < 1)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hGp : MemLp G p (mu.restrict Omega))
    (hG : MemLp G 2 (mu.restrict Omega)) {f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)}
    (hf : eLpNorm f p (mu.restrict Omega) ≤ ENNReal.ofReal ((2 * K : ℝ) ^ θ * Lam⁻¹ /
      (1 - (2 * K : ℝ) ^ θ * √(1 - lam / Lam))) * eLpNorm G p (mu.restrict Omega)) :
    eLpNorm ((d1p0Submodule mu Omega 2).toSubmodule.starProjection (perturbedDatum h ha hG f)) p
        (mu.restrict Omega) ≤
      ENNReal.ofReal ((2 * K : ℝ) ^ θ * Lam⁻¹ /
        (1 - (2 * K : ℝ) ^ θ * √(1 - lam / Lam))) * eLpNorm G p (mu.restrict Omega) := by
  have hκ' : ((((2 : ℝ≥0) * K) ^ θ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((2 * K : ℝ) ^ θ) := by
    simp [← ENNReal.ofReal_coe_nnreal]
  set κ : ℝ := (2 * K : ℝ) ^ θ
  set ρ := √(1 - lam / Lam)
  set c := Lam⁻¹
  have hκ : 0 ≤ κ := by positivity
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hc : 0 ≤ c := inv_nonneg.2 (h.pos.le.trans h.le)
  have hpd := eLpNorm_perturbedDatum_le h ha hG (one_le_two.trans hp2) f
  have hmem : MemLp (perturbedDatum h ha hG f) p (mu.restrict Omega) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans_le hp2).ne').2
      (hpd.trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf.trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top hGp.eLpNorm_lt_top)),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGp.eLpNorm_lt_top⟩))
  refine (eLpNorm_starProjection_le_of_laplacianW1qRegular hfin hq hlap hθ hp _ hmem).trans ?_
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
constant `K` (`TauCeti.PDE.LaplacianW1qRegular`): every `w ∈ H¹₀(Ω)` with `-Δw = -div H` against
test functions, `H ∈ L^q(Ω)`, has `‖∇w‖_q ≤ K ‖H‖_q`. Let `a` be measurable and uniformly elliptic
on `Ω` in the inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with constants `λ ≤ Λ`,
not necessarily symmetric, and let `1 / p = (1 - θ) / 2 + θ / q` with `0 < θ < 1` small enough that

`κ ρ < 1`, where `κ = (2 K) ^ θ` and `ρ = √(1 - λ / Λ)`.

Then every `v ∈ H¹₀(Ω)` with `-div (a ∇v) = -div G` against test functions and `G ∈ Lᵖ(Ω)` has
`∇v ∈ Lᵖ(Ω)` and

`‖∇v‖_p ≤ κ Λ⁻¹ ‖G‖_p / (1 - κ ρ)`.

The admissible exponents `p > 2` shrink to `2` as the ellipticity ratio `Λ / λ` grows, since then
`ρ → 1`. This is the range above `2` of Meyers' Theorem 1. -/
theorem memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular (hfin : mu Omega ≠ ∞)
    (hq : 2 ≤ q) (hlap : LaplacianW1qRegular mu Omega q K)
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - lam / Lam) < 1) {v : W1p mu Omega 2}
    (hv : v ∈ w1p0Submodule mu Omega 2) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hvG : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hG : MemLp G p (mu.restrict Omega)) :
    MemLp (W1p.gradient v) p (mu.restrict Omega) ∧
      eLpNorm (W1p.gradient v) p (mu.restrict Omega) ≤
        ENNReal.ofReal ((2 * K : ℝ) ^ θ * Lam⁻¹ /
          (1 - (2 * K : ℝ) ^ θ * √(1 - lam / Lam))) * eLpNorm G p (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  have hp2 : 2 ≤ p :=
    (le_inf le_rfl hq).trans (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hp).1
  have hG2 : MemLp G 2 (mu.restrict Omega) := hG.mono_exponent hp2
  set R := ENNReal.ofReal ((2 * K : ℝ) ^ θ * Lam⁻¹ /
    (1 - (2 * K : ℝ) ^ θ * √(1 - lam / Lam))) * eLpNorm G p (mu.restrict Omega)
  -- `∇v` is the fixed point of the contraction `f ↦ P (f - Λ⁻¹ a f + Λ⁻¹ G)` of `L²`.
  have hρ1 : √(1 - lam / Lam) < 1 := by
    have : 0 < lam / Lam := div_pos h.pos (h.pos.trans_le h.le)
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hΦ : ContractingWith ⟨_, Real.sqrt_nonneg (1 - lam / Lam)⟩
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
    refine ((lowerSemicontinuous_eLpNorm_Lp .rfl p).isClosed_preimage R).mem_of_tendsto hlim
      (.of_forall fun n => ?_)
    induction n with
    | zero =>
      rw [Set.mem_preimage, Set.mem_Iic, Function.iterate_zero_apply,
        eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
      exact zero_le
    | succ n ih =>
      rw [Set.mem_preimage, Set.mem_Iic, Function.iterate_succ_apply']
      exact eLpNorm_starProjection_perturbedDatum_le hfin hq hlap h ha hθ hp hp2 hsmall hG hG2 ih
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans_le hp2).ne').2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top)), hle⟩

/-- **Meyers' estimate below `2` on a domain where the Laplacian is `W^{1,q}`-regular.** In the
setting of `TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular`, let `p'`
be the Hölder conjugate of `p`, so `q' ≤ p' ≤ 2`. Every `u ∈ W^{1,p'}_0(Ω)` with
`∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ Lᵖ(Ω)` satisfies

`‖∇u‖_{p'} ≤ κ Λ⁻¹ ‖F‖_{p'} / (1 - κ ρ)`,

with `κ = (2 K) ^ θ` and `ρ = √(1 - λ / Λ)`. The test functions include `C_c^∞(Ω)`, and every
`u ∈ H¹₀(Ω)` solving the equation against all of `H¹₀(Ω)` is such a solution
(`TauCeti.W1p0.ofExponentLEL`). This is the range below `2` of Meyers' Theorem 1: by duality, it is
the estimate above `2` for the adjoint coefficient `aᵀ`. -/
theorem eLpNorm_gradient_le_of_laplacianW1qRegular_of_holderConjugate [Nonempty ι]
    (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : LaplacianW1qRegular mu Omega q K)
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - lam / Lam) < 1) {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    [p'.HolderConjugate p] {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p'}
    (hu : ∀ v : W1p0 mu Omega 2,
      MemLp (W1p.gradient (v : W1p mu Omega 2)) p (mu.restrict Omega) →
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient (u : W1p mu Omega p') x) ∂mu =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    eLpNorm (W1p.gradient (u : W1p mu Omega p')) p' (mu.restrict Omega) ≤
      ENNReal.ofReal ((2 * K : ℝ) ^ θ * Lam⁻¹ /
        (1 - (2 * K : ℝ) ^ θ * √(1 - lam / Lam))) * eLpNorm F p' (mu.restrict Omega) := by
  -- The duality argument applies to a representative `b` of `a` with pointwise bounds.
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  have hub (v : W1p0 mu Omega 2)
      (hv : MemLp (W1p.gradient (v : W1p mu Omega 2)) p (mu.restrict Omega)) :
      ∫ x in Omega, matrixBilinearForm (b x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient (u : W1p mu Omega p') x) ∂mu =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    rw [← hu v hv]
    exact integral_congr_ae (hab.mono fun x hx => by simp only [hx])
  refine eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose
    (hb.mono_set (subset_univ _)) (ha.congr hab) hfin (fun v g _ hgp hv => ?_) hub
  -- The adjoint solution `v` solves `-div (bᵀ ∇v) = 0 - div g` against `H¹₀(Ω)`,
  have hv' (w : W1p0 mu Omega 2) : energyFormH1 (fun x => (b x)ᵀ) 0 0 (v : W1p mu Omega 2)
      (w : W1p mu Omega 2) = ∫ x in Omega, (0 : EuclideanSpace ℝ ι → ℝ) x *
        W1p.value (w : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪g x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]
    exact hv w
  -- so `-div (bᵀ ∇v) = -div (-g)` against test functions.
  have htest (φ : 𝓓(Omega, ℝ)) : energyFormH1 (fun x => (b x)ᵀ) 0 0 (v : W1p mu Omega 2)
      (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪(-g) x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    rw [energyFormH1_ofTestFunctionₗ_eq_of_forall_w1p0 hv' φ]
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
  have hadj := memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular hfin hq hlap
    (h.congr_ae hab).transpose
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable (ha.congr hab)) hθ hp hsmall
    v.property htest hgp.neg
  rwa [eLpNorm_neg] at hadj

/-- **Meyers' well-posedness below `2` on a domain where the Laplacian is `W^{1,q}`-regular.** In
the setting of `TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular`, let
`p'` be the Hölder conjugate of `p`. For every `F ∈ L^{p'}(Ω; ℝⁿ)`, which need not be square
integrable, the Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly one
solution `u ∈ W^{1,p'}_0(Ω)` in the sense that `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ H¹₀(Ω)` with `∇v ∈ Lᵖ(Ω)`; it obeys the estimate of
`TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1qRegular_of_holderConjugate`. -/
theorem existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_laplacianW1qRegular
    [Nonempty ι] (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q)
    (hlap : LaplacianW1qRegular mu Omega q K)
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - lam / Lam) < 1) {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    [p'.HolderConjugate p] {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F p' (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega p', ∀ v : W1p0 mu Omega 2,
      MemLp (W1p.gradient (v : W1p mu Omega 2)) p (mu.restrict Omega) →
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient (u : W1p mu Omega p') x) ∂mu =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have hp2 : 2 ≤ p :=
    (le_inf le_rfl hq).trans (mem_uIcc_of_inv_eq (Ioo_subset_Icc_self hθ) hp).1
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine (existsUnique_congr fun u => forall₂_congr fun v _ => ?_).1 <|
    existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_eLpNorm_gradient_le
    ((ENNReal.HolderConjugate.ne_top_iff_ne_one p' p).2 (ENNReal.one_lt_two.trans_le hp2).ne')
    (ENNReal.HolderConjugate.le_two hp2) hfin (hb.mono_set (subset_univ _)) (ha.congr hab)
    ENNReal.ofReal_ne_top (fun _ _ hu =>
      eLpNorm_gradient_le_of_laplacianW1qRegular_of_holderConjugate hfin hq hlap (h.congr_ae hab)
        (ha.congr hab) hθ hp hsmall hu) hF
  rw [integral_congr_ae (g := fun x => matrixBilinearForm (a x)
    (W1p.gradient (v : W1p mu Omega 2) x) (W1p.gradient (u : W1p mu Omega p') x))
    (hab.mono fun x hx => by simp only [hx])]

/-- For `ρ < 1` and any `B`, `max 1 B ^ θ₀ ρ < 1` for some `0 < θ₀ < 1`, since `max 1 B ^ θ ρ → ρ`
as `θ → 0`. -/
private theorem exists_mem_Ioo_max_one_rpow_mul_lt_one {ρ : ℝ} (hρ : ρ < 1) (B : ℝ) :
    ∃ θ₀ ∈ Ioo (0 : ℝ) 1, max 1 B ^ θ₀ * ρ < 1 := by
  have hlim : Tendsto (fun θ : ℝ => max 1 B ^ θ * ρ) (𝓝[>] 0) (𝓝 (max 1 B ^ (0 : ℝ) * ρ)) :=
    (((Real.continuous_const_rpow (zero_lt_one.trans_le (le_max_left 1 B)).ne').tendsto
      0).mul_const ρ).mono_left nhdsWithin_le_nhds
  rw [Real.rpow_zero, one_mul] at hlim
  obtain ⟨θ₀, h, hθ₀⟩ := ((hlim.eventually_lt_const hρ).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨θ₀, hθ₀, h⟩

/-- **The exponents near `2`.** Let `2 < q` and `0 < λ ≤ Λ`. There are `0 < ε < 1` and
`C`, depending only on `q`, `K`, `λ` and `Λ`, such that every `p > 2` with `1 / 2 - 1 / p ≤ ε` is
`1 / p = (1 - θ) / 2 + θ / q` for some `0 < θ < 1` with `(2 K) ^ θ √(1 - λ / Λ) < 1`, and the
constant of Meyers' estimate for this `θ` is at most `C`. -/
private theorem exists_forall_exists_inv_eq_and_rpow_mul_sqrt_lt_one (hq : 2 < q) (K : ℝ≥0)
    (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 2 < p →
      (2 : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal ≤ ε → ∃ θ ∈ Ioo (0 : ℝ) 1,
        p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹ ∧
        (2 * K : ℝ) ^ θ * √(1 - lam / Lam) < 1 ∧
        ENNReal.ofReal ((2 * K : ℝ) ^ θ * Lam⁻¹ /
          (1 - (2 * K : ℝ) ^ θ * √(1 - lam / Lam))) ≤ C := by
  have hLam : 0 < Lam := hlam.trans_le hle
  set ρ := √(1 - lam / Lam)
  have : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [div_pos hlam hLam]
  set M : ℝ := max 1 (2 * K)
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨θ₀, hθ₀, hθ₀ρ⟩ := exists_mem_Ioo_max_one_rpow_mul_lt_one hρ1 (2 * K)
  have hinv {s : ℝ≥0∞} (hs : 2 < s) : s⁻¹.toReal < (2 : ℝ≥0∞)⁻¹.toReal :=
    ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.2 two_ne_zero) (ENNReal.inv_lt_inv.2 hs)
  set δ := (2 : ℝ≥0∞)⁻¹.toReal - q⁻¹.toReal
  have hδ0 : 0 < δ := sub_pos.2 (hinv hq)
  have hδ1 : δ < 1 := by
    have h2 : (2 : ℝ≥0∞)⁻¹.toReal = 2⁻¹ := by simp
    linarith [ENNReal.toReal_nonneg (a := q⁻¹)]
  refine ⟨θ₀ * δ, ⟨mul_pos hθ₀.1 hδ0, (mul_lt_of_lt_one_left hδ0 hθ₀.2).trans hδ1⟩,
    (M ^ θ₀ * Lam⁻¹ / (1 - M ^ θ₀ * ρ)).toNNReal, fun p hp2 hpε => ?_⟩
  have hpq : p ≤ q := by
    by_contra! h
    have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (zero_lt_two.trans hq).ne')
      (ENNReal.inv_le_inv.2 h.le)
    nlinarith [hθ₀.2]
  obtain ⟨-, hp⟩ := mem_Icc_and_inv_eq_of_le_of_le two_ne_zero hp2.le hpq
  set θ := ((2 : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal) / δ
  have hθ0 : 0 < θ := div_pos (sub_pos.2 (hinv hp2)) hδ0
  have hθθ₀ : θ ≤ θ₀ := (div_le_iff₀ hδ0).2 hpε
  have hκ : (2 * K : ℝ) ^ θ ≤ M ^ θ₀ :=
    (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hθ0.le).trans
      (Real.rpow_le_rpow_of_exponent_le hM hθθ₀)
  have hκρ : (2 * K : ℝ) ^ θ * ρ ≤ M ^ θ₀ * ρ := by gcongr
  refine ⟨θ, ⟨hθ0, hθθ₀.trans_lt hθ₀.2⟩, hp, hκρ.trans_lt hθ₀ρ, ENNReal.ofReal_le_ofReal ?_⟩
  have := sub_pos.2 hθ₀ρ
  gcongr

/-- **Meyers' theorem above `2`, in a neighbourhood of `2`.** Let `2 < q` and `0 < λ ≤ Λ`. There
are `0 < ε < 1` and `C`, depending only on `q`, `K`, `λ` and `Λ`, with the following property. Let
`Ω` have finite measure, let the Laplacian be `W^{1,q}`-regular on `Ω` with constant `K`
(`TauCeti.PDE.LaplacianW1qRegular`), and let `a` be measurable and uniformly elliptic on `Ω` in the
inverse-coercive sense with constants `λ, Λ`, not necessarily symmetric. Let `2 < p < 2 + ε`. Then
every `v ∈ H¹₀(Ω)` with `-div (a ∇v) = -div G` against test functions and `G ∈ Lᵖ(Ω)` has
`∇v ∈ Lᵖ(Ω)` and `‖∇v‖_p ≤ C ‖G‖_p`. The explicit form is
`TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular`. -/
theorem exists_forall_memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular (hq : 2 < q)
    (K : ℝ≥0) (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ≥0, ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}, mu Omega ≠ ∞ → LaplacianW1qRegular mu Omega q K →
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      ∀ {p : ℝ≥0∞}, 2 < p → p < ENNReal.ofReal (2 + ε) →
      ∀ {v : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
      v ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp G p (mu.restrict Omega) →
      MemLp (W1p.gradient v) p (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient v) p (mu.restrict Omega) ≤ C * eLpNorm G p (mu.restrict Omega) := by
  obtain ⟨ε, hε, C, hC⟩ :=
    exists_forall_exists_inv_eq_and_rpow_mul_sqrt_lt_one hq K hlam hle
  refine ⟨ε, hε, C, fun {Omega a} hfin hlap h ha {p} hp2 hpε {v G} hv hvG hG => ?_⟩
  obtain ⟨θ, hθ, hp, hsmall, hle'⟩ := hC p hp2 <| by
    have hp2' : 2 < p.toReal := by
      simpa using ENNReal.toReal_strict_mono hpε.ne_top hp2
    have hpε' : p.toReal < 2 + ε := ENNReal.toReal_lt_of_lt_ofReal hpε
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      inv_sub_inv two_ne_zero (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [hε.1]
  obtain ⟨hmem, hbd⟩ := memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular hfin hq.le
    hlap h ha hθ hp hsmall hv hvG hG
  exact ⟨hmem, hbd.trans (by gcongr)⟩

end Meyers

/-! ### The `W^{1,p}_0(Ω)` test class -/

section TestClass

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {K : ℝ≥0}

/-- If the Laplacian is `W^{1,q}_0`-regular on `Ω`, the projection onto gradients sends every
`f ∈ L² ∩ L^q` to the gradient of an element of `W^{1,q}_0(Ω)`. -/
private theorem exists_gradient_ae_eq_starProjection_of_memLp [Nonempty ι] (hfin : mu Omega ≠ ∞)
    (hlap : LaplacianW1q0Regular mu Omega q K)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f q (mu.restrict Omega)) :
    ∃ w : W1p0 mu Omega q, W1p.gradient (w : W1p mu Omega q) =ᵐ[mu.restrict Omega]
      (d1p0Submodule mu Omega 2).toSubmodule.starProjection f := by
  obtain ⟨v, htest, hPv⟩ := exists_forall_energyFormH1_eq_and_starProjection_eq hfin f
  rw [hPv]
  exact hlap.exists_gradient_ae_eq v.property htest hf

/-- If the Laplacian is `W^{1,q}_0`-regular on `Ω` and `1 / p = (1 - θ) / 2 + θ / q`, the
projection onto gradients sends every `f ∈ L² ∩ Lᵖ` to the gradient of an element of
`W^{1,p}_0(Ω)`. This holds for indicator functions, which lie in `L^q`, and passes to `Lᵖ` limits:
the projection is bounded in `Lᵖ` by interpolation, and the gradients of `W^{1,p}_0(Ω)` are closed
in `Lᵖ(Ω)` by the Poincaré inequality (`TauCeti.W1p.isClosed_gradient_w1p0Submodule`). -/
private theorem exists_gradient_ae_eq_starProjection_of_laplacianW1q0Regular [Nonempty ι]
    (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q) (hlap : LaplacianW1q0Regular mu Omega q K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (hf : MemLp f p (mu.restrict Omega)) :
    ∃ w : W1p0 mu Omega p, W1p.gradient (w : W1p mu Omega p) =ᵐ[mu.restrict Omega]
      (d1p0Submodule mu Omega 2).toSubmodule.starProjection f := by
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨⟨hp2, hpq⟩, hptop⟩ := mem_Icc_and_ne_top_of_inv_eq hq ENNReal.ofNat_ne_top hθ hp
  set P := (d1p0Submodule mu Omega 2).toSubmodule.starProjection
  -- The projection restricts to an operator `S` on `Lᵖ`.
  obtain ⟨S, -, hSP⟩ := Lp.exists_opNorm_le_and_ae_eq_of_eLpNorm_le hp2 P.toLinearMap
    fun f hf => eLpNorm_starProjection_le_of_laplacianW1qRegular hfin hq hlap.laplacianW1qRegular
      hθ hp f hf
  set V := (w1p0Submodule mu Omega p).toSubmodule.map
    (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap
  -- `S` maps every `g ∈ Lᵖ` into the gradients of `W^{1,p}_0(Ω)`.
  have key : ∀ g, S g ∈ V := by
    refine Lp.induction hptop (fun g => S g ∈ V) (fun c t ht hμt => ?_)
      (fun g g' _ _ _ hg hg' => by rw [map_add]; exact V.add_mem hg hg')
      ((W1p.isClosed_gradient_w1p0Submodule hptop hfin).preimage S.continuous)
    -- For an indicator datum the Laplace solution lies in `W^{1,q}_0(Ω) ⊆ W^{1,p}_0(Ω)`.
    set g : Lp (EuclideanSpace ℝ ι) p (mu.restrict Omega) :=
      ↑(Lp.simpleFunc.indicatorConst p ht hμt.ne c) with hgdef
    have hg : ⇑(Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hp2 g) =ᵐ[mu.restrict Omega]
        t.indicator fun _ => c := by
      rw [Lp.coeFn_ofExponentLEL, hgdef, Lp.simpleFunc.coe_indicatorConst]
      exact indicatorConstLp_coeFn
    obtain ⟨w', hw'⟩ := exists_gradient_ae_eq_starProjection_of_memLp hfin hlap _
      ((memLp_indicator_const q ht.nullMeasurableSet c (Or.inr hμt.ne)).ae_eq hg.symm)
    refine ⟨W1p.ofExponentLE hpq w', W1p.ofExponentLE_mem_w1p0Submodule hpq w'.property,
      Lp.ext ?_⟩
    rw [ContinuousLinearMap.coe_coe, W1p.coeFn_gradient_ofExponentLE]
    exact hw'.trans (hSP g).symm
  obtain ⟨w, hw, hwS⟩ := key (hf.toLp f)
  refine ⟨⟨w, hw⟩, ?_⟩
  have h₀ : Lp.ofExponentLEL ℝ (EuclideanSpace ℝ ι) hp2 (hf.toLp f) = f :=
    Lp.ext (by rw [Lp.coeFn_ofExponentLEL]; exact hf.coeFn_toLp)
  have hSf := hSP (hf.toLp f)
  rw [h₀, ← hwS] at hSf
  exact hSf

/-- **The `W^{1,p}_0(Ω)` test class on a domain where the Laplacian is `W^{1,q}_0`-regular.** Let
`Ω` have finite measure, let `2 ≤ q`, and suppose the Laplacian is `W^{1,q}_0`-regular on `Ω`
(`TauCeti.PDE.LaplacianW1q0Regular`). Let `0 < θ < 1` and `1 / p = (1 - θ) / 2 + θ / q`. A
function `u ∈ W^{1,r}(Ω)` satisfies `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,p}_0(Ω)` exactly
when it satisfies `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ Lᵖ(Ω)`, the
test class of `TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1qRegular_of_holderConjugate`.

The `W^{1,q}_0` membership, not only the bound of `TauCeti.PDE.LaplacianW1qRegular`, is needed
here. On the punctured disc `B(0, 1) \ {0}` of `ℝ²`, `H¹₀(Ω)` is `H¹₀` of the disc, so the bound
holds; but a smooth function compactly supported in `B(0, 1)` with value `1` at `0` lies in
`H¹₀(Ω)` with `∇v ∈ Lᵖ` for every `p`, and not in `W^{1,p}_0(Ω)` for `p > 2`, so the two test
classes differ. -/
theorem forall_energyFormIntegral_eq_iff_of_laplacianW1q0Regular [Nonempty ι]
    (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q) (hlap : LaplacianW1q0Regular mu Omega q K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : W1p mu Omega r) :
    (∀ v : W1p0 mu Omega p, energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
        (jetField (v : W1p mu Omega p)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu) ↔
      ∀ v : W1p0 mu Omega 2, MemLp (W1p.gradient (v : W1p mu Omega 2)) p (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient u x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu :=
  forall_energyFormIntegral_eq_iff_of_forall_exists_gradient_ae_eq hfin
    (mem_Icc_and_ne_top_of_inv_eq hq ENNReal.ofNat_ne_top hθ hp).1.1 (fun v hvp => by
      -- `∇v` is its own projection, the gradient of an element of `W^{1,p}_0(Ω)`.
      obtain ⟨w, hw⟩ :=
        exists_gradient_ae_eq_starProjection_of_laplacianW1q0Regular hfin hq hlap hθ hp _ hvp
      rw [Submodule.starProjection_eq_self_iff.2 (W1p.gradient_mem_d1p0Submodule v.property)] at hw
      exact ⟨w, hw⟩) a F u

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

/-- **Meyers' estimate below `2` for the usual weak solutions.** In the setting of
`TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1qRegular_of_holderConjugate`, suppose moreover that
the Laplacian is `W^{1,q}_0`-regular on `Ω` (`TauCeti.PDE.LaplacianW1q0Regular`). Then every
`u ∈ W^{1,p'}_0(Ω)` with `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,p}_0(Ω)` satisfies

`‖∇u‖_{p'} ≤ κ Λ⁻¹ ‖F‖_{p'} / (1 - κ ρ)`,

with `κ = (2 K) ^ θ` and `ρ = √(1 - λ / Λ)`. -/
theorem eLpNorm_gradient_le_of_laplacianW1q0Regular_of_holderConjugate [Nonempty ι]
    (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q) (hlap : LaplacianW1q0Regular mu Omega q K)
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - lam / Lam) < 1) {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    [p'.HolderConjugate p] {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p'}
    (hu : ∀ v : W1p0 mu Omega p, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u : W1p mu Omega p')) (jetField (v : W1p mu Omega p)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu) :
    eLpNorm (W1p.gradient (u : W1p mu Omega p')) p' (mu.restrict Omega) ≤
      ENNReal.ofReal ((2 * K : ℝ) ^ θ * Lam⁻¹ /
        (1 - (2 * K : ℝ) ^ θ * √(1 - lam / Lam))) * eLpNorm F p' (mu.restrict Omega) :=
  eLpNorm_gradient_le_of_laplacianW1qRegular_of_holderConjugate hfin hq hlap.laplacianW1qRegular h
    ha hθ hp hsmall ((forall_energyFormIntegral_eq_iff_of_laplacianW1q0Regular hfin hq hlap hθ hp
      a F _).1 hu)

/-- **Meyers' Theorem 1 below `2` for the usual weak solutions.** In the setting of
`TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1q0Regular_of_holderConjugate`, for every
`F ∈ L^{p'}(Ω; ℝⁿ)`, which need not be square integrable, the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly one solution `u ∈ W^{1,p'}_0(Ω)` in the
usual weak sense: `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,p}_0(Ω)`. Its gradient obeys the
estimate of `TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1q0Regular_of_holderConjugate`. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_laplacianW1q0Regular [Nonempty ι]
    (hfin : mu Omega ≠ ∞) (hq : 2 ≤ q) (hlap : LaplacianW1q0Regular mu Omega q K)
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q⁻¹)
    (hsmall : (2 * K : ℝ) ^ θ * √(1 - lam / Lam) < 1) {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    [p'.HolderConjugate p] {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F p' (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega p', ∀ v : W1p0 mu Omega p, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u : W1p mu Omega p')) (jetField (v : W1p mu Omega p)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu :=
  (existsUnique_congr fun _ =>
    forall_energyFormIntegral_eq_iff_of_laplacianW1q0Regular hfin hq hlap hθ hp a F _).2
      (existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_laplacianW1qRegular hfin
        hq hlap.laplacianW1qRegular h ha hθ hp hsmall hF)

/-- **Meyers' Theorem 1 below `2`, in a neighbourhood of `2`.** Let `2 < q` and `0 < λ ≤ Λ`. There
are `0 < ε < 1` and `C`, depending only on `q`, `K`, `λ` and `Λ`, with the following property. Let
`Ω` have finite measure, let the Laplacian be `W^{1,q}_0`-regular on `Ω` with constant `K`
(`TauCeti.PDE.LaplacianW1q0Regular`), and let `a` be measurable and uniformly elliptic on `Ω` in
the inverse-coercive sense with constants `λ, Λ`, not necessarily symmetric. Let `2 - ε < p' < 2`
have Hölder conjugate `p`. Then the Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on
`∂Ω`, is well posed in `W^{1,p'}_0(Ω)`: for every `F ∈ L^{p'}(Ω; ℝⁿ)` there is exactly one
`u ∈ W^{1,p'}_0(Ω)` with `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,p}_0(Ω)`, and every such `u`
satisfies `‖∇u‖_{p'} ≤ C ‖F‖_{p'}`. The explicit forms are
`TauCeti.PDE.eLpNorm_gradient_le_of_laplacianW1q0Regular_of_holderConjugate` and
`existsUnique_forall_energyFormIntegral_eq_divergence_of_laplacianW1q0Regular`. -/
theorem exists_forall_existsUnique_and_eLpNorm_gradient_le_of_laplacianW1q0Regular [Nonempty ι]
    (hq : 2 < q) (K : ℝ≥0) (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ≥0, ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}, mu Omega ≠ ∞ → LaplacianW1q0Regular mu Omega q K →
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      ∀ {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p'.HolderConjugate p],
      ENNReal.ofReal (2 - ε) < p' → p' < 2 → ∀ {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
      MemLp F p' (mu.restrict Omega) →
      (∃! u : W1p0 mu Omega p', ∀ v : W1p0 mu Omega p, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u : W1p mu Omega p')) (jetField (v : W1p mu Omega p)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu) ∧
      ∀ u : W1p0 mu Omega p', (∀ v : W1p0 mu Omega p, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u : W1p mu Omega p')) (jetField (v : W1p mu Omega p)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu) →
        eLpNorm (W1p.gradient (u : W1p mu Omega p')) p' (mu.restrict Omega) ≤
          C * eLpNorm F p' (mu.restrict Omega) := by
  obtain ⟨ε, hε, C, hC⟩ :=
    exists_forall_exists_inv_eq_and_rpow_mul_sqrt_lt_one hq K hlam hle
  refine ⟨ε, hε, C, fun {Omega a} hfin hlap h ha {p p'} _ _ _ hp'ε hp'2 {F} hF => ?_⟩
  have hadd : p'⁻¹ + p⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p' p
  have hp2 : 2 < p := by
    by_contra! hle2
    have h1 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ < p'⁻¹ + p⁻¹ :=
      ENNReal.add_lt_add_of_lt_of_le (by simp) (ENNReal.inv_lt_inv.2 hp'2)
        (ENNReal.inv_le_inv.2 hle2)
    rw [ENNReal.inv_two_add_inv_two, hadd] at h1
    exact h1.false
  obtain ⟨θ, hθ, hp, hsmall, hle'⟩ := hC p hp2 <| by
    -- `1 / 2 - 1 / p = 1 / p' - 1 / 2 ≤ ε`, since `p' > 2 - ε > 1`.
    have hp'ε' : 2 - ε < p'.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hε.2]) hp'2.ne_top).1 hp'ε
    have hp'0 : 0 < p'.toReal := by linarith [hε.2]
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hadd ▸ le_self_add))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hadd ▸ le_add_self)), ENNReal.toReal_one] at hreal
    have h1 : p'⁻¹.toReal - 2⁻¹ ≤ ε := by
      rw [ENNReal.toReal_inv, inv_sub_inv hp'0.ne' two_ne_zero, div_le_iff₀ (by positivity)]
      nlinarith [hε.1, hε.2]
    rw [ENNReal.toReal_inv 2, ENNReal.toReal_ofNat]
    linarith
  exact ⟨existsUnique_forall_energyFormIntegral_eq_divergence_of_laplacianW1q0Regular hfin hq.le
    hlap h ha hθ hp hsmall hF, fun u hu =>
      (eLpNorm_gradient_le_of_laplacianW1q0Regular_of_holderConjugate hfin hq.le hlap h ha hθ hp
        hsmall hu).trans (by gcongr)⟩

end TestClass

end PDE

end TauCeti

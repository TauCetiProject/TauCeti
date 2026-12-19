/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Commutator
public import TauCeti.Analysis.Sobolev.W1p.Product
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Checks for the product and commutator estimates at integer orders

The tame product estimate and the Kato–Ponce commutator estimate on the Bessel-potential spaces
`Hˢ = J^{-s} L²`, for `s > 0`,

`‖f g‖_{Hˢ} ≤ C (‖f‖_∞ ‖g‖_{Hˢ} + ‖f‖_{Hˢ} ‖g‖_∞)`,
`‖J^s (f g) - f J^s g‖₂ ≤ C (‖∇f‖_∞ ‖J^{s-1} g‖₂ + ‖J^s f‖₂ ‖g‖_∞)`

(`TemperedDistribution.exists_norm_toBesselPotentialSpace_smul_le`,
`TemperedDistribution.exists_besselPotential_smul_eq_and_norm_sub_smul_le`), are proved by
paraproducts and come with unspecified constants. At the integer orders `s = 1` and `s = 2` the
same shapes follow from the Leibniz rule alone, with explicit constants, when the Bessel potentials
are replaced by derivatives.

* **`s = 1`: the product estimate.** For `u, v ∈ H¹(E) = W^{1,2}(E)` with `|u| ≤ R` and `|v| ≤ S`,
  the product `u v` lies in `H¹(E)` with `∇(u v) = u ∇v + v ∇u` and
  `‖u v‖_{W^{1,2}} ≤ R ‖v‖_{W^{1,2}} + ‖u‖_{W^{1,2}} S`, so `C = 1` for the norm
  `(‖u‖₂² + ‖∇u‖₂²)^{1/2}`, which is equivalent to the norm of `H¹`. This is
  `TauCeti.W1p.exists_value_gradient_ae_eq_mul_and_norm_le_of_ae_bound` at `p = 2` on the whole
  space.
* **`s = 2`: the commutator with the Laplacian.** With `J²` replaced by `Δ`, the commutator of `Δ`
  with multiplication by a scalar function `f` is a first-order operator,

  `Δ (f g) - f Δg = (Δf) g + 2 ∂_{∇f} g`,

  which for scalar `g` is `g Δf + 2 ⟪∇f, ∇g⟫`. Hence
  `‖Δ (f g) - f Δg‖_p ≤ 2 ‖∇f‖_∞ ‖∇g‖_p + ‖Δf‖_p ‖g‖_∞`
  (`TauCeti.eLpNorm_laplacian_smul_sub_smul_laplacian_le`): no more than one derivative falls on
  `g`, and no more than two on `f`, as on the right-hand side of the Kato–Ponce estimate.
* **`s = 2` on `H²`.** The same identity holds in the weak sense for locally square-integrable
  functions whose weak gradients have locally square-integrable weak derivatives
  (`TauCeti.HasWeakFDerivOn.integral_laplacian_smul_mul_eq`): the distributional Laplacian of
  `f g` is `f tr D²g + g tr D²f + 2 ⟪∇f, ∇g⟫`. For `f, g ∈ H²(E) = W^{2,2}(E)` with `∇f` and `g`
  essentially bounded, the commutator `g Δf + 2 ⟪∇f, ∇g⟫` therefore satisfies
  `‖g Δf + 2 ⟪∇f, ∇g⟫‖₂ ≤ ‖g‖_∞ ‖Δf‖₂ + 2 ‖∇f‖_∞ ‖∇g‖₂`, where `Δ` is the trace of the weak Hessian.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* L. Grafakos and S. Oh, *The Kato–Ponce inequality*, Comm. Partial Differential Equations **39**
  (2014), 1128–1157.
-/

public section

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient Laplacian

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### `s = 1`: the product estimate in `H¹` with constant `1` -/

/-- The `s = 1` product estimate in `H¹(E) = W^{1,2}(E)`: the product of two bounded elements is
in `H¹(E)`, with constant `1` for the graph norm. -/
example (u v : W1p (volume : Measure E) ⊤ 2) {R S : ℝ}
    (hu : ∀ᵐ x ∂volume, ‖W1p.value u x‖ ≤ R) (hv : ∀ᵐ x ∂volume, ‖W1p.value v x‖ ≤ S) :
    ∃ w : W1p (volume : Measure E) ⊤ 2,
      (W1p.value w : E → ℝ) =ᵐ[volume] (fun x ↦ W1p.value u x * W1p.value v x) ∧
      ‖w‖ ≤ R * ‖v‖ + ‖u‖ * S := by
  obtain ⟨w, hw, -, hwn⟩ := W1p.exists_value_gradient_ae_eq_mul_and_norm_le_of_ae_bound
    (by norm_num) u v (by simpa using hu) (by simpa using hv)
  exact ⟨w, by simpa using hw, hwn⟩

/-! ### `s = 2`: the commutator of the Laplacian with a multiplication -/

/-- The commutator of `Δ` with multiplication by a scalar `C²` function `f`, applied to a scalar
`C²` function `g`: `Δ (f g) - f Δg = g Δf + 2 ⟪∇f, ∇g⟫`. -/
example {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x - f x * Δ g x = g x * Δ f x + 2 * inner ℝ (∇ f x) (∇ g x) := by
  rw [hf.laplacian_fun_mul hg]
  ring

/-! ### `s = 2` on `H²`: the commutator in the weak sense -/

/-- The commutator at `s = 2` on `H²(E) = W^{2,2}(E)`, with `J²` replaced by the weak Laplacian
`Δ = tr D²`: for `f, g ∈ H²(E)`, `Δ (f g) - f Δg = g Δf + 2 ⟪∇f, ∇g⟫` in the sense of
distributions, and if `‖∇f‖ ≤ K` and `|g| ≤ M` almost everywhere, then
`‖g Δf + 2 ⟪∇f, ∇g⟫‖₂ ≤ M ‖Δf‖₂ + 2 K ‖∇g‖₂`. -/
example (f g : Wkp (volume : Measure E) ⊤ 2 2) {K M : ℝ}
    (hfK : ∀ᵐ x ∂volume, ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f) x‖ ≤ K)
    (hgM : ∀ᵐ x ∂volume, ‖Wkp.value 2 g x‖ ≤ M) :
    (∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x • (Wkp.value 2 f x * Wkp.value 2 g x) =
        ∫ x, (φ : E → ℝ) x • (Wkp.value 2 f x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 g x) +
          (Wkp.value 2 g x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x) +
            2 * ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f) x,
              Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g) x⟫_ℝ))) ∧
    eLpNorm (fun x ↦ Wkp.value 2 g x * LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x) +
        2 * ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f) x,
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g) x⟫_ℝ) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x))
        2 volume +
      ENNReal.ofReal (2 * K) * eLpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g)) 2 volume := by
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  refine ⟨fun φ ↦ ?_, ?_⟩
  · rw [Wkp.value_succ 1 f, Wkp.value_succ 1 g]
    exact HasWeakFDerivOn.integral_laplacian_smul_mul_eq
      (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 f)) (Wkp.hasWeakFDerivOn_iteratedGradient 0 f)
      (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 g)) (Wkp.hasWeakFDerivOn_iteratedGradient 0 g)
      -- The values, gradients and weak Hessians are locally square-integrable.
      (fun _ _ ↦ (Lp.memLp _).restrict_of_subset) (fun _ _ ↦ (Lp.memLp _).restrict_of_subset)
      (fun _ _ ↦ (Lp.memLp _).restrict_of_subset) (fun _ _ ↦ (Lp.memLp _).restrict_of_subset)
      (fun _ _ ↦ (Lp.memLp _).restrict_of_subset) (fun _ _ ↦ (Lp.memLp _).restrict_of_subset) φ
  have hM : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hgM.exists
    exact (norm_nonneg _).trans hx
  have hK : 0 ≤ K := by
    obtain ⟨x, hx⟩ := hfK.exists
    exact (norm_nonneg _).trans hx
  have hT : AEStronglyMeasurable (fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x))
      volume := by
    simpa only [hμ] using (Lp.aestronglyMeasurable (Wkp.value 0 (Wkp.laplacianL 0 f))).congr
      (Wkp.value_laplacianL_zero_ae_eq_trace f)
  have hg : AEStronglyMeasurable (Wkp.value 2 g) volume := by
    simpa only [hμ] using Lp.aestronglyMeasurable (Wkp.value 2 g)
  have ha : AEStronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f)) volume := by
    simpa only [hμ] using Lp.aestronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 f))
  have hb : AEStronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g)) volume := by
    simpa only [hμ] using Lp.aestronglyMeasurable (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g))
  refine eLpNorm_le_mul_add_mul_of_ae_norm_le (f := fun x ↦ Wkp.value 2 g x *
    LinearMap.trace ℝ E (Wkp.iteratedGradient 1 f x) + 2 * ⟪Wkp.iteratedGradient 0
      (Wkp.lowerOrder 1 f) x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g) x⟫_ℝ)
    (A := M.toNNReal) (B := (2 * K).toNNReal) one_le_two
    ((hg.mul hT).add ((ha.inner hb).const_mul 2)) hT hb ?_
  filter_upwards [hfK, hgM] with x hx₁ hx₂
  rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ (by positivity)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx₂ (norm_nonneg _)
  · rw [norm_mul, Real.norm_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) zero_le_two
    exact mul_le_mul_of_nonneg_right hx₁ (norm_nonneg _)

end TauCeti

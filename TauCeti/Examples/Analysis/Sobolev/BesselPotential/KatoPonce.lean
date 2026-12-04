/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.W1p.Product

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

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* L. Grafakos and S. Oh, *The Kato–Ponce inequality*, Comm. Partial Differential Equations **39**
  (2014), 1128–1157.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal Gradient Laplacian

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The commutator of `Δ` with multiplication by a scalar `C²` function `f`, applied to a scalar
`C²` function `g`: `Δ (f g) - f Δg = g Δf + 2 ⟪∇f, ∇g⟫`. -/
example {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x - f x * Δ g x = g x * Δ f x + 2 * inner ℝ (∇ f x) (∇ g x) := by
  rw [hf.laplacian_fun_mul hg]
  ring

/-- **The commutator of the Laplacian with a multiplication.** Let `f : E → ℝ` and `g : E → F`
be of class `C²`, with `‖∇f‖ ≤ K` and `‖g‖ ≤ M` everywhere. For every measure `μ` and `1 ≤ p`,
the commutator `Δ (f g) - f Δg = (Δf) g + 2 ∂_{∇f} g` satisfies

`‖Δ (f g) - f Δg‖_p ≤ M ‖Δf‖_p + 2 K ‖∇g‖_p`,

the Kato–Ponce estimate at `s = 2` with `J²` replaced by `Δ`. -/
theorem eLpNorm_laplacian_smul_sub_smul_laplacian_le {f : E → ℝ} {g : E → F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {K M : ℝ} (hfK : ∀ x, ‖∇ f x‖ ≤ K)
    (hgM : ∀ x, ‖g x‖ ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure E) :
    eLpNorm (fun x ↦ Δ (fun y ↦ f y • g y) x - f x • Δ g x) p μ ≤
      ENNReal.ofReal M * eLpNorm (Δ f) p μ + ENNReal.ofReal (2 * K) * eLpNorm (fderiv ℝ g) p μ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgM 0)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hfK 0)
  have hΔf : AEStronglyMeasurable (Δ f) μ := hf.continuous_laplacian.aestronglyMeasurable
  have hDg : AEStronglyMeasurable (fderiv ℝ g) μ :=
    (hg.continuous_fderiv (by norm_num)).aestronglyMeasurable
  -- The pointwise bound `‖(Δf) g + 2 ∂_{∇f} g‖ ≤ M |Δf| + 2 K ‖∇g‖`.
  have hpt : ∀ x, ‖Δ (fun y ↦ f y • g y) x - f x • Δ g x‖ ≤
      M * ‖Δ f x‖ + 2 * K * ‖fderiv ℝ g x‖ := fun x ↦ by
    rw [hf.contDiffAt.laplacian_fun_smul hg.contDiffAt,
      show ∀ a b c : F, a + b + c - a = c + b from fun a b c ↦ by abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
    · have h := ((fderiv ℝ g x).le_opNorm (∇ f x)).trans
        (mul_le_mul_of_nonneg_left (hfK x) (norm_nonneg _))
      rw [norm_smul, Real.norm_two]
      linarith
  calc eLpNorm (fun x ↦ Δ (fun y ↦ f y • g y) x - f x • Δ g x) p μ
      ≤ eLpNorm (fun x ↦ M * ‖Δ f x‖ + 2 * K * ‖fderiv ℝ g x‖) p μ :=
        eLpNorm_mono_real ((hf.smul hg).continuous_laplacian.sub
          (hf.continuous.smul hg.continuous_laplacian)).aestronglyMeasurable hpt
    _ ≤ eLpNorm (fun x ↦ M * ‖Δ f x‖) p μ + eLpNorm (fun x ↦ 2 * K * ‖fderiv ℝ g x‖) p μ :=
        eLpNorm_add_le (f := fun x ↦ M * ‖Δ f x‖) (g := fun x ↦ 2 * K * ‖fderiv ℝ g x‖) hp
    _ = ENNReal.ofReal M * eLpNorm (Δ f) p μ +
        ENNReal.ofReal (2 * K) * eLpNorm (fderiv ℝ g) p μ := by
      have e₁ : (fun x ↦ M * ‖Δ f x‖) = M • fun x ↦ ‖Δ f x‖ := by
        ext
        rw [Pi.smul_apply, smul_eq_mul]
      have e₂ : (fun x ↦ 2 * K * ‖fderiv ℝ g x‖) = (2 * K) • fun x ↦ ‖fderiv ℝ g x‖ := by
        ext
        rw [Pi.smul_apply, smul_eq_mul]
      rw [e₁, e₂, eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ hΔf, eLpNorm_norm _ hDg,
        Real.eNorm_of_nonneg hM, Real.eNorm_of_nonneg (by positivity)]

end TauCeti

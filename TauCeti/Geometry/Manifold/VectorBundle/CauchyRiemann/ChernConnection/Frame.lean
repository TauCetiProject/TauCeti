/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hermitian

/-!
# The Chern connection in a holomorphic frame

Let `V` be a complex vector bundle with a Hermitian metric `⟪·, ·⟫` (conjugate linear in the first
variable) over a manifold with an almost complex structure `j`, and let `∇` be a Chern connection
of an operator `D` (`TauCeti.IsChernConnection`). In terms of the Hermitian metric, the formula
which determines `∇` is

`⟪τ, ∇σ⟫ = ∂⟪τ, σ⟫ - ⟪D τ, σ⟫ + ⟪τ, D σ⟫`

(`TauCeti.IsChernConnection.inner_complex_apply`), with `∂` the `(1,0)`-part of the differential
(`TauCeti.SmoothAlmostComplexStructure.delFunction`).

Let `e₁, …, e_r` be sections in the kernel of `D` which form a basis of the fibre at a point `x`,
for instance a holomorphic frame of a holomorphic bundle, and let `h = (⟪e_i, e_k⟫)` be the matrix
of the metric. Then the connection matrix of `∇` at `x` is `A = h⁻¹ ∂h`:

`∇ e_l = ∑ₖ (h⁻¹ ∂h)_{k l} e_k`

(`TauCeti.IsChernConnection.apply_eq_sum_inv_gram_mul`). For a line bundle this is
`∇ e = ∂ log ‖e‖² ⊗ e`, that is `∇ e = ‖e‖⁻² ∂‖e‖² ⊗ e`
(`TauCeti.IsChernConnection.apply_eq_div_smul_of_mem_span`). The formulas hold in every such frame.

## Implementation notes

The fibres carry a complex inner product, the Hermitian metric, and a real one with the same norm,
which is therefore its real part (`TauCeti.inner_real_eq_re_inner`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold Topology Matrix InnerProductSpace

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [IsContMDiffRiemannianBundle I 1 F V]
  {τ σ : Π x : M, V x} {x : M}

open SmoothAlmostComplexStructure

namespace IsChernConnection

variable [ContMDiffVectorBundle 1 F V I] {cov : CovariantDerivative I F V}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

/-- A Chern connection preserves the Hermitian metric:
`d⟪τ, σ⟫ = ⟪∇τ, σ⟫ + ⟪τ, ∇σ⟫` for the complex-valued pairing. -/
theorem mvfderiv_inner_complex (h : IsChernConnection j D cov) (hτ : MDiffAt (T% τ) x)
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ⟪τ y, σ y⟫_ℂ) x v = ⟪cov τ x v, σ x⟫_ℂ + ⟪τ x, cov σ x v⟫_ℂ :=
  h.isMetricCompatible.mvfderiv_inner_complex_of_apply_I_smul hτ hσ (h.apply_I_smul hτ) v

/-- **The formula for a Chern connection in terms of the Hermitian metric**:
`⟪τ, ∇σ⟫ = ∂⟪τ, σ⟫ - ⟪D τ, σ⟫ + ⟪τ, D σ⟫`. -/
theorem inner_complex_apply (h : IsChernConnection j D cov) (hτ : MDiffAt (T% τ) x)
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    ⟪τ x, cov σ x v⟫_ℂ = j.delFunction (fun y ↦ ⟪τ y, σ y⟫_ℂ) x v -
      ⟪D τ x v, σ x⟫_ℂ + ⟪τ x, D σ x v⟫_ℂ := by
  rw [delFunction_apply, h.mvfderiv_inner_complex hτ hσ, h.mvfderiv_inner_complex hτ hσ,
    h.apply_almostComplex hτ, h.apply_almostComplex hσ]
  -- The real scalar `2` acts as the complex one.
  have h2 (w : V x) : (2 : ℝ) • w = (2 : ℂ) • w := by simpa using (algebraMap_smul ℂ (2 : ℝ) w).symm
  simp only [h2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I, Complex.conj_ofNat, smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination (2⁻¹ * ⟪τ x, cov σ x v⟫_ℂ - 2⁻¹ * ⟪cov τ x v, σ x⟫_ℂ +
    ⟪D τ x v, σ x⟫_ℂ - ⟪τ x, D σ x v⟫_ℂ) * Complex.I_sq

/-- Against sections in the kernel of `D` at the point, `⟪τ, ∇σ⟫ = ∂⟪τ, σ⟫`. -/
theorem inner_complex_apply_of_eq_zero (h : IsChernConnection j D cov) (hτ : MDiffAt (T% τ) x)
    (hσ : MDiffAt (T% σ) x) (hτ0 : D τ x = 0) (hσ0 : D σ x = 0) (v : TangentSpace I x) :
    ⟪τ x, cov σ x v⟫_ℂ = j.delFunction (fun y ↦ ⟪τ y, σ y⟫_ℂ) x v := by
  rw [h.inner_complex_apply hτ hσ, hτ0, hσ0, zero_apply, inner_zero_left, inner_zero_right,
    sub_zero, add_zero]

/-- **The Chern connection in a holomorphic frame is `h⁻¹ ∂h`.** Let `e_i` be sections in the kernel
of `D` at `x` whose values form a basis of the fibre at `x`, and let `h = (⟪e_i, e_k⟫)` be the
matrix of the metric. Then `∇ e_l = ∑ₖ (h⁻¹ ∂h)_{k l} e_k` at `x`. -/
theorem apply_eq_sum_inv_gram_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : IsChernConnection j D cov) {e : ι → Π x : M, V x} (he : ∀ i, MDiffAt (T% (e i)) x)
    (he0 : ∀ i, D (e i) x = 0) (hli : LinearIndependent ℂ fun i ↦ e i x)
    (hsp : ⊤ ≤ Submodule.span ℂ (range fun i ↦ e i x)) (l : ι) (v : TangentSpace I x) :
    cov (e l) x v = ∑ k, ((Matrix.gram ℂ fun i ↦ e i x)⁻¹ *
      Matrix.of fun i k ↦ j.delFunction (fun y ↦ ⟪e i y, e k y⟫_ℂ) x v) k l • e k x := by
  let b := Basis.mk hli hsp
  set G := Matrix.gram ℂ fun i ↦ e i x
  set A := Matrix.of fun i k ↦ j.delFunction (fun y ↦ ⟪e i y, e k y⟫_ℂ) x v
  have hG : IsUnit G.det := (Matrix.det_gram_ne_zero_iff_linearIndependent.2 hli).isUnit
  -- The coordinates `c` of `∇ e_l` solve `h c = ∂h_{· l}`.
  have hc : G *ᵥ b.repr (cov (e l) x v) = fun i ↦ A i l := by
    funext i
    have hsum := b.sum_repr (cov (e l) x v)
    calc (G *ᵥ b.repr (cov (e l) x v)) i
        = ⟪e i x, ∑ k, b.repr (cov (e l) x v) k • b k⟫_ℂ := by
          simp [Matrix.mulVec, dotProduct, G, b, inner_sum, inner_smul_right, mul_comm]
      _ = A i l := by
          rw [hsum, h.inner_complex_apply_of_eq_zero (he i) (he l) (he0 i) (he0 l)]
          simp only [A, Matrix.of_apply]
  have hc' : (b.repr (cov (e l) x v) : ι → ℂ) = fun k ↦ (G⁻¹ * A) k l := by
    calc (b.repr (cov (e l) x v) : ι → ℂ)
        = G⁻¹ *ᵥ (G *ᵥ b.repr (cov (e l) x v)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
      _ = fun k ↦ (G⁻¹ * A) k l := by
          funext k
          rw [hc]
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← b.sum_repr (cov (e l) x v)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hc' k, Basis.mk_apply]

/-- **The Chern connection of a line bundle is `∂ log ‖σ‖²`.** If `σ` is a section in the kernel of
`D` at `x` and the fibre at `x` is spanned by `σ x`, then `∇σ = (∂‖σ‖² / ‖σ‖²) ⊗ σ` at `x`. -/
theorem apply_eq_div_smul_of_mem_span (h : IsChernConnection j D cov) (hσ : MDiffAt (T% σ) x)
    (h0 : D σ x = 0) (hsp : ∀ w : V x, w ∈ Submodule.span ℂ {σ x})
    (v : TangentSpace I x) :
    cov σ x v = (j.delFunction (fun y ↦ ((‖σ y‖ ^ 2 : ℝ) : ℂ)) x v / (‖σ x‖ ^ 2 : ℝ)) • σ x := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsp (cov σ x v))
  rcases eq_or_ne (σ x) 0 with hσx | hσx
  · rw [← hc, hσx, smul_zero, smul_zero]
  have hn (y : M) : ⟪σ y, σ y⟫_ℂ = ((‖σ y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have hx := h.inner_complex_apply_of_eq_zero hσ hσ h0 h0 v
  rw [← hc, inner_smul_right, funext hn, hn] at hx
  have hne : ((‖σ x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hσx))
  rw [← hx, mul_div_cancel_right₀ _ hne, hc]

end IsChernConnection

end TauCeti

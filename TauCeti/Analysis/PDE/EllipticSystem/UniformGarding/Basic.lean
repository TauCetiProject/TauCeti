/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticSystem.Garding
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.MeanInequalities.ScaledYoung
import TauCeti.Analysis.PDE.EllipticSystem.UniformGarding.Localization
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.DotProductBounds
import TauCeti.MeasureTheory.Integral.Bochner.Finset

/-!
# Gårding's inequality with uniformly continuous coefficients

Let `A : ℝ^d → ℝ^{N×d × N×d}` be uniformly continuous on a bounded open set `Ω`
and satisfy
the Legendre–Hadamard condition there with constant `λ`. Then, for measurable coefficients
`b`, `c` bounded by `M` and every `ε > 0`, there is `β` such that
`B(u, u) ≥ (λ - ε) ‖∇u‖² - β ‖u‖²` for every `u ∈ H¹₀(Ω)^N`.

The proof is the standard freezing argument. Uniform continuity and boundedness of `Ω` give a
finite cover of `Ω` by balls on which the oscillation of `A` is smaller than a prescribed
`δ > 0`. A smooth partition of unity subordinate to those balls is normalized to a partition by
squares `∑ J_k² = 1`. On each ball, the constant-coefficient inequality
(`TauCeti.PDE.garding_of_constant`) applies to the frozen tensor `A(p_k)` and to `J_k u`.
Expanding the sum of the localized graded energies, the gradient identity
`∑_k |∇(J_k u)|² = |∇u|² + ∑_k |∇J_k|² u²` and the smallness of `δ` leave an `ε/2`
oscillation in the gradient term and a finite multiple of `‖u‖²`; Young's inequality absorbs
the lower-order terms with the remaining `ε/2`.

## Main result

* `Bornology.IsBounded.exists_garding_of_uniformContinuousOn`: Gårding's inequality for
  uniformly continuous principal coefficients on a bounded open set.

## References

* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 3.
* W. McLean, *Strongly Elliptic Systems and Boundary Integral Equations*, Cambridge University
  Press, 2000, Theorem 4.6.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- Almost everywhere gradient formula for the localized components. -/
private lemma gradient_localized_ae {Ω : Opens (EuclideanSpace ℝ ι)} [Finite κ]
    {s : Finset Ω} {J : Ω → EuclideanSpace ℝ ι → ℝ}
    {u : κ → W1p0 volume Ω 2} {M : ℝ} (hM0 : 0 ≤ M)
    (hJsmooth : ∀ k, ContDiff ℝ ∞ (J k))
    (hJM : ∀ k ∈ s, ∀ x, |J k x| ≤ M)
    (hJg : ∀ k ∈ s, ∀ x, ‖∇ (J k) x‖ ≤ M) :
    let v : Ω → κ → W1p volume Ω 2 := fun k i =>
      if hk : k ∈ s then
        W1p.contDiffSMul (J k) (hJsmooth k) hM0 (fun x _ => hJM k hk x)
          (fun x _ => hJg k hk x) (u i : W1p volume Ω 2)
      else (u i : W1p volume Ω 2)
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ k ∈ s, ∀ i : κ,
        W1p.gradient (v k i) x =
          J k x • W1p.gradient (u i : W1p volume Ω 2) x +
            W1p.value (u i : W1p volume Ω 2) x • ∇ (J k) x := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  intro v
  refine (Filter.eventually_all_finset s).2 fun k hk => ?_
  refine ae_all_iff.2 fun i => ?_
  have hv : v k i =
      W1p.contDiffSMul (J k) (hJsmooth k) hM0 (fun x _ => hJM k hk x)
        (fun x _ => hJg k hk x) (u i : W1p volume Ω 2) := by
    simp only [v, dite_eq_left hk]
  rw [hv]
  exact W1p.gradient_contDiffSMul_ae (hJsmooth k) hM0 (fun x _ => hJM k hk x)
    (fun x _ => hJg k hk x) (u i : W1p volume Ω 2)

/-- **The pointwise localized gradient identity.** For a partition by squares `∑ J_k² = 1` on
`Ω`, the sum of the squared norms of the weak gradients of the localized components is the
original squared gradient plus the potential term `∑_k |∇J_k|² |u|²`. -/
private lemma sum_grad_contDiffSMul_sq_ae {Ω : Opens (EuclideanSpace ℝ ι)}
    {s : Finset Ω} {J : Ω → EuclideanSpace ℝ ι → ℝ}
    {u : κ → W1p0 volume Ω 2} {M : ℝ} (hM0 : 0 ≤ M)
    (hJsmooth : ∀ k, ContDiff ℝ ∞ (J k))
    (hJM : ∀ k ∈ s, ∀ x, |J k x| ≤ M)
    (hJg : ∀ k ∈ s, ∀ x, ‖∇ (J k) x‖ ≤ M)
    (hJsq : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), ∑ k ∈ s, J k x ^ 2 = 1) :
    let v : Ω → κ → W1p volume Ω 2 := fun k i =>
      if hk : k ∈ s then
        W1p.contDiffSMul (J k) (hJsmooth k) hM0 (fun x _ => hJM k hk x)
          (fun x _ => hJg k hk x) (u i : W1p volume Ω 2)
      else (u i : W1p volume Ω 2)
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i) x‖ ^ 2 =
        ∑ q : κ × ι, gradMatrix (fun i => (u i : W1p volume Ω 2)) x q ^ 2 +
          (∑ i : κ, valueVec (fun i => (u i : W1p volume Ω 2)) x i ^ 2) *
            (∑ k ∈ s, ‖∇ (J k) x‖ ^ 2) := by
  classical
  intro v
  have hgrad_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ k ∈ s, ∀ i : κ,
        W1p.gradient (v k i) x =
          J k x • W1p.gradient (u i : W1p volume Ω 2) x +
            W1p.value (u i : W1p volume Ω 2) x • ∇ (J k) x := by
    simpa only [v] using gradient_localized_ae (Ω := Ω) (s := s) (J := J) (u := u) (M := M)
      hM0 hJsmooth hJM hJg
  filter_upwards [hgrad_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hgrad hx
  have hJsq_x : ∑ k ∈ s, J k x ^ 2 = 1 := hJsq x (subset_closure hx)
  have hnorm (k : Ω) (hk : k ∈ s) (i : κ) :
      ‖W1p.gradient (v k i) x‖ ^ 2 =
        J k x ^ 2 * ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 +
          2 * J k x * W1p.value (u i : W1p volume Ω 2) x *
            ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ +
          W1p.value (u i : W1p volume Ω 2) x ^ 2 * ‖∇ (J k) x‖ ^ 2 := by
    rw [hgrad k hk i, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      real_inner_smul_left, real_inner_smul_right]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hcross (i : κ) :
      ∑ k ∈ s, J k x * W1p.value (u i : W1p volume Ω 2) x *
          ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ = 0 := by
    have hinner : ∑ k ∈ s, J k x * ⟪W1p.gradient (u i : W1p volume Ω 2) x,
        ∇ (J k) x⟫_ℝ = 0 := by
      have hd : ∀ k ∈ s, DifferentiableAt ℝ (J k) x := fun k _ =>
        ((hJsmooth k).differentiable (by simp)) x
      have hev : (fun y => ∑ k ∈ s, J k y ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
        exact hJsq y (subset_closure hy)
      have h0 := TauCeti.sum_mul_fderiv_apply_eq_zero_of_sum_sq_eventuallyEq_const hd hev
        (W1p.gradient (u i : W1p volume Ω 2) x)
      calc ∑ k ∈ s, J k x * ⟪W1p.gradient (u i : W1p volume Ω 2) x,
            ∇ (J k) x⟫_ℝ
          = ∑ k ∈ s, J k x * fderiv ℝ (J k) x
              (W1p.gradient (u i : W1p volume Ω 2) x) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [inner_gradient_right, conj_trivial]
        _ = 0 := h0
    calc ∑ k ∈ s, J k x * W1p.value (u i : W1p volume Ω 2) x *
          ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ
        = W1p.value (u i : W1p volume Ω 2) x *
            ∑ k ∈ s, J k x * ⟪W1p.gradient (u i : W1p volume Ω 2) x,
              ∇ (J k) x⟫_ℝ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hinner, mul_zero]
  have hterm1_sum :
      ∑ k ∈ s, ∑ i : κ, J k x ^ 2 *
          ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 =
        ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ k ∈ s, J k x ^ 2 * ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2
        = (∑ k ∈ s, J k x ^ 2) * ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 := by
          rw [Finset.sum_mul]
      _ = ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 := by
          rw [hJsq_x, one_mul]
  have hterm2_sum :
      ∑ k ∈ s, ∑ i : κ, 2 * J k x * W1p.value (u i : W1p volume Ω 2) x *
          ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 : ∑ k ∈ s, 2 * J k x * W1p.value (u i : W1p volume Ω 2) x *
        ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ =
        2 * (∑ k ∈ s, J k x * W1p.value (u i : W1p volume Ω 2) x *
          ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, hcross i, mul_zero]
  have hterm3_sum :
      ∑ k ∈ s, ∑ i : κ, W1p.value (u i : W1p volume Ω 2) x ^ 2 *
          ‖∇ (J k) x‖ ^ 2 =
        (∑ i : κ, W1p.value (u i : W1p volume Ω 2) x ^ 2) *
          (∑ k ∈ s, ‖∇ (J k) x‖ ^ 2) := by
    rw [Finset.sum_comm]
    have houter : ∀ i : κ,
        ∑ k ∈ s, W1p.value (u i : W1p volume Ω 2) x ^ 2 * ‖∇ (J k) x‖ ^ 2 =
          W1p.value (u i : W1p volume Ω 2) x ^ 2 *
            ∑ k ∈ s, ‖∇ (J k) x‖ ^ 2 := by
      intro i
      rw [Finset.mul_sum]
    simp_rw [houter, ← Finset.sum_mul]
  have hexpand :
      ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i) x‖ ^ 2 =
        ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 +
          (∑ i : κ, W1p.value (u i : W1p volume Ω 2) x ^ 2) *
            (∑ k ∈ s, ‖∇ (J k) x‖ ^ 2) := by
    calc ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i) x‖ ^ 2
        = ∑ k ∈ s, ∑ i : κ,
            (J k x ^ 2 * ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 +
              2 * J k x * W1p.value (u i : W1p volume Ω 2) x *
                ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ +
              W1p.value (u i : W1p volume Ω 2) x ^ 2 * ‖∇ (J k) x‖ ^ 2) := by
            refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i _ => ?_
            exact hnorm k hk i
      _ = (∑ k ∈ s, ∑ i : κ, J k x ^ 2 *
              ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2) +
          (∑ k ∈ s, ∑ i : κ, 2 * J k x *
              W1p.value (u i : W1p volume Ω 2) x *
                ⟪W1p.gradient (u i : W1p volume Ω 2) x, ∇ (J k) x⟫_ℝ) +
          (∑ k ∈ s, ∑ i : κ, W1p.value (u i : W1p volume Ω 2) x ^ 2 *
              ‖∇ (J k) x‖ ^ 2) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by
            rw [hterm1_sum, hterm2_sum, hterm3_sum]
            simp only [add_zero]
  have hGsum :
      ∑ q : κ × ι, gradMatrix (fun i => (u i : W1p volume Ω 2)) x q ^ 2 =
        ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2) x‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, gradMatrix_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hexpand, hGsum]
  simp only [valueVec_apply]

/-- The integrated form of `sum_grad_contDiffSMul_sq_ae`: the sum of the squared localized
gradient norms equals the original gradient norm squared plus the integrated potential term
`∫ (∑_i u_i²) (∑_k |∇J_k|²)`. -/
private lemma sum_norm_gradient_localized_eq {Ω : Opens (EuclideanSpace ℝ ι)}
    {s : Finset Ω} {J : Ω → EuclideanSpace ℝ ι → ℝ}
    {u : κ → W1p0 volume Ω 2} {M : ℝ} (hM0 : 0 ≤ M)
    (hJsmooth : ∀ k, ContDiff ℝ ∞ (J k))
    (hJM : ∀ k ∈ s, ∀ x, |J k x| ≤ M)
    (hJg : ∀ k ∈ s, ∀ x, ‖∇ (J k) x‖ ≤ M)
    (hJsq : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), ∑ k ∈ s, J k x ^ 2 = 1) :
    let v : Ω → κ → W1p volume Ω 2 := fun k i =>
      if hk : k ∈ s then
        W1p.contDiffSMul (J k) (hJsmooth k) hM0 (fun x _ => hJM k hk x)
          (fun x _ => hJg k hk x) (u i : W1p volume Ω 2)
      else (u i : W1p volume Ω 2)
    ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2 =
      (∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (∑ i : κ, valueVec (fun i => (u i : W1p volume Ω 2)) x i ^ 2) *
            (∑ k ∈ s, ‖∇ (J k) x‖ ^ 2) ∂volume := by
  classical
  intro v
  let uW : κ → W1p volume Ω 2 := fun i => (u i : W1p volume Ω 2)
  let SJ : EuclideanSpace ℝ ι → ℝ := fun x => ∑ k ∈ s, ‖∇ (J k) x‖ ^ 2
  have hgrad_int :
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i) x‖ ^ 2 ∂volume =
        ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2 := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ =>
          W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (v k i)
      · intro i _
        exact (Lp.memLp (W1p.gradient (v k i))).integrable_norm_pow two_ne_zero
    · intro k _
      exact integrable_finsetSum _ fun i _ =>
        (Lp.memLp (W1p.gradient (v k i))).integrable_norm_pow two_ne_zero
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i) x‖ ^ 2 =
        ∑ q : κ × ι, gradMatrix uW x q ^ 2 +
          (∑ i : κ, valueVec uW x i ^ 2) * SJ x := by
    simpa only [v, uW, SJ] using
      sum_grad_contDiffSMul_sq_ae (Ω := Ω) (s := s) (J := J) (u := u) (M := M)
        hM0 hJsmooth hJM hJg hJsq
  have hGint : Integrable (fun x => ∑ q : κ × ι, gradMatrix uW x q ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    integrable_finsetSum _ fun q _ => by
      simpa only [sq] using (integrableOn_gradMatrix_mul_gradMatrix uW uW q q).integrable
  have hVint : Integrable (fun x => ∑ i : κ, valueVec uW x i ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    integrable_finsetSum _ fun i _ => by
      simpa only [sq] using (integrableOn_valueVec_mul_valueVec uW uW i i).integrable
  have hSJcont : Continuous SJ := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((ContDiff.continuous_gradient (hJsmooth k) (by simp)).norm.pow 2)
  have hSJbound : ∀ x, SJ x ≤ (s.card : ℝ) * M ^ 2 := by
    intro x
    calc SJ x = ∑ k ∈ s, ‖∇ (J k) x‖ ^ 2 := rfl
      _ ≤ ∑ _k ∈ s, M ^ 2 := Finset.sum_le_sum fun k hk =>
          pow_le_pow_left₀ (norm_nonneg _) (hJg k hk x) 2
      _ = (s.card : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hVSint : Integrable (fun x => (∑ i : κ, valueVec uW x i ^ 2) * SJ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine hVint.mul_bdd hSJcont.aestronglyMeasurable (c := (s.card : ℝ) * M ^ 2) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hSJnn : 0 ≤ SJ x := by
      dsimp only [SJ]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hSJnn]
    exact hSJbound x
  calc ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2
      = ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i) x‖ ^ 2 ∂volume := hgrad_int.symm
    _ = ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (∑ q : κ × ι, gradMatrix uW x q ^ 2 +
            (∑ i : κ, valueVec uW x i ^ 2) * SJ x) ∂volume :=
        integral_congr_ae hpoint
    _ = (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          ∑ q : κ × ι, gradMatrix uW x q ^ 2 ∂volume) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (∑ i : κ, valueVec uW x i ^ 2) * SJ x ∂volume) :=
        integral_add hGint hVSint
    _ = (∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (∑ i : κ, valueVec (fun i => (u i : W1p volume Ω 2)) x i ^ 2) *
            (∑ k ∈ s, ‖∇ (J k) x‖ ^ 2) ∂volume := by
        rw [setIntegral_sum_sq_gradMatrix uW]

/-- The constant-coefficient Gårding inequalities for a localized family, summed over the
partition and written as one integral. -/
private lemma localized_constant_energy_le {Ω : Opens (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ} {lam Λ : ℝ}
    {s : Finset Ω} {v : Ω → κ → W1p volume Ω 2} {v0 : Ω → κ → W1p0 volume Ω 2}
    (hA : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ (ζ : κ → ℝ) (η : ι → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A x *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (hAb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ q q', |A x q q'| ≤ Λ)
    (hv : ∀ (k : Ω), k ∈ s → ∀ i : κ, (v0 k i : W1p volume Ω 2) = v k i) :
    lam * ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        ∑ k ∈ s, gradMatrix (fun i => v k i) x ⬝ᵥ
          (A k.val *ᵥ gradMatrix (fun i => v k i) x) ∂volume := by
  classical
  have hgard : ∀ (k : Ω) (hk : k ∈ s),
      lam * ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2 ≤
        systemEnergyForm (fun _ => A k.val) 0 0 (fun i => v k i) (fun i => v k i) := by
    intro k hk
    have hkA : ∀ (ζ : κ → ℝ) (η : ι → ℝ),
        lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
          (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ
            (A k.val *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := hA k.val k.property
    have h := garding_of_constant (mu := volume) (A := A k.val) Ω hkA (fun i => v0 k i)
    simpa only [hv k hk] using h
  have hsum_gard :
      lam * ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2 ≤
        ∑ k ∈ s, systemEnergyForm (fun _ => A k.val) 0 0
          (fun i => v k i) (fun i => v k i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => hgard k hk
  have hEnergyEq : ∀ (k : Ω), k ∈ s →
      systemEnergyForm (fun _ => A k.val) 0 0 (fun i => v k i) (fun i => v k i) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          gradMatrix (fun i => v k i) x ⬝ᵥ
            (A k.val *ᵥ gradMatrix (fun i => v k i) x) ∂volume := by
    intro k _
    exact systemEnergyForm_zero_zero (fun _ => A k.val) (fun i => v k i) (fun i => v k i)
  have hTermInt : ∀ (k : Ω), k ∈ s → Integrable
      (fun x => gradMatrix (fun i => v k i) x ⬝ᵥ
        (A k.val *ᵥ gradMatrix (fun i => v k i) x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    intro k _
    refine integrable_dotProduct_mulVec (A := fun _ => A k.val) (Λ := Λ)
      (fun q q' => aestronglyMeasurable_const) ?_ ?_
    · exact Filter.Eventually.of_forall fun _ => hAb k.val k.property
    · intro q q'
      exact integrableOn_gradMatrix_mul_gradMatrix (fun i => v k i) (fun i => v k i) q q'
  have hsum_int :
      ∑ k ∈ s, systemEnergyForm (fun _ => A k.val) 0 0 (fun i => v k i) (fun i => v k i) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          ∑ k ∈ s, gradMatrix (fun i => v k i) x ⬝ᵥ
            (A k.val *ᵥ gradMatrix (fun i => v k i) x) ∂volume := by
    rw [Finset.sum_congr rfl fun k hk => hEnergyEq k hk]
    rw [integral_finsetSum]
    intro k hk
    exact hTermInt k hk
  exact hsum_gard.trans hsum_int.le

/-- **Localized integral bound.** The sum of the localized frozen-tensor energies is bounded
above by the variable-coefficient energy plus a small gradient error and a value error. -/
private lemma localized_integral_bound_le {Ω : Opens (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {s : Finset Ω} {J : Ω → EuclideanSpace ℝ ι → ℝ}
    {v : Ω → κ → W1p volume Ω 2} {uW : κ → W1p volume Ω 2}
    {δ_entry ε C Λ : ℝ}
    (hAc : UniformContinuousOn A Ω)
    (hAb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ q q', |A x q q'| ≤ Λ)
    (hCbound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ (G : κ × ι → ℝ) (V : κ → ℝ),
      ∑ k ∈ s, (fun q => J k x * G q + V q.1 * ∇ (J k) x q.2) ⬝ᵥ
          (A k.val *ᵥ fun q => J k x * G q + V q.1 * ∇ (J k) x q.2) ≤
        G ⬝ᵥ (A x *ᵥ G) + δ_entry * (Fintype.card (κ × ι) : ℝ) * (G ⬝ᵥ G) +
          (ε / 4) * (G ⬝ᵥ G) + C * (V ⬝ᵥ V))
    (hgrad_v : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ k ∈ s, ∀ i : κ,
        W1p.gradient (v k i) x =
          J k x • W1p.gradient (uW i) x + W1p.value (uW i) x • ∇ (J k) x) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        ∑ k ∈ s, gradMatrix (fun i => v k i) x ⬝ᵥ
          (A k.val *ᵥ gradMatrix (fun i => v k i) x) ∂volume ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) ∂volume) +
        (δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) *
          (∑ i : κ, ‖W1p.gradient (uW i)‖ ^ 2) +
        C * (∑ i : κ, ‖W1p.value (uW i)‖ ^ 2) := by
  classical
  have hTermInt : ∀ (k : Ω), k ∈ s → Integrable
      (fun x => gradMatrix (fun i => v k i) x ⬝ᵥ
        (A k.val *ᵥ gradMatrix (fun i => v k i) x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    intro k _
    refine integrable_dotProduct_mulVec (A := fun _ => A k.val) (Λ := Λ)
      (fun q q' => aestronglyMeasurable_const) ?_ ?_
    · exact Filter.Eventually.of_forall fun _ => hAb k.val k.property
    · intro q q'
      exact integrableOn_gradMatrix_mul_gradMatrix (fun i => v k i) (fun i => v k i) q q'
  have hgradMatrix_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ k ∈ s, gradMatrix (fun i => v k i) x =
        fun q => J k x * gradMatrix uW x q + valueVec uW x q.1 * ∇ (J k) x q.2 := by
    filter_upwards [hgrad_v] with x hx k hk
    ext q
    rw [gradMatrix_apply]
    have h := hx k hk q.1
    rw [h]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      gradMatrix_apply, valueVec_apply]
  have hpoint_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∑ k ∈ s, gradMatrix (fun i => v k i) x ⬝ᵥ
          (A k.val *ᵥ gradMatrix (fun i => v k i) x) ≤
        gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) +
          δ_entry * (Fintype.card (κ × ι) : ℝ) *
            (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
          (ε / 4) * (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
          C * (valueVec uW x ⬝ᵥ valueVec uW x) := by
    filter_upwards [hgradMatrix_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hmat hx
    have hle := hCbound x hx (gradMatrix uW x) (valueVec uW x)
    have hsum_eq :
        ∑ k ∈ s, gradMatrix (fun i => v k i) x ⬝ᵥ
            (A k.val *ᵥ gradMatrix (fun i => v k i) x) =
          ∑ k ∈ s,
            (fun q => J k x * gradMatrix uW x q +
                valueVec uW x q.1 * ∇ (J k) x q.2) ⬝ᵥ
              (A k.val *ᵥ fun q => J k x * gradMatrix uW x q +
                valueVec uW x q.1 * ∇ (J k) x q.2) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hmat k hk]
    rw [hsum_eq]
    exact hle
  have hAmeas : ∀ p q : κ × ι,
      AEStronglyMeasurable (fun x => A x p q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := fun p q =>
    (hAc.matrix_elem p q).continuousOn.aestronglyMeasurable
      Ω.isOpen.measurableSet
  have hApreInt : Integrable
      (fun x => gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine integrable_dotProduct_mulVec (A := A) (Λ := Λ) hAmeas ?_ ?_
    · exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hAb x hx
    · intro q q'
      exact integrableOn_gradMatrix_mul_gradMatrix uW uW q q'
  have hGint : Integrable (fun x => gradMatrix uW x ⬝ᵥ gradMatrix uW x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    have hfun : (fun x => gradMatrix uW x ⬝ᵥ gradMatrix uW x) =
        fun x => ∑ q : κ × ι, gradMatrix uW x q ^ 2 := by
      funext x
      exact Matrix.dotProduct_self_eq_sum_sq _
    rw [hfun]
    refine integrable_finsetSum _ fun q _ => ?_
    simpa only [sq] using (integrableOn_gradMatrix_mul_gradMatrix uW uW q q).integrable
  have hVint : Integrable (fun x => valueVec uW x ⬝ᵥ valueVec uW x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    have hfun : (fun x => valueVec uW x ⬝ᵥ valueVec uW x) =
        fun x => ∑ i : κ, valueVec uW x i ^ 2 := by
      funext x
      exact Matrix.dotProduct_self_eq_sum_sq _
    rw [hfun]
    refine integrable_finsetSum _ fun i _ => ?_
    simpa only [sq] using (integrableOn_valueVec_mul_valueVec uW uW i i).integrable
  have hAllInt : Integrable
      (fun x => ∑ k ∈ s, gradMatrix (fun i => v k i) x ⬝ᵥ
        (A k.val *ᵥ gradMatrix (fun i => v k i) x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    integrable_finsetSum _ fun k hk => hTermInt k hk
  have hBoundInt : Integrable
      (fun x => gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) +
          δ_entry * (Fintype.card (κ × ι) : ℝ) *
            (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
          (ε / 4) * (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
          C * (valueVec uW x ⬝ᵥ valueVec uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine ((hApreInt.add ?_).add ?_).add ?_
    · exact hGint.const_mul _
    · exact hGint.const_mul _
    · exact hVint.const_mul _
  have hint_le := integral_mono_ae hAllInt hBoundInt hpoint_le
  have hGnorm : ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
      gradMatrix uW x ⬝ᵥ gradMatrix uW x ∂volume =
      ∑ i : κ, ‖W1p.gradient (uW i)‖ ^ 2 := by
    have hfun : (fun x => gradMatrix uW x ⬝ᵥ gradMatrix uW x) =
        fun x => ∑ q : κ × ι, gradMatrix uW x q ^ 2 := by
      funext x
      exact Matrix.dotProduct_self_eq_sum_sq _
    rw [hfun]
    exact setIntegral_sum_sq_gradMatrix uW
  have hVnorm : ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
      valueVec uW x ⬝ᵥ valueVec uW x ∂volume =
      ∑ i : κ, ‖W1p.value (uW i)‖ ^ 2 := by
    have hfun : (fun x => valueVec uW x ⬝ᵥ valueVec uW x) =
        fun x => ∑ i : κ, valueVec uW x i ^ 2 := by
      funext x
      exact Matrix.dotProduct_self_eq_sum_sq _
    rw [hfun]
    exact setIntegral_sum_sq_valueVec uW
  have hbound_integral :
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        (gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) +
          δ_entry * (Fintype.card (κ × ι) : ℝ) *
            (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
          (ε / 4) * (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
          C * (valueVec uW x ⬝ᵥ valueVec uW x)) ∂volume =
        (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) ∂volume) +
          (δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) *
            (∑ i : κ, ‖W1p.gradient (uW i)‖ ^ 2) +
          C * (∑ i : κ, ‖W1p.value (uW i)‖ ^ 2) := by
    have hGc : Integrable (fun x =>
        (δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) *
          (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
        C * (valueVec uW x ⬝ᵥ valueVec uW x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
      (hGint.const_mul _).add (hVint.const_mul _)
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) +
            δ_entry * (Fintype.card (κ × ι) : ℝ) *
              (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
            (ε / 4) * (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
            C * (valueVec uW x ⬝ᵥ valueVec uW x)) ∂volume
        = ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            (gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) +
              ((δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) *
                (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
              C * (valueVec uW x ⬝ᵥ valueVec uW x))) ∂volume := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          ring
      _ = (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) ∂volume) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            ((δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) *
              (gradMatrix uW x ⬝ᵥ gradMatrix uW x) +
            C * (valueVec uW x ⬝ᵥ valueVec uW x)) ∂volume := by
          rw [integral_add hApreInt hGc]
      _ = (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) ∂volume) +
          ((δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) *
            (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
              gradMatrix uW x ⬝ᵥ gradMatrix uW x ∂volume) +
            C * (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
              valueVec uW x ⬝ᵥ valueVec uW x ∂volume)) := by
          congr 1
          rw [integral_add (hGint.const_mul _) (hVint.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = _ := by
          rw [hGnorm, hVnorm]
          ring
  exact hint_le.trans_eq hbound_integral

/-- **Gårding's inequality for the principal part.** Under the partition hypotheses, the energy
form with lower-order coefficients set to zero satisfies a Gårding bound with loss `ε/2` in the
gradient term. -/
private lemma principal_energy_garding {Ω : Opens (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ} {lam ε : ℝ}
    (hAc : UniformContinuousOn A Ω)
    (hA : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ (ζ : κ → ℝ) (η : ι → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A x *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (hε : 0 < ε)
    {s : Finset Ω} {J : Ω → EuclideanSpace ℝ ι → ℝ} {M Λ δ_entry : ℝ}
    (hM1 : 1 ≤ M) (hΛ0 : 0 ≤ Λ)
    (hJcont : ∀ k, ContDiff ℝ ∞ (J k))
    (hJM : ∀ k ∈ s, ∀ x, |J k x| ≤ M)
    (hJg : ∀ k ∈ s, ∀ x, ‖∇ (J k) x‖ ≤ M)
    (hJsq : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), ∑ k ∈ s, J k x ^ 2 = 1)
    (hosc : ∀ k ∈ s, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), J k x ≠ 0 →
      ∀ q q', |A x q q' - A k.val q q'| ≤ δ_entry)
    (hAb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ q q', |A x q q'| ≤ Λ)
    (hδ0 : 0 ≤ δ_entry)
    (hδD : δ_entry * (Fintype.card (κ × ι) : ℝ) ≤ ε / 4) :
    ∃ β : ℝ, ∀ u : κ → W1p0 volume Ω 2,
      (lam - ε / 2) * ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2 -
          β * ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2 ≤
        systemEnergyForm A 0 0 (fun i => (u i : W1p volume Ω 2))
          (fun i => (u i : W1p volume Ω 2)) := by
  classical
  have hM0 : 0 ≤ M := by linarith
  have hη0 : 0 < ε / 4 := by positivity
  obtain ⟨C, _, hCbound⟩ := localized_energy_le (Ω := Ω) (A := A) (s := s) (J := J)
    (M := M) (Λ := Λ) (δ_entry := δ_entry) (η := ε / 4)
    hM0 hΛ0 hδ0 hη0 hJM hJg hJsq hosc hAb
  refine ⟨C + |lam| * (s.card : ℝ) * M ^ 2, fun u => ?_⟩
  let uW : κ → W1p volume Ω 2 := fun i => (u i : W1p volume Ω 2)
  let v : Ω → κ → W1p volume Ω 2 := fun k i =>
    if hk : k ∈ s then
      W1p.contDiffSMul (J k) (hJcont k) hM0 (fun x _ => hJM k hk x)
        (fun x _ => hJg k hk x) (u i : W1p volume Ω 2)
    else (u i : W1p volume Ω 2)
  let v0 : Ω → κ → W1p0 volume Ω 2 := fun k i =>
    if hk : k ∈ s then
      ⟨W1p.contDiffSMul (J k) (hJcont k) hM0 (fun x _ => hJM k hk x)
          (fun x _ => hJg k hk x) (u i : W1p volume Ω 2),
        W1p.contDiffSMul_mem_w1p0Submodule (hJcont k) hM0
          (fun x _ => hJM k hk x) (fun x _ => hJg k hk x) (u i).property⟩
    else u i
  have hv0 : ∀ (k : Ω) (_ : k ∈ s) (i : κ),
      (v0 k i : W1p volume Ω 2) = v k i := by
    intro k hk i
    simp only [v0, v, dite_eq_left hk]
  have hsum_gard := localized_constant_energy_le (Ω := Ω) (A := A) (lam := lam)
    (s := s) (v := v) (v0 := v0) hA hAb hv0
  have hgrad_v' : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ k ∈ s, ∀ i : κ,
        W1p.gradient (v k i) x =
          J k x • W1p.gradient (uW i) x + W1p.value (uW i) x • ∇ (J k) x := by
    simpa only [v, uW] using gradient_localized_ae (Ω := Ω) (s := s) (J := J) (u := u)
      (M := M) hM0 hJcont hJM hJg
  have hbound_le := localized_integral_bound_le (Ω := Ω) (A := A) (s := s) (J := J)
    (v := v) (uW := uW) (C := C) (δ_entry := δ_entry) (ε := ε) (Λ := Λ)
    hAc hAb hCbound hgrad_v'
  -- Combine the estimates.
  let SJ : EuclideanSpace ℝ ι → ℝ := fun x => ∑ k ∈ s, ‖∇ (J k) x‖ ^ 2
  have hVsumInt : Integrable (fun x => ∑ i : κ, valueVec uW x i ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    integrable_finsetSum _ fun i _ => by
      simpa only [sq] using (integrableOn_valueVec_mul_valueVec uW uW i i).integrable
  have hSJcont : Continuous SJ := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((ContDiff.continuous_gradient (hJcont k) (by simp)).norm.pow 2)
  have hSJbound : ∀ x, SJ x ≤ (s.card : ℝ) * M ^ 2 := by
    intro x
    calc SJ x = ∑ k ∈ s, ‖∇ (J k) x‖ ^ 2 := rfl
      _ ≤ ∑ _k ∈ s, M ^ 2 := Finset.sum_le_sum fun k hk =>
          pow_le_pow_left₀ (norm_nonneg _) (hJg k hk x) 2
      _ = (s.card : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hPotInt : Integrable (fun x => (∑ i : κ, valueVec uW x i ^ 2) * SJ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine hVsumInt.mul_bdd hSJcont.aestronglyMeasurable (c := (s.card : ℝ) * M ^ 2) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hSJnn : 0 ≤ SJ x := by
      dsimp only [SJ]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hSJnn]
    exact hSJbound x
  have hVsum_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
      (∑ i : κ, valueVec uW x i ^ 2) ∂volume =
      ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2 := by
    simpa only [uW] using setIntegral_sum_sq_valueVec uW
  have hPot_nonneg :
      0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        (∑ i : κ, valueVec uW x i ^ 2) * SJ x ∂volume :=
    integral_nonneg fun x => mul_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg (valueVec uW x i))
      (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hPot_bound :
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        (∑ i : κ, valueVec uW x i ^ 2) * SJ x ∂volume ≤
        (s.card : ℝ) * M ^ 2 *
          (∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2) := by
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (∑ i : κ, valueVec uW x i ^ 2) * SJ x ∂volume
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          ((s.card : ℝ) * M ^ 2) * (∑ i : κ, valueVec uW x i ^ 2) ∂volume := by
          refine integral_mono_ae hPotInt (hVsumInt.const_mul _)
            (Filter.Eventually.of_forall fun x => ?_)
          have hnn : 0 ≤ ∑ i : κ, valueVec uW x i ^ 2 :=
            Finset.sum_nonneg fun i _ => sq_nonneg _
          have hle := hSJbound x
          calc (∑ i : κ, valueVec uW x i ^ 2) * SJ x
              ≤ (∑ i : κ, valueVec uW x i ^ 2) * ((s.card : ℝ) * M ^ 2) :=
                mul_le_mul_of_nonneg_left hle hnn
            _ = ((s.card : ℝ) * M ^ 2) * (∑ i : κ, valueVec uW x i ^ 2) := by ring
      _ = (s.card : ℝ) * M ^ 2 *
          (∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2) := by
          rw [integral_const_mul, hVsum_eq]
  have hnorm_eq :
      ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2 =
        (∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            (∑ i : κ, valueVec uW x i ^ 2) * SJ x ∂volume := by
    have h := sum_norm_gradient_localized_eq (Ω := Ω) (s := s) (J := J) (u := u) (M := M)
      hM0 hJcont hJM hJg hJsq
    simpa only [v, uW, SJ] using h
  have hlocal_le := hsum_gard.trans hbound_le
  let gradN : ℝ := ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2
  let valN : ℝ := ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2
  let P : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
    (∑ i : κ, valueVec uW x i ^ 2) * SJ x ∂volume
  have hnorm_eq' : ∑ k ∈ s, ∑ i : κ, ‖W1p.gradient (v k i)‖ ^ 2 = gradN + P := by
    simpa only [gradN, valN, P, SJ, uW] using hnorm_eq
  have hlocal_exp :
      lam * gradN + lam * P ≤
        (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) ∂volume) +
          (δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) * gradN +
          C * valN := by
    have h := hlocal_le
    rw [hnorm_eq'] at h
    simpa only [gradN, valN, mul_add] using h
  have hPot_lower : -(|lam| * ((s.card : ℝ) * M ^ 2 * valN)) ≤ lam * P := by
    have hPnn : 0 ≤ P := by
      dsimp only [P]
      exact hPot_nonneg
    have hPbd : P ≤ (s.card : ℝ) * M ^ 2 * valN := by
      simpa only [P, valN, mul_assoc] using hPot_bound
    have h1 : -|lam| * P ≤ lam * P :=
      mul_le_mul_of_nonneg_right (neg_abs_le lam) hPnn
    have h2 : -|lam| * ((s.card : ℝ) * M ^ 2 * valN) ≤ -|lam| * P :=
      mul_le_mul_of_nonpos_left hPbd (neg_nonpos.mpr (abs_nonneg lam))
    calc -(|lam| * ((s.card : ℝ) * M ^ 2 * valN))
        = -|lam| * ((s.card : ℝ) * M ^ 2 * valN) := by ring
      _ ≤ -|lam| * P := h2
      _ ≤ lam * P := h1
  have hgradN_nonneg : 0 ≤ gradN :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hδD' : δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4 ≤ ε / 2 := by
    linarith [hδD]
  have hδg : (δ_entry * (Fintype.card (κ × ι) : ℝ) + ε / 4) * gradN ≤
      (ε / 2) * gradN :=
    mul_le_mul_of_nonneg_right hδD' hgradN_nonneg
  have hfinal :
      (lam - ε / 2) * gradN - (C + |lam| * (s.card : ℝ) * M ^ 2) * valN ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) ∂volume := by
    have hPot' : -(|lam| * (s.card : ℝ) * M ^ 2 * valN) ≤ lam * P := by
      simpa only [mul_assoc] using hPot_lower
    have hlin : (lam - ε / 2) * gradN - (C + |lam| * (s.card : ℝ) * M ^ 2) * valN =
        lam * gradN - (ε / 2) * gradN -
          (C * valN + |lam| * (s.card : ℝ) * M ^ 2 * valN) := by ring
    rw [hlin]
    linarith [hlocal_exp, hδg, hPot']
  rw [systemEnergyForm_zero_zero]
  exact hfinal

/-- **Absorption of the lower-order terms.** With `b` and `c` measurable and bounded by `M`
and `ε > 0`, the lower-order part of the system energy is bounded below by
`-(ε/2) ‖∇u‖² - C ‖u‖²`. -/
private lemma lower_order_ge {Ω : Opens (EuclideanSpace ℝ ι)}
    {b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ}
    {c : EuclideanSpace ℝ ι → Matrix κ κ ℝ} {M ε : ℝ}
    (hε : 0 < ε)
    (hbm : AEStronglyMeasurable b (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (hb : ∀ x i q, |b x i q| ≤ M) (hc : ∀ x i j, |c x i j| ≤ M)
    (u : κ → W1p0 volume Ω 2) :
    -((ε / 2) * ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2) -
        (|M| ^ 2 * ((Fintype.card (κ × ι) : ℝ) + 1) * (Fintype.card κ : ℝ) / ε +
          |M| * (Fintype.card κ : ℝ)) *
          ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        (valueVec (fun i => (u i : W1p volume Ω 2)) x ⬝ᵥ
            (b x *ᵥ gradMatrix (fun i => (u i : W1p volume Ω 2)) x) +
          valueVec (fun i => (u i : W1p volume Ω 2)) x ⬝ᵥ
            (c x *ᵥ valueVec (fun i => (u i : W1p volume Ω 2)) x)) ∂volume := by
  classical
  let uW : κ → W1p volume Ω 2 := fun i => (u i : W1p volume Ω 2)
  let N : ℝ := (Fintype.card κ : ℝ)
  let D : ℝ := (Fintype.card (κ × ι) : ℝ)
  let Cb : ℝ := |M| ^ 2 * (D + 1) * N / ε
  let Cc : ℝ := |M| * N
  let Cbc : ℝ := Cb + Cc
  have hMabs0 : 0 ≤ |M| := abs_nonneg M
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hpt : ∀ x, -((ε / 2) * ∑ q : κ × ι, gradMatrix uW x q ^ 2 +
        Cbc * ∑ i : κ, valueVec uW x i ^ 2) ≤
      valueVec uW x ⬝ᵥ (b x *ᵥ gradMatrix uW x) +
        valueVec uW x ⬝ᵥ (c x *ᵥ valueVec uW x) := by
    intro x
    let G : κ × ι → ℝ := gradMatrix uW x
    let V : κ → ℝ := valueVec uW x
    let SG : ℝ := ∑ q : κ × ι, |G q|
    let SV : ℝ := ∑ i : κ, |V i|
    have hGG : 0 ≤ G ⬝ᵥ G := Matrix.dotProduct_self_nonneg G
    have hSG2 : SG ^ 2 ≤ D * (G ⬝ᵥ G) := by
      simpa only [SG, D] using Matrix.sq_sum_abs_le_card_mul_dotProduct G
    have hSV2 : SV ^ 2 ≤ N * (V ⬝ᵥ V) := by
      simpa only [SV, N] using Matrix.sq_sum_abs_le_card_mul_dotProduct V
    have hbabs : ∀ x i q, |b x i q| ≤ |M| := fun x i q => (hb x i q).trans (le_abs_self M)
    have hcabs : ∀ x i j, |c x i j| ≤ |M| := fun x i j => (hc x i j).trans (le_abs_self M)
    have hb_bound : |V ⬝ᵥ (b x *ᵥ G)| ≤ (ε / 2) * (G ⬝ᵥ G) + Cb * (V ⬝ᵥ V) := by
      have h1 := Matrix.abs_dotProduct_mulVec_le_sum_abs (hbabs x) V G
      have h2raw := TauCeti.scaled_mul_le (a := SG) (b := SV) (D := D) (N := N)
        (P := G ⬝ᵥ G) (Q := V ⬝ᵥ V) (η := ε / 2) (B := |M|)
        hD0 (by positivity) hGG hSG2 hSV2
      have hcoef : |M| ^ 2 * (D + 1) * N / (2 * (ε / 2)) = Cb := by
        simp only [Cb]
        field_simp
      have h2 : |M| * SG * SV ≤ (ε / 2) * (G ⬝ᵥ G) + Cb * (V ⬝ᵥ V) := by
        simpa only [hcoef] using h2raw
      calc |V ⬝ᵥ (b x *ᵥ G)| ≤ |M| * SV * SG := by
            simpa only [SV, SG] using h1
        _ = |M| * SG * SV := by ring
        _ ≤ (ε / 2) * (G ⬝ᵥ G) + Cb * (V ⬝ᵥ V) := h2
    have hc_bound : |V ⬝ᵥ (c x *ᵥ V)| ≤ Cc * (V ⬝ᵥ V) := by
      have h1 := Matrix.abs_dotProduct_mulVec_le_sum_abs (hcabs x) V V
      have h2 : SV ^ 2 ≤ N * (V ⬝ᵥ V) := hSV2
      have h3 : |M| * SV ^ 2 ≤ Cc * (V ⬝ᵥ V) := by
        calc |M| * SV ^ 2 ≤ |M| * (N * (V ⬝ᵥ V)) :=
              mul_le_mul_of_nonneg_left h2 hMabs0
          _ = Cc * (V ⬝ᵥ V) := by simp only [Cc]; ring
      calc |V ⬝ᵥ (c x *ᵥ V)| ≤ |M| * SV * SV := by
            simpa only [SV] using h1
        _ = |M| * SV ^ 2 := by ring
        _ ≤ Cc * (V ⬝ᵥ V) := h3
    have hGGsum : G ⬝ᵥ G = ∑ q : κ × ι, gradMatrix uW x q ^ 2 := by
      exact Matrix.dotProduct_self_eq_sum_sq G
    have hVVsum : V ⬝ᵥ V = ∑ i : κ, valueVec uW x i ^ 2 := by
      exact Matrix.dotProduct_self_eq_sum_sq V
    rw [← hGGsum, ← hVVsum]
    have h1 : -(ε / 2 * (G ⬝ᵥ G) + Cb * (V ⬝ᵥ V)) ≤ V ⬝ᵥ (b x *ᵥ G) := by
      linarith [neg_abs_le (V ⬝ᵥ (b x *ᵥ G)), hb_bound]
    have h2 : -(Cc * (V ⬝ᵥ V)) ≤ V ⬝ᵥ (c x *ᵥ V) := by
      linarith [neg_abs_le (V ⬝ᵥ (c x *ᵥ V)), hc_bound]
    have h3 : ε / 2 * (G ⬝ᵥ G) + Cbc * (V ⬝ᵥ V) =
        (ε / 2 * (G ⬝ᵥ G) + Cb * (V ⬝ᵥ V)) + Cc * (V ⬝ᵥ V) := by
      simp only [Cbc]; ring
    linarith [h1, h2, h3]
  -- Integrability of the lower-order integrand.
  have hbentry (i : κ) (q : κ × ι) :
      AEStronglyMeasurable (fun x => b x i q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    exact (hbm.eval (i := i)).eval (i := q)
  have hcentry (i j : κ) :
      AEStronglyMeasurable (fun x => c x i j)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    exact (hcm.eval (i := i)).eval (i := j)
  have hbInt : Integrable
      (fun x => valueVec uW x ⬝ᵥ (b x *ᵥ gradMatrix uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine integrable_dotProduct_mulVec (A := b) (Λ := |M|) hbentry ?_ ?_
    · exact Filter.Eventually.of_forall fun x i q => (hb x i q).trans (le_abs_self M)
    · intro i q
      exact integrableOn_valueVec_mul_gradMatrix uW uW i q
  have hcInt : Integrable
      (fun x => valueVec uW x ⬝ᵥ (c x *ᵥ valueVec uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine integrable_dotProduct_mulVec (A := c) (Λ := |M|) hcentry ?_ ?_
    · exact Filter.Eventually.of_forall fun x i j => (hc x i j).trans (le_abs_self M)
    · intro i j
      exact integrableOn_valueVec_mul_valueVec uW uW i j
  have hbcInt : Integrable
      (fun x => valueVec uW x ⬝ᵥ (b x *ᵥ gradMatrix uW x) +
        valueVec uW x ⬝ᵥ (c x *ᵥ valueVec uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := hbInt.add hcInt
  have hGsumInt : Integrable (fun x => ∑ q : κ × ι, gradMatrix uW x q ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    integrable_finsetSum _ fun q _ => by
      simpa only [sq] using (integrableOn_gradMatrix_mul_gradMatrix uW uW q q).integrable
  have hVsumInt : Integrable (fun x => ∑ i : κ, valueVec uW x i ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    integrable_finsetSum _ fun i _ => by
      simpa only [sq] using (integrableOn_valueVec_mul_valueVec uW uW i i).integrable
  have hnegInt : Integrable
      (fun x => -((ε / 2) * ∑ q : κ × ι, gradMatrix uW x q ^ 2 +
        Cbc * ∑ i : κ, valueVec uW x i ^ 2))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    ((hGsumInt.const_mul _).add (hVsumInt.const_mul _)).neg
  have hint := integral_mono_ae hnegInt hbcInt (Filter.Eventually.of_forall hpt)
  have hint_eq :
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        -((ε / 2) * ∑ q : κ × ι, gradMatrix uW x q ^ 2 +
          Cbc * ∑ i : κ, valueVec uW x i ^ 2) ∂volume =
        -((ε / 2) * ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2) -
          Cbc * ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2 := by
    rw [integral_neg, integral_add (hGsumInt.const_mul _) (hVsumInt.const_mul _),
      integral_const_mul, integral_const_mul, ← setIntegral_sum_sq_gradMatrix uW,
      ← setIntegral_sum_sq_valueVec uW]
    ring
  rw [hint_eq] at hint
  simpa only [Cbc, Cb, Cc, D, N] using hint

/-- **Gårding's inequality for uniformly continuous coefficients.** On a bounded open set
`Ω ⊆ ℝ^d`, if `A` is uniformly continuous on `Ω` and satisfies the Legendre–Hadamard
condition with constant `λ`, and `b`, `c` are measurable and bounded by `M`, then for every
`ε > 0` there is `β` with
`B(u, u) ≥ (λ − ε)‖∇u‖²_{L²} − β‖u‖²_{L²}` for every `u ∈ H¹₀(Ω)^N`. -/
theorem _root_.Bornology.IsBounded.exists_garding_of_uniformContinuousOn
    {Ω : Opens (EuclideanSpace ℝ ι)}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ}
    {c : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    {lam M : ℝ} (hAc : UniformContinuousOn A Ω)
    (hA : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ (ζ : κ → ℝ) (η : ι → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A x *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (hbm : AEStronglyMeasurable b (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (hb : ∀ x i q, |b x i q| ≤ M) (hc : ∀ x i j, |c x i j| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, ∀ u : κ → W1p0 volume Ω 2,
      (lam - ε) * ∑ i, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2 -
          β * ∑ i, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2 ≤
        systemEnergyForm A b c (fun i => (u i : W1p volume Ω 2))
          (fun i => (u i : W1p volume Ω 2)) := by
  classical
  let D : ℝ := (Fintype.card (κ × ι) : ℝ)
  let δ_entry : ℝ := ε / (4 * (D + 1))
  have hδpos : 0 < δ_entry := by
    dsimp only [δ_entry]
    positivity
  have hδ0 : 0 ≤ δ_entry := le_of_lt hδpos
  have hδD : δ_entry * D ≤ ε / 4 := by
    have h1 : (ε / (4 * (D + 1))) * D = ε * D / (4 * (D + 1)) := by ring
    rw [show δ_entry * D = (ε / (4 * (D + 1))) * D from rfl, h1]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (D + 1))]
    have h2 : ε * D ≤ ε * (D + 1) := by nlinarith
    linarith [h2]
  obtain ⟨s, J, M₀, Λ, hM₁, hΛpos, hJcont, _, hJM, hJg, hJsq, hosc, hAb⟩ :=
    _root_.Bornology.IsBounded.exists_garding_partition (Ω := Ω) hΩ hAc hδpos
  have hΛ0 : 0 ≤ Λ := le_of_lt hΛpos
  have hδD' : δ_entry * (Fintype.card (κ × ι) : ℝ) ≤ ε / 4 := by
    simpa only [D] using hδD
  obtain ⟨β₁, hβ₁⟩ := principal_energy_garding (Ω := Ω) (A := A) hAc hA hε
    hM₁ hΛ0 hJcont hJM hJg hJsq hosc hAb hδ0 hδD'
  let C₂ : ℝ := |M| ^ 2 * ((Fintype.card (κ × ι) : ℝ) + 1) * (Fintype.card κ : ℝ) / ε +
    |M| * (Fintype.card κ : ℝ)
  refine ⟨β₁ + C₂, fun u => ?_⟩
  let uW : κ → W1p volume Ω 2 := fun i => (u i : W1p volume Ω 2)
  have hprincipal := hβ₁ u
  have hlower := lower_order_ge (Ω := Ω) (b := b) (c := c) (M := M) (ε := ε)
    hε hbm hcm hb hc u
  -- Split the energy form into its principal and lower-order parts.
  have hAmeas : ∀ p q : κ × ι,
      AEStronglyMeasurable (fun x => A x p q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := fun p q =>
    (hAc.matrix_elem p q).continuousOn.aestronglyMeasurable
      Ω.isOpen.measurableSet
  have hA_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ q q' : κ × ι, |A x q q'| ≤ Λ :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hAb x hx
  have hAint : Integrable
      (fun x => gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine integrable_dotProduct_mulVec (A := A) (Λ := Λ) hAmeas hA_bound ?_
    intro q q'
    exact integrableOn_gradMatrix_mul_gradMatrix uW uW q q'
  have hb_entry : ∀ i q, AEStronglyMeasurable (fun x => b x i q)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := fun i q =>
    (hbm.eval (i := i)).eval (i := q)
  have hc_entry : ∀ i j, AEStronglyMeasurable (fun x => c x i j)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := fun i j =>
    (hcm.eval (i := i)).eval (i := j)
  have hTotalInt : Integrable
      (fun x => gradMatrix uW x ⬝ᵥ (A x *ᵥ gradMatrix uW x) +
        valueVec uW x ⬝ᵥ (b x *ᵥ gradMatrix uW x) +
        valueVec uW x ⬝ᵥ (c x *ᵥ valueVec uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    integrableOn_systemEnergyForm_integrand (mu := volume) (Omega := Ω)
      (A := A) (b := b) (c := c) (Λ := Λ) (M := M)
      hAmeas hA_bound hb_entry (Filter.Eventually.of_forall fun x => hb x)
      hc_entry (Filter.Eventually.of_forall fun x => hc x) uW uW |>.integrable
  have hbcInt : Integrable
      (fun x => valueVec uW x ⬝ᵥ (b x *ᵥ gradMatrix uW x) +
        valueVec uW x ⬝ᵥ (c x *ᵥ valueVec uW x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine (hTotalInt.sub hAint).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have hsplit : systemEnergyForm A b c uW uW =
      systemEnergyForm A 0 0 uW uW +
        ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (valueVec uW x ⬝ᵥ (b x *ᵥ gradMatrix uW x) +
            valueVec uW x ⬝ᵥ (c x *ᵥ valueVec uW x)) ∂volume := by
    rw [systemEnergyForm_def, systemEnergyForm_zero_zero A uW uW]
    rw [← integral_add hAint hbcInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  calc (lam - ε) * ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2 -
        (β₁ + C₂) * ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2
      = ((lam - ε / 2) * ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2 -
            β₁ * ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2) +
        (-((ε / 2) * ∑ i : κ, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2) -
          C₂ * ∑ i : κ, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2) := by ring
    _ ≤ systemEnergyForm A 0 0 uW uW +
        ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (valueVec uW x ⬝ᵥ (b x *ᵥ gradMatrix uW x) +
            valueVec uW x ⬝ᵥ (c x *ᵥ valueVec uW x)) ∂volume :=
        add_le_add hprincipal hlower
    _ = systemEnergyForm A b c uW uW := hsplit.symm

end TauCeti.PDE

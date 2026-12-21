/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.Support

/-!
# Localized energy of finite divergence-form systems with a shared principal matrix

The principal part is diagonal in the components: the same scalar matrix `a` acts on the
spatial gradient of each component `f i`. The divergence forcing `U` and residual `W` can
couple components, but the principal part has no such coupling. Testing diffusion with the
squared cutoff times the field subtracts a multiple of the weighted gradient energy.
Divergence forcing is controlled by part of that energy and a lower-order flux term. The
system bound subtracts `λ/4` times the nonnegative localized gradient energy summed over
the components.

The estimate is at a fixed parameter value and is uniform under a bound on the principal
coefficients and a common ellipticity lower bound.
For a time slice of a parabolic equation, the left-hand side is the energy rate integrand after
spatial integration. This gives a local Euclidean analogue of the integration by parts and
absorption in Kotschwar's Proposition 7 for Ricci-flow uniqueness. The error term here is an
unweighted integral over the cutoff support; the proposition uses a weighted error bound.

## Main declarations

* `IsOpen.exists_uniform_localized_elliptic_energy_bound` controls the diffusion.
* `IsOpen.exists_localized_divergence_flux_bound` controls the divergence forcing.
* `IsOpen.exists_uniform_system_energy_rate_bound` combines these bounds with a
  coupled residual estimate.

## References

* Brett Kotschwar, *An energy approach to the problem of uniqueness for the Ricci flow*,
  Proposition 7 and its pointwise inputs, equations (12)–(15).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open MeasureTheory Set
open scoped ContDiff Gradient Matrix Matrix.Norms.L2Operator Topology

namespace TauCeti.PDE

/-- A finite sum of squares continuous on the cutoff support is integrable after weighting by
the squared cutoff. -/
private theorem integrable_cutoff_sq_mul_sum_sq {ι : Type*} [Fintype ι] {I : Type*} [Fintype I]
    {s : Set (EuclideanSpace ℝ ι)} {φ : EuclideanSpace ℝ ι → ℝ} {f : I → EuclideanSpace ℝ ι → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ s)
    (hf : ∀ i, ContinuousOn (f i) s) : Integrable (fun x ↦ φ x ^ 2 * ∑ i, f i x ^ 2) := by
  have hs := tsupport_pow_subset φ two_ne_zero
  exact (hφ.pow 2).integrable_mul_of_continuousOn
    (hφc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hφs)
    (continuousOn_finsetSum _ fun i _ ↦ (hf i).pow 2)

/-- The cutoff test is continuously differentiable and has compact support inside the
support of the cutoff. -/
private theorem cutoff_sq_mul_test {ι : Type*} [Fintype ι]
    {V : Set (EuclideanSpace ℝ ι)} {φ f : EuclideanSpace ℝ ι → ℝ} (hV : IsOpen V)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V)
    (hf : ContDiffOn ℝ 1 f V) :
    ContDiff ℝ 1 (fun x ↦ φ x ^ 2 * f x) ∧ HasCompactSupport (fun x ↦ φ x ^ 2 * f x) ∧
      tsupport (fun x ↦ φ x ^ 2 * f x) ⊆ tsupport φ := by
  have hs := tsupport_pow_subset φ two_ne_zero
  have hsub : tsupport (fun x ↦ φ x ^ 2 * f x) ⊆ tsupport φ :=
    tsupport_mul_subset_left.trans hs
  exact ⟨hf.contDiff_smul_of_tsupport_subset hV (hφ.contDiffOn.pow 2) (hs.trans hφV),
    hφc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub⟩

/-- After integration by parts, a finite directional flux pairs with the expanded derivative
of the cutoff test; this expanded pairing is integrable. -/
private theorem integral_cutoff_flux_eq {ι : Type*} [Fintype ι]
    {V : Set (EuclideanSpace ℝ ι)} {φ f : EuclideanSpace ℝ ι → ℝ} (hV : IsOpen V)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V)
    (hf : ContDiffOn ℝ 1 f V) (q : ι → EuclideanSpace ℝ ι → ℝ)
    (hq : ∀ i, ContDiffOn ℝ 1 (q i) V) (e : ι → EuclideanSpace ℝ ι) :
    let R : EuclideanSpace ℝ ι → ℝ := fun x ↦ -∑ i,
      (φ x ^ 2 * fderiv ℝ f x (e i) + 2 * φ x * fderiv ℝ φ x (e i) * f x) * q i x
    Integrable R ∧
      (∫ x, φ x ^ 2 * f x * ∑ i, fderiv ℝ (q i) x (e i)) = ∫ x, R x := by
  dsimp only
  obtain ⟨hg, hgc, hgφ⟩ := cutoff_sq_mul_test hV hφ hφc hφV hf
  have hq' (i) (x) (hx : x ∈ tsupport (fun y ↦ φ y ^ 2 * f y)) :
      ContDiffAt ℝ 1 (q i) x := (hq i).contDiffAt (hV.mem_nhds (hφV (hgφ hx)))
  have hqi (i) : IntegrableOn (q i) (tsupport (fun y ↦ φ y ^ 2 * f y)) :=
    ((hq i).continuousOn.mono (hgφ.trans hφV)).integrableOn_compact hgc
  have hdi (i) : IntegrableOn (fun x ↦ fderiv ℝ (q i) x (e i))
      (tsupport (fun y ↦ φ y ^ 2 * f y)) :=
    ((((hq i).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const).mono
      (hgφ.trans hφV)).integrableOn_compact hgc
  have hd := hφ.differentiable one_ne_zero
  have hs := (tsupport_pow_subset φ two_ne_zero).trans hφV
  -- Put the cutoff in the second slot to use the derivative rule on its support.
  have hmul : (fun y ↦ φ y ^ 2 * f y) =
      fun y ↦ (ContinuousLinearMap.mul ℝ ℝ).flip (f y) ((φ ^ 2) y) := by
    funext y
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', Pi.pow_apply]
  have hD (x w) : fderiv ℝ (fun y ↦ φ y ^ 2 * f y) x w = φ x ^ 2 * fderiv ℝ f x w +
      2 * φ x * fderiv ℝ φ x w * f x := by
    rw [hmul, (ContinuousLinearMap.mul ℝ ℝ).flip.fderiv_of_tsupport_subset_right
      (hf.differentiableOn one_ne_zero) (hd.pow 2) hV hs x, fderiv_pow 2 (hd x)]
    simp only [ContinuousLinearMap.flip_mul, ContinuousLinearMap.precompR_apply,
      Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, map_smul,
      ContinuousLinearMap.compL_apply, Pi.pow_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
      ContinuousLinearMap.precompL_apply]
    ring
  constructor
  · have hi := (integrable_finsetSum Finset.univ fun i _ ↦
      (hqi i).integrable_fderiv_smul_of_tsupport hg hgc (e i)).neg
    exact hi.congr (ae_of_all _ fun x ↦ by simp only [Pi.neg_apply, smul_eq_mul, hD])
  · rw [integral_neg]
    simpa only [smul_eq_mul, hD] using integral_smul_sum_fderiv_eq_neg hg hgc q
      (fun i x hx ↦ (hq' i x hx).differentiableAt one_ne_zero) e hdi (μ := volume)

/-- Absorb the differentiated-field and differentiated-cutoff terms in a flux pairing. -/
private theorem cutoff_flux_pairing_le (w f p d u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -((w ^ 2 * p + 2 * w * d * f) * u) ≤ ε * (w * p) ^ 2 +
      (f * d) ^ 2 + (1 + 1 / (4 * ε)) * (w * u) ^ 2 := by
  have h := two_mul_le_add_mul_sq (a := -(w * p)) (b := w * u / 2) hε
  have hfirst : -(w * p) * (w * u) ≤ ε * (w * p) ^ 2 +
      (1 / (4 * ε)) * (w * u) ^ 2 := by
    -- Normalize the Young bound after halving the second argument.
    convert h using 1 <;> ring
  have hsecond := two_mul_le_add_sq (-(f * d)) (w * u)
  nlinarith only [hfirst, hsecond]

/-- Sum the pointwise Young inequalities and use the bound on the cutoff gradient. -/
private theorem cutoff_flux_sum_pairing_le {ι : Type*} [Fintype ι]
    (w f : ℝ) (p d u : ι → ℝ) {ε A : ℝ} (hε : 0 < ε) (hd : (∑ i, d i ^ 2) ≤ A) :
    -(∑ i, (w ^ 2 * p i + 2 * w * d i * f) * u i) ≤
      ε * (w ^ 2 * ∑ i, p i ^ 2) + A * f ^ 2 +
        (1 + 1 / (4 * ε)) * (w ^ 2 * ∑ i, u i ^ 2) := by
  calc
    _ = ∑ i, -((w ^ 2 * p i + 2 * w * d i * f) * u i) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ i, (ε * (w * p i) ^ 2 + (f * d i) ^ 2 +
        (1 + 1 / (4 * ε)) * (w * u i) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ cutoff_flux_pairing_le w f (p i) (d i) (u i) hε
    _ = ε * (w ^ 2 * ∑ i, p i ^ 2) + f ^ 2 * (∑ i, d i ^ 2) +
        (1 + 1 / (4 * ε)) * (w ^ 2 * ∑ i, u i ^ 2) := by
      simp only [mul_pow, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have hrem := mul_le_mul_of_nonneg_right hd (sq_nonneg f)
      linarith only [hrem]

/-- Multiply a pointwise bound by the squared cutoff and integrate the finite sum. -/
private theorem integral_sum_cutoff_sq_le {ι I : Type*} [Fintype ι] [Fintype I]
    {φ R : EuclideanSpace ℝ ι → ℝ} {F : I → EuclideanSpace ℝ ι → ℝ}
    (hF : ∀ i, Integrable (fun x ↦ φ x ^ 2 * F i x))
    (hR : Integrable (fun x ↦ φ x ^ 2 * R x))
    (h : ∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, F i x) ≤ R x) :
    (∑ i, ∫ x, φ x ^ 2 * F i x) ≤ ∫ x, φ x ^ 2 * R x := by
  rw [← integral_finsetSum _ (fun i _ ↦ hF i)]
  exact integral_mono_of_eq_zero_off (isClosed_tsupport φ).measurableSet
    (integrable_finsetSum _ (fun i _ ↦ hF i)).integrableOn hR.integrableOn
    (ae_of_all _ fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (ae_of_all _ fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) <|
    ((ae_restrict_iff' (isClosed_tsupport φ).measurableSet).1 h).mono fun x hx hmem ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hx hmem) (sq_nonneg (φ x))

/-- A cutoff-weighted pointwise bound on the support gives the corresponding summed integral
bound. The densities are integrable after multiplying by the squared cutoff. -/
private theorem integral_sum_cutoff_sq_le_add {ι I : Type*} [Fintype ι] [Fintype I]
    {φ ρ : EuclideanSpace ℝ ι → ℝ} {F G : I → EuclideanSpace ℝ ι → ℝ} {a b : ℝ}
    (hF : ∀ i, Integrable (fun x ↦ φ x ^ 2 * F i x))
    (hG : ∀ i, Integrable (fun x ↦ φ x ^ 2 * G i x))
    (hρ : Integrable (fun x ↦ φ x ^ 2 * ρ x))
    (h : ∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, F i x) ≤ a * (∑ i, G i x) + b * ρ x) :
    (∑ i, ∫ x, φ x ^ 2 * F i x) ≤ a * (∑ i, ∫ x, φ x ^ 2 * G i x) +
      b * (∫ x, φ x ^ 2 * ρ x) := by
  classical
  have heq (x) : φ x ^ 2 * (a * (∑ i, G i x) + b * ρ x) =
      a * (∑ i, φ x ^ 2 * G i x) + b * (φ x ^ 2 * ρ x) := by
    rw [mul_add, mul_left_comm (φ x ^ 2) a, Finset.mul_sum, mul_left_comm (φ x ^ 2) b]
  have hGi := (integrable_finsetSum Finset.univ (fun i _ ↦ hG i)).const_mul a
  have hρi := hρ.const_mul b
  calc
    _ ≤ ∫ x, φ x ^ 2 * (a * (∑ i, G i x) + b * ρ x) :=
      integral_sum_cutoff_sq_le hF ((hGi.add hρi).congr (ae_of_all _ fun x ↦ (heq x).symm)) h
    _ = _ := by
      simp_rw [heq, integral_add hGi hρi, integral_const_mul,
        integral_finsetSum _ (fun i _ ↦ hG i)]

/-- The weighted rates split into two principal terms and a residual whenever the equation
holds on the cutoff support. -/
private theorem integral_sum_cutoff_rate_eq {ι I : Type*} [Fintype ι] [Fintype I]
    {φ : EuclideanSpace ℝ ι → ℝ} {f v P Q W : I → EuclideanSpace ℝ ι → ℝ}
    (hP : ∀ i, Integrable (fun x ↦ φ x ^ 2 * f i x * P i x))
    (hQ : ∀ i, Integrable (fun x ↦ φ x ^ 2 * f i x * Q i x))
    (hW : ∀ i, Integrable (fun x ↦ φ x ^ 2 * (2 * f i x * W i x)))
    (heq : ∀ i, ∀ᵐ x ∂volume.restrict (tsupport φ), v i x = P i x + Q i x + W i x) :
    (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) =
      2 * (∑ i, ∫ x, φ x ^ 2 * f i x * P i x) +
      2 * (∑ i, ∫ x, φ x ^ 2 * f i x * Q i x) +
      (∑ i, ∫ x, φ x ^ 2 * (2 * f i x * W i x)) := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hfirst := (hP i).const_mul 2
  have hsecond := (hQ i).const_mul 2
  have hsum : Integrable (fun x ↦ 2 * (φ x ^ 2 * f i x * P i x) +
      2 * (φ x ^ 2 * f i x * Q i x)) := hfirst.add hsecond
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hfirst hsecond,
    ← integral_add hsum (hW i)]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' (isClosed_tsupport φ).measurableSet).1 (heq i)] with x hxEq
  by_cases hx : x ∈ tsupport φ
  · rw [hxEq hx]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]


private theorem cutoff_matrix_pairing_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w f : ℝ) (a : ι → ι → ℝ) (p d : EuclideanSpace ℝ ι) {lambda L M : ℝ}
    (hlambda : 0 < lambda)
    (hell : lambda * (∑ i, p i ^ 2) ≤ ∑ i, ∑ j, a i j * p i * p j)
    (ha : ‖(Matrix.of a : Matrix ι ι ℝ)‖ ≤ L) (hM : 0 ≤ M) (hd : ‖d‖ ≤ M) :
    -(∑ i, (w ^ 2 * p i + 2 * w * d i * f) * (∑ j, a i j * p j)) ≤
      -(lambda / 2) * (w ^ 2 * ∑ i, p i ^ 2) + (2 * L ^ 2 / lambda * M ^ 2) * f ^ 2 := by
  let A : Matrix ι ι ℝ := Matrix.of a
  have hlow : lambda * ‖p‖ ^ 2 ≤ A.toQuadraticForm' p := by
    simpa only [EuclideanSpace.real_norm_sq_eq, Matrix.toQuadraticForm'_apply_eq_sum_sum,
      A, Matrix.of_apply, mul_assoc] using hell
  have hu : |d ⬝ᵥ (A *ᵥ p)| ≤ L * ‖d‖ * ‖p‖ := by
    have h := Matrix.norm_star_dotProduct_mulVec_le_l2_opNorm A d.ofLp p.ofLp
    simp only [star_trivial, WithLp.toLp_ofLp, Real.norm_eq_abs] at h
    rw [mul_comm L ‖d‖]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (norm_nonneg d)) (norm_nonneg p))
  have habsorb := mul_sq_mul_norm_sq_le_matrixBilinearForm_add hlambda w f p d hlow hu
  have htest : matrixBilinearForm A (w • (w • p + f • d) + (w * f) • d) p =
      ∑ i, (w ^ 2 * p i + 2 * w * d i * f) * (∑ j, a i j * p j) := by
    rw [matrixBilinearForm_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    congr 1
    ring
  rw [htest, EuclideanSpace.real_norm_sq_eq] at habsorb
  have hrem := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg d) hM).mpr hd) (sq_nonneg f)
  have hrem' := mul_le_mul_of_nonneg_left hrem
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg L)) hlambda.le)
  nlinarith only [habsorb, hrem']

private theorem integral_le_add_field_energy {ι : Type*} [Fintype ι]
    {φ R P f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} (hφc : HasCompactSupport φ)
    (hf : ContinuousOn f (tsupport φ)) (hR : Integrable R) (hP : Integrable P)
    (hR₀ : ∀ x ∉ tsupport φ, R x = 0) (hP₀ : ∀ x ∉ tsupport φ, P x = 0)
    (h : ∀ x ∈ tsupport φ, R x ≤ P x + C * f x ^ 2) :
    (∫ x, R x) ≤ (∫ x, P x) + C * ∫ x in tsupport φ, f x ^ 2 := by
  have hm := (isClosed_tsupport φ).measurableSet
  have hKi : Integrable ((tsupport φ).indicator (fun x ↦ f x ^ 2)) :=
    ((hf.pow 2).integrableOn_compact' hφc hm).integrable_indicator hm
  calc
    (∫ x, R x) ≤ ∫ x, P x + C * (tsupport φ).indicator (fun y ↦ f y ^ 2) x :=
      integral_mono_of_eq_zero_off hm hR.integrableOn (hP.add (hKi.const_mul C)).integrableOn
        (ae_of_all _ hR₀)
        (ae_of_all _ fun x hx ↦ by simp [hP₀ x hx, indicator_of_notMem hx])
        (ae_of_all _ fun x hx ↦ by simpa only [indicator_of_mem hx] using h x hx)
    _ = _ := by rw [integral_add hP (hKi.const_mul C), integral_const_mul, integral_indicator hm]

/-- Testing the divergence of the flux `a ∇f` against `φ² f` gives at most
`-(lambda / 2) ∫ φ² |∇f|² + C ∫_{tsupport φ} f²`. The constant `C` depends only on the
cutoff and the bounds `lambda` and `Λ` (with the coordinate type fixed). The entry bounds
and ellipticity are required only on `tsupport φ`. -/
theorem _root_.IsOpen.exists_uniform_localized_elliptic_energy_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V)
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ V) {lambda : ℝ} (hlambda : 0 < lambda) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : EuclideanSpace ℝ ι → ι → ι → ℝ,
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) V) →
      (∀ x ∈ tsupport φ, ∀ i j, |a x i j| ≤ Λ) →
      (∀ x ∈ tsupport φ, ∀ z : ι → ℝ,
        lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a x i j * z i * z j) →
      ∀ f : EuclideanSpace ℝ ι → ℝ,
      ContDiffOn ℝ 2 f V →
      (∫ x, φ x ^ 2 * f x *
        ∑ i, fderiv ℝ
          (fun y ↦ ∑ j, a y i j * fderiv ℝ f y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1)) ≤
        -(lambda / 2) * (∫ x, φ x ^ 2 *
          ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) +
        C * (∫ x in tsupport φ, f x ^ 2) := by
  classical
  let e (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  obtain ⟨M, hM, -, hgrad⟩ := hφ.exists_abs_le_and_norm_gradient_le hφc
  let L : ℝ := (Fintype.card ι : ℝ) * max Λ 0
  let C : ℝ := 2 * L ^ 2 / lambda * M ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a ha habs haell f hf
  -- Integrate by parts to put one derivative on the cutoff test.
  let p (i : ι) (x : EuclideanSpace ℝ ι) : ℝ := fderiv ℝ f x (e i)
  let q (i : ι) (x : EuclideanSpace ℝ ι) : ℝ := ∑ j, a x i j * p j x
  have hp (i : ι) : ContDiffOn ℝ 1 (p i) V :=
    (hf.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : ι) : ContDiffOn ℝ 1 (q i) V :=
    ContDiffOn.sum (fun j _ ↦ (ha i j).mul (hp j))
  have hf1 : ContDiffOn ℝ 1 f V := hf.of_le (by norm_num)
  let R (x : EuclideanSpace ℝ ι) : ℝ := -∑ i,
    (φ x ^ 2 * p i x + 2 * φ x * fderiv ℝ φ x (e i) * f x) * q i x
  let G (x : EuclideanSpace ℝ ι) : ℝ := φ x ^ 2 * ∑ i, p i x ^ 2
  have hGi : Integrable G :=
    integrable_cutoff_sq_mul_sum_sq hφ.continuous hφc hφV fun i ↦ (hp i).continuousOn
  obtain ⟨hRi, hsum⟩ := integral_cutoff_flux_eq hV hφ hφc hφV hf1 q hq e
  -- Ellipticity absorbs half of the localized gradient energy.
  have hpoint : ∀ x ∈ tsupport φ, R x ≤ -(lambda / 2) * G x + C * f x ^ 2 := by
    intro x hx
    have hA : ‖(Matrix.of (a x) : Matrix ι ι ℝ)‖ ≤ L :=
      Matrix.l2_opNorm_le_card_mul_of_norm_apply_le fun i j ↦
        (habs x hx i j).trans (le_max_left Λ 0)
    simpa only [R, G, C, q, p, e, PiLp.toLp_apply, gradient_apply_eq_fderiv_apply_single] using
      cutoff_matrix_pairing_le (φ x) (f x) (a x) (WithLp.toLp 2 fun i ↦ p i x)
        (∇ φ x) hlambda (haell x hx _) hA hM (hgrad x)
  have hle := integral_le_add_field_energy hφc (hf.continuousOn.mono hφV) hRi
    (hGi.const_mul (-(lambda / 2)))
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun x hx ↦ by simp [G, image_eq_zero_of_notMem_tsupport hx]) hpoint
  rw [integral_const_mul] at hle
  exact hsum.le.trans hle

/-- Localized divergence forcing is bounded by an arbitrarily small positive multiple of the
gradient energy and by lower-order field and flux energies. The cutoff constant is independent of
the absorption parameter and both fields. -/
theorem _root_.IsOpen.exists_localized_divergence_flux_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V)
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∀ f : EuclideanSpace ℝ ι → ℝ,
      ContDiffOn ℝ 1 f V →
      ∀ U : EuclideanSpace ℝ ι → ι → ℝ,
      (∀ i, ContDiffOn ℝ 1 (fun x ↦ U x i) V) →
      (∫ x, φ x ^ 2 * f x *
        ∑ i, fderiv ℝ (fun y ↦ U y i) x (EuclideanSpace.single i 1)) ≤
        epsilon * (∫ x, φ x ^ 2 *
          ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) +
        A * (∫ x in tsupport φ, f x ^ 2) +
        (1 + 1 / (4 * epsilon)) * (∫ x, φ x ^ 2 * ∑ i, (U x i) ^ 2) := by
  classical
  let e (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let d (i : ι) (x : EuclideanSpace ℝ ι) : ℝ := fderiv ℝ φ x (e i)
  obtain ⟨M, hM, -, hgrad⟩ := hφ.exists_abs_le_and_norm_gradient_le hφc
  let A := M ^ 2
  have hbound (x : EuclideanSpace ℝ ι) : (∑ i, d i x ^ 2) ≤ A := by
    have h := (sq_le_sq₀ (norm_nonneg _) hM).mpr (hgrad x)
    simpa only [EuclideanSpace.real_norm_sq_eq, gradient_apply_eq_fderiv_apply_single,
      d, e, A] using h
  refine ⟨A, sq_nonneg M, ?_⟩
  intro epsilon hepsilon f hf U hU
  let p (i : ι) (x : EuclideanSpace ℝ ι) : ℝ := fderiv ℝ f x (e i)
  have hp (i : ι) : ContinuousOn (p i) V :=
    (hf.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  let R (x : EuclideanSpace ℝ ι) : ℝ := -∑ i,
    (φ x ^ 2 * p i x + 2 * φ x * d i x * f x) * U x i
  let G (x : EuclideanSpace ℝ ι) : ℝ := φ x ^ 2 * ∑ i, p i x ^ 2
  let H (x : EuclideanSpace ℝ ι) : ℝ := φ x ^ 2 * ∑ i, (U x i) ^ 2
  have hGi : Integrable G := integrable_cutoff_sq_mul_sum_sq hφ.continuous hφc hφV hp
  have hHi : Integrable H :=
    integrable_cutoff_sq_mul_sum_sq hφ.continuous hφc hφV fun i ↦ (hU i).continuousOn
  obtain ⟨hRi, hsum⟩ := integral_cutoff_flux_eq hV hφ hφc hφV hf (fun i x ↦ U x i) hU e
  let c := 1 + 1 / (4 * epsilon)
  have hpoint : ∀ x ∈ tsupport φ, R x ≤ epsilon * G x + c * H x + A * f x ^ 2 := by
    intro x _
    rw [add_right_comm]
    exact cutoff_flux_sum_pairing_le (φ x) (f x) (fun i ↦ p i x) (fun i ↦ d i x)
      (U x) hepsilon (hbound x)
  have hle := integral_le_add_field_energy hφc (hf.continuousOn.mono hφV) hRi
    ((hGi.const_mul epsilon).add (hHi.const_mul c))
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun x hx ↦ by simp [G, H, image_eq_zero_of_notMem_tsupport hx]) hpoint
  simp only [Pi.add_apply] at hle
  rw [integral_add (hGi.const_mul epsilon) (hHi.const_mul c),
    integral_const_mul, integral_const_mul, add_right_comm] at hle
  exact hsum.le.trans hle

/-- Add the three energy inequalities with the factors from testing the system equations. -/
private theorem rate_le_of_energy_bounds {lambda CE CD CU CR cU B G H Z F ρ P Q R : ℝ}
    (hCE : 0 ≤ CE) (hCD : 0 ≤ CD) (hCU : 0 ≤ CU) (hCR : 0 ≤ CR) (hcU : 0 ≤ cU)
    (hP : P ≤ -(lambda / 2) * G + CE * H)
    (hQ : Q ≤ lambda / 4 * G + CD * H + cU * F)
    (hR : R ≤ lambda / 4 * G + CR * Z)
    (hH : H ≤ ρ) (hF : F ≤ CU * Z) (hZ : Z ≤ B * ρ) :
    2 * P + 2 * Q + R ≤ (2 * (CE + CD) + (2 * cU * CU + CR) * B) * ρ - lambda / 4 * G := by
  have hfield := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2 * (CE + CD) by positivity)
  have hflux := mul_le_mul_of_nonneg_left hF (show 0 ≤ 2 * cU by positivity)
  have hdensity := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2 * cU * CU + CR by positivity)
  -- The gradient budget is 2(-λ/2) + 2(λ/4) + λ/4 = -λ/4.
  nlinarith only [hP, hQ, hR, hfield, hflux, hdensity]

/-- Sum the scalar energy estimates and use the common density to bound the lower-order terms. -/
private theorem localized_rate_le_of_scalar_bounds {ι I : Type*} [Fintype ι] [Fintype I]
    {φ ρ : EuclideanSpace ℝ ι → ℝ} {f v P Q W G F : I → EuclideanSpace ℝ ι → ℝ}
    {lambda CE CD CU CR cU B : ℝ} (hCE : 0 ≤ CE) (hCD : 0 ≤ CD)
    (hCU : 0 ≤ CU) (hCR : 0 ≤ CR) (hcU : 0 ≤ cU)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hB : ∀ x, φ x ^ 2 ≤ B)
    (hf : ∀ i, ContinuousOn (f i) (tsupport φ))
    (hP : ∀ i, Integrable (fun x ↦ φ x ^ 2 * f i x * P i x))
    (hQ : ∀ i, Integrable (fun x ↦ φ x ^ 2 * f i x * Q i x))
    (hG : ∀ i, Integrable (fun x ↦ φ x ^ 2 * G i x))
    (hF : ∀ i, Integrable (fun x ↦ φ x ^ 2 * F i x))
    (hW : ∀ i, IntegrableOn (W i) (tsupport φ)) (hρ : IntegrableOn ρ (tsupport φ))
    (hfs : ∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, f i x ^ 2) ≤ ρ x)
    (hFs : ∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, F i x) ≤ CU * ρ x)
    (hWs : ∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, 2 * f i x * W i x) ≤
      lambda / 4 * (∑ i, G i x) + CR * ρ x)
    (heq : ∀ i, ∀ᵐ x ∂volume.restrict (tsupport φ), v i x = P i x + Q i x + W i x)
    (hEll : ∀ i, (∫ x, φ x ^ 2 * f i x * P i x) ≤
      -(lambda / 2) * (∫ x, φ x ^ 2 * G i x) + CE * (∫ x in tsupport φ, f i x ^ 2))
    (hDiv : ∀ i, (∫ x, φ x ^ 2 * f i x * Q i x) ≤
      lambda / 4 * (∫ x, φ x ^ 2 * G i x) + CD * (∫ x in tsupport φ, f i x ^ 2) +
        cU * (∫ x, φ x ^ 2 * F i x)) :
    (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) ≤
      (2 * (CE + CD) + (2 * cU * CU + CR) * B) * (∫ x in tsupport φ, ρ x) -
        lambda / 4 * (∑ i, ∫ x, φ x ^ 2 * G i x) := by
  classical
  have hm := (isClosed_tsupport φ).measurableSet
  have hfs' := (ae_restrict_iff' hm).1 hfs
  have hρ0 : ∀ᵐ x ∂volume, x ∈ tsupport φ → 0 ≤ ρ x :=
    hfs'.mono fun x hx hs ↦ (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i x)).trans (hx hs)
  have hcut := (hφ.continuousOn (s := tsupport φ)).pow 2
  have hRe (i : I) : Integrable (fun x ↦ φ x ^ 2 * (2 * f i x * W i x)) := by
    have hcont : ContinuousOn (fun x ↦ φ x ^ 2 * (2 * f i x)) (tsupport φ) :=
      hcut.mul ((hf i).const_mul 2)
    have hi := ((hW i).continuousOn_smul hcont hφc).integrable_of_forall_notMem_eq_zero
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    simpa only [smul_eq_mul, mul_assoc] using hi
  have hZ : Integrable (fun x ↦ φ x ^ 2 * ρ x) :=
    (hρ.continuousOn_smul hcut hφc).integrable_of_forall_notMem_eq_zero
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hField : (∑ i, ∫ x in tsupport φ, f i x ^ 2) ≤ ∫ x in tsupport φ, ρ x := by
    have hfi (i : I) (_ : i ∈ Finset.univ) :
        IntegrableOn (fun x ↦ f i x ^ 2) (tsupport φ) :=
      ((hf i).pow 2).integrableOn_compact hφc
    rw [← integral_finsetSum _ hfi]
    exact setIntegral_mono_on_ae (integrable_finsetSum _ hfi) hρ hm hfs'
  have hZbound := integral_smul_le_const_smul_setIntegral (w := fun x ↦ φ x ^ 2) hm
    (ae_of_all _ fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (ae_of_all _ fun x _ ↦ hB x) hρ0 hρ hZ.integrableOn
  have hFlux : (∑ i, ∫ x, φ x ^ 2 * F i x) ≤ CU * ∫ x, φ x ^ 2 * ρ x := by
    rw [← integral_const_mul]
    simpa only [mul_left_comm (φ _ ^ 2) CU] using integral_sum_cutoff_sq_le hF
      (by simpa only [mul_left_comm (φ _ ^ 2) CU] using hZ.const_mul CU) hFs
  have hReaction := integral_sum_cutoff_sq_le_add hRe hG hZ hWs
  rw [integral_sum_cutoff_rate_eq hP hQ hRe heq]
  apply rate_le_of_energy_bounds hCE hCD hCU hCR hcU _ _ hReaction hField hFlux
    (by simpa only [smul_eq_mul] using hZbound)
  · simpa only [Finset.sum_add_distrib, Finset.mul_sum, Pi.pow_apply] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hEll i
  · simpa only [Finset.sum_add_distrib, Finset.mul_sum, Pi.pow_apply] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hDiv i

/-- In a finite system whose components share the scalar principal matrix `a`, test each equation
against twice its component times the squared cutoff. The sum is bounded by a uniform multiple
of the integral of `rho`, minus `lambda / 4` times the nonnegative localized gradient energy.
Here `v` records the rates, `U` the divergence forcing, and `W` the coupled residual. The
coefficients and fields can be chosen after
the energy constant, which depends on the same matrix bounds as the scalar elliptic estimate
and on the lower-order constants `CU` and `CR`. -/
theorem _root_.IsOpen.exists_uniform_system_energy_rate_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Type*} [Fintype I]
    {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V)
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ V) {lambda CU CR : ℝ}
    (hlambda : 0 < lambda) (hCU : 0 ≤ CU) (hCR : 0 ≤ CR) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : EuclideanSpace ℝ ι → ι → ι → ℝ,
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) V) →
      (∀ x ∈ tsupport φ, ∀ i j, |a x i j| ≤ Λ) →
      (∀ x ∈ tsupport φ, ∀ z : ι → ℝ,
        lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a x i j * z i * z j) →
      ∀ f : I → EuclideanSpace ℝ ι → ℝ,
      (∀ i, ContDiffOn ℝ 2 (f i) V) →
      ∀ U : I → EuclideanSpace ℝ ι → ι → ℝ,
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ U i x j) V) →
      ∀ W v : I → EuclideanSpace ℝ ι → ℝ,
      (∀ i, IntegrableOn (W i) (tsupport φ)) →
      ∀ rho : EuclideanSpace ℝ ι → ℝ, IntegrableOn rho (tsupport φ) →
      (∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, f i x ^ 2) ≤ rho x) →
      (∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, ∑ j, (U i x j) ^ 2) ≤ CU * rho x) →
      (∀ᵐ x ∂volume.restrict (tsupport φ), (∑ i, 2 * f i x * W i x) ≤
        lambda / 4 * (∑ i, ∑ j,
          (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) + CR * rho x) →
      (∀ i, ∀ᵐ x ∂volume.restrict (tsupport φ), v i x =
        (∑ j, fderiv ℝ
          (fun y ↦ ∑ k, a y j k * fderiv ℝ (f i) y (EuclideanSpace.single k 1))
          x (EuclideanSpace.single j 1)) +
        (∑ j, fderiv ℝ (fun y ↦ U i y j) x (EuclideanSpace.single j 1)) + W i x) →
      (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) ≤
        C * (∫ x in tsupport φ, rho x) - lambda / 4 *
          (∑ i, ∫ x, φ x ^ 2 * ∑ j,
            (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) := by
  classical
  -- Choose both scalar energy constants before choosing the fields or coefficients.
  obtain ⟨CE, hCE, hell⟩ :=
    hV.exists_uniform_localized_elliptic_energy_bound hφ hφc hφV hlambda Λ
  obtain ⟨CD, hCD, hdiv⟩ := hV.exists_localized_divergence_flux_bound hφ hφc hφV
  obtain ⟨M, -, habs, -⟩ := hφ.exists_abs_le_and_norm_gradient_le hφc
  let B := M ^ 2
  have hBbound (x) : φ x ^ 2 ≤ B := sq_le_sq.mpr ((habs x).trans (le_abs_self M))
  let cU := 1 + 1 / lambda
  let C := 2 * (CE + CD) + (2 * cU * CU + CR) * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a ha habs haell f hf U hU W v hW rho hrho hfs hUs hWs heq
  let e (j : ι) := EuclideanSpace.single j (1 : ℝ)
  let q (i : I) (x : EuclideanSpace ℝ ι) (j : ι) :=
    ∑ k, a x j k * fderiv ℝ (f i) x (e k)
  have hpartial (i : I) (j : ι) : ContDiffOn ℝ 1
      (fun x ↦ fderiv ℝ (f i) x (e j)) V :=
    ((hf i).fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : I) (j : ι) : ContDiffOn ℝ 1 (fun x ↦ q i x j) V :=
    ContDiffOn.sum (fun k _ ↦ (ha j k).mul (hpartial i k))
  have hf1 (i : I) : ContDiffOn ℝ 1 (f i) V := (hf i).of_le (by norm_num)
  let g (i : I) (x : EuclideanSpace ℝ ι) := φ x ^ 2 * f i x
  have hflux (i : I) (Q : ι → EuclideanSpace ℝ ι → ℝ) (hQ : ∀ j, ContDiffOn ℝ 1 (Q j) V) :
      Integrable (fun x ↦ g i x * ∑ j, fderiv ℝ (Q j) x (e j)) := by
    obtain ⟨hg, hgc, hgV⟩ := cutoff_sq_mul_test hV hφ hφc hφV (hf1 i)
    exact hg.continuous.integrable_mul_of_continuousOn hgc (hgV.trans hφV) <|
      continuousOn_finsetSum _ fun j _ ↦
        ((hQ j).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have hc : 1 + 1 / (4 * (lambda / 4)) = cU := by
    have hfour : 4 * (lambda / 4) = lambda := by ring
    dsimp [cU]
    rw [hfour]
  refine localized_rate_le_of_scalar_bounds hCE hCD hCU hCR (by positivity)
    hφ.continuous hφc hBbound (fun i ↦ (hf i).continuousOn.mono hφV)
    (fun i ↦ hflux i (fun j x ↦ q i x j) (hq i)) (fun i ↦ hflux i (fun j x ↦ U i x j) (hU i))
    (fun i ↦ integrable_cutoff_sq_mul_sum_sq hφ.continuous hφc hφV
      fun j ↦ (hpartial i j).continuousOn)
    (fun i ↦ integrable_cutoff_sq_mul_sum_sq hφ.continuous hφc hφV fun j ↦ (hU i j).continuousOn)
    hW hrho hfs hUs hWs heq (fun i ↦ hell a ha habs haell (f i) (hf i)) ?_
  intro i
  rw [← hc]
  exact hdiv (lambda / 4) (by positivity) (f i) (hf1 i) (U i) (hU i)

end TauCeti.PDE

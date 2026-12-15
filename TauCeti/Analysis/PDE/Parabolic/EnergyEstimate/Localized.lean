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
import Mathlib.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Localized energy of a finite divergence-form system

Testing the diffusion term with a cutoff-square times the field leaves a negative multiple of the
weighted gradient energy. Divergence forcing is controlled by a small part of that energy and a
lower-order flux term. Summing across a finite family retains a strictly negative gradient term,
even when the lower-order residual couples the components.

The estimate is at a fixed parameter value and is uniform over a compact parameter family.
For a time slice of a parabolic equation, the left-hand side is the energy rate integrand after
spatial integration. It is the spatial estimate used in the curvature-difference part of
Ricci-flow uniqueness.

## Main declarations

* `IsCompact.exists_uniform_localized_elliptic_energy_bound` controls the diffusion.
* `IsOpen.exists_localized_divergence_flux_bound` controls the divergence forcing.
* `IsCompact.exists_uniform_coordinate_energy_rate_bound` combines these bounds with a
  coupled residual estimate.

## References

* Brett Kotschwar, *An energy approach to the problem of uniqueness for the Ricci flow*,
  equations (12)–(15).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace TauCeti.PDE

private theorem integrable_of_continuousOn_tsupport {ι : Type*} [Fintype ι]
    {φ g : EuclideanSpace ℝ ι → ℝ} {s : Set (EuclideanSpace ℝ ι)}
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ s) (hg : ContinuousOn g s)
    (hzero : ∀ x ∉ tsupport φ, g x = 0) : Integrable g :=
  (ContinuousOn.integrableOn_compact hφc (hg.mono hφs)).integrable_of_forall_notMem_eq_zero hzero

private theorem integrable_cutoff_sq_mul {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ ι)} {φ f g : EuclideanSpace ℝ ι → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hfs : ContinuousOn f s) (hφs : tsupport φ ⊆ s)
    (hg : IntegrableOn g (tsupport φ)) : Integrable (fun x ↦ φ x ^ 2 * f x * g x) := by
  have hcont : ContinuousOn (fun x ↦ φ x ^ 2 * f x) (tsupport φ) :=
    (hφ.continuousOn.pow 2).mul (hfs.mono hφs)
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hcont
  have hmeas := isClosed_tsupport φ |>.measurableSet
  have hC' : ∀ᵐ x ∂volume.restrict (tsupport φ), ‖φ x ^ 2 * f x‖ ≤ C :=
    (ae_restrict_mem hmeas).mono fun x hx ↦ hC x hx
  have hi : IntegrableOn (fun x ↦ φ x ^ 2 * f x * g x) (tsupport φ) :=
    hg.bdd_mul (hcont.aestronglyMeasurable hmeas) hC'
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- The common Young bound used to absorb a cutoff cross term into a positive quadratic. -/
private theorem neg_two_mul_le_young (u v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -2 * u * v ≤ ε * u ^ 2 + ε⁻¹ * v ^ 2 := by
  simpa only [mul_neg, neg_mul, neg_sq] using two_mul_le_add_mul_sq (a := -u) (b := v) hε

/-- Expand the finite sum paired against the derivative of the elliptic cutoff test. -/
private theorem sum_cutoff_matrix_pairing {ι : Type*} [Fintype ι]
    (w f : ℝ) (a : ι → ι → ℝ) (p d : ι → ℝ) :
    (∑ i, (w ^ 2 * p i + 2 * w * d i * f) * (∑ j, a i j * p j)) =
      w ^ 2 * (∑ i, ∑ j, a i j * p i * p j) +
        2 * w * f * (∑ j, (∑ i, d i * a i j) * p j) := by
  have hcross : (∑ i, ∑ j, d i * a i j * p j) = ∑ j, (∑ i, d i * a i j) * p j := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, (w ^ 2 * (a i j * p i * p j) +
        2 * w * f * (d i * a i j * p j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = w ^ 2 * (∑ i, ∑ j, a i j * p i * p j) +
        2 * w * f * (∑ i, ∑ j, d i * a i j * p j) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [hcross]

/-- Apply weighted Young to each coordinate of the elliptic cutoff cross term. -/
private theorem cutoff_cross_le {ι : Type*} [Fintype ι] (w f : ℝ) (b p : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    -2 * w * f * (∑ j, b j * p j) ≤ ε * (w ^ 2 * ∑ j, p j ^ 2) +
      ε⁻¹ * f ^ 2 * (∑ j, b j ^ 2) := by
  calc
    _ = ∑ j, -2 * (w * p j) * (f * b j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j, (ε * (w * p j) ^ 2 + ε⁻¹ * (f * b j) ^ 2) :=
      Finset.sum_le_sum (fun j _ ↦ neg_two_mul_le_young (w * p j) (f * b j) hε)
    _ = _ := by
      simp only [mul_pow, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Absorb the differentiated-field and differentiated-cutoff terms in a flux pairing. -/
private theorem cutoff_flux_pairing_le (w f p d u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    -((w ^ 2 * p + 2 * w * d * f) * u) ≤ ε * (w * p) ^ 2 +
      (f * d) ^ 2 + (1 + 1 / (4 * ε)) * (w * u) ^ 2 := by
  have h := neg_two_mul_le_young (w * p) (w * u / 2) hε
  have hfirst : -(w * p) * (w * u) ≤ ε * (w * p) ^ 2 +
      (1 / (4 * ε)) * (w * u) ^ 2 := by
    -- Normalize the Young bound after halving the second argument.
    convert h using 1 <;> ring
  have hsecond := two_mul_le_add_sq (-(f * d)) (w * u)
  nlinarith only [hfirst, hsecond]

/-- A cutoff-weighted pointwise bound on the support gives the corresponding summed integral
bound. The densities are integrable after multiplying by the squared cutoff. -/
private theorem integral_sum_cutoff_sq_le {ι I : Type*} [Fintype ι] [Fintype I]
    {φ ρ : EuclideanSpace ℝ ι → ℝ} {F G : I → EuclideanSpace ℝ ι → ℝ} {a b : ℝ}
    (hF : ∀ i, Integrable (fun x ↦ φ x ^ 2 * F i x))
    (hG : ∀ i, Integrable (fun x ↦ φ x ^ 2 * G i x))
    (hρ : Integrable (fun x ↦ φ x ^ 2 * ρ x))
    (h : ∀ x ∈ tsupport φ, (∑ i, F i x) ≤ a * (∑ i, G i x) + b * ρ x) :
    (∑ i, ∫ x, φ x ^ 2 * F i x) ≤ a * (∑ i, ∫ x, φ x ^ 2 * G i x) +
      b * (∫ x, φ x ^ 2 * ρ x) := by
  classical
  have hpoint (x) : (∑ i, φ x ^ 2 * F i x) ≤
      a * (∑ i, φ x ^ 2 * G i x) + b * (φ x ^ 2 * ρ x) := by
    by_cases hx : x ∈ tsupport φ
    · have hw := mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg (φ x))
      simpa only [mul_add, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hw
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hGi := (integrable_finsetSum Finset.univ (fun i _ ↦ hG i)).const_mul a
  have hρi := hρ.const_mul b
  have hm := integral_mono (integrable_finsetSum Finset.univ (fun i _ ↦ hF i))
    (hGi.add hρi) hpoint
  simpa only [Pi.add_apply, integral_add hGi hρi, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ hF i), integral_finsetSum _ (fun i _ ↦ hG i)] using hm

/-- The weighted rates split into two principal terms and a residual whenever the equation
holds on the cutoff support. -/
private theorem integral_sum_cutoff_rate_eq {ι I : Type*} [Fintype ι] [Fintype I]
    {φ : EuclideanSpace ℝ ι → ℝ} {f v P Q W : I → EuclideanSpace ℝ ι → ℝ}
    (hP : ∀ i, Integrable (fun x ↦ φ x ^ 2 * f i x * P i x))
    (hQ : ∀ i, Integrable (fun x ↦ φ x ^ 2 * f i x * Q i x))
    (hW : ∀ i, Integrable (fun x ↦ φ x ^ 2 * (2 * f i x * W i x)))
    (heq : ∀ i, ∀ x ∈ tsupport φ, v i x = P i x + Q i x + W i x) :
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
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · rw [heq i x hx]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]


/-- Uniform localized elliptic energy bound from a compact coefficient family and a positive
ellipticity constant. The constant is independent of the tested field. -/
theorem _root_.IsCompact.exists_uniform_localized_elliptic_energy_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type u} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V)
    {a : X → EuclideanSpace ℝ ι → ι → ι → ℝ}
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hac : ∀ i j, ContinuousOn
      (fun p : X × EuclideanSpace ℝ ι ↦ a p.1 p.2 i j) (K ×ˢ tsupport φ))
    (ha : ∀ t ∈ K, ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a t x i j) V)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ V) {lambda : ℝ} (hlambda : 0 < lambda)
    (haell : ∀ t ∈ K, ∀ x ∈ tsupport φ, ∀ z : ι → ℝ,
      lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a t x i j * z i * z j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ f : EuclideanSpace ℝ ι → ℝ,
      ContDiffOn ℝ 2 f V →
      (∫ x, φ x ^ 2 * f x *
        ∑ i, fderiv ℝ
          (fun y ↦ ∑ j, a t y i j * fderiv ℝ f y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1)) ≤
        -(lambda / 2) * (∫ x, φ x ^ 2 *
          ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) +
        C * (∫ x in tsupport φ, f x ^ 2) := by
  classical
  let e (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let B (j : ι) (p : X × EuclideanSpace ℝ ι) : ℝ :=
    ∑ i, fderiv ℝ φ p.2 (e i) * a p.1 p.2 i j
  let S (p : X × EuclideanSpace ℝ ι) : ℝ := ∑ j, B j p ^ 2
  have hφd (i : ι) : Continuous (fun x ↦ fderiv ℝ φ x (e i)) :=
    (hφ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hB (j : ι) : ContinuousOn (B j) (K ×ˢ tsupport φ) :=
    continuousOn_finsetSum _ (fun i _ =>
      ((hφd i).continuousOn.comp (s := K ×ˢ tsupport φ) continuousOn_snd
        (fun _ hp ↦ hp.2)).mul (hac i j))
  have hS : ContinuousOn S (K ×ˢ tsupport φ) :=
    continuousOn_finsetSum _ (fun j _ ↦ (hB j).pow 2)
  obtain ⟨b, hb⟩ := (hK.prod hφc).exists_bound_of_continuousOn hS
  have hbound : ∀ t ∈ K, ∀ x ∈ tsupport φ, S (t, x) ≤ max b 0 := by
    intro t ht x hx
    exact (le_abs_self (S (t, x))).trans
      ((hb (t, x) ⟨ht, hx⟩).trans (le_max_left b 0))
  let C : ℝ := (2 / lambda) * max b 0
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (by norm_num) hlambda.le) (le_max_right b 0)
  refine ⟨C, hC, ?_⟩
  intro t ht f hf
  let p (i : ι) (x : EuclideanSpace ℝ ι) : ℝ := fderiv ℝ f x (e i)
  let q (i : ι) (x : EuclideanSpace ℝ ι) : ℝ := ∑ j, a t x i j * p j x
  have hp (i : ι) : ContDiffOn ℝ 1 (p i) V :=
    (hf.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : ι) : ContDiffOn ℝ 1 (q i) V :=
    ContDiffOn.sum (fun j _ ↦ (ha t ht i j).mul (hp j))
  have hf1 : ContDiffOn ℝ 1 f V := hf.of_le (by norm_num)
  let R (i : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
    (φ x ^ 2 * p i x + 2 * φ x * fderiv ℝ φ x (e i) * f x) * q i x
  let G (x : EuclideanSpace ℝ ι) : ℝ := φ x ^ 2 * ∑ i, p i x ^ 2
  have hGi : Integrable G := integrable_of_continuousOn_tsupport hφc hφV
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun i _ ↦ (hp i).continuousOn.pow 2)))
    (fun x hx ↦ by simp [G, image_eq_zero_of_notMem_tsupport hx])
  have hKi : Integrable ((tsupport φ).indicator (fun x ↦ f x ^ 2)) :=
    (ContinuousOn.integrableOn_compact hφc
      ((hf.continuousOn.pow 2).mono hφV)).integrable_indicator (isClosed_tsupport φ).measurableSet
  obtain ⟨-, hRi, hsum⟩ :=
    integral_sq_mul_sum_fderiv_eq_neg hV hf1 q hq hφ hφc hφV e (μ := volume)
  have hRform (x : EuclideanSpace ℝ ι) : (∑ i, R i x) =
      φ x ^ 2 * (∑ i, ∑ j, a t x i j * p i x * p j x) +
        2 * φ x * f x * (∑ j, B j (t, x) * p j x) :=
    sum_cutoff_matrix_pairing (φ x) (f x) (a t x) (fun i ↦ p i x)
      (fun i ↦ fderiv ℝ φ x (e i))
  have hpoint : ∀ x, -(∑ i, R i x) ≤ -(lambda / 2) * G x +
      C * (tsupport φ).indicator (fun y ↦ f y ^ 2) x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hell := mul_le_mul_of_nonneg_left (haell t ht x hx (fun i ↦ p i x)) (sq_nonneg (φ x))
      have herror : -2 * φ x * f x * (∑ j, B j (t, x) * p j x) ≤
          lambda / 2 * G x + (2 / lambda) * f x ^ 2 * S (t, x) := by
        simpa only [inv_div, one_div] using
          cutoff_cross_le (φ x) (f x) (fun j ↦ B j (t, x)) (fun j ↦ p j x) (half_pos hlambda)
      have hrem : (2 / lambda) * f x ^ 2 * S (t, x) ≤ C * f x ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (hbound t ht x hx)
          (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlambda.le) (sq_nonneg (f x)))
        dsimp only [C]
        nlinarith only [h]
      rw [hRform, indicator_of_mem hx]
      dsimp only [G] at herror ⊢
      nlinarith only [hell, herror, hrem]
    · simp [R, G, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  -- Use the principal flux and gradient density in the integral estimate.
  change (∫ x, φ x ^ 2 * f x * ∑ i, fderiv ℝ (q i) x (e i)) ≤
    -(lambda / 2) * (∫ x, G x) + C * (∫ x in tsupport φ, f x ^ 2)
  rw [hsum, ← integral_neg]
  calc
    (∫ x, -(∑ i, R i x)) ≤ ∫ x, -(lambda / 2) * G x +
        C * (tsupport φ).indicator (fun y ↦ f y ^ 2) x :=
      integral_mono hRi.neg
        ((hGi.const_mul _).add (hKi.const_mul _)) hpoint
    _ = _ := by
      rw [integral_add (hGi.const_mul _) (hKi.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_indicator (isClosed_tsupport φ).measurableSet]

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
  let S (x : EuclideanSpace ℝ ι) : ℝ := ∑ i, d i x ^ 2
  obtain ⟨M, hM, -, hgrad⟩ := hφ.exists_abs_le_and_norm_gradient_le hφc
  let A := M ^ 2
  have hbound (x : EuclideanSpace ℝ ι) : S x ≤ A := by
    have h := (sq_le_sq₀ (norm_nonneg _) hM).mpr (hgrad x)
    simpa only [EuclideanSpace.real_norm_sq_eq, gradient_apply_eq_fderiv_apply_single,
      S, d, e, A] using h
  refine ⟨A, sq_nonneg M, ?_⟩
  intro epsilon hepsilon f hf U hU
  let p (i : ι) (x : EuclideanSpace ℝ ι) : ℝ := fderiv ℝ f x (e i)
  have hp (i : ι) : ContinuousOn (p i) V :=
    (hf.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  let R (i : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
    (φ x ^ 2 * p i x + 2 * φ x * d i x * f x) * U x i
  let G (x : EuclideanSpace ℝ ι) : ℝ := φ x ^ 2 * ∑ i, p i x ^ 2
  let H (x : EuclideanSpace ℝ ι) : ℝ := φ x ^ 2 * ∑ i, (U x i) ^ 2
  have hGi : Integrable G := integrable_of_continuousOn_tsupport hφc hφV
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun i _ ↦ (hp i).pow 2)))
    (fun x hx ↦ by simp [G, image_eq_zero_of_notMem_tsupport hx])
  have hHi : Integrable H := integrable_of_continuousOn_tsupport hφc hφV
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun i _ ↦ (hU i).continuousOn.pow 2)))
    (fun x hx ↦ by simp [H, image_eq_zero_of_notMem_tsupport hx])
  have hKi : Integrable ((tsupport φ).indicator (fun x ↦ f x ^ 2)) :=
    (ContinuousOn.integrableOn_compact hφc
      ((hf.continuousOn.pow 2).mono hφV)).integrable_indicator (isClosed_tsupport φ).measurableSet
  obtain ⟨-, hRi, hsum⟩ := integral_sq_mul_sum_fderiv_eq_neg
    hV hf (fun i x ↦ U x i) hU hφ hφc hφV e (μ := volume)
  have hpoint : ∀ x, -(∑ i, R i x) ≤ epsilon * G x +
      A * (tsupport φ).indicator (fun y ↦ f y ^ 2) x +
      (1 + 1 / (4 * epsilon)) * H x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hterm (i : ι) : -R i x ≤ epsilon * (φ x * p i x) ^ 2 +
          (f x * d i x) ^ 2 + (1 + 1 / (4 * epsilon)) * (φ x * U x i) ^ 2 :=
        cutoff_flux_pairing_le (φ x) (f x) (p i x) (d i x) (U x i) hepsilon
      have htotal : -(∑ i, R i x) ≤ epsilon * G x + f x ^ 2 * S x +
          (1 + 1 / (4 * epsilon)) * H x := by
        calc
          -(∑ i, R i x) = ∑ i, -R i x := by rw [Finset.sum_neg_distrib]
          _ ≤ ∑ i, (epsilon * (φ x * p i x) ^ 2 + (f x * d i x) ^ 2 +
              (1 + 1 / (4 * epsilon)) * (φ x * U x i) ^ 2) :=
            Finset.sum_le_sum (fun i _ ↦ hterm i)
          _ = _ := by
            simp only [G, H, S, mul_pow, Finset.sum_add_distrib, Finset.mul_sum]
      have hrem := mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg (f x))
      rw [indicator_of_mem hx]
      nlinarith only [htotal, hrem]
    · simp [R, G, H, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  -- Use the gradient and divergence flux densities in the integral estimate.
  change (∫ x, φ x ^ 2 * f x * ∑ i, fderiv ℝ (fun y ↦ U y i) x (e i)) ≤
    epsilon * (∫ x, G x) + A * (∫ x in tsupport φ, f x ^ 2) +
      (1 + 1 / (4 * epsilon)) * (∫ x, H x)
  rw [hsum, ← integral_neg]
  calc
    (∫ x, -(∑ i, R i x)) ≤ ∫ x, epsilon * G x +
        A * (tsupport φ).indicator (fun y ↦ f y ^ 2) x + (1 + 1 / (4 * epsilon)) * H x :=
      integral_mono hRi.neg
        (((hGi.const_mul _).add (hKi.const_mul _)).add (hHi.const_mul _)) hpoint
    _ = _ := by
      have hsumI : Integrable (fun x ↦ epsilon * G x +
          A * (tsupport φ).indicator (fun y ↦ f y ^ 2) x) :=
        (hGi.const_mul _).add (hKi.const_mul _)
      rw [integral_add hsumI (hHi.const_mul _),
        integral_add (hGi.const_mul _) (hKi.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator (isClosed_tsupport φ).measurableSet]

/-- In a finite divergence-form system, test each equation against twice its component times
the squared cutoff. The sum is bounded by a uniform multiple of the integral of `rho`, minus a
positive multiple of the localized gradient energy. Here `v` records the rates, `U` the
divergence forcing, and `W` the coupled residual. The parameter and fields can be chosen after
the energy constant. -/
theorem _root_.IsCompact.exists_uniform_coordinate_energy_rate_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {I X : Type*} [Fintype I] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V)
    {a : X → EuclideanSpace ℝ ι → ι → ι → ℝ}
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hac : ∀ i j, ContinuousOn
      (fun p : X × EuclideanSpace ℝ ι ↦ a p.1 p.2 i j) (K ×ˢ tsupport φ))
    (ha : ∀ t ∈ K, ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a t x i j) V)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ V) {lambda CU CR : ℝ}
    (hlambda : 0 < lambda) (hCU : 0 ≤ CU) (hCR : 0 ≤ CR)
    (haell : ∀ t ∈ K, ∀ x ∈ tsupport φ, ∀ z : ι → ℝ,
      lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a t x i j * z i * z j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K,
      ∀ f : I → EuclideanSpace ℝ ι → ℝ,
      (∀ i, ContDiffOn ℝ 2 (f i) V) →
      ∀ U : I → EuclideanSpace ℝ ι → ι → ℝ,
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ U i x j) V) →
      ∀ W v : I → EuclideanSpace ℝ ι → ℝ,
      (∀ i, IntegrableOn (W i) (tsupport φ)) →
      ∀ rho : EuclideanSpace ℝ ι → ℝ, IntegrableOn rho (tsupport φ) →
      (∀ x ∈ tsupport φ, (∑ i, f i x ^ 2) ≤ rho x) →
      (∀ x ∈ tsupport φ, (∑ i, ∑ j, (U i x j) ^ 2) ≤ CU * rho x) →
      (∀ x ∈ tsupport φ, (∑ i, 2 * f i x * W i x) ≤
        lambda / 4 * (∑ i, ∑ j,
          (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) + CR * rho x) →
      (∀ i, ∀ x ∈ tsupport φ, v i x =
        (∑ j, fderiv ℝ
          (fun y ↦ ∑ k, a t y j k * fderiv ℝ (f i) y (EuclideanSpace.single k 1))
          x (EuclideanSpace.single j 1)) +
        (∑ j, fderiv ℝ (fun y ↦ U i y j) x (EuclideanSpace.single j 1)) + W i x) →
      (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) ≤
        C * (∫ x in tsupport φ, rho x) - lambda / 4 *
          (∑ i, ∫ x, φ x ^ 2 * ∑ j,
            (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) := by
  classical
  obtain ⟨CE, hCE, hell⟩ := hK.exists_uniform_localized_elliptic_energy_bound
    hV hac ha hφ hφc hφV hlambda haell
  obtain ⟨CD, hCD, hdiv⟩ := hV.exists_localized_divergence_flux_bound hφ hφc hφV
  obtain ⟨M, -, habs, -⟩ := hφ.exists_abs_le_and_norm_gradient_le hφc
  let B := M ^ 2
  have hBbound (x) : φ x ^ 2 ≤ B := sq_le_sq.mpr ((habs x).trans (le_abs_self M))
  let cU := 1 + 1 / lambda
  let C := 2 * (CE + CD) + (2 * cU * CU + CR) * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht f hf U hU W v hW rho hrho hfs hUs hWs heq
  have hrho0 (x : EuclideanSpace ℝ ι) (hx : x ∈ tsupport φ) : 0 ≤ rho x :=
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i x)).trans (hfs x hx)
  let e (j : ι) := EuclideanSpace.single j (1 : ℝ)
  let q (i : I) (x : EuclideanSpace ℝ ι) (j : ι) :=
    ∑ k, a t x j k * fderiv ℝ (f i) x (e k)
  let El (i : I) (x : EuclideanSpace ℝ ι) :=
    φ x ^ 2 * f i x * ∑ j, fderiv ℝ (fun y ↦ q i y j) x (e j)
  let Di (i : I) (x : EuclideanSpace ℝ ι) :=
    φ x ^ 2 * f i x * ∑ j, fderiv ℝ (fun y ↦ U i y j) x (e j)
  let Re (i : I) (x : EuclideanSpace ℝ ι) :=
    φ x ^ 2 * (2 * f i x * W i x)
  let Gr (i : I) (x : EuclideanSpace ℝ ι) :=
    φ x ^ 2 * ∑ j, (fderiv ℝ (f i) x (e j)) ^ 2
  let Fl (i : I) (x : EuclideanSpace ℝ ι) := φ x ^ 2 * ∑ j, (U i x j) ^ 2
  let Z (x : EuclideanSpace ℝ ι) := φ x ^ 2 * rho x
  have hpartial (i : I) (j : ι) : ContDiffOn ℝ 1
      (fun x ↦ fderiv ℝ (f i) x (e j)) V :=
    ((hf i).fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : I) (j : ι) : ContDiffOn ℝ 1 (fun x ↦ q i x j) V :=
    ContDiffOn.sum (fun k _ ↦ (ha t ht j k).mul (hpartial i k))
  have hEl (i : I) : Integrable (El i) := integrable_of_continuousOn_tsupport hφc hφV
    (((hφ.continuous.continuousOn.pow 2).mul (hf i).continuousOn).mul
      (continuousOn_finsetSum _ (fun j _ =>
        ((hq i j).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)))
    (fun x hx ↦ by simp [El, image_eq_zero_of_notMem_tsupport hx])
  have hDi (i : I) : Integrable (Di i) := integrable_of_continuousOn_tsupport hφc hφV
    (((hφ.continuous.continuousOn.pow 2).mul (hf i).continuousOn).mul
      (continuousOn_finsetSum _ (fun j _ =>
        ((hU i j).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)))
    (fun x hx ↦ by simp [Di, image_eq_zero_of_notMem_tsupport hx])
  have hRe (i : I) : Integrable (Re i) :=
    integrable_cutoff_sq_mul hφ.continuous hφc
      ((hf i).continuousOn.const_mul 2) hφV (hW i) |>.congr (by
        filter_upwards with x
        simp only [Re, mul_assoc])
  have hGr (i : I) : Integrable (Gr i) := integrable_of_continuousOn_tsupport hφc hφV
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun j _ ↦ (hpartial i j).continuousOn.pow 2)))
    (fun x hx ↦ by simp [Gr, image_eq_zero_of_notMem_tsupport hx])
  have hFl (i : I) : Integrable (Fl i) := integrable_of_continuousOn_tsupport hφc hφV
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun j _ ↦ (hU i j).continuousOn.pow 2)))
    (fun x hx ↦ by simp [Fl, image_eq_zero_of_notMem_tsupport hx])
  have hZ : Integrable Z := by
    simpa only [Z, mul_one] using integrable_cutoff_sq_mul hφ.continuous hφc
      (continuousOn_const (c := (1 : ℝ))) hφV hrho
  have hfi (i : I) : IntegrableOn (fun x ↦ f i x ^ 2) (tsupport φ) :=
    ContinuousOn.integrableOn_compact hφc (((hf i).continuousOn.pow 2).mono hφV)
  let G := ∑ i, ∫ x, Gr i x
  let H := ∑ i, ∫ x in tsupport φ, f i x ^ 2
  let Rho := ∫ x in tsupport φ, rho x
  have hH : H ≤ Rho := by
    dsimp only [H, Rho]
    rw [← integral_finsetSum _ (fun i _ ↦ hfi i)]
    exact setIntegral_mono_on (integrable_finsetSum _ (fun i _ ↦ hfi i))
      hrho (isClosed_tsupport φ).measurableSet hfs
  have hZbound : (∫ x, Z x) ≤ B * Rho := by
    have hi := hrho.integrable_indicator (isClosed_tsupport φ).measurableSet
    have hpoint (x) : Z x ≤ B * (tsupport φ).indicator rho x := by
      by_cases hx : x ∈ tsupport φ
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (hBbound x) (hrho0 x hx)
      · simp [Z, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    have h := integral_mono hZ (hi.const_mul B) hpoint
    simpa only [integral_const_mul, integral_indicator (isClosed_tsupport φ).measurableSet,
      Rho] using h
  have hFlux : (∑ i, ∫ x, Fl i x) ≤ CU * ∫ x, Z x := by
    have hz (_ : I) : Integrable (fun x : EuclideanSpace ℝ ι ↦ φ x ^ 2 * (0 : ℝ)) := by
      simp
    have hp (x) (hx : x ∈ tsupport φ) :
        (∑ i, ∑ j, U i x j ^ 2) ≤ 0 * (∑ _ : I, (0 : ℝ)) + CU * rho x := by
      simpa only [zero_mul, zero_add] using hUs x hx
    simpa only [Fl, Z, zero_mul, zero_add] using integral_sum_cutoff_sq_le hFl hz hZ hp
  have hReaction : (∑ i, ∫ x, Re i x) ≤ lambda / 4 * G + CR * ∫ x, Z x :=
    integral_sum_cutoff_sq_le hRe hGr hZ hWs
  have hElliptic : (∑ i, ∫ x, El i x) ≤ -(lambda / 2) * G + CE * H := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hell t ht (f i) (hf i))
    simpa only [El, q, Gr, e, G, H, Finset.sum_add_distrib, Finset.mul_sum] using h
  have hDivergence : (∑ i, ∫ x, Di i x) ≤ lambda / 4 * G + CD * H +
      cU * (∑ i, ∫ x, Fl i x) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      hdiv (lambda / 4) (by positivity) (f i) ((hf i).of_le (by norm_num))
        (U i) (hU i))
    have hfour : 4 * (lambda / 4) = lambda := by ring
    simpa only [hfour, Di, Gr, Fl, e, G, H, cU,
      Finset.sum_add_distrib, Finset.mul_sum] using h
  have hRate : (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) =
      2 * (∑ i, ∫ x, El i x) + 2 * (∑ i, ∫ x, Di i x) + (∑ i, ∫ x, Re i x) :=
    integral_sum_cutoff_rate_eq hEl hDi hRe heq
  rw [hRate]
  -- Express the conclusion in the two energies already bounded above.
  change _ ≤ C * Rho - lambda / 4 * G
  have hCD' : 0 ≤ 2 * (CE + CD) := by positivity
  have hCU' : 0 ≤ 2 * cU := by positivity
  have hCR' : 0 ≤ 2 * cU * CU + CR := by positivity
  have hHF := mul_le_mul_of_nonneg_left hH hCD'
  have hUF := mul_le_mul_of_nonneg_left hFlux hCU'
  have hZF := mul_le_mul_of_nonneg_left hZbound hCR'
  dsimp only [C]
  nlinarith only [hElliptic, hDivergence, hReaction, hHF, hUF, hZF]

end TauCeti.PDE

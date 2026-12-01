/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Smooth Hadamard factorization

This file develops the first-order factorization of a smooth map through displacement from a
basepoint. It is the analytic input for identifying point derivations on a finite-dimensional
smooth manifold with tangent vectors.
On open sets `U`, `TauCeti.segmentPreimage U` gives the open domain of the segment factorization.

The factor `hadamardFactor f x y`, the averaged derivative of `f` along the segment from `x` to
`y`, depends smoothly on `x` and `y` jointly. Since `hadamardFactor f x x` is the derivative of `f`
at `x`, it is invertible for all `x` and `y` near a point where the derivative of `f` is
invertible (`ContDiff.exists_mem_nhds_isUnit_hadamardFactor`), and it stays within `C` of a linear
map `A` when the derivative of `f` does along the segment (`norm_hadamardFactor_sub_le`).
For a family `Φ : P × ℝ → F` it gives Hadamard division in the real variable,
`Φ (p, h) - Φ (p, 0) = h • D (p, h)` with `D` jointly `C^k` when `Φ` is `C^(k + 1)`
(`ContDiff.exists_contDiff_sub_eq_smul`).

Its higher-order analogue is `TauCeti.taylorRemainderFactor n f x y`, the averaged `(n + 1)`-st
derivative of `f` along the segment from `x` to `y` with the weight of Taylor's integral remainder.
Evaluated on `n + 1` copies of `y - x`, it is the remainder of the Taylor expansion of order `n`
of `f` at `x`, and it depends smoothly on `y`. Expanding the increment in a basis turns this
remainder into a combination of products of `n + 1` coordinate functions vanishing at `x`, which
is how the powers of the vanishing ideal of a point are described by vanishing derivatives.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Topology unitInterval

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weighted average of `g` along the segment from `x` to `x + v`. -/
noncomputable def segmentAverage (w : ℝ → ℝ) (g : E → F) (x v : E) : F :=
  ∫ t in (0 : ℝ)..1, w t • g (x + t • v)

/-- A weighted segment average written as an integral over the compact unit interval. -/
theorem segmentAverage_eq_integral_Icc (w : ℝ → ℝ) (g : E → F) (x : E) :
    segmentAverage w g x = fun v ↦ ∫ t in Set.Icc (0 : ℝ) 1, w t • g (x + t • v) := by
  funext v
  rw [segmentAverage, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

/-- Weighted segment averages of a jointly `C^n` family are jointly `C^n` in the parameter and
the displacement. -/
theorem ContDiff.contDiff_segmentAverage_param
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ∞} {w : ℝ → ℝ} {g : P × E → F}
    (hg : ContDiff ℝ n g) (hw : IntervalIntegrable w volume 0 1) (x : E) :
    ContDiff ℝ n (fun p : P × E ↦ segmentAverage w (fun y ↦ g (p.1, y)) x p.2) := by
  have hwi : IntegrableOn w (Set.Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hw
  rw [← contDiffOn_univ]
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    ((integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hwi)
    continuous_subtypeVal isOpen_univ
    ((hg.comp (by fun_prop :
      ContDiff ℝ n (fun p : (P × E) × ℝ ↦ (p.1.1, x + p.2 • p.1.2)))).contDiffOn)
    (fun _ _ _ ↦ Set.mem_univ _)).congr fun v _ ↦ ?_
  rw [segmentAverage, TauCeti.intervalIntegral_eq_integral_unitInterval]
  rfl

/-- A weighted segment average is `C^n` in its displacement when the integrand is `C^n` and the
weight is interval integrable. -/
theorem ContDiff.contDiff_segmentAverage {n : ℕ∞} {w : ℝ → ℝ} {g : E → F}
    (hg : ContDiff ℝ n g) (hw : IntervalIntegrable w volume 0 1) (x : E) :
    ContDiff ℝ n (segmentAverage w g x) := by
  exact ((hg.comp contDiff_snd).contDiff_segmentAverage_param hw x).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ n (fun v : E ↦ ((0 : E), v)))

/-- A continuous linear map commutes with a weighted segment average. -/
theorem ContinuousLinearMap.segmentAverage_apply
    [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) (w : ℝ → ℝ) (g : E → F) (x v : E)
    (h : IntervalIntegrable (fun t : ℝ ↦ w t • g (x + t • v)) volume 0 1) :
    L (segmentAverage w g x v) = ∫ t in (0 : ℝ)..1, L (w t • g (x + t • v)) := by
  rw [segmentAverage]
  exact (L.intervalIntegral_comp_comm h).symm

/-- At zero displacement, a weighted segment average is the integral of the weight times the
value of the integrand at the basepoint. -/
@[simp]
theorem segmentAverage_zero [CompleteSpace F] (w : ℝ → ℝ) (g : E → F) (x : E) :
    segmentAverage w g x 0 = (∫ t in (0 : ℝ)..1, w t) • g x := by
  rw [segmentAverage]
  simp only [smul_zero, add_zero]
  exact intervalIntegral.integral_smul_const w (g x)

/-- The averaged derivative along the segment from `x` to `y`. -/
noncomputable def hadamardFactor (f : E → F) (x y : E) : E →L[ℝ] F :=
  segmentAverage (fun _ ↦ 1) (fderiv ℝ f) x (y - x)

/-- The averaged derivative written as an integral over the compact unit interval. -/
theorem hadamardFactor_eq_integral_Icc (f : E → F) (x : E) :
    hadamardFactor f x = fun y ↦ ∫ t in Set.Icc (0 : ℝ) 1,
      fderiv ℝ f (x + t • (y - x)) := by
  funext y
  simp only [hadamardFactor, segmentAverage_eq_integral_Icc, one_smul]

/-- Write the Hadamard factor as the interval average of the derivative along the affine segment. -/
theorem TauCeti.hadamardFactor_eq_intervalIntegral_lineMap (g : E → F) (A B : E) :
    hadamardFactor g A B = ∫ t in (0 : ℝ)..1, fderiv ℝ g (AffineMap.lineMap A B t) := by
  have h := congrFun (hadamardFactor_eq_integral_Icc g A) B
  rw [h, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp only [AffineMap.lineMap_apply_module', add_comm A]

/-- Evaluating the Hadamard factor on a direction commutes with averaging along the segment. -/
theorem TauCeti.hadamardFactor_apply_eq_intervalIntegral {g : E → F} {A B H : E}
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (AffineMap.lineMap A B t)) (Set.Icc 0 1)) :
    hadamardFactor g A B H = ∫ t in (0 : ℝ)..1, fderiv ℝ g (AffineMap.lineMap A B t) H := by
  rw [hadamardFactor_eq_intervalIntegral_lineMap]
  exact ContinuousLinearMap.intervalIntegral_apply
    (hcont.intervalIntegrable_of_Icc zero_le_one) H

/-- At the basepoint, the averaged derivative is the ordinary derivative. -/
@[simp]
theorem hadamardFactor_self [CompleteSpace F] (f : E → F) (x : E) :
    hadamardFactor f x x = fderiv ℝ f x := by
  simp [hadamardFactor]

/-- If the derivative of `f` stays within `C` of a fixed linear map `A` along the segment from `x`
to `y`, then so does its average, the Hadamard factor. -/
theorem norm_hadamardFactor_sub_le [CompleteSpace F] {f : E → F} {x y : E}
    (hf : ContinuousOn (fderiv ℝ f) (segment ℝ x y)) {A : E →L[ℝ] F} {C : ℝ}
    (hC : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - A‖ ≤ C) : ‖hadamardFactor f x y - A‖ ≤ C := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ht ↦ by
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ht
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ f (x + t • (y - x))) (Set.uIcc 0 1) :=
    hf.comp (by fun_prop) fun t ht ↦ hseg t (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  have h : hadamardFactor f x y - A = ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • (y - x)) - A) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
    simp [hadamardFactor, segmentAverage]
  rw [h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht ↦
    hC _ (hseg t (Set.Ioc_subset_Icc_self ?_))).trans (by simp)
  rwa [Set.uIoc_of_le zero_le_one] at ht

/-- If `f` is `n + 1` times continuously differentiable, its Hadamard factor is `n` times
continuously differentiable in the endpoint. -/
theorem ContDiff.contDiff_hadamardFactor_of_succ
    (n : ℕ∞) (f : E → F) (hf : ContDiff ℝ (n + 1) f) (x : E) :
    ContDiff ℝ n (hadamardFactor f x) := by
  have hd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (m := n) (by norm_num)
  exact (hd.contDiff_segmentAverage intervalIntegrable_const x).comp (by fun_prop)

namespace TauCeti

/-- Pairs `(x, y) ∈ E × E` whose closed line segment `[x, y]` lies inside `U`. -/
def segmentPreimage (U : Set E) : Set (E × E) :=
  {p : E × E | ∀ τ : unitInterval, p.1 + (τ : ℝ) • (p.2 - p.1) ∈ U}

/-- Membership in `segmentPreimage U` means every point of the closed segment lies in `U`. -/
@[simp] theorem mem_segmentPreimage_iff {U : Set E} {p : E × E} :
    p ∈ segmentPreimage U ↔ ∀ τ : unitInterval, p.1 + (τ : ℝ) • (p.2 - p.1) ∈ U := Iff.rfl

/-- The left endpoint of a pair in `segmentPreimage U` belongs to `U`. -/
theorem fst_mem_of_mem_segmentPreimage {U : Set E} {p : E × E} (hp : p ∈ segmentPreimage U) :
    p.1 ∈ U := by simpa using hp ⟨0, unitInterval.zero_mem⟩

/-- The right endpoint of a pair in `segmentPreimage U` belongs to `U`. -/
theorem snd_mem_of_mem_segmentPreimage {U : Set E} {p : E × E} (hp : p ∈ segmentPreimage U) :
    p.2 ∈ U := by simpa using hp ⟨1, unitInterval.one_mem⟩

/-- Every diagonal pair `(x, x)` with `x ∈ U` belongs to `segmentPreimage U`. -/
theorem mem_segmentPreimage_diag {U : Set E} {x : E} (hx : x ∈ U) :
    (x, x) ∈ segmentPreimage U := fun _ ↦ by simpa using hx

/-- If `U` is open, then `segmentPreimage U` is open in `E × E` by compactness of `[0, 1]`. -/
theorem isOpen_segmentPreimage {U : Set E} (hU : IsOpen U) : IsOpen (segmentPreimage U) :=
  isOpen_forall_prodMk_mem continuous_subtypeVal
    (hU.preimage (by fun_prop : Continuous fun q : (E × E) × ℝ ↦ q.1.1 + q.2 • (q.1.2 - q.1.1)))

/-- If `f` is `C^{m + 1}` on an open set `U`, its uncurried Hadamard factor is `C^m` on
`segmentPreimage U`. -/
theorem contDiffOn_uncurry_hadamardFactor {U : Set E} (hU : IsOpen U) {m : ℕ∞} {f : E → F}
    (hf : ContDiffOn ℝ (m + 1) f U) :
    ContDiffOn ℝ m (Function.uncurry (hadamardFactor f)) (segmentPreimage U) := by
  have hseg : ContDiff ℝ m (fun q : (E × E) × ℝ ↦ q.1.1 + q.2 • (q.1.2 - q.1.1)) := by fun_prop
  refine (contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure unitInterval))
    (U := segmentPreimage U) (integrable_const (1 : ℝ)) continuous_subtypeVal
    (hU.preimage hseg.continuous)
    ((hf.fderiv_of_isOpen hU (m := (m : ℕ∞ω)) (by norm_cast)).comp hseg.contDiffOn fun _ h ↦ h)
    fun p hp τ ↦ hp τ).congr fun ⟨x, y⟩ _ ↦ by
      rw [Function.uncurry_apply_pair, hadamardFactor, segmentAverage,
        intervalIntegral_eq_integral_unitInterval]; rfl

/-- First-order Taylor factorization along `[p.1, p.2] ⊆ U` for `f` of class `C^1` on open `U`. -/
theorem sub_eq_hadamardFactor_apply_of_contDiffOn [CompleteSpace F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ 1 f U) {p : E × E} (hp : p ∈ segmentPreimage U) :
    f p.2 - f p.1 = hadamardFactor f p.1 p.2 (p.2 - p.1) := by
  have hInt : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (p.1 + t • (p.2 - p.1))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp
        (by fun_prop : Continuous fun t : ℝ ↦ p.1 + t • (p.2 - p.1)).continuousOn
        fun t ht ↦ hp ⟨t, ht⟩).integrableOn_Icc)
  rw [hadamardFactor, segmentAverage]
  simp only [one_smul, ContinuousLinearMap.intervalIntegral_apply hInt (p.2 - p.1)]
  simpa [sub_eq_iff_eq_add, add_comm] using map_add_eq_sum_add_integral_iteratedFDeriv (n := 0)
    (f := f) (x := p.1) (y := p.2 - p.1) fun τ hτ ↦ hf.contDiffAt (hU.mem_nhds (hp ⟨τ, hτ⟩))

end TauCeti

/-- First-order Taylor expansion along a segment, with its coefficient bundled as a continuous
linear map. -/
theorem ContDiff.sub_eq_hadamardFactor_apply [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E) :
    f y - f x = hadamardFactor f x y (y - x) :=
  TauCeti.sub_eq_hadamardFactor_apply_of_contDiffOn isOpen_univ hf.contDiffOn (p := (x, y))
    fun _ ↦ Set.mem_univ _

/-- For a smooth function, the averaged derivative in Hadamard's factorization depends smoothly on
the endpoint. -/
theorem ContDiff.contDiff_hadamardFactor (f : E → F)
    (hf : ContDiff ℝ ∞ f)
    (x : E) : ContDiff ℝ ∞ (hadamardFactor f x) := by
  simpa using ContDiff.contDiff_hadamardFactor_of_succ (⊤ : ℕ∞) f (by simpa using hf) x

/-- If `f` is `n + 1` times continuously differentiable, its Hadamard factor is `n` times
continuously differentiable in the basepoint and the endpoint jointly. -/
theorem ContDiff.contDiff_hadamardFactor_uncurry_of_succ
    (n : ℕ∞) (f : E → F) (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun p : E × E ↦ hadamardFactor f p.1 p.2) := by
  have hd : ContDiff ℝ n (fun q : E × E ↦ fderiv ℝ f (q.1 + q.2)) :=
    (hf.fderiv_right (m := n) (by norm_num)).comp (contDiff_fst.add contDiff_snd)
  have h := (hd.contDiff_segmentAverage_param (w := fun _ ↦ (1 : ℝ))
      intervalIntegrable_const 0).comp
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst) :
      ContDiff ℝ n (fun p : E × E ↦ (p.1, p.2 - p.1)))
  convert h using 1
  funext p
  simp [hadamardFactor, segmentAverage]

/-- For a smooth function, the averaged derivative in Hadamard's factorization depends smoothly on
the basepoint and the endpoint jointly. -/
theorem ContDiff.contDiff_hadamardFactor_uncurry (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : E × E ↦ hadamardFactor f p.1 p.2) := by
  simpa using ContDiff.contDiff_hadamardFactor_uncurry_of_succ (⊤ : ℕ∞) f (by simpa using hf)

/-- **Hadamard division in a real variable, with parameters.** If `Φ : P × ℝ → F` is `C^(k + 1)`,
then `Φ (p, h) - Φ (p, 0) = h • D (p, h)` for a function `D` that is `C^k` jointly in the parameter
`p` and the variable `h`. -/
theorem ContDiff.exists_contDiff_sub_eq_smul [CompleteSpace F]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ∞} {Φ : P × ℝ → F}
    (hΦ : ContDiff ℝ (k + 1 : ℕ∞) Φ) :
    ∃ D : P × ℝ → F, ContDiff ℝ k D ∧ ∀ p h, Φ (p, h) - Φ (p, 0) = h • D (p, h) := by
  refine ⟨fun q ↦ hadamardFactor Φ (q.1, 0) q ((0 : P), (1 : ℝ)), ?_, fun p h ↦ ?_⟩
  · exact ((ContDiff.contDiff_hadamardFactor_uncurry_of_succ k Φ hΦ).comp
      (by fun_prop : ContDiff ℝ k fun q : P × ℝ ↦ ((q.1, (0 : ℝ)), q))).clm_apply contDiff_const
  · have hd : ((p, h) : P × ℝ) - (p, 0) = h • ((0 : P), (1 : ℝ)) := by ext <;> simp
    rw [ContDiff.sub_eq_hadamardFactor_apply Φ (hΦ.of_le (by exact_mod_cast le_add_self)) (p, 0)
      (p, h), hd, map_smul]

/-- Near a point where the derivative of a `C¹` map `f : E → E` is invertible, the averaged
derivative `hadamardFactor f y x` is invertible for all basepoints `y` and endpoints `x`. -/
theorem ContDiff.exists_mem_nhds_isUnit_hadamardFactor [CompleteSpace E] {f : E → E}
    (hf : ContDiff ℝ 1 f) {x₀ : E} (hx₀ : IsUnit (fderiv ℝ f x₀)) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ y ∈ U, IsUnit (hadamardFactor f y x) := by
  have hcont : Continuous fun w : E × E ↦ hadamardFactor f w.2 w.1 :=
    ((ContDiff.contDiff_hadamardFactor_uncurry_of_succ 0 f (by simpa using hf)).comp
      (contDiff_snd.prodMk contDiff_fst)).continuous
  have hmem : {w : E × E | IsUnit (hadamardFactor f w.2 w.1)} ∈ 𝓝 (x₀, x₀) :=
    (Units.isOpen.preimage hcont).mem_nhds (by simpa using hx₀)
  obtain ⟨U, hU, U', hU', hUU'⟩ := mem_nhds_prod_iff.1 hmem
  exact ⟨U ∩ U', Filter.inter_mem hU hU', fun x hx y hy ↦ @hUU' (x, y) ⟨hx.1, hy.2⟩⟩

namespace TauCeti

open scoped Nat in
/-- The averaged `(n + 1)`-st derivative of `f` along the segment from `x` to `y`, with the weight
`(1 - t) ^ n / n!` of the integral form of Taylor's remainder. Evaluated on `n + 1` copies of
`y - x`, it is the remainder of the Taylor expansion of order `n` of `f` at `x`
(`ContDiff.eq_sum_add_taylorRemainderFactor_apply`). -/
noncomputable def taylorRemainderFactor (n : ℕ) (f : E → F) (x y : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ E) F :=
  (n ! : ℝ)⁻¹ • segmentAverage (fun t ↦ (1 - t) ^ n) (iteratedFDeriv ℝ (n + 1) f) x (y - x)

open scoped Nat in
/-- At the basepoint, the Taylor remainder factor of order `n` is the leading Taylor coefficient
`iteratedFDeriv ℝ (n + 1) f x / (n + 1)!`. -/
@[simp]
theorem taylorRemainderFactor_self [CompleteSpace F] (n : ℕ) (f : E → F) (x : E) :
    taylorRemainderFactor n f x x = ((n + 1)! : ℝ)⁻¹ • iteratedFDeriv ℝ (n + 1) f x := by
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ((n : ℝ) + 1)⁻¹ := by
    simp [intervalIntegral.integral_comp_sub_left fun t : ℝ ↦ t ^ n, integral_pow]
  rw [taylorRemainderFactor, sub_self, segmentAverage_zero, hint, smul_smul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm]

end TauCeti

open TauCeti

/-- If `f` is `k + (n + 1)` times continuously differentiable, its Taylor remainder factor of
order `n` is `k` times continuously differentiable in the endpoint. -/
theorem ContDiff.contDiff_taylorRemainderFactor {f : E → F} {k : ℕ∞} {n : ℕ}
    (hf : ContDiff ℝ (k + (n + 1) : ℕ∞) f) (x : E) :
    ContDiff ℝ k (taylorRemainderFactor n f x) := by
  have hd : ContDiff ℝ k (iteratedFDeriv ℝ (n + 1) f) :=
    hf.iteratedFDeriv_right (by push_cast; exact le_rfl)
  exact ((hd.contDiff_segmentAverage
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ n).intervalIntegrable 0 1) x).comp
      (contDiff_id.sub contDiff_const)).const_smul _

open scoped Nat in
/-- **Taylor's formula with the remainder as an averaged derivative.** A `C^(n + 1)` function is
its Taylor polynomial of order `n` at `x` plus the Taylor remainder factor evaluated on `n + 1`
copies of the increment. -/
theorem ContDiff.eq_sum_add_taylorRemainderFactor_apply [CompleteSpace F] {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) (x y : E) :
    f y = ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y - x) +
      taylorRemainderFactor n f x y (fun _ ↦ y - x) := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) (x := x) (y := y - x)
    (fun _ _ ↦ hf.contDiffAt)
  rw [add_sub_cancel] at h
  rw [h, taylorRemainderFactor, smul_apply]
  congr 2
  have hcont : Continuous fun t : ℝ ↦
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • (y - x)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ n).smul
      ((hf.continuous_iteratedFDeriv le_rfl).comp (by fun_prop))
  have hApply := ContinuousLinearMap.segmentAverage_apply
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ E) F fun _ ↦ y - x)
    (fun t ↦ (1 - t) ^ n) (iteratedFDeriv ℝ (n + 1) f) x (y - x) (hcont.intervalIntegrable 0 1)
  simpa using hApply.symm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.ContDiff.Pi
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Smooth Hadamard factorization

This file develops the first-order factorization of a smooth map through displacement from a
basepoint. It is the analytic input for identifying point derivations on a finite-dimensional
smooth manifold with tangent vectors.

The factor `hadamardFactor f x y`, the averaged derivative of `f` along the segment from `x` to
`y`, depends smoothly on `x` and `y` jointly, and also on a parameter when `f` does
(`ContDiff.contDiff_hadamardFactor_param`). Since `hadamardFactor f x x` is the derivative of `f`
at `x`, it is invertible for all `x` and `y` near a point where the derivative of `f` is
invertible (`ContDiff.exists_mem_nhds_isUnit_hadamardFactor`), and it stays within `C` of a linear
map `A` when the derivative of `f` does along the segment (`norm_hadamardFactor_sub_le`). For a
family `f p` this gives `f p x - f p x₀ = M (p, x) (x - x₀)` with `M` as regular as the derivative
of the family (`ContDiff.exists_contDiff_sub_eq_apply`), and the same for the derivatives of the
family (`ContDiff.exists_contDiff_fderiv_sub_eq_apply`). When
the derivative of `f` stays within `‖A⁻¹‖⁻¹ / 2` of a linear equivalence `A` everywhere, all
derivatives and Hadamard factors of `f` are invertible
(`ContDiff.isUnit_fderiv_and_hadamardFactor_of_nnNorm_fderiv_sub_le`).
For a family `Φ : P × D → F` and a basis `b` of `D` it gives Hadamard division in the second
variable: the difference `Φ (p, y) - Φ (p, 0)` is `∑ i, b.repr y i • G i (p, y)` with each `G i`
jointly `C^k` when `Φ` is `C^(k + 1)` (`ContDiff.exists_contDiff_sub_eq_sum_smul`). For `D = ℝ`
this reads `Φ (p, h) - Φ (p, 0) = h • D (p, h)` (`ContDiff.exists_contDiff_sub_eq_smul`); after
the substitution `τ = b² - h`, a function of `(τ, b)` vanishing on the parabola `τ = b²` is
`(b² - τ) • Q (τ, b)` (`ContDiff.exists_contDiff_eq_sq_sub_smul`). On `ℝ^ι`, a function
vanishing on the face `c i = 0` of the closed orthant near a point is `c i • H c` on the orthant
there, with `H` smooth near that point (`ContDiff.exists_eventually_eq_smul_of_eventually_eq_zero`);
this is how smooth invariant functions of the squared moduli of complex coordinates are divided by
one of them.

Its higher-order analogue is `TauCeti.taylorRemainderFactor n f x y`, the averaged `(n + 1)`-st
derivative of `f` along the segment from `x` to `y` with the weight of Taylor's integral remainder.
Evaluated on `n + 1` copies of `y - x`, it is the remainder of the Taylor expansion of order `n`
of `f` at `x`, and it depends smoothly on `y`. Expanding the increment in a basis turns this
remainder into a combination of products of `n + 1` coordinate functions vanishing at `x`, which
is how the powers of the vanishing ideal of a point are described by vanishing derivatives. In one
variable, a function vanishing to second order at `0` is `a ^ 2 • Q a` for a smooth `Q`
(`ContDiff.exists_contDiff_eq_sq_smul`).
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

/-- The derivative of a weighted segment average in its displacement is the segment average of the
derivative, with the weight multiplied by the time along the segment. -/
theorem ContDiff.hasFDerivAt_segmentAverage {w : ℝ → ℝ} {g : E → F} (hg : ContDiff ℝ 1 g)
    (hw : IntervalIntegrable w volume 0 1) (x v : E) :
    HasFDerivAt (segmentAverage w g x)
      (segmentAverage (fun t ↦ w t * t) (fderiv ℝ g) x v) v := by
  have hwi : IntegrableOn w (Set.Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hw
  have h := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    (F := fun p : E × ℝ ↦ g (x + p.2 • p.1))
    ((integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hwi)
    continuous_subtypeVal isOpen_univ (hg.comp (by fun_prop)).contDiffOn (x₀ := v)
    (fun _ ↦ Set.mem_univ _)
  have hd (t : ℝ) : fderiv ℝ (fun u ↦ g (x + t • u)) v = t • fderiv ℝ g (x + t • v) := by
    have ht : HasFDerivAt (fun u : E ↦ x + t • u) (t • ContinuousLinearMap.id ℝ E) v :=
      ((hasFDerivAt_id v).const_smul t).const_add x
    refine ((hg.differentiable one_ne_zero _).hasFDerivAt.comp v ht).fderiv.trans ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hL : segmentAverage w g x = fun u ↦ ∫ t : I, w t • g (x + (t : ℝ) • u) := by
    funext u
    rw [segmentAverage, TauCeti.intervalIntegral_eq_integral_unitInterval]
  have hR : segmentAverage (fun t ↦ w t * t) (fderiv ℝ g) x v =
      ∫ t : I, w t • fderiv ℝ (fun u ↦ g (x + (t : ℝ) • u)) v := by
    rw [segmentAverage, TauCeti.intervalIntegral_eq_integral_unitInterval]
    simp only [hd, mul_smul]
  rw [hL, hR]
  exact h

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

/-- First-order Taylor expansion along a segment, with its coefficient bundled as a continuous
linear map. -/
theorem ContDiff.sub_eq_hadamardFactor_apply [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E) :
    f y - f x = hadamardFactor f x y (y - x) := by
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 0) (x := x) (y := y - x)
    (fun _ _ ↦ hf.contDiffAt)
  have hIntegrable : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (x + t • (y - x)))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (hf.fderiv_right (m := 0) (by norm_num)).continuous.comp (by fun_prop)
  rw [hadamardFactor, segmentAverage]
  simp only [one_smul]
  rw [ContinuousLinearMap.intervalIntegral_apply hIntegrable (y - x)]
  simpa [sub_eq_iff_eq_add, add_comm] using hTaylor

/-- For a smooth function, the averaged derivative in Hadamard's factorization depends smoothly on
the endpoint. -/
theorem ContDiff.contDiff_hadamardFactor (f : E → F)
    (hf : ContDiff ℝ ∞ f)
    (x : E) : ContDiff ℝ ∞ (hadamardFactor f x) := by
  simpa using ContDiff.contDiff_hadamardFactor_of_succ (⊤ : ℕ∞) f (by simpa using hf) x

/-- If a family of maps `f p` is `n + 1` times continuously differentiable jointly in the parameter
`p` and the variable, its Hadamard factors are `n` times continuously differentiable in the
parameter, the basepoint and the endpoint jointly. -/
theorem ContDiff.contDiff_hadamardFactor_param_of_succ {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (n : ℕ∞) {f : P → E → F}
    (hf : ContDiff ℝ (n + 1) fun q : P × E ↦ f q.1 q.2) :
    ContDiff ℝ n (fun q : P × E × E ↦ hadamardFactor (f q.1) q.2.1 q.2.2) := by
  have hd : ContDiff ℝ n (fun s : (P × E) × E ↦ fderiv ℝ (f s.1.1) (s.1.2 + s.2)) :=
    ContDiff.fderiv (f := fun s : (P × E) × E ↦ f s.1.1)
      (hf.comp (by fun_prop : ContDiff ℝ (n + 1) fun r : ((P × E) × E) × E ↦ (r.1.1.1, r.2)))
      (by fun_prop : ContDiff ℝ n fun s : (P × E) × E ↦ s.1.2 + s.2) le_rfl
  have h := (hd.contDiff_segmentAverage_param (w := fun _ ↦ (1 : ℝ))
      intervalIntegrable_const 0).comp
    (by fun_prop : ContDiff ℝ n fun q : P × E × E ↦ ((q.1, q.2.1), q.2.2 - q.2.1))
  convert h using 1
  funext q
  simp [hadamardFactor, segmentAverage]

/-- For a family of maps `f p` smooth jointly in the parameter `p` and the variable, the averaged
derivatives in Hadamard's factorization depend smoothly on the parameter, the basepoint and the
endpoint jointly. -/
theorem ContDiff.contDiff_hadamardFactor_param {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {f : P → E → F} (hf : ContDiff ℝ ∞ fun q : P × E ↦ f q.1 q.2) :
    ContDiff ℝ ∞ (fun q : P × E × E ↦ hadamardFactor (f q.1) q.2.1 q.2.2) := by
  simpa using ContDiff.contDiff_hadamardFactor_param_of_succ (⊤ : ℕ∞) (by simpa using hf)

/-- **Hadamard's factorization with parameters.** If the maps `f p` are `C^(n + 1)` jointly in the
parameter `p` and the variable, then `f p x - f p x₀ = M (p, x) (x - x₀)` with `M` of class `C^n`
jointly, and `M (p, x₀)` is the derivative of `f p` at `x₀`. -/
theorem ContDiff.exists_contDiff_sub_eq_apply [CompleteSpace F] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {f : P → E → F}
    (hf : ContDiff ℝ (n + 1) fun q : P × E ↦ f q.1 q.2) (x₀ : E) :
    ∃ M : P × E → E →L[ℝ] F, ContDiff ℝ n M ∧ (∀ p, M (p, x₀) = fderiv ℝ (f p) x₀) ∧
      ∀ p x, f p x - f p x₀ = M (p, x) (x - x₀) := by
  refine ⟨fun q ↦ hadamardFactor (f q.1) x₀ q.2, ?_, fun p ↦ hadamardFactor_self _ _, fun p x ↦ ?_⟩
  · exact (ContDiff.contDiff_hadamardFactor_param_of_succ n hf).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd) :
        ContDiff ℝ n fun q : P × E ↦ (q.1, x₀, q.2))
  · have hslice : ContDiff ℝ (n + 1) (f p) := hf.comp (contDiff_prodMk_right p)
    exact ContDiff.sub_eq_hadamardFactor_apply (f p)
      (hslice.of_le (by exact_mod_cast le_add_self)) x₀ x

/-- **Hadamard's factorization of the derivatives of a family.** If the maps `Φ p` are `C^(n + 2)`
jointly in the parameter `p` and the variable, then `D(Φ p)(x) - D(Φ p)(x₀) = M (p, x) (x - x₀)`
with `M` of class `C^n` jointly, and `M (p, x₀)` is the second derivative of `Φ p` at `x₀`. -/
theorem ContDiff.exists_contDiff_fderiv_sub_eq_apply [CompleteSpace F] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {Φ : P → E → F}
    (hΦ : ContDiff ℝ (n + 1 + 1) fun q : P × E ↦ Φ q.1 q.2) (x₀ : E) :
    ∃ M : P × E → E →L[ℝ] E →L[ℝ] F, ContDiff ℝ n M ∧
      (∀ p, M (p, x₀) = fderiv ℝ (fderiv ℝ (Φ p)) x₀) ∧
      ∀ p x, fderiv ℝ (Φ p) x - fderiv ℝ (Φ p) x₀ = M (p, x) (x - x₀) := by
  refine ContDiff.exists_contDiff_sub_eq_apply (f := fun p ↦ fderiv ℝ (Φ p)) ?_ x₀
  simpa only [Set.univ_prod_univ, contDiffOn_univ] using
    ContDiffOn.fderiv_right (f := Φ) (s := Set.univ) isOpen_univ hΦ.contDiffOn

/-- If `f` is `n + 1` times continuously differentiable, its Hadamard factor is `n` times
continuously differentiable in the basepoint and the endpoint jointly. -/
theorem ContDiff.contDiff_hadamardFactor_uncurry_of_succ
    (n : ℕ∞) (f : E → F) (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun p : E × E ↦ hadamardFactor f p.1 p.2) :=
  (ContDiff.contDiff_hadamardFactor_param_of_succ n (f := fun _ : Unit ↦ f)
    (hf.comp contDiff_snd)).comp (contDiff_const (c := ()) |>.prodMk contDiff_id)

/-- For a smooth function, the averaged derivative in Hadamard's factorization depends smoothly on
the basepoint and the endpoint jointly. -/
theorem ContDiff.contDiff_hadamardFactor_uncurry (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : E × E ↦ hadamardFactor f p.1 p.2) := by
  simpa using ContDiff.contDiff_hadamardFactor_uncurry_of_succ (⊤ : ℕ∞) f (by simpa using hf)

/-- **Hadamard division in a vector variable, with parameters.** If `Φ : P × D → F` is
`C^(k + 1)` and `b` is a basis of `D`, then `Φ (p, y) - Φ (p, 0) = ∑ i, b.repr y i • G i (p, y)`
for functions `G i` that are `C^k` jointly in the parameter `p` and the variable `y`. -/
theorem ContDiff.exists_contDiff_sub_eq_sum_smul [CompleteSpace F]
    {P D : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup D]
    [NormedSpace ℝ D] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ D) {k : ℕ∞} {Φ : P × D → F}
    (hΦ : ContDiff ℝ (k + 1 : ℕ∞) Φ) :
    ∃ G : ι → P × D → F, (∀ i, ContDiff ℝ k (G i)) ∧
      ∀ p y, Φ (p, y) - Φ (p, 0) = ∑ i, b.repr y i • G i (p, y) := by
  refine ⟨fun i q ↦ hadamardFactor Φ (q.1, 0) q ((0 : P), b i), fun i ↦ ?_, fun p y ↦ ?_⟩
  · exact ((ContDiff.contDiff_hadamardFactor_uncurry_of_succ k Φ hΦ).comp
      (by fun_prop : ContDiff ℝ k fun q : P × D ↦ ((q.1, (0 : D)), q))).clm_apply contDiff_const
  · have hd : ((p, y) : P × D) - (p, 0) = ∑ i, b.repr y i • ((0 : P), b i) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, b.sum_repr]
    rw [ContDiff.sub_eq_hadamardFactor_apply Φ (hΦ.of_le (by exact_mod_cast le_add_self)) (p, 0)
      (p, y), hd, map_sum]
    simp_rw [map_smul]

/-- **Hadamard division in a real variable, with parameters.** If `Φ : P × ℝ → F` is `C^(k + 1)`,
then `Φ (p, h) - Φ (p, 0) = h • D (p, h)` for a function `D` that is `C^k` jointly in the parameter
`p` and the variable `h`. -/
theorem ContDiff.exists_contDiff_sub_eq_smul [CompleteSpace F]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ∞} {Φ : P × ℝ → F}
    (hΦ : ContDiff ℝ (k + 1 : ℕ∞) Φ) :
    ∃ D : P × ℝ → F, ContDiff ℝ k D ∧ ∀ p h, Φ (p, h) - Φ (p, 0) = h • D (p, h) := by
  obtain ⟨G, hG, hΦG⟩ := hΦ.exists_contDiff_sub_eq_sum_smul (Module.Basis.singleton Unit ℝ)
  exact ⟨G (), hG (), fun p h ↦ by simpa using hΦG p h⟩

/-- **Hadamard division by a coordinate on the closed orthant.** Let `G : ℝ^ι → F` be
`C^(k + 1)` and let `c₀ : ℝ^ι`. If `G` vanishes at the points of the closed orthant near `c₀`
whose `i`-th coordinate is zero, then near `c₀` on the closed orthant
`G c = c i • H c` for a function `H` which is `C^k` near `c₀`. -/
theorem ContDiff.exists_eventually_eq_smul_of_eventually_eq_zero [CompleteSpace F]
    {ι : Type*} [Fintype ι] {k : ℕ∞} {G : (ι → ℝ) → F}
    (hG : ContDiff ℝ (k + 1 : ℕ∞) G) {c₀ : ι → ℝ} (i : ι)
    (hvan : ∀ᶠ c in 𝓝 c₀, 0 ≤ c → c i = 0 → G c = 0) :
    ∃ H : (ι → ℝ) → F, (∀ᶠ c in 𝓝 c₀, ContDiffAt ℝ k H c) ∧
      ∀ᶠ c in 𝓝 c₀, 0 ≤ c → G c = c i • H c := by
  classical
  rcases ne_or_eq (c₀ i) 0 with hne | hz
  · -- Away from the hyperplane `c i = 0`, divide by `c i`.
    have hev : ∀ᶠ c in 𝓝 c₀, c i ≠ 0 := (continuous_apply i).continuousAt.eventually_ne hne
    refine ⟨fun c ↦ (c i)⁻¹ • G c, ?_, ?_⟩
    · filter_upwards [hev] with c hc
      exact (((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).contDiffAt).inv hc).smul
        ((hG.of_le (by exact_mod_cast le_self_add)).contDiffAt)
    · filter_upwards [hev] with c hc _
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  · -- Near the face, divide by `c i` with Hadamard's lemma in the `i`-th coordinate.
    have hupd : ContDiff ℝ ⊤ fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 i q.2 :=
      contDiff_fst.update i contDiff_snd
    obtain ⟨D, hD, hGD⟩ := (hG.comp (hupd.of_le le_top)).exists_contDiff_sub_eq_smul
    have ht : Filter.Tendsto (fun c ↦ Function.update c i 0) (𝓝 c₀) (𝓝 c₀) := by
      have h := (hupd.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).tendsto c₀
      have hc : Function.update c₀ i 0 = c₀ := by
        rw [← hz]
        exact Function.update_eq_self i c₀
      simpa [Function.comp_def, hc] using h
    have hvan' := ht.eventually hvan
    refine ⟨fun c ↦ D (c, c i), Filter.Eventually.of_forall fun c ↦
      (hD.comp (contDiff_id.prodMk (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i))).contDiffAt, ?_⟩
    filter_upwards [hvan'] with c hc hc0
    have h0 : G (Function.update c i 0) = 0 := hc (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [Function.update_of_ne hj] using hc0 j) (by simp)
    simpa [h0] using hGD c (c i)

/-- **Hadamard division by `b² - τ`.** A `C^(m + 1)` function of `(τ, b)` that vanishes on the
parabola `τ = b²` for `b` near `0` is `(b² - τ) • Q(τ, b)` for `b` near `0`, with `Q` of class
`C^m`. -/
theorem ContDiff.exists_contDiff_eq_sq_sub_smul [CompleteSpace F] {m : ℕ} {D : ℝ × ℝ → F}
    (hD : ContDiff ℝ (m + 1 : ℕ) D) (h0 : ∀ᶠ w in 𝓝 0, D (w ^ 2, w) = 0) :
    ∃ Q : ℝ × ℝ → F, ContDiff ℝ m Q ∧
      ∀ᶠ b in 𝓝 0, ∀ τ, D (τ, b) = (b ^ 2 - τ) • Q (τ, b) := by
  obtain ⟨K, hK, hKeq⟩ := ContDiff.exists_contDiff_sub_eq_smul (P := ℝ) (k := (m : ℕ))
    (Φ := fun q : ℝ × ℝ ↦ D (q.1 ^ 2 - q.2, q.1)) (by exact_mod_cast hD.comp (by fun_prop))
  refine ⟨fun p ↦ K (p.2, p.2 ^ 2 - p.1), hK.comp (by fun_prop), ?_⟩
  filter_upwards [h0] with b hb τ
  have h := hKeq b (b ^ 2 - τ)
  simpa only [sub_zero, hb, sub_sub_cancel] using h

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

/-- A `C¹` map whose derivative stays within `‖A⁻¹‖⁻¹ / 2` of a linear equivalence `A`
everywhere has invertible derivatives and invertible Hadamard factors `∫₀¹ Dg(y + t (x - y)) dt`. -/
theorem ContDiff.isUnit_fderiv_and_hadamardFactor_of_nnNorm_fderiv_sub_le [CompleteSpace E]
    {g : E → E} (hg : ContDiff ℝ 1 g) {A : E ≃L[ℝ] E}
    (hgd : ∀ x, ‖fderiv ℝ g x - A‖₊ ≤ ‖(A.symm : E →L[ℝ] E)‖₊⁻¹ / 2) :
    (∀ y, IsUnit (fderiv ℝ g y)) ∧ ∀ x y, IsUnit (hadamardFactor g y x) := by
  refine ⟨fun y ↦ ?_, fun x y ↦ ?_⟩
  · exact ContinuousLinearMap.isInvertible_iff_isUnit.1
      (ContinuousLinearMap.isInvertible_of_norm_sub_le_half A (hgd y))
  · refine ContinuousLinearMap.isInvertible_iff_isUnit.1
      (ContinuousLinearMap.isInvertible_of_norm_sub_le_half A ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact norm_hadamardFactor_sub_le (hg.continuous_fderiv one_ne_zero).continuousOn
      fun z _ ↦ by exact_mod_cast hgd z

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

/-- A function `ℝ → F` of class `C^(m + 3)` vanishing to second order at `0` is `a ^ 2 • Q a` with
`Q` of class `C^(m + 1)` and `2 • Q 0 = f''(0)`: `Q a` is the Taylor remainder factor of order `1`
at `0` evaluated on two copies of `1`. -/
theorem ContDiff.exists_contDiff_eq_sq_smul [CompleteSpace F] {m : ℕ} {f : ℝ → F}
    (hf : ContDiff ℝ (m + 3 : ℕ) f) (h0 : f 0 = 0) (h1 : deriv f 0 = 0) :
    ∃ Q : ℝ → F, ContDiff ℝ (m + 1 : ℕ) Q ∧ (∀ a, f a = a ^ 2 • Q a) ∧
      (2 : ℝ) • Q 0 = deriv (deriv f) 0 := by
  refine ⟨fun a ↦ taylorRemainderFactor 1 f 0 a (fun _ ↦ 1), ?_, fun a ↦ ?_, ?_⟩
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) F (fun _ ↦ 1)).contDiff.comp
      (hf.contDiff_taylorRemainderFactor (k := (m + 1 : ℕ)) (n := 1) 0)
  · have h := (hf.of_le (by exact_mod_cast (by omega : 2 ≤ m + 3))
      ).eq_sum_add_taylorRemainderFactor_apply (n := 1) 0 a
    have hm : taylorRemainderFactor 1 f 0 a (fun _ ↦ a) =
        a ^ 2 • taylorRemainderFactor 1 f 0 a (fun _ ↦ 1) := by
      simpa [sq] using (taylorRemainderFactor 1 f 0 a).map_smul_univ (fun _ ↦ a) (fun _ ↦ 1)
    simpa [Finset.sum_range_succ, h0, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, h1, hm]
      using h
  · simp only [taylorRemainderFactor_self]
    simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, smul_smul]

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Convex
public import TauCeti.NumberTheory.ModularForms.Terry.DarbouxFactorization.Basic

/-!
# Analytic exactness and uniqueness for Darboux factorization

This file proves the global analytic input on the upper half-plane, the exact solution sequence,
and extensional uniqueness of the canonical right factor.
-/

open MeasureTheory UpperHalfPlane ModularForm
open scoped Interval Manifold MatrixGroups ModularForm Topology

namespace TauCeti

public noncomputable section

open Derivative

private theorem wedgeIntegral_sub_eq {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Complex.wedgeIntegral Complex.I w G - Complex.wedgeIntegral Complex.I z G =
      Complex.wedgeIntegral z w G := by
  have hh (a b y : ℝ) (hy : 0 < y) :
      IntervalIntegrable (fun x : ℝ ↦ G (x + y * Complex.I)) volume a b :=
    (hG.continuousOn.comp
      ((continuous_add_const _).comp Complex.continuous_ofReal).continuousOn
      (fun _ _ ↦ by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy)).intervalIntegrable
  have hv (x a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      IntervalIntegrable (fun y : ℝ ↦ G (x + y * Complex.I)) volume a b := by
    apply (hG.continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      ?_).intervalIntegrable
    intro y hy
    have hy' : 0 < y := (show Set.uIcc a b ⊆ Set.Ioi 0 by
      simpa [Set.uIcc, Set.Icc_subset_Ioi_iff] using And.intro ha hb) hy
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hy'
  have hcons := hG.isConservativeOn
  have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := convex_halfSpace_im_gt 0
  have hrect : Complex.Rectangle (z.re + Complex.I) (w.re + z.im * Complex.I) ⊆
      UpperHalfPlane.upperHalfPlaneSet :=
    Complex.Convex.rectangle_subset hconv
      (by simp [UpperHalfPlane.upperHalfPlaneSet])
      (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz)
      (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz)
      (by simp [UpperHalfPlane.upperHalfPlaneSet])
  rw [Complex.wedgeIntegral, Complex.wedgeIntegral, Complex.wedgeIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hh Complex.I.re z.re Complex.I.im (by norm_num))
      (hh z.re w.re Complex.I.im (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hv w.re Complex.I.im z.im (by norm_num)
        (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz))
      (hv w.re z.im w.im (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz)
        (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hw)), smul_add]
  have := hcons _ _ hrect
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at this
  have hrecteq :
      (∫ x : ℝ in z.re..w.re, G (x + Complex.I.im * Complex.I)) -
        (∫ x : ℝ in z.re..w.re, G (x + z.im * Complex.I)) +
        Complex.I • (∫ y : ℝ in Complex.I.im..z.im, G (w.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in Complex.I.im..z.im, G (z.re + y * Complex.I)) = 0 := by
    simpa using this
  linear_combination hrecteq

private theorem hasDerivAt_wedgeIntegral_I {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (fun w ↦ Complex.wedgeIntegral Complex.I w G) (G z) z := by
  let P := fun w : ℂ ↦ Complex.wedgeIntegral Complex.I w G
  have hball : Metric.ball z z.im ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    have h := (Complex.abs_im_le_norm (w - z)).trans_lt
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hw)
    rw [Complex.sub_im, abs_lt] at h
    simpa [UpperHalfPlane.upperHalfPlaneSet] using (show 0 < w.im by linarith [h.1])
  have hlocal := (hG.isConservativeOn.mono hball).hasDerivAt_wedgeIntegral
    (hG.continuousOn.mono hball) (Metric.mem_ball_self hz)
  apply (hlocal.const_add (P z)).congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact wedgeIntegral_sub_eq hG hz hw

/-- Every holomorphic function on the upper half-plane has a primitive for the normalized
derivative. -/
theorem exists_normalizedPrimitive (g : ℍ → ℂ) (hg : MDiff g) :
    ∃ z : ℍ → ℂ, MDiff z ∧ D z = g := by
  let G := fun w : ℂ ↦ 2 * Real.pi * Complex.I * g (UpperHalfPlane.ofComplex w)
  have hG : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet := by
    simpa [G, mul_assoc] using
      (UpperHalfPlane.mdifferentiable_iff.mp hg).const_mul (2 * Real.pi * Complex.I)
  let z := fun τ : ℍ ↦ Complex.wedgeIntegral Complex.I (τ : ℂ) G
  have hz (w : ℂ) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
      HasDerivAt (z ∘ UpperHalfPlane.ofComplex) (G w) w :=
    (hasDerivAt_wedgeIntegral_I hG hw).congr_of_eventuallyEq (by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
      simp [z, UpperHalfPlane.ofComplex_apply_of_im_pos hu])
  refine ⟨z, UpperHalfPlane.mdifferentiable_iff.mpr fun w hw ↦
    (hz w hw).differentiableAt.differentiableWithinAt, ?_⟩
  funext τ
  rw [normalizedDerivOfComplex, (hz τ τ.im_pos).deriv]
  simp [G, UpperHalfPlane.ofComplex_apply]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-- A holomorphic function on the connected upper half-plane whose normalized derivative vanishes
is constant. -/
theorem exists_const_of_normalizedDeriv_eq_zero {z : ℍ → ℂ} (hz : MDiff z)
    (hDz : D z = 0) : ∃ c : ℂ, z = fun _ => c := by
  have hz' := UpperHalfPlane.mdifferentiable_iff.mp hz
  have hderiv : UpperHalfPlane.upperHalfPlaneSet.EqOn
      (deriv (z ∘ UpperHalfPlane.ofComplex)) 0 := by
    intro w hw
    have hw' := congrFun hDz ⟨w, hw⟩
    simp only [normalizedDerivOfComplex, Pi.zero_apply] at hw'
    exact (mul_eq_zero.mp hw').resolve_left (inv_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
  obtain ⟨c, hc⟩ := UpperHalfPlane.isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz' hderiv
  exact ⟨c, funext fun τ ↦ by simpa using hc (τ : ℂ) τ.im_pos⟩

private theorem normalizedDerivOfComplex_cexp {f : ℍ → ℂ} (hf : MDiff f) :
    D (fun τ ↦ Complex.exp (f τ)) = (fun τ ↦ Complex.exp (f τ)) * D f := by
  funext τ
  rw [normalizedDerivOfComplex]
  have hd := (UpperHalfPlane.mdifferentiableAt_iff.mp (hf τ)).hasDerivAt.cexp
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv (fun x ↦ Complex.exp ((f ∘ UpperHalfPlane.ofComplex) x)) (τ : ℂ) = _
  rw [hd.deriv]
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, Pi.mul_apply]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (Complex.exp (f τ) * deriv (f ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) =
    Complex.exp (f τ) *
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * deriv (f ∘ UpperHalfPlane.ofComplex) (τ : ℂ))
  ring

private theorem EisensteinSeries.E2_mdifferentiable : MDiff EisensteinSeries.E2 := by
  have h := serreDerivative_mdifferentiable (12 : ℂ)
    (F := (1 : ℍ → ℂ)) mdifferentiable_const
  have heq : serreDerivative (12 : ℂ) (1 : ℍ → ℂ) = -EisensteinSeries.E2 := by
    funext τ
    change D (fun _ : ℍ ↦ (1 : ℂ)) τ -
      (12 : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ * 1 = -EisensteinSeries.E2 τ
    rw [normalizedDerivOfComplex_const]
    norm_num
  rw [heq] at h
  simpa using h.neg

/-- Every Serre derivative on the upper half-plane is onto on holomorphic functions, and a
preimage can be prescribed at one point.  The integrating factor is constructed from an actual
primitive of `E₂`; no surjectivity or exactness hypothesis is used. -/
theorem exists_serreDerivative_eq_and_apply (k : ℂ) (g : ℍ → ℂ) (hg : MDiff g)
    (τ : ℍ) (a : ℂ) :
    ∃ f : ℍ → ℂ, MDiff f ∧ serreDerivative k f = g ∧ f τ = a := by
  obtain ⟨e, he, hDe⟩ :=
    exists_normalizedPrimitive EisensteinSeries.E2 EisensteinSeries.E2_mdifferentiable
  let c : ℂ := k * 12⁻¹
  let u : ℍ → ℂ := c • e
  let H : ℍ → ℂ := fun z ↦ Complex.exp (u z)
  have hu : MDiff u := he.const_smul c
  have hH : MDiff H := fun z ↦ UpperHalfPlane.mdifferentiableAt_iff.mpr
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hu z)).cexp
  have hDu : D u = c • EisensteinSeries.E2 := by
    have h := serreDerivative_smul (0 : ℂ) c he
    simpa [u, serreDerivative, hDe] using h
  have hDH : D H = H * (c • EisensteinSeries.E2) := by
    simpa [H, hDu] using normalizedDerivOfComplex_cexp hu
  have hsk : serreDerivative k H = 0 := by
    funext z
    simp only [serreDerivative, hDH, Pi.mul_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, c]
    ring
  have hH0 : ∀ z, H z ≠ 0 := fun z ↦ Complex.exp_ne_zero _
  have hdiv : MDiff (g / H) := hg.div hH hH0
  obtain ⟨v, hv, hDv⟩ := exists_normalizedPrimitive (g / H) hdiv
  let f₀ := H * v
  have hf₀ : MDiff f₀ := hH.mul hv
  have hdf₀ : serreDerivative k f₀ = g := by
    have hmul := serreDerivative_mul k 0 hH hv
    simp only [add_zero] at hmul
    rw [show f₀ = H * v by rfl, hmul, hsk]
    have hzero : serreDerivative 0 v = D v := by
      funext z
      simp [serreDerivative]
    rw [hzero, hDv]
    funext z
    simp only [Pi.add_apply, Pi.zero_apply, Pi.mul_apply, Pi.div_apply, zero_mul, zero_add]
    simpa only [div_eq_mul_inv, mul_assoc] using mul_div_cancel_left₀ (g z) (hH0 z)
  let d : ℂ := (a - f₀ τ) / H τ
  let f : ℍ → ℂ := f₀ + d • H
  have hf : MDiff f := hf₀.add (hH.const_smul d)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [show f = f₀ + d • H by rfl, serreDerivative_add k hf₀ (hH.const_smul d),
      serreDerivative_smul k d hH, hdf₀, hsk, smul_zero, add_zero]
  · simp only [f, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hH0 τ]
    ring

/-- At a point, every finite Serre jet is realized by a global holomorphic test function. -/
theorem exists_iteratedSerreDerivative_apply_eq (k : ℂ) (τ : ℍ) (a : ℕ → ℂ) (n : ℕ) :
    ∃ f : ℍ → ℂ, MDiff f ∧ ∀ j, j ≤ n → ((serreDerivativeState^[j]) (k, f)).2 τ = a j := by
  induction n generalizing k a with
  | zero =>
      refine ⟨fun _ ↦ a 0, mdifferentiable_const, ?_⟩
      intro j hj
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      rfl
  | succ n ih =>
      obtain ⟨g, hg, hgj⟩ := ih (k := k + 2) (a := fun j ↦ a (j + 1))
      obtain ⟨f, hf, hdf, hfτ⟩ := exists_serreDerivative_eq_and_apply k g hg τ (a 0)
      refine ⟨f, hf, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hfτ
      | succ j =>
          rw [← iteratedSerreDerivative_serreDerivative k f j, hdf]
          exact hgj j (Nat.le_of_succ_le_succ hj)

/-- Equality on all holomorphic test functions determines a monic Serre operator.  The proof
compares one finite jet at a time, so coefficient equality is a consequence rather than an
assumed triangular recurrence. -/
theorem MonicSerreOperator.eq_of_eval_eq {k : ℂ} {s : ℕ}
    {P Q : MonicSerreOperator k s}
    (h : ∀ f : ℍ → ℂ, MDiff f → P.eval f = Q.eval f) : P = Q := by
  apply MonicSerreOperator.ext
  funext j τ
  classical
  obtain ⟨f, hf, hj⟩ := exists_iteratedSerreDerivative_apply_eq k τ
    (fun n ↦ if n = (j : ℕ) then 1 else 0) s
  have heval := congrFun (h f hf) τ
  rw [P.eval_apply, Q.eval_apply] at heval
  have hj' (i : Fin (s + 1)) : ((serreDerivativeState^[i]) (k, f)).2 τ =
      (if (i : ℕ) = (j : ℕ) then 1 else 0) :=
    hj i (Nat.le_of_lt_succ i.isLt)
  simp_rw [hj'] at heval
  simpa only [mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using heval

/-- The logarithmic first-order Darboux arrow is onto on all holomorphic functions. -/
theorem serreFirstOrderFactor_surjective {k : ℂ} {F : ℍ → ℂ}
    (hF : MDiff F) (hF0 : ∀ τ, F τ ≠ 0) {g : ℍ → ℂ} (hg : MDiff g) :
    ∃ f : ℍ → ℂ, MDiff f ∧
      serreFirstOrderFactor k (serreLogDerivative k F) f = g := by
  have hdiv : MDiff (g / F) := hg.div hF hF0
  obtain ⟨z, hz, hDz⟩ := exists_normalizedPrimitive (g / F) hdiv
  exact ⟨F * z, hF.mul hz, serreFirstOrderFactor_lift_of_primitive k hF hF0 hz hDz⟩

/-- Extensional uniqueness of the Darboux quotient.  Any monic operator giving the same actual
factorization on every holomorphic test function is the canonical finite-recursion quotient. -/
theorem IsSerreRightFactor.eq_darbouxQuotient {k : ℂ} {s : ℕ}
    {L : MonicSerreOperator k (s + 1)} {Q : MonicSerreOperator (k + 2) s}
    {F : ℍ → ℂ} (hF : L.IsSolution F) (hF0 : ∀ τ, F τ ≠ 0)
    (hQ : IsSerreRightFactor L Q (serreLogDerivative k F)) :
    Q = darbouxQuotient L (serreLogDerivative k F) := by
  apply MonicSerreOperator.eq_of_eval_eq
  intro g hg
  obtain ⟨f, hf, hAf⟩ := serreFirstOrderFactor_surjective hF.mdifferentiable hF0 hg
  calc
    Q.eval g = Q.eval (serreFirstOrderFactor k (serreLogDerivative k F) f) := by rw [hAf]
    _ = L.eval f := (hQ.eval_eq hf).symm
    _ = (darbouxQuotient L (serreLogDerivative k F)).eval
        (serreFirstOrderFactor k (serreLogDerivative k F) f) :=
      (darbouxFactorization L hF hF0).eval_eq hf
    _ = (darbouxQuotient L (serreLogDerivative k F)).eval g := by rw [hAf]

/-- Every quotient solution has an actual lift obtained by taking a primitive of `g/F`. -/
theorem exists_solution_lift_of_normalizedPrimitives {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) {F : ℍ → ℂ}
    (hF : L.IsSolution F) (hF0 : ∀ τ, F τ ≠ 0)
    {g : ℍ → ℂ} (hg : (darbouxQuotient L (serreLogDerivative k F)).IsSolution g) :
    ∃ f : ℍ → ℂ, L.IsSolution f ∧
      serreFirstOrderFactor k (serreLogDerivative k F) f = g := by
  have hdiv : MDiff (g / F) := hg.mdifferentiable.div hF.mdifferentiable hF0
  obtain ⟨z, hz, hDz⟩ := exists_normalizedPrimitive (g / F) hdiv
  have hA := serreFirstOrderFactor_lift_of_primitive k hF.mdifferentiable hF0 hz hDz
  refine ⟨F * z, MonicSerreOperator.isSolution_of (hF.mdifferentiable.mul hz) ?_, hA⟩
  calc
    L.eval (F * z) = (darbouxQuotient L (serreLogDerivative k F)).eval
        (serreFirstOrderFactor k (serreLogDerivative k F) (F * z)) :=
      (darbouxFactorization L hF hF0).eval_eq (hF.mdifferentiable.mul hz)
    _ = (darbouxQuotient L (serreLogDerivative k F)).eval g := by rw [hA]
    _ = 0 := hg.eval_eq_zero

/-- The kernel of the first-order arrow is exactly the scalar solution line. -/
theorem serreFirstOrderFactor_eq_zero_iff_mem_solutionLine {k : ℂ} {F f : ℍ → ℂ}
    (hF : MDiff F) (hF0 : ∀ τ, F τ ≠ 0) (hf : MDiff f) :
    serreFirstOrderFactor k (serreLogDerivative k F) f = 0 ↔
      ∃ c : ℂ, f = c • F := by
  constructor
  · intro hAf
    have hz : MDiff (f / F) := hf.div hF hF0
    have hmul : F * (f / F) = f := by
      funext τ
      simp only [Pi.mul_apply, Pi.div_apply]
      simpa only [div_eq_mul_inv, mul_assoc] using mul_div_cancel_left₀ (f τ) (hF0 τ)
    have hD := serreFirstOrderFactor_mul_solution k hF hF0 hz
    rw [hmul, hAf] at hD
    have hDz : D (f / F) = 0 := by
      funext τ
      have hτ := congrFun hD τ
      simp only [Pi.zero_apply, Pi.mul_apply] at hτ
      exact (mul_eq_zero.mp hτ.symm).resolve_left (hF0 τ)
    obtain ⟨c, hc⟩ := exists_const_of_normalizedDeriv_eq_zero hz hDz
    refine ⟨c, ?_⟩
    rw [← hmul, hc]
    funext τ
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨c, rfl⟩
    rw [serreFirstOrderFactor_smul k c hF, serreFirstOrderFactor_self k hF0]
    exact smul_zero c

/-- The fibers of the first-order arrow are exactly the cosets of the scalar solution line. -/
theorem serreFirstOrderFactor_eq_iff_sub_mem_solutionLine {k : ℂ} {F f₁ f₂ : ℍ → ℂ}
    (hF : MDiff F) (hF0 : ∀ τ, F τ ≠ 0) (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) :
    serreFirstOrderFactor k (serreLogDerivative k F) f₁ =
        serreFirstOrderFactor k (serreLogDerivative k F) f₂ ↔
      ∃ c : ℂ, f₁ - f₂ = c • F := by
  rw [← serreFirstOrderFactor_eq_zero_iff_mem_solutionLine hF hF0 (hf₁.sub hf₂),
    serreFirstOrderFactor_sub k hf₁ hf₂, sub_eq_zero]

/-- The actual holomorphic solutions of `L`, a complex subspace of the functions on `ℍ`. -/
@[expose]
def MonicSerreOperator.solutionSpace {k : ℂ} {s : ℕ} (L : MonicSerreOperator k s) :
    Submodule ℂ (ℍ → ℂ) where
  carrier := {f | L.IsSolution f}
  add_mem' {f g} hf hg := MonicSerreOperator.isSolution_of
    (hf.mdifferentiable.add hg.mdifferentiable) (by
      rw [L.eval_add hf.mdifferentiable hg.mdifferentiable, hf.eval_eq_zero, hg.eval_eq_zero,
        add_zero])
  zero_mem' := MonicSerreOperator.isSolution_of mdifferentiable_const (by
    simpa only [zero_smul] using L.eval_smul 0 (f := 0) mdifferentiable_const)
  smul_mem' c f hf := MonicSerreOperator.isSolution_of (hf.mdifferentiable.const_smul c) (by
    rw [L.eval_smul c hf.mdifferentiable, hf.eval_eq_zero, smul_zero])

@[simp]
theorem MonicSerreOperator.mem_solutionSpace {k : ℂ} {s : ℕ} {L : MonicSerreOperator k s}
    {f : ℍ → ℂ} : f ∈ L.solutionSpace ↔ L.IsSolution f :=
  Iff.rfl

/-- The first-order Darboux arrow is additive on holomorphic functions. -/
theorem serreFirstOrderFactor_add (k : ℂ) {q f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    serreFirstOrderFactor k q (f + g) =
      serreFirstOrderFactor k q f + serreFirstOrderFactor k q g := by
  rw [serreFirstOrderFactor, serreFirstOrderFactor, serreFirstOrderFactor,
    serreDerivative_add k hf hg]
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

/-- Exactness of `0 → ℂF → Sol(L) → Sol(Q) → 0` on actual holomorphic solutions, where
`Q = darbouxQuotient L q` and `q` is the logarithmic Serre derivative of `F`. The first two fields
make `ℂ F` a line inside `Sol(L)`. -/
structure DarbouxSolutionSequenceExact {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) (F : ℍ → ℂ) : Prop where
  isSolution : L.IsSolution F
  ne_zero : F ≠ 0
  map_isSolution : ∀ f, L.IsSolution f →
    (darbouxQuotient L (serreLogDerivative k F)).IsSolution
      (serreFirstOrderFactor k (serreLogDerivative k F) f)
  eq_zero_iff : ∀ f, L.IsSolution f →
    (serreFirstOrderFactor k (serreLogDerivative k F) f = 0 ↔ ∃ c : ℂ, f = c • F)
  exists_lift : ∀ g, (darbouxQuotient L (serreLogDerivative k F)).IsSolution g →
    ∃ f, L.IsSolution f ∧ serreFirstOrderFactor k (serreLogDerivative k F) f = g

/-- The full exact analytic Darboux solution sequence. -/
theorem darbouxSolutionSequence_exact {k : ℂ} {s : ℕ}
    (L : MonicSerreOperator k (s + 1)) {F : ℍ → ℂ}
    (hF : L.IsSolution F) (hF0 : ∀ τ, F τ ≠ 0) :
    DarbouxSolutionSequenceExact L F where
  isSolution := hF
  ne_zero h := hF0 UpperHalfPlane.I (congrFun h _)
  map_isSolution f hf := by
    have hq : MDiff (serreLogDerivative k F) := by
      rw [serreLogDerivative]
      exact (serreDerivative_mdifferentiable k hF.mdifferentiable).div hF.mdifferentiable hF0
    apply MonicSerreOperator.isSolution_of
      (serreFirstOrderFactor_mdifferentiable k hq hf.mdifferentiable)
    calc
      (darbouxQuotient L (serreLogDerivative k F)).eval
          (serreFirstOrderFactor k (serreLogDerivative k F) f) = L.eval f :=
        ((darbouxFactorization L hF hF0).eval_eq hf.mdifferentiable).symm
      _ = 0 := hf.eval_eq_zero
  eq_zero_iff f hf :=
    serreFirstOrderFactor_eq_zero_iff_mem_solutionLine hF.mdifferentiable hF0 hf.mdifferentiable
  exists_lift _ hg := exists_solution_lift_of_normalizedPrimitives L hF hF0 hg

/-- The first-order Darboux arrow `Sol(L) → Sol(Q)` as a linear map, given that it sends solutions
of `L` to solutions of `Q`. -/
@[expose]
def darbouxSolutionLinearMap {k : ℂ} {s : ℕ} (L : MonicSerreOperator k (s + 1)) (F : ℍ → ℂ)
    (hmap : ∀ f, L.IsSolution f → (darbouxQuotient L (serreLogDerivative k F)).IsSolution
      (serreFirstOrderFactor k (serreLogDerivative k F) f)) :
    L.solutionSpace →ₗ[ℂ] (darbouxQuotient L (serreLogDerivative k F)).solutionSpace where
  toFun f := ⟨_, hmap f f.property⟩
  map_add' f g := Subtype.ext
    (serreFirstOrderFactor_add k f.property.mdifferentiable g.property.mdifferentiable)
  map_smul' c f := Subtype.ext (serreFirstOrderFactor_smul k c f.property.mdifferentiable)

@[simp]
theorem darbouxSolutionLinearMap_apply {k : ℂ} {s : ℕ} (L : MonicSerreOperator k (s + 1))
    (F : ℍ → ℂ) (hmap : ∀ f, L.IsSolution f →
      (darbouxQuotient L (serreLogDerivative k F)).IsSolution
        (serreFirstOrderFactor k (serreLogDerivative k F) f)) (f : L.solutionSpace) :
    (darbouxSolutionLinearMap L F hmap f : ℍ → ℂ) =
      serreFirstOrderFactor k (serreLogDerivative k F) f :=
  rfl

/-- A surjective linear map out of `Sol(L)` whose kernel is the line through `F` induces a linear
isomorphism from `Sol(L) ⧸ ℂ F`. -/
private theorem exists_linearEquiv_of_ker {k : ℂ} {s : ℕ} {L : MonicSerreOperator k s}
    {F : ℍ → ℂ} (hF : L.IsSolution F) {M : Submodule ℂ (ℍ → ℂ)} (φ : L.solutionSpace →ₗ[ℂ] M)
    (hker : ∀ f : L.solutionSpace, φ f = 0 ↔ ∃ c : ℂ, (f : ℍ → ℂ) = c • F)
    (hsurj : Function.Surjective φ) :
    ∃ e : (L.solutionSpace ⧸ ℂ ∙ (⟨F, hF⟩ : L.solutionSpace)) ≃ₗ[ℂ] M,
      ∀ f : L.solutionSpace, e (Submodule.Quotient.mk f) = φ f := by
  have hk : LinearMap.ker φ = ℂ ∙ (⟨F, hF⟩ : L.solutionSpace) := by
    ext f
    rw [LinearMap.mem_ker, hker, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc.symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (φ.quotKerEquivOfSurjective hsurj),
    fun _ ↦ rfl⟩

/-- Exactness in use: the first-order arrow induces a linear isomorphism
`Sol(L) ⧸ ℂ F ≃ Sol(Q)`. -/
theorem DarbouxSolutionSequenceExact.exists_linearEquiv {k : ℂ} {s : ℕ}
    {L : MonicSerreOperator k (s + 1)} {F : ℍ → ℂ} (h : DarbouxSolutionSequenceExact L F) :
    ∃ e : (L.solutionSpace ⧸ ℂ ∙ (⟨F, L.mem_solutionSpace.mpr h.isSolution⟩ : L.solutionSpace)) ≃ₗ[ℂ]
        (darbouxQuotient L (serreLogDerivative k F)).solutionSpace,
      ∀ f : L.solutionSpace, (e (Submodule.Quotient.mk f) : ℍ → ℂ) =
        serreFirstOrderFactor k (serreLogDerivative k F) f := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_ker h.isSolution
    (darbouxSolutionLinearMap L F h.map_isSolution)
    (fun f ↦ (Subtype.ext_iff.trans (h.eq_zero_iff f f.property)))
    (fun g ↦ by
      obtain ⟨f, hf, hfg⟩ := h.exists_lift g g.property
      exact ⟨⟨f, hf⟩, Subtype.ext hfg⟩)
  exact ⟨e, fun f ↦ by rw [he]; rfl⟩

/-- The continuation-equivariant form of the exact Darboux sequence, with `Q` and `q` as in
`DarbouxSolutionSequenceExact`. Besides stability of the two actual solution spaces, this records
that the arrow intertwines slash, that `ℂ F` is the `χ`-stable line inside `Sol(L)`, and that its
fibers are exactly the cosets of that line. Together with the surjectivity field, this gives the
induced identification `Sol(L) ⧸ ℂ F ≃ Sol(Q)`, which intertwines slash; see
`DarbouxContinuationQuotientExact.exists_linearEquiv`. -/
structure DarbouxContinuationQuotientExact (Γ : Subgroup SL(2, ℤ)) (χ : SL(2, ℤ) → ℂ)
    (k : ℤ) {s : ℕ} (L : MonicSerreOperator (k : ℂ) (s + 1)) (F : ℍ → ℂ) : Prop where
  isSolution : L.IsSolution F
  ne_zero : F ≠ 0
  slash_isSolution : ∀ γ ∈ Γ, ∀ f, L.IsSolution f → L.IsSolution (f ∣[k] γ)
  slash_isSolution_quotient : ∀ γ ∈ Γ, ∀ g,
    (darbouxQuotient L (serreLogDerivative (k : ℂ) F)).IsSolution g →
      (darbouxQuotient L (serreLogDerivative (k : ℂ) F)).IsSolution (g ∣[k + 2] γ)
  map_slash : ∀ γ ∈ Γ, ∀ f, L.IsSolution f →
    (darbouxQuotient L (serreLogDerivative (k : ℂ) F)).IsSolution
        (serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) f) ∧
      serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) (f ∣[k] γ) =
        serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) f ∣[k + 2] γ
  smul_slash : ∀ γ ∈ Γ, ∀ c : ℂ, (c • F) ∣[k] γ = (c * χ γ) • F
  eq_iff : ∀ f₁ f₂, L.IsSolution f₁ → L.IsSolution f₂ →
    (serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) f₁ =
        serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) f₂ ↔
      ∃ c : ℂ, f₁ - f₂ = c • F)
  exists_lift : ∀ g, (darbouxQuotient L (serreLogDerivative (k : ℂ) F)).IsSolution g →
    ∃ f, L.IsSolution f ∧ serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) f = g

/-- Actual coefficient covariance and a scalar-character continuation of the chosen solution
realize the quotient of the `L` continuation representation by `ℂ F` as the `Q` continuation
representation. -/
theorem darbouxContinuationQuotient_exact {Γ : Subgroup SL(2, ℤ)} {χ : SL(2, ℤ) → ℂ}
    {k : ℤ} {s : ℕ} (L : MonicSerreOperator (k : ℂ) (s + 1)) {F : ℍ → ℂ}
    (hL : ∀ j : Fin (s + 2), IsModularCoefficient Γ (s + 1 - (j : ℕ)) (L.coeff j))
    (hF : L.IsSolution F) (hF0 : ∀ τ, F τ ≠ 0)
    (hFslash : ∀ γ ∈ Γ, F ∣[k] γ = χ γ • F) :
    DarbouxContinuationQuotientExact Γ χ k L F := by
  let q := serreLogDerivative (k : ℂ) F
  let Q := darbouxQuotient L q
  have hq : IsModularCoefficient Γ 1 q := by
    rw [isModularCoefficient_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [q]
      exact (serreDerivative_mdifferentiable k hF.mdifferentiable).div
        hF.mdifferentiable hF0
    · intro γ hγ
      dsimp only [q]
      simpa only [Int.ofNat_one, mul_one] using
        serreLogDerivative_slash_character hF.mdifferentiable (hFslash γ hγ)
  have hQ (i : Fin (s + 1)) : IsModularCoefficient Γ (s - (i : ℕ)) (Q.coeff i) := by
    dsimp only [Q]
    apply darbouxQuotient_coeff_isModularCoefficient L i
    · intro t ht
      have hts : t ≤ s := by omega
      have hw : s + 1 - (s - t) = t + 1 := by omega
      rw [MonicSerreOperator.coeffNat_eq_of_lt L (by omega)]
      simpa only [hw] using hL ⟨s - t, by omega⟩
    · exact hq
  have hLslash (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (j : Fin (s + 2)) :
      L.coeff j ∣[(2 * (((s + 1) - (j : ℕ) : ℕ) : ℤ))] γ = L.coeff j := by
    have hj := hL j
    rw [isModularCoefficient_iff] at hj
    exact hj.2 γ hγ
  have hQslash (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (i : Fin (s + 1)) :
      Q.coeff i ∣[(2 * ((s - (i : ℕ) : ℕ) : ℤ))] γ = Q.coeff i := by
    have hi := hQ i
    rw [isModularCoefficient_iff] at hi
    exact hi.2 γ hγ
  obtain ⟨_, hne, hmap, _, hsurj⟩ := darbouxSolutionSequence_exact L hF hF0
  refine ⟨hF, hne, ?_, ?_, ?_, ?_, ?_, hsurj⟩
  · intro γ hγ f hf
    exact hf.slash rfl (hLslash γ hγ)
  · intro γ hγ g hg
    exact hg.slash (by push_cast; ring) (hQslash γ hγ)
  · intro γ hγ f hf
    exact ⟨hmap f hf, darbouxSolutionMap_slash_intertwines hF.mdifferentiable
      (hFslash γ hγ) hf.mdifferentiable⟩
  · intro γ hγ c
    rw [ModularForm.SL_smul_slash, hFslash γ hγ, smul_smul]
  · intro f₁ f₂ hf₁ hf₂
    exact serreFirstOrderFactor_eq_iff_sub_mem_solutionLine hF.mdifferentiable hF0
      hf₁.mdifferentiable hf₂.mdifferentiable

/-- The continuation quotient in use: the first-order arrow induces a linear isomorphism
`Sol(L) ⧸ ℂ F ≃ Sol(Q)` which intertwines the weight-`k` slash action of `Γ` on `Sol(L)` with
the weight-`k + 2` slash action on `Sol(Q)`. -/
theorem DarbouxContinuationQuotientExact.exists_linearEquiv {Γ : Subgroup SL(2, ℤ)}
    {χ : SL(2, ℤ) → ℂ} {k : ℤ} {s : ℕ} {L : MonicSerreOperator (k : ℂ) (s + 1)} {F : ℍ → ℂ}
    (h : DarbouxContinuationQuotientExact Γ χ k L F) :
    ∃ e : (L.solutionSpace ⧸ ℂ ∙ (⟨F, L.mem_solutionSpace.mpr h.isSolution⟩ : L.solutionSpace)) ≃ₗ[ℂ]
        (darbouxQuotient L (serreLogDerivative (k : ℂ) F)).solutionSpace,
      (∀ f : L.solutionSpace, (e (Submodule.Quotient.mk f) : ℍ → ℂ) =
        serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) f) ∧
      ∀ γ ∈ Γ, ∀ f f' : L.solutionSpace, (f' : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] γ →
        (e (Submodule.Quotient.mk f') : ℍ → ℂ) =
          (e (Submodule.Quotient.mk f) : ℍ → ℂ) ∣[k + 2] γ := by
  have hmap (f : ℍ → ℂ) (hf : L.IsSolution f) := (h.map_slash 1 Γ.one_mem f hf).1
  have h0 : serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) 0 = 0 := by
    simpa only [zero_smul] using
      serreFirstOrderFactor_smul (k : ℂ) 0 (q := serreLogDerivative (k : ℂ) F) (f := 0)
        mdifferentiable_const
  obtain ⟨e, he⟩ := exists_linearEquiv_of_ker h.isSolution
    (darbouxSolutionLinearMap L F hmap)
    (fun f ↦ by
      rw [Subtype.ext_iff, darbouxSolutionLinearMap_apply, ZeroMemClass.coe_zero, ← h0,
        h.eq_iff f 0 f.property L.solutionSpace.zero_mem, sub_zero])
    (fun g ↦ by
      obtain ⟨f, hf, hfg⟩ := h.exists_lift g g.property
      exact ⟨⟨f, hf⟩, Subtype.ext hfg⟩)
  have he' (f : L.solutionSpace) : (e (Submodule.Quotient.mk f) : ℍ → ℂ) =
      serreFirstOrderFactor k (serreLogDerivative (k : ℂ) F) f := by
    rw [he]; rfl
  refine ⟨e, he', fun γ hγ f f' hf' ↦ ?_⟩
  rw [he', he', hf']
  exact (h.map_slash γ hγ f f.property).2

end

end TauCeti

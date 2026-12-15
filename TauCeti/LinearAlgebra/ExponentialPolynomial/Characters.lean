/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Regular
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic

/-!
# Character factors for real Jordan decomposition

Separate a complex number into its modulus and its unit circle factor.
The paths for the positive and unipotent parts are real. Complex
conjugation and uniqueness show that every regular function with real
natural samples remains real on these paths.
-/

@[expose] public section

open Polynomial
open scoped ComplexConjugate

namespace ExponentialPolynomial

noncomputable section

/-- The two coordinates respect complex conjugation. -/
def RealPoint (z : Point) : Prop :=
  (∀ a : ℂˣ, (z.1 (star a) : ℂ) = conj (z.1 a : ℂ)) ∧ conj z.2.toAdd = z.2.toAdd

theorem realPoint_generator_pow (n : ℕ) : RealPoint (generator ^ n) := by
  constructor <;> simp only [generator_pow_fst, Units.coe_star, Complex.star_def, map_pow,
    generator_pow_snd, map_natCast, forall_const]

private theorem Regular.conjugate {f : Point → ℂ} (hf : Regular f) :
    ∃ g : Point → ℂ, Regular g ∧ ∀ z, RealPoint z → g z = conj (f z) := by
  induction hf with
  | atom a p =>
    refine ⟨_, Regular.atom (star a) (p.map (starRingEnd ℂ)), fun z hz ↦ ?_⟩
    rw [hz.1, map_mul, ← eval_map_apply, hz.2]
  | add _ _ ih jh =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨k, hk, he'⟩ := jh
    exact ⟨_, hg.add hk, fun z hz ↦ by rw [he z hz, he' z hz, map_add]⟩

/-- Real natural samples imply real values at every real point. -/
theorem Regular.real {f : Point → ℂ} (hf : Regular f)
    (h : ∀ n : ℕ, conj (f (generator ^ n)) = f (generator ^ n))
    {z : Point} (hz : RealPoint z) : ((f z).re : ℂ) = f z := by
  obtain ⟨g, hg, he⟩ := hf.conjugate
  exact Complex.conj_eq_iff_re.mp ((he z hz).symm.trans
    (hg.ext hf (fun n ↦ (he _ (realPoint_generator_pow n)).trans (h n)) z))

/-- The path of positive character values. -/
def dilation (t : ℝ) : Point :=
  ((TauCeti.normCpowCharacter ℂ (t : ℂ)).toMonoidHom, 1)

/-- The path along the additive coordinate. -/
def translation (t : ℝ) : Point := (1, Multiplicative.ofAdd (t : ℂ))

@[simp]
theorem dilation_fst (t : ℝ) (a : ℂˣ) :
    ((dilation t).1 a : ℂ) = ((‖(a : ℂ)‖ ^ t : ℝ) : ℂ) := by
  change (TauCeti.normCpowCharacter ℂ (t : ℂ) a : ℂ) = _
  rw [TauCeti.coe_normCpowCharacter_apply, Complex.ofReal_cpow (norm_nonneg _)]

@[simp]
theorem dilation_snd (t : ℝ) : (dilation t).2.toAdd = 0 := rfl

@[simp]
theorem translation_fst (t : ℝ) (a : ℂˣ) : ((translation t).1 a : ℂ) = 1 := rfl

@[simp]
theorem translation_snd (t : ℝ) : (translation t).2.toAdd = (t : ℂ) := rfl

theorem realPoint_dilation (t : ℝ) : RealPoint (dilation t) := by
  constructor <;> simp

theorem realPoint_translation (t : ℝ) : RealPoint (translation t) := by
  constructor <;> simp

@[simp]
theorem dilation_zero : dilation 0 = 1 := by
  rw [dilation, Complex.ofReal_zero, TauCeti.normCpowCharacter_zero]
  rfl

@[simp]
theorem translation_zero : translation 0 = 1 := by simp [translation]

theorem dilation_add (s t : ℝ) : dilation (s + t) = dilation s * dilation t := by
  simp only [dilation, Complex.ofReal_add, TauCeti.normCpowCharacter_add]
  exact Prod.ext rfl (one_mul (1 : Multiplicative ℂ)).symm

theorem translation_add (s t : ℝ) : translation (s + t) = translation s * translation t := by
  simp [translation, one_mul (1 : ℂˣ →* ℂˣ)]

/-- The remaining factor of the generator has unit modulus and no
additive part. -/
def phase : Point := (TauCeti.complexAngularCharacter.toMonoidHom, 1)

theorem phase_mul : phase * (dilation 1 * translation 1) = generator := by
  refine Prod.ext (MonoidHom.ext fun a ↦ Units.ext ?_) ?_
  · simp only [Prod.fst_mul, MonoidHom.mul_apply, Units.val_mul, dilation_fst, translation_fst,
      Real.rpow_one, mul_one]
    change (TauCeti.complexAngularCharacter a : ℂ) * (‖(a : ℂ)‖ : ℂ) = (a : ℂ)
    rw [TauCeti.coe_complexAngularCharacter_apply]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr a.ne_zero).ne')
  · simp [phase, dilation, translation, generator]

theorem phase_norm (a : ℂˣ) : ‖((phase.1 a : ℂ))‖ = 1 := by
  change ‖(TauCeti.complexAngularCharacter a : ℂ)‖ = 1
  simp

theorem phase_snd : phase.2.toAdd = 0 := rfl

theorem Regular.continuous_comp {f : Point → ℂ} (hf : Regular f) {p : ℝ → Point}
    (hχ : ∀ a : ℂˣ, Continuous fun t ↦ ((p t).1 a : ℂ))
    (ht : Continuous fun t ↦ (p t).2.toAdd) : Continuous fun t ↦ f (p t) := by
  induction hf with
  | atom a q => exact (hχ a).mul (q.continuous.comp ht)
  | add _ _ ih jh => exact ih.add jh

theorem Regular.continuous_dilation {f : Point → ℂ} (hf : Regular f) :
    Continuous fun t ↦ f (dilation t) := by
  refine hf.continuous_comp (fun a ↦ ?_) continuous_const
  simp only [dilation_fst]
  exact Complex.continuous_ofReal.comp (Real.continuous_const_rpow
    (norm_pos_iff.mpr a.ne_zero).ne')

theorem Regular.continuous_translation {f : Point → ℂ} (hf : Regular f) :
    Continuous fun t ↦ f (translation t) :=
  hf.continuous_comp (fun _ ↦ continuous_const) Complex.continuous_ofReal

end

end ExponentialPolynomial

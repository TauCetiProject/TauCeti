/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ExponentialPolynomial.Regular
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic

/-!
# Character factors for real Jordan decomposition

The generator factors into the phase and the time-one dilation and translation.
These parameters separate the elliptic, hyperbolic and unipotent factors in
real Jordan decomposition. Regular functions with real natural samples take
real values on the dilation and translation paths.

## References

* D. W. Morris, *Ratner's Theorems on Unipotent Flows*, §4.3, Proposition 4.3.3 and
  Theorem 4.3.4, pp. 131–132, for the real Jordan factors in an algebraic group.
  The interpolation argument here uses exponential polynomials.
-/

public section

open Polynomial
open scoped ComplexConjugate

namespace TauCeti.ExponentialPolynomial

noncomputable section

/-- The two coordinates respect complex conjugation. -/
def IsRealPoint (z : Point) : Prop :=
  (∀ a : ℂˣ, (z.1 (star a) : ℂ) = conj (z.1 a : ℂ)) ∧ conj z.2.toAdd = z.2.toAdd

theorem isRealPoint_iff {z : Point} :
    IsRealPoint z ↔
      (∀ a : ℂˣ, (z.1 (star a) : ℂ) = conj (z.1 a : ℂ)) ∧ conj z.2.toAdd = z.2.toAdd :=
  Iff.rfl

theorem isRealPoint_generator_pow (n : ℕ) : IsRealPoint (generator ^ n) := by
  constructor <;> simp only [generator_pow_fst, Units.coe_star, Complex.star_def, map_pow,
    generator_pow_snd, map_natCast, forall_const]

private theorem Regular.conjugate {f : Point → ℂ} (hf : Regular f) :
    ∃ g : Point → ℂ, Regular g ∧ ∀ z, IsRealPoint z → g z = conj (f z) := by
  induction hf with
  | atom a p =>
    refine ⟨_, Regular.atom (star a) (p.map (starRingEnd ℂ)), fun z hz ↦ ?_⟩
    rw [hz.1, map_mul, ← eval_map_apply, hz.2]
  | add _ _ ih jh =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨k, hk, he'⟩ := jh
    exact ⟨_, hg.add hk, fun z hz ↦ by rw [he z hz, he' z hz, map_add]⟩

/-- Real natural samples imply real values at every real point. -/
theorem Regular.ofReal_re_eq_of_isRealPoint {f : Point → ℂ} (hf : Regular f)
    (h : ∀ n : ℕ, conj (f (generator ^ n)) = f (generator ^ n))
    {z : Point} (hz : IsRealPoint z) : ((f z).re : ℂ) = f z := by
  obtain ⟨g, hg, he⟩ := hf.conjugate
  exact Complex.conj_eq_iff_re.mp ((he z hz).symm.trans
    (hg.eq_of_forall_generator_pow hf (fun n ↦ (he _ (isRealPoint_generator_pow n)).trans (h n)) z))

/-- The path of positive character values. -/
def dilation (t : ℝ) : Point :=
  ((TauCeti.normCpowCharacter ℂ (t : ℂ)).toMonoidHom, 1)

/-- The path along the additive coordinate. -/
def translation (t : ℝ) : Point := (1, Multiplicative.ofAdd (t : ℂ))

@[simp]
theorem dilation_fst (t : ℝ) (a : ℂˣ) :
    ((dilation t).1 a : ℂ) = ((‖(a : ℂ)‖ ^ t : ℝ) : ℂ) := by
  -- Evaluate the underlying monoid homomorphism of the continuous character.
  change (TauCeti.normCpowCharacter ℂ (t : ℂ) a : ℂ) = _
  rw [TauCeti.coe_normCpowCharacter_apply, Complex.ofReal_cpow (norm_nonneg _)]

@[simp]
theorem dilation_snd (t : ℝ) : (dilation t).2.toAdd = 0 := (rfl)

@[simp]
theorem translation_fst (t : ℝ) (a : ℂˣ) : ((translation t).1 a : ℂ) = 1 := (rfl)

@[simp]
theorem translation_snd (t : ℝ) : (translation t).2.toAdd = (t : ℂ) := (rfl)

theorem isRealPoint_dilation (t : ℝ) : IsRealPoint (dilation t) := by
  constructor <;> simp

theorem isRealPoint_translation (t : ℝ) : IsRealPoint (translation t) := by
  constructor <;> simp

@[simp]
theorem dilation_zero : dilation 0 = 1 := by
  refine Prod.ext (MonoidHom.ext fun a ↦ Units.ext ?_) (Multiplicative.toAdd.injective ?_)
  · simp
  · simp

@[simp]
theorem translation_zero : translation 0 = 1 := by
  refine Prod.ext (MonoidHom.ext fun a ↦ Units.ext ?_) (Multiplicative.toAdd.injective ?_)
  · simp
  · simp

theorem dilation_add (s t : ℝ) : dilation (s + t) = dilation s * dilation t := by
  refine Prod.ext (MonoidHom.ext fun a ↦ Units.ext ?_) (Multiplicative.toAdd.injective ?_)
  · simp [Real.rpow_add (norm_pos_iff.mpr a.ne_zero)]
  · simp

theorem translation_add (s t : ℝ) : translation (s + t) = translation s * translation t := by
  refine Prod.ext (MonoidHom.ext fun a ↦ Units.ext ?_) (Multiplicative.toAdd.injective ?_)
  · simp
  · simp

/-- The remaining factor of the generator has unit modulus and no
additive part. -/
def phase : Point := (TauCeti.complexAngularCharacter.toMonoidHom, 1)

@[simp] theorem coe_phase_fst_apply (a : ℂˣ) :
    (phase.1 a : ℂ) = a / (‖(a : ℂ)‖ : ℂ) :=
  TauCeti.coe_complexAngularCharacter_apply a

@[simp] theorem phase_snd : phase.2.toAdd = 0 := (rfl)

/-- The generator is the product of the phase and the time-one dilation and translation. -/
theorem phase_mul_dilation_one_mul_translation_one :
    phase * (dilation 1 * translation 1) = generator := by
  refine Prod.ext (MonoidHom.ext fun a ↦ Units.ext ?_) (Multiplicative.toAdd.injective ?_)
  · simp only [Prod.fst_mul, MonoidHom.mul_apply, Units.val_mul, dilation_fst, translation_fst,
      Real.rpow_one, mul_one, coe_phase_fst_apply, generator_fst, MonoidHom.id_apply]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr a.ne_zero).ne')
  · simp

/-- Every value of the phase character has norm one. -/
theorem norm_phase_fst_apply (a : ℂˣ) : ‖(phase.1 a : ℂ)‖ = 1 := by
  rw [coe_phase_fst_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr a.ne_zero).ne']

/-- A regular function is continuous along a path with continuous coordinates. -/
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

end TauCeti.ExponentialPolynomial

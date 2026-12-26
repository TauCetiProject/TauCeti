/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Clearing explicit cusp poles with the discriminant

At a cusp of positive natural width `w`, the discriminant has Laurent order exactly `w` and
leading coefficient one.  Consequently an explicit pole bound `p ≤ m * w` is enough to show
that multiplication by `Δ ^ m` removes the principal part.  Applying this at every cusp gives a
modular form for the fixed exponent `m`, rather than merely for an unspecified sufficiently large
exponent.
-/

public noncomputable section

open Function UpperHalfPlane Filter Topology
open ModularForm CongruenceSubgroup
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

/-- At natural width `w`, if the Laurent order of `f` is at least `-p` and
`p ≤ m * w`, then the Laurent expansion of `f * Δ ^ m` has nonnegative order. -/
theorem orderTop_laurentQExpansion_mul_discriminant_pow_nonneg
    {f : ℍ → ℂ} (w p m : ℕ)
    (hfmer : MeromorphicAt (cuspFunction (w : ℝ) f) 0)
    (hpole : ((-(p : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w : ℝ) f).orderTop)
    (hclear : p ≤ m * w) :
    0 ≤ (UpperHalfPlane.laurentQExpansion (w : ℝ)
      (f * discriminant ^ m)).orderTop := by
  have hfmer' : MeromorphicAt (cuspFunction w (UpperHalfPlane.exponentGauge w 0 f)) 0 := by
    simpa only [UpperHalfPlane.exponentGauge_zero_exponent] using hfmer
  have hbound : ((-(m * w : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion w (UpperHalfPlane.exponentGauge w 0 f)).orderTop := by
    rw [UpperHalfPlane.exponentGauge_zero_exponent]
    have hclear' : (p : ℤ) ≤ (m : ℤ) * (w : ℤ) := by exact_mod_cast hclear
    exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg hclear')) hpole
  have han :=
    (ModularForm.analyticAt_cuspFunction_exponentGauge_discriminant_pow_mul_iff m hfmer').mpr hbound
  rw [UpperHalfPlane.exponentGauge_zero_exponent, mul_comm] at han
  exact (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
    han.meromorphicAt).mp han

/-- The explicit local pole inequality makes the discriminant-cleared function bounded at the
cusp.  This statement includes the case `f = 0`, whose Laurent order is `⊤`. -/
theorem isBoundedAtImInfty_mul_discriminant_pow_of_cuspPoleBound
    {f : ℍ → ℂ} (w p m : ℕ) (hw : 0 < w)
    (hfper : Periodic (f ∘ ofComplex) (w : ℝ))
    (hfmer : MeromorphicAt (cuspFunction (w : ℝ) f) 0)
    (hpole : ((-(p : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w : ℝ) f).orderTop)
    (hclear : p ≤ m * w) :
    IsBoundedAtImInfty (f * discriminant ^ m) := by
  have hnonneg := orderTop_laurentQExpansion_mul_discriminant_pow_nonneg
    w p m hfmer hpole hclear
  have hΔper : Periodic (discriminant ∘ ofComplex) (w : ℝ) :=
    ModularForm.periodic_natCast_discriminant_comp_ofComplex w
  have hΔpowper : Periodic (((discriminant ^ m : ℍ → ℂ) ∘ ofComplex)) (w : ℝ) := by
    intro z
    exact congrArg (· ^ m) (hΔper z)
  have hprodper : Periodic (((f * discriminant ^ m) : ℍ → ℂ) ∘ ofComplex) (w : ℝ) := by
    intro z
    exact congrArg₂ (· * ·) (hfper z) (hΔpowper z)
  have hprodmer : MeromorphicAt (cuspFunction (w : ℝ) (f * discriminant ^ m)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_mul hfmer
      (ModularForm.meromorphicAt_cuspFunction_discriminant_pow m)
  have ht := UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero
    (by exact_mod_cast hw) hprodper hprodmer hnonneg
  exact Tendsto.isBigO_one ℝ ht

/-- If every translate `f ∣[k] g` has positive natural period `w g`, a meromorphic cusp germ,
and a pole of order at most `p g ≤ m * w g`, then
`(f * discriminant ^ m) ∣[k + 12 * m] g` is bounded at `i∞` for every `g : SL(2, ℤ)`. -/
theorem forall_isBoundedAtImInfty_slash_mul_discriminant_pow_of_cuspPoleBounds
    {k : ℤ} {f : ℍ → ℂ} (m : ℕ) (w p : SL(2, ℤ) → ℕ)
    (hw : ∀ g, 0 < w g)
    (hperiodic : ∀ g, Periodic (((f ∣[k] g) : ℍ → ℂ) ∘ ofComplex) (w g : ℝ))
    (hmeromorphic : ∀ g, MeromorphicAt (cuspFunction (w g : ℝ) (f ∣[k] g)) 0)
    (hpole : ∀ g, ((-(p g : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w g : ℝ) (f ∣[k] g)).orderTop)
    (hclear : ∀ g, p g ≤ m * w g) :
    ∀ g : SL(2, ℤ), IsBoundedAtImInfty
      ((((f * discriminant ^ m) : ℍ → ℂ) ∣[k + 12 * (m : ℤ)] g)) := by
  have hΔm := isWeakForm_discriminant.pow m
  have hweight : k + 12 * (m : ℤ) = k + (m : ℤ) * 12 := by ring
  intro g
  rw [hweight, mul_slash_SL2, hΔm.slash_eq g (Subgroup.mem_top g)]
  exact isBoundedAtImInfty_mul_discriminant_pow_of_cuspPoleBound
    (w g) (p g) m (hw g) (hperiodic g) (hmeromorphic g) (hpole g) (hclear g)

/-- Let `f` be a weak form of weight `k` on a finite-index subgroup `Γ`. If every translate
`f ∣[k] g` has positive natural period `w g` and a pole of order at most
`p g ≤ m * w g`, then `f * discriminant ^ m` is the function of a modular form of weight
`k + 12 * m` on `Γ`. The resulting weight may be negative. -/
theorem IsWeakForm.exists_modularForm_coe_eq_mul_discriminant_pow_of_cuspPoleBounds
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ k f) (m : ℕ) (w p : SL(2, ℤ) → ℕ)
    (hw : ∀ g, 0 < w g)
    (hperiodic : ∀ g, Periodic (((f ∣[k] g) : ℍ → ℂ) ∘ ofComplex) (w g : ℝ))
    (hpole : ∀ g, ((-(p g : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w g : ℝ) (f ∣[k] g)).orderTop)
    (hclear : ∀ g, p g ≤ m * w g) :
    ∃ F : ModularForm Γ (k + 12 * m), ⇑F = f * discriminant ^ m := by
  have hΔm := isWeakForm_discriminant.pow m
  have hprod : IsWeakForm Γ (k + 12 * m) (f * discriminant ^ m) := by
    convert hf.mul (hΔm.mono (le_top : Γ ≤ ⊤)) using 1
    ring
  have hmeromorphic : ∀ g, MeromorphicAt
      (cuspFunction (w g : ℝ) (f ∣[k] g)) 0 := by
    intro g
    exact (hf.slash g).meromorphicAt_cuspFunction (hperiodic g)
  exact exists_modularForm_coe_eq_iff.mpr ⟨hprod,
    forall_isBoundedAtImInfty_slash_mul_discriminant_pow_of_cuspPoleBounds
      m w p hw hperiodic hmeromorphic hpole hclear⟩

end TauCeti

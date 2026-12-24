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

At a cusp of positive integral width `w`, the discriminant has Laurent order exactly `w` and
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

/-- An explicit pole bound `p ≤ m * w` makes `f * Δ ^ m` holomorphic at a cusp of width `w`. -/
theorem orderTop_laurentQExpansion_mul_discriminant_pow_nonneg
    {f : ℍ → ℂ} (w p m : ℕ)
    (hfmer : MeromorphicAt (cuspFunction (w : ℝ) f) 0)
    (hpole : ((-(p : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w : ℝ) f).orderTop)
    (hclear : p ≤ m * w) :
    0 ≤ (UpperHalfPlane.laurentQExpansion (w : ℝ)
      (f * discriminant ^ m)).orderTop := by
  rcases eq_or_ne w 0 with rfl | hw
  · have han : AnalyticAt ℂ
        (cuspFunction ((0 : ℕ) : ℝ) (f * discriminant ^ m)) 0 :=
      analyticAt_const.congr
        (UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos (by norm_num) _).symm
    exact (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      han.meromorphicAt).mp han
  let A := UpperHalfPlane.laurentQExpansion (w : ℝ) f
  have : NeZero w := ⟨hw⟩
  have hΔmer : MeromorphicAt (cuspFunction (w : ℝ) discriminant) 0 :=
    (ModularForm.analyticAt_cuspFunction_natCast_discriminant w).meromorphicAt
  have hseries : UpperHalfPlane.laurentQExpansion (w : ℝ) (f * discriminant ^ m) =
      A * UpperHalfPlane.laurentQExpansion (w : ℝ) (discriminant ^ m) := by
    dsimp [A]
    rw [UpperHalfPlane.laurentQExpansion_mul hfmer
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔmer m)]
  rw [hseries, HahnSeries.orderTop_mul,
    ModularForm.orderTop_laurentQExpansion_discriminant_pow]
  cases hA : A.orderTop using WithTop.recTopCoe with
  | top => simp
  | coe a =>
      rw [hA] at hpole
      norm_cast at hpole
      have hclear' : (p : ℤ) ≤ ((m * w : ℕ) : ℤ) := by exact_mod_cast hclear
      have hnonneg : (0 : ℤ) ≤ a + (m : ℤ) * (w : ℤ) := by
        calc
          0 ≤ a + (p : ℤ) := by omega
          _ ≤ a + ((m * w : ℕ) : ℤ) := by
            simpa [add_comm] using add_le_add_left hclear' a
          _ = a + (m : ℤ) * (w : ℤ) := by norm_num
      rw [← WithTop.coe_natCast m, ← WithTop.coe_natCast w, ← WithTop.coe_mul,
        ← WithTop.coe_add]
      exact WithTop.coe_nonneg.mpr hnonneg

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
  have hΔmer : MeromorphicAt (cuspFunction (w : ℝ) discriminant) 0 :=
    (ModularForm.analyticAt_cuspFunction_natCast_discriminant w).meromorphicAt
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
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔmer m)
  have ht := UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero
    (by exact_mod_cast hw) hprodper hprodmer hnonneg
  exact Tendsto.isBigO_one ℝ ht

/-- If every translate `f ∣[k] g` has positive integral period `w g`, a meromorphic cusp germ,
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
`f ∣[k] g` has positive integral period `w g` and a pole of order at most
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

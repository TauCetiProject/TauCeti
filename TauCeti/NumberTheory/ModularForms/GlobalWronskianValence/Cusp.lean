/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.GlobalWronskianValence.Character
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Growth
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet

/-!
# Cusp growth of the actual modular Wronskian

This file transports the exponential bounds on the original component functions through the
actual changing-weight Serre jets and their determinant.  In particular, the cusp bound used
later is derived from the original functions rather than imposed on the Wronskian.

The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/

public noncomputable section

open Asymptotics Filter Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti.GlobalWronskianValence

/-- The determinant of the actual Serre jets has finite exponential growth.  Its rate is
constructed from the supplied component rates; no growth condition on the determinant is an
extra hypothesis.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem exists_isBigO_modularWronskian_exp {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    ∃ D : ℝ, 0 ≤ D ∧ modularWronskian k F =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (D * z.im) := by
  classical
  let Cplus : Fin r → ℝ := fun i => max (C i) 0
  have hCplus (i : Fin r) : 0 ≤ Cplus i := by
    exact le_max_right _ _
  have hgrowthplus (i : Fin r) : F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (Cplus i * z.im) :=
    TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left _ _) (hgrowth i)
  let rate : Equiv.Perm (Fin r) → ℝ := fun σ =>
    ∑ i : Fin r, (2 : ℝ) ^ i.val * Cplus (σ i)
  let D : ℝ := ∑ σ : Equiv.Perm (Fin r), rate σ
  have hrate (σ : Equiv.Perm (Fin r)) : 0 ≤ rate σ := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hCplus (σ i))
  have hD : 0 ≤ D := Finset.sum_nonneg fun σ _ => hrate σ
  refine ⟨D, hD, ?_⟩
  let T : Equiv.Perm (Fin r) → ℍ → ℂ := fun σ z =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, serreIter k i.val (F (σ i)) z
  have hterm (σ : Equiv.Perm (Fin r)) :
      T σ =O[UpperHalfPlane.atImInfty] fun z => Real.exp (D * z.im) := by
    have hp : (fun z => ∏ i : Fin r, serreIter k i.val (F (σ i)) z) =O[
        UpperHalfPlane.atImInfty] fun z => Real.exp (rate σ * z.im) := by
      simpa only [rate, ← Real.exp_sum, ← Finset.sum_mul, Finset.prod_apply] using
        Asymptotics.IsBigO.finsetProd
          (fun (i : Fin r) (_ : i ∈ Finset.univ) =>
            serreIter_isBigO_exp k i.val (hF (σ i))
              (hCplus (σ i)) (hgrowthplus (σ i)))
    have hσ : T σ =O[UpperHalfPlane.atImInfty]
        fun z => Real.exp (rate σ * z.im) := by
      simpa [T] using hp.const_mul_left (((Equiv.Perm.sign σ : ℤ) : ℂ))
    have hle : rate σ ≤ D := by
      exact Finset.single_le_sum (fun τ _ => hrate τ) (Finset.mem_univ σ)
    exact TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le hle hσ
  have hsum := Asymptotics.IsBigO.fun_sum (s := Finset.univ) (fun σ _ => hterm σ)
  apply hsum.congr_left
  intro z
  simp [modularWronskian_apply, T, Matrix.det_apply']

/-- The character-killing twelfth power retains finite exponential growth, still derived solely
from the original component bounds.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem exists_isBigO_modularWronskian_pow_twelve_exp {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    ∃ D : ℝ, 0 ≤ D ∧ (fun z => modularWronskian k F z ^ 12) =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (D * z.im) := by
  obtain ⟨D, hD, hW⟩ := exists_isBigO_modularWronskian_exp k F hF C hgrowth
  refine ⟨12 * D, mul_nonneg (by norm_num) hD, ?_⟩
  have hpow := hW.pow 12
  simpa only [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc] using hpow

/-- The twelfth power of the actual Wronskian is a scalar weak form.  Its slash invariance comes
from the native abelianization bound on the determinant character, and its cusp growth comes from
the original component functions.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem isWeakForm_modularWronskian_pow_twelve {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (12 * totalWeight r k)
      (fun z => modularWronskian k F z ^ 12) := by
  obtain ⟨D, _, hW⟩ := exists_isBigO_modularWronskian_pow_twelve_exp k F hF C hgrowth
  rw [← Pi.pow_def]
  refine
    { mdifferentiable := (mdifferentiable_modularWronskian hF k).pow 12
      slash_eq := fun γ _ => ?_
      exists_isBigO_exp := fun γ => ⟨D, ?_⟩ }
  · exact wronskian_pow_twelve_slash k ρ F hF hρ γ
  · rw [wronskian_pow_twelve_slash k ρ F hF hρ γ]
    rw [← Pi.pow_def] at hW
    exact hW

/-- The actual scalar twelfth power has a meromorphic germ at the width-one cusp.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem meromorphicAt_wronskian_pow_twelve_cusp {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    MeromorphicAt
      (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0 := by
  have h := IsWeakForm.meromorphicAt_cuspFunction_slash
    (isWeakForm_modularWronskian_pow_twelve k ρ F hF hρ C hgrowth) 1
  simpa only [Subgroup.strictLevel_top, Nat.cast_one, SlashAction.slash_one] using h

/-- The actual Wronskian, before taking its twelfth power, has a meromorphic germ in its
native period-twelve parameter.  Both the period and the growth bound are derived.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem meromorphicAt_wronskian_cusp_twelve {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    MeromorphicAt (cuspFunction 12 (modularWronskian k F)) 0 := by
  obtain ⟨D, _, hW⟩ := exists_isBigO_modularWronskian_exp k F hF C hgrowth
  exact UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp (by norm_num)
    (periodic_modularWronskian_comp_ofComplex k ρ F hF hρ)
    (.of_forall fun z => mdifferentiable_modularWronskian hF k z) hW

/-- Finite-part order of the width-one cusp function of `W¹²`. The native meromorphic order is
zero for nonmeromorphic germs and `⊤` for the identically-zero germ; `untop₀` sends `⊤` to zero.
Covariance and component growth establish the meromorphic periodic interpretation, and linear
independence excludes the identically-zero case in the divisor identities. -/
def wronskianCuspOrder {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) : ℤ :=
  (meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0).untop₀

/-- The supported cross-module expansion of the actual Wronskian cusp order. -/
theorem wronskianCuspOrder_eq {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) :
    wronskianCuspOrder k F =
      (meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0).untop₀ := by
  unfold wronskianCuspOrder
  rfl

/-- Finite-part order of the width-twelve cusp function of `W`. Nonmeromorphic and
identically-zero germs yield zero by the native meromorphic-order and `untop₀` conventions.
Covariance derives period twelve; component growth supplies cusp meromorphy. -/
def wronskianCuspOrderTwelve {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) : ℤ :=
  (meromorphicOrderAt (cuspFunction 12 (modularWronskian k F)) 0).untop₀

private theorem periodic_modularWronskian_pow_twelve_comp_ofComplex {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.Periodic (((modularWronskian k F) ^ 12) ∘ ofComplex) 1 := by
  simpa using TauCeti.periodic_slash_comp_ofComplex
    (Γ := (⊤ : Subgroup SL(2, ℤ)))
    (fun γ _ => wronskian_pow_twelve_slash k ρ F hF hρ γ) 1

/-- Passing from the width-one parameter for `W¹²` to the native width-twelve parameter for
`W` preserves the meromorphic order in `WithTop ℤ`, including `⊤` for an identically
zero Wronskian. -/
theorem meromorphicOrderAt_wronskian_cusp_twelve {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    meromorphicOrderAt (cuspFunction 12 (modularWronskian k F)) 0 =
      meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0 := by
  have heq : (modularWronskian k F) ^ 12 = fun z => modularWronskian k F z ^ 12 :=
    Pi.pow_def _ _
  have hW12 := meromorphicAt_wronskian_pow_twelve_cusp k ρ F hF hρ C hgrowth
  rw [← heq] at hW12
  have hord := UpperHalfPlane.meromorphicOrderAt_cuspFunction_pnat_mul_eq_pow
    (h := 1) (12 : ℕ+) (modularWronskian k F)
    (by simpa using meromorphicAt_wronskian_cusp_twelve k ρ F hF hρ C hgrowth)
    hW12
    (periodic_modularWronskian_pow_twelve_comp_ofComplex k ρ F hF hρ)
  simpa [Pi.pow_def] using hord

/-- The defining finite-part convention for the width-twelve Wronskian cusp order. -/
theorem wronskianCuspOrderTwelve_def {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) :
    wronskianCuspOrderTwelve k F =
      (meromorphicOrderAt (cuspFunction 12 (modularWronskian k F)) 0).untop₀ :=
  wronskianCuspOrderTwelve.eq_def k F

/-- The native width-twelve order of `W` is the integer used in the normalized cusp mass.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskianCuspOrderTwelve_eq {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    wronskianCuspOrderTwelve k F = wronskianCuspOrder k F := by
  unfold wronskianCuspOrderTwelve wronskianCuspOrder
  rw [meromorphicOrderAt_wronskian_cusp_twelve k ρ F hF hρ C hgrowth]

/-- One twelfth of the finite-part width-one order of `W¹²`. Nonmeromorphic and identically-zero
germs yield zero by the order conventions. Covariance and component growth identify this with
the width-twelve cusp contribution of `W`. -/
def wronskianCuspMass {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) : ℚ :=
  (wronskianCuspOrder k F : ℚ) / 12

/-- The supported cross-module expansion of the normalized actual Wronskian cusp mass. -/
theorem wronskianCuspMass_eq {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) :
    wronskianCuspMass k F = (wronskianCuspOrder k F : ℚ) / 12 := by
  unfold wronskianCuspMass
  rfl

/-- The normalized cusp mass is one twelfth of the order in the Wronskian's native
period-twelve parameter.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/
theorem wronskianCuspMass_eq_orderTwelve_div {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    wronskianCuspMass k F = (wronskianCuspOrderTwelve k F : ℚ) / 12 := by
  rw [wronskianCuspMass, wronskianCuspOrderTwelve_eq k ρ F hF hρ C hgrowth]

/-- The normalized cusp contribution is independent of an invertible constant change of the
ordered component family. -/
theorem wronskianCuspMass_linear_change {r : ℕ} (k : ℤ)
    (A : GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) :
    wronskianCuspMass k
        (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) =
      wronskianCuspMass k F := by
  let c : ℂ := Matrix.det (A : Matrix (Fin r) (Fin r) ℂ) ^ 12
  have hc : c ≠ 0 := pow_ne_zero 12 (Matrix.GeneralLinearGroup.det_ne_zero A)
  have hfun :
      (fun z => modularWronskian k
          (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) z ^ 12) =
        fun z => c * modularWronskian k F z ^ 12 := by
    funext z
    rw [congrFun (modularWronskian_sum_mul hF (A : Matrix (Fin r) (Fin r) ℂ) k) z, mul_pow]
  have heq :
      cuspFunction 1 (fun z => modularWronskian k
          (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) z ^ 12) =ᶠ[
        𝓝[≠] 0] fun q => c * cuspFunction 1 (fun z => modularWronskian k F z ^ 12) q := by
    rw [hfun]
    exact UpperHalfPlane.cuspFunction_map_eventuallyEq (c * ·)
      (fun z => modularWronskian k F z ^ 12)
  unfold wronskianCuspMass wronskianCuspOrder
  rw [meromorphicOrderAt_congr heq]
  -- Pi.smul_def and smul_eq_mul identify this constant multiplication with function smul.
  change ((meromorphicOrderAt
      (c • cuspFunction 1 (fun z => modularWronskian k F z ^ 12)) 0).untop₀ : ℚ) / 12 = _
  rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc]

/-- The scalar twelfth power remains nonzero when the original analytic component family is
linearly independent. -/
theorem wronskian_pow_twelve_ne_zero {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) :
    (fun z => modularWronskian k F z ^ 12) ≠ 0 := by
  simpa only [Pi.pow_def] using pow_ne_zero 12 (modularWronskian_ne_zero hF hli k)

/-- Every sufficiently large discriminant power makes `W¹²Δᵐ` a native modular form. -/
theorem eventually_exists_wronskian_clearing {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    ∀ᶠ m : ℕ in atTop, ∃ G : ModularForm (⊤ : Subgroup SL(2, ℤ))
        (12 * totalWeight r k + 12 * m),
      ⇑G = (fun z => modularWronskian k F z ^ 12) * ModularForm.discriminant ^ m :=
  IsWeakForm.eventually_exists_modularForm_coe_eq_mul_discriminant_pow
    (isWeakForm_modularWronskian_pow_twelve k ρ F hF hρ C hgrowth)

/-- A native modular form equal to `W¹²Δᵐ`. These data require no component-growth premise;
that premise is used by the existence theorem to supply sufficiently large clearing exponents. -/
structure WronskianClearingData {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) (m : ℕ) where
  /-- The native modular form representing `W¹²Δᵐ`. -/
  form : ModularForm 𝒮ℒ (12 * totalWeight r k + 12 * m)
  /-- Its equality with the actual determinant construction. -/
  coe_form : ⇑form = (fun z => modularWronskian k F z ^ 12) * ModularForm.discriminant ^ m

/-- Clearing data exist for every sufficiently large exponent. -/
theorem eventually_nonempty_wronskianClearingData {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    ∀ᶠ m : ℕ in atTop, Nonempty (WronskianClearingData k F m) := by
  filter_upwards [eventually_exists_wronskian_clearing k ρ F hF hρ C hgrowth]
    with m hm
  rw [Subgroup.map_top] at hm
  obtain ⟨G, hG⟩ := hm
  exact ⟨⟨G, hG⟩⟩

/-- A clearing form is nonzero exactly when the common Wronskian power is nonzero. -/
theorem WronskianClearingData.form_ne_zero_iff {r : ℕ} {k : ℤ} {F : Fin r → ℍ → ℂ}
    {m : ℕ} (d : WronskianClearingData k F m) :
    (⇑d.form : ℍ → ℂ) ≠ 0 ↔ (fun z => modularWronskian k F z ^ 12) ≠ 0 := by
  rw [d.coe_form]
  constructor
  · intro hd hW
    apply hd
    rw [hW, zero_mul]
  · intro hW hprod
    apply hW
    funext z
    have hz := congrFun hprod z
    simp only [Pi.mul_apply, Pi.pow_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_right
      (pow_ne_zero m (ModularForm.discriminant_ne_zero z))

/-- A clearing form is nonzero when the analytic component family is linearly independent. -/
theorem WronskianClearingData.form_ne_zero {r : ℕ} {k : ℤ} {F : Fin r → ℍ → ℂ}
    {m : ℕ} (d : WronskianClearingData k F m)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) : (⇑d.form : ℍ → ℂ) ≠ 0 :=
  d.form_ne_zero_iff.mpr (wronskian_pow_twelve_ne_zero k F hF hli)

/-- Clearing data alone make the width-one Wronskian-power cusp germ meromorphic. -/
theorem WronskianClearingData.meromorphicAt_cuspFunction {r : ℕ} {k : ℤ}
    {F : Fin r → ℍ → ℂ} {m : ℕ} (d : WronskianClearingData k F m) :
    MeromorphicAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0 := by
  have hw : IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (12 * totalWeight r k)
      (fun z => modularWronskian k F z ^ 12) := by
    apply isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mpr
    rw [Subgroup.map_top]
    exact ⟨m, d.form, d.coe_form⟩
  simpa only [Subgroup.strictLevel_top, Nat.cast_one, SlashAction.slash_one] using
    hw.meromorphicAt_cuspFunction_slash 1

/-- At the width-one cusp, clearing by `Δᵐ` adds `m` to the `WithTop ℤ` meromorphic
order of `W¹²`. This identity includes the zero germ, whose order is `⊤`, and uses no
component-growth, covariance, or nonvanishing hypothesis. -/
theorem WronskianClearingData.meromorphicOrderAt_cuspFunction {r : ℕ} {k : ℤ}
    {F : Fin r → ℍ → ℂ} {m : ℕ} (d : WronskianClearingData k F m) :
    meromorphicOrderAt (cuspFunction 1 (⇑d.form : ℍ → ℂ)) 0 =
      m + meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0 := by
  have hΔ : MeromorphicAt (cuspFunction 1 ModularForm.discriminant) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL).meromorphicAt
  have hΔpow := UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔ m
  have hW := d.meromorphicAt_cuspFunction
  have heq :
      cuspFunction 1 (⇑d.form : ℍ → ℂ) =ᶠ[𝓝[≠] 0]
        cuspFunction 1 (fun z => modularWronskian k F z ^ 12) *
          cuspFunction 1 (ModularForm.discriminant ^ m) := by
    rw [d.coe_form]
    exact UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· * ·)
      (fun z => modularWronskian k F z ^ 12) (ModularForm.discriminant ^ m)
  have hΔpowOrder :
      meromorphicOrderAt (cuspFunction 1 (ModularForm.discriminant ^ m)) 0 = m := by
    rw [← UpperHalfPlane.orderTop_laurentQExpansion hΔpow]
    simpa using ModularForm.orderTop_laurentQExpansion_discriminant_pow (N := 1) m
  rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hW hΔpow, hΔpowOrder]
  exact add_comm _ _

/-- Integer form of the exact clearing relation.  In particular, subtracting the clearing
exponent recovers the actual cusp order and is therefore independent of the chosen `m`.
The clearing data supplies cusp meromorphy without component-growth or covariance hypotheses.
Finite-part subtraction uses only nonvanishing of the clearing form. -/
theorem WronskianClearingData.cuspOrder_sub_exponent {r : ℕ} {k : ℤ}
    {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hd : (⇑d.form : ℍ → ℂ) ≠ 0) :
    (meromorphicOrderAt (cuspFunction 1 (⇑d.form : ℍ → ℂ)) 0).untop₀ - m =
      wronskianCuspOrder k F := by
  have hdan : AnalyticAt ℂ (cuspFunction 1 (⇑d.form : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero d.form one_pos
      (by simpa only [Subgroup.map_top] using one_mem_strictPeriods_SL)
  have hdtop :
      meromorphicOrderAt (cuspFunction 1 (⇑d.form : ℍ → ℂ)) 0 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hdan.meromorphicAt).mpr
      (ModularForm.cuspFunction_eventually_ne_zero one_pos
        (by simpa only [Subgroup.map_top] using one_mem_strictPeriods_SL)
        hd)
  have hord := d.meromorphicOrderAt_cuspFunction
  have hWtop :
      meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0 ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hord
    exact hdtop hord
  have hu := congrArg WithTop.untop₀ hord
  have hmTop : (m : WithTop ℤ) ≠ ⊤ := by simp
  rw [WithTop.untop₀_add hmTop hWtop] at hu
  simp only [WithTop.untop₀_natCast] at hu
  unfold wronskianCuspOrder
  omega

/-- Native `q`-expansion form of the clearing relation:
`ord∞(Gₘ) - m = ord₀(W¹²)`.
The clearing data supplies cusp meromorphy without component-growth or covariance hypotheses.
Finite-part subtraction uses only nonvanishing of the clearing form. -/
theorem WronskianClearingData.qExpansionOrderAtCusp_sub_exponent {r : ℕ} {k : ℤ}
    {F : Fin r → ℍ → ℂ} {m : ℕ}
    (d : WronskianClearingData k F m)
    (hd : (⇑d.form : ℍ → ℂ) ≠ 0) :
    qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) - m = wronskianCuspOrder k F := by
  rw [qExpansionOrderAtCusp_eq_meromorphicOrderAt_untop₀
    (ModularFormClass.analyticAt_cuspFunction_zero d.form one_pos
      (by simpa only [Subgroup.map_top] using one_mem_strictPeriods_SL))]
  exact d.cuspOrder_sub_exponent hd

/-- The cusp order recovered from a clearing form is independent of the chosen clearing
exponent and of the corresponding native modular form.
The clearing data supplies cusp meromorphy without component-growth or covariance hypotheses.
Finite-part subtraction uses only nonvanishing of the clearing form. -/
theorem WronskianClearingData.qExpansionOrderAtCusp_sub_exponent_eq {r : ℕ} {k : ℤ}
    {F : Fin r → ℍ → ℂ} {m n : ℕ}
    (d : WronskianClearingData k F m) (e : WronskianClearingData k F n)
    (hd : (⇑d.form : ℍ → ℂ) ≠ 0) :
    qExpansionOrderAtCusp 1 (⇑d.form : ℍ → ℂ) - m =
      qExpansionOrderAtCusp 1 (⇑e.form : ℍ → ℂ) - n := by
  have he := e.form_ne_zero_iff.mpr (d.form_ne_zero_iff.mp hd)
  rw [d.qExpansionOrderAtCusp_sub_exponent hd,
    e.qExpansionOrderAtCusp_sub_exponent he]

/-- Under the explicit totalized-order convention, the empty determinant has zero cusp mass. -/
@[simp] theorem rankZero_cuspMass (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    wronskianCuspMass k F = 0 := by
  rw [wronskianCuspMass_eq]
  rw [wronskianCuspOrder_eq]
  rw [modularWronskian_fin_zero]
  simp [meromorphicOrderAt_const]

/-- An analytic rank-one family with cusp order zero has zero normalized cusp mass. -/
theorem rankOne_cuspMass_eq_zero (k : ℤ) (f : ℍ → ℂ)
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (horder : qExpansionOrderAtCusp 1 f = 0) :
    wronskianCuspMass k (fun _ : Fin 1 => f) = 0 := by
  have hpow : AnalyticAt ℂ (cuspFunction 1 (f ^ 12)) 0 := by
    rw [UpperHalfPlane.cuspFunction_pow hf.continuousAt]
    exact hf.pow 12
  rw [wronskianCuspMass_eq, wronskianCuspOrder_eq, modularWronskian_fin_one]
  rw [← Pi.pow_def f 12]
  rw [← qExpansionOrderAtCusp_eq_meromorphicOrderAt_untop₀ hpow,
    qExpansionOrderAtCusp_pow 12 hf, horder]
  norm_num

end TauCeti.GlobalWronskianValence

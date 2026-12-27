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
# Cusp order and mass of the modular Wronskian

The Serre derivatives and their determinant inherit exponential bounds from the components.
The twelfth power is a scalar weak form (`isWeakForm_modularWronskian_pow_twelve`).

* `wronskianCuspOrder` is the finite order of the twelfth power at width one.
* `wronskianCuspOrderTwelve` is the finite order of the Wronskian at width twelve.
  These orders agree, and `wronskianCuspMass` divides their common value by twelve.
* `WronskianClearingData` records a modular form obtained by multiplying the twelfth power by a
  power of the discriminant. The clearing form and cusp mass enter the valence identity in
  `GlobalWronskianValence.Divisor`.

The cusp results use an exponential bound on the Wronskian itself, uniform over all real
parts at `atImInfty`. Component bounds imply this bound by summing their rates. -/

public noncomputable section

open Asymptotics Filter Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti.GlobalWronskianValence

/-- Raising the Wronskian to the twelfth power multiplies its exponential rate by twelve. -/
theorem isBigO_modularWronskian_pow_twelve_exp {r : ℕ} {k : ℂ} {F : Fin r → ℍ → ℂ}
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    (fun z => modularWronskian k F z ^ 12) =O[atImInfty]
      fun z => Real.exp ((12 * C) * z.im) := by
  simpa only [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc] using hW.pow 12

/-- For a holomorphic level-one covariant family whose Wronskian is exponentially bounded, the
twelfth power of the Wronskian is a scalar weak form of twelve times the Wronskian weight. -/
theorem isWeakForm_modularWronskian_pow_twelve {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (12 * modularWronskianWeight r k)
      (fun z => modularWronskian k F z ^ 12) := by
  have hW12 := isBigO_modularWronskian_pow_twelve_exp hW
  have hslash (γ : SL(2, ℤ)) :=
    wronskian_pow_twelve_slash k ρ F hF γ (fun i ↦ by
      simpa only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] using hρ γ i)
  rw [← Pi.pow_def]
  refine
    { mdifferentiable := (mdifferentiable_modularWronskian hF k).pow 12
      slash_eq := fun γ _ => hslash γ
      exists_isBigO_exp := fun γ => ⟨12 * C, ?_⟩ }
  rw [hslash γ]
  simpa only [Pi.pow_def] using hW12

/-- The actual scalar twelfth power has a meromorphic germ at the width-one cusp. -/
theorem meromorphicAt_wronskian_pow_twelve_cusp {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    MeromorphicAt
      (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0 := by
  have h := IsWeakForm.meromorphicAt_cuspFunction_slash
    (isWeakForm_modularWronskian_pow_twelve k ρ F hF hρ hW) 1
  simpa only [Subgroup.strictLevel_top, Nat.cast_one, SlashAction.slash_one] using h

/-- For a holomorphic level-one covariant family whose Wronskian is exponentially bounded, the
Wronskian is meromorphic at the cusp in the width-twelve coordinate. -/
theorem meromorphicAt_wronskian_cusp_twelve {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ i, F i ∣[k] (ModularGroup.T ^ (12 : ℤ)) =
      ∑ j, (ρ (ModularGroup.T ^ (12 : ℤ)) : Matrix (Fin r) (Fin r) ℂ) i j • F j)
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    MeromorphicAt (cuspFunction 12 (modularWronskian k F)) 0 := by
  exact UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp (by norm_num)
    (periodic_modularWronskian_comp_ofComplex k ρ F hF hρ)
    (.of_forall fun z => mdifferentiable_modularWronskian hF k z) hW

/-- Finite-part order of the width-one cusp function of `W¹²`. The native meromorphic order is
zero for nonmeromorphic germs and `⊤` for the identically-zero germ; `untop₀` sends `⊤` to zero.
Covariance and Wronskian growth establish the meromorphic periodic interpretation, and linear
independence excludes the identically-zero case in the divisor identities. -/
def wronskianCuspOrder {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ) : ℤ :=
  (meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0).untop₀

/-- The supported cross-module expansion of the actual Wronskian cusp order. -/
theorem wronskianCuspOrder_def {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ) :
    wronskianCuspOrder k F =
      (meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0).untop₀ := by
  unfold wronskianCuspOrder
  rfl

/-- Finite-part order of the width-twelve cusp function of `W`. Nonmeromorphic and
identically-zero germs yield zero by the native meromorphic-order and `untop₀` conventions.
Translation covariance yields period twelve and Wronskian growth supplies cusp meromorphy. -/
def wronskianCuspOrderTwelve {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ) : ℤ :=
  (meromorphicOrderAt (cuspFunction 12 (modularWronskian k F)) 0).untop₀

private theorem periodic_modularWronskian_pow_twelve_comp_ofComplex {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.Periodic (((modularWronskian k F) ^ 12) ∘ ofComplex) 1 := by
  simpa using TauCeti.periodic_slash_comp_ofComplex
    (Γ := (⊤ : Subgroup SL(2, ℤ)))
    (fun γ _ => wronskian_pow_twelve_slash k ρ F hF γ (fun i ↦ by
      simpa only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] using hρ γ i)) 1

/-- Passing from the width-one parameter for `W¹²` to the native width-twelve parameter for
`W` preserves the meromorphic order in `WithTop ℤ`, including `⊤` for an identically
zero Wronskian. -/
theorem meromorphicOrderAt_wronskian_cusp_twelve {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    meromorphicOrderAt (cuspFunction 12 (modularWronskian k F)) 0 =
      meromorphicOrderAt (cuspFunction 1 fun z => modularWronskian k F z ^ 12) 0 := by
  have heq : (modularWronskian k F) ^ 12 = fun z => modularWronskian k F z ^ 12 :=
    Pi.pow_def _ _
  have hW12 := meromorphicAt_wronskian_pow_twelve_cusp k ρ F hF hρ hW
  rw [← heq] at hW12
  have hord := UpperHalfPlane.meromorphicOrderAt_cuspFunction_pnat_mul_eq_pow
    (h := 1) (12 : ℕ+) (modularWronskian k F)
    (by
      simpa using meromorphicAt_wronskian_cusp_twelve k ρ F hF (fun i ↦ by
        simpa only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] using
          hρ (ModularGroup.T ^ (12 : ℤ)) i) hW)
    hW12
    (periodic_modularWronskian_pow_twelve_comp_ofComplex k ρ F hF hρ)
  simpa [Pi.pow_def] using hord

/-- The defining finite-part convention for the width-twelve Wronskian cusp order. -/
theorem wronskianCuspOrderTwelve_def {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ) :
    wronskianCuspOrderTwelve k F =
      (meromorphicOrderAt (cuspFunction 12 (modularWronskian k F)) 0).untop₀ :=
  wronskianCuspOrderTwelve.eq_def k F

/-- The native width-twelve order of `W` is the integer used in the normalized cusp mass. -/
theorem wronskianCuspOrderTwelve_eq {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    wronskianCuspOrderTwelve k F = wronskianCuspOrder k F := by
  unfold wronskianCuspOrderTwelve wronskianCuspOrder
  rw [meromorphicOrderAt_wronskian_cusp_twelve k ρ F hF hρ hW]

/-- One twelfth of the finite-part width-one order of `W¹²`. Nonmeromorphic and identically-zero
germs yield zero by the order conventions. Covariance and Wronskian growth identify this with
the width-twelve cusp contribution of `W`. -/
def wronskianCuspMass {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ) : ℚ :=
  (wronskianCuspOrder k F : ℚ) / 12

/-- The supported cross-module expansion of the normalized actual Wronskian cusp mass. -/
theorem wronskianCuspMass_def {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ) :
    wronskianCuspMass k F = (wronskianCuspOrder k F : ℚ) / 12 := by
  unfold wronskianCuspMass
  rfl

/-- The normalized cusp mass is one twelfth of the order in the Wronskian's native
period-twelve parameter. -/
theorem wronskianCuspMass_eq_orderTwelve_div {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    wronskianCuspMass k F = (wronskianCuspOrderTwelve k F : ℚ) / 12 := by
  rw [wronskianCuspMass, wronskianCuspOrderTwelve_eq k ρ F hF hρ hW]

/-- The normalized cusp contribution is independent of an invertible constant change of the
ordered component family. -/
theorem wronskianCuspMass_linear_change {r : ℕ} (k : ℂ)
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
    have hW := modularWronskian_sum_smul hF (A : Matrix (Fin r) (Fin r) ℂ) k
    simp only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] at hW
    rw [congrFun hW z, mul_pow]
  have heq :
      cuspFunction 1 (fun z => modularWronskian k
          (fun i τ => ∑ j, (A : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) z ^ 12) =ᶠ[
        𝓝[≠] 0] fun q => c * cuspFunction 1 (fun z => modularWronskian k F z ^ 12) q := by
    rw [hfun]
    exact UpperHalfPlane.cuspFunction_map_eventuallyEq (c * ·)
      (fun z => modularWronskian k F z ^ 12)
  unfold wronskianCuspMass wronskianCuspOrder
  rw [meromorphicOrderAt_congr heq]
  simpa only [Pi.smul_def, smul_eq_mul] using
    congrArg (fun n : WithTop ℤ => (n.untop₀ : ℚ) / 12)
      (meromorphicOrderAt_const_smul_eq_meromorphicOrderAt
        (f := cuspFunction 1 fun z => modularWronskian k F z ^ 12) (x := 0) hc)

/-- The scalar twelfth power remains nonzero when the original analytic component family is
linearly independent. -/
theorem wronskian_pow_twelve_ne_zero {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) :
    (fun z => modularWronskian k F z ^ 12) ≠ 0 := by
  simpa only [Pi.pow_def] using pow_ne_zero 12 (modularWronskian_ne_zero hF hli k)

/-- A native modular form equal to `W¹²Δᵐ`. These data require no growth premise;
that premise is used by the existence theorem to supply sufficiently large clearing exponents. -/
structure WronskianClearingData {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) (m : ℕ) where
  /-- The native modular form representing `W¹²Δᵐ`. -/
  form : ModularForm 𝒮ℒ (12 * modularWronskianWeight r k + 12 * m)
  /-- Its equality with the actual determinant construction. -/
  coe_form : ⇑form = (fun z => modularWronskian k F z ^ 12) * ModularForm.discriminant ^ m

/-- Clearing data exist for every sufficiently large exponent. -/
theorem eventually_nonempty_wronskianClearingData {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    {C : ℝ} (hW : modularWronskian k F =O[atImInfty] fun z => Real.exp (C * z.im)) :
    ∀ᶠ m : ℕ in atTop, Nonempty (WronskianClearingData k F m) := by
  filter_upwards [(isWeakForm_modularWronskian_pow_twelve k ρ F hF
    hρ hW).eventually_exists_modularForm_coe_eq_mul_discriminant_pow] with m hm
  rw [Subgroup.map_top] at hm
  obtain ⟨G, hG⟩ := hm
  exact ⟨⟨G, hG⟩⟩

/-- A clearing form is nonzero exactly when the common Wronskian power is nonzero. -/
theorem WronskianClearingData.form_ne_zero_iff {r : ℕ} {k : ℤ} {F : Fin r → ℍ → ℂ}
    {m : ℕ} (d : WronskianClearingData k F m) :
    (⇑d.form : ℍ → ℂ) ≠ 0 ↔ (fun z => modularWronskian k F z ^ 12) ≠ 0 := by
  have hΔ : IsUnit ModularForm.discriminant :=
    Pi.isUnit_iff.mpr fun z => (ModularForm.discriminant_ne_zero z).isUnit
  rw [d.coe_form, ne_eq, ne_eq, (hΔ.pow m).mul_left_eq_zero]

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
  have hw : IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (12 * modularWronskianWeight r k)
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
  have hW := d.meromorphicAt_cuspFunction
  have hform : MeromorphicAt (cuspFunction 1 (⇑d.form : ℍ → ℂ)) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero d.form one_pos
      (by simpa only [Subgroup.map_top] using one_mem_strictPeriods_SL)).meromorphicAt
  have hGauge : MeromorphicAt
      (cuspFunction (1 : ℕ) (UpperHalfPlane.exponentGauge (1 : ℕ) (0 : ℂ)
        (fun z => modularWronskian k F z ^ 12))) 0 := by
    simpa only [Nat.cast_one, UpperHalfPlane.exponentGauge_zero_exponent] using hW
  have hshift := ModularForm.orderTop_laurentQExpansion_exponentGauge_discriminant_pow_mul
    (N := 1) (r := 0) m hGauge
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hform,
    ← UpperHalfPlane.orderTop_laurentQExpansion hW, d.coe_form]
  simpa only [Nat.cast_one, UpperHalfPlane.exponentGauge_zero_exponent, mul_one, mul_comm]
    using hshift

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

/-- The rank-zero Wronskian is the constant `1`, so its cusp mass is zero. -/
@[simp] theorem rankZero_cuspMass (k : ℂ) (F : Fin 0 → ℍ → ℂ) :
    wronskianCuspMass k F = 0 := by
  rw [wronskianCuspMass_def]
  rw [wronskianCuspOrder_def]
  rw [modularWronskian_fin_zero]
  simp [meromorphicOrderAt_const]

/-- The cusp mass of a rank-one Wronskian with meromorphic cusp germ is the finite part of
the original function's meromorphic cusp order. -/
theorem rankOne_cuspMass_of_meromorphicAt (k : ℂ) (f : ℍ → ℂ)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) :
    wronskianCuspMass k (fun _ : Fin 1 ↦ f) =
      ((meromorphicOrderAt (cuspFunction 1 f) 0).untop₀ : ℚ) := by
  rw [wronskianCuspMass_def, wronskianCuspOrder_def, modularWronskian_fin_one,
    meromorphicOrderAt_congr
      (TauCeti.UpperHalfPlane.cuspFunction_map_eventuallyEq (· ^ (12 : ℕ)) f),
    fun_meromorphicOrderAt_pow hf, WithTop.untop₀_mul, WithTop.untop₀_natCast]
  push_cast
  ring

/-- For a rank-one family whose width-one cusp germ is analytic at zero, the normalized
cusp mass equals the original function's `qExpansionOrderAtCusp 1 f`. -/
theorem rankOne_cuspMass (k : ℂ) (f : ℍ → ℂ)
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    wronskianCuspMass k (fun _ : Fin 1 => f) = (qExpansionOrderAtCusp 1 f : ℚ) := by
  rw [qExpansionOrderAtCusp_eq_meromorphicOrderAt_untop₀ hf]
  exact rankOne_cuspMass_of_meromorphicAt k f hf.meromorphicAt

end TauCeti.GlobalWronskianValence

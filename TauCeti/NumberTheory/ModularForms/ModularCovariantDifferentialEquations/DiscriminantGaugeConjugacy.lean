/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.SerreDerivative
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Integral discriminant gauges for modular differential equations

Multiplication by an integral power of the modular discriminant conjugates changing-weight
Serre jets.  Negative powers are allowed because the discriminant has no zero on the upper
half-plane. The resulting linear equivalence acts on every coordinate of the holomorphic
kernel of an arbitrary full monic Serre operator, with inverse multiplication by the opposite
integer power.

At the width-one cusp, callers supply analytic unit and coefficient germs and local punctured
representations of the actual upper-half-plane functions. The Serre recurrence then determines
the indicial polynomial of an actual solution. Multiplication by Δ^m shifts its integral leading
index and indicial variable by m, preserving the leading coefficient. No boundedness or cuspidality
claim is made for negative powers.
-/

public section
noncomputable section

open UpperHalfPlane ModularForm Derivative TauCeti.SerreDerivative
open scoped BigOperators Manifold Topology

namespace TauCeti.DiscriminantGaugeConjugacy

/-- The nowhere-vanishing scalar gauge given by an integral power of the discriminant. -/
@[expose] public def discriminantGauge (m : ℤ) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ m

/-- The discriminant gauge has weight `12m`. -/
@[expose] public def gaugeWeight (m : ℤ) : ℤ := 12 * m

theorem discriminantGauge_ne_zero (m : ℤ) (τ : ℍ) : discriminantGauge m τ ≠ 0 :=
  zpow_ne_zero m (ModularForm.discriminant_ne_zero τ)

private theorem discriminant_pow_mdifferentiable (n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (fun τ : ℍ => ModularForm.discriminant τ ^ n) :=
  CuspForm.discriminant.holo'.pow n

theorem discriminantGauge_mdifferentiable (m : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (discriminantGauge m) := by
  cases m with
  | ofNat n =>
      -- Unfold the relevant function application or subtype coercion to its scalar form.
      change MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ)
        (fun τ : ℍ => ModularForm.discriminant τ ^ (n : ℤ))
      convert discriminant_pow_mdifferentiable n using 1
      ext τ
      rfl
  | negSucc n =>
      have hpow := discriminant_pow_mdifferentiable (n + 1)
      have hnz : ∀ τ : ℍ, ModularForm.discriminant τ ^ (n + 1) ≠ 0 :=
        fun τ => pow_ne_zero _ (ModularForm.discriminant_ne_zero τ)
      -- Unfold the relevant function application or subtype coercion to its scalar form.
      change MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ)
        (fun τ : ℍ => ModularForm.discriminant τ ^ Int.negSucc n)
      convert hpow.inv hnz using 1
      ext τ
      simp only [zpow_negSucc, Pi.inv_apply]

private theorem discriminant_pow_serreDerivative_zero (n : ℕ) :
    serreDerivative (12 * (n : ℂ)) (fun τ : ℍ => ModularForm.discriminant τ ^ n) = 0 := by
  induction n with
  | zero =>
      have hfun : (fun τ : ℍ => ModularForm.discriminant τ ^ 0) = 1 := by
        ext τ
        simp
      rw [hfun]
      simpa only [Nat.cast_zero, mul_zero] using serreDerivative_one
  | succ n ih =>
      have hΔ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) ModularForm.discriminant :=
        CuspForm.discriminant.holo'
      have hn := discriminant_pow_mdifferentiable n
      have hmul := serreDerivative_mul (12 * (n : ℂ)) 12 hn hΔ
      rw [ih, ModularForm.serreDerivative_discriminant, zero_mul, mul_zero, add_zero] at hmul
      have hpow : (fun τ : ℍ => ModularForm.discriminant τ ^ (n + 1)) =
          (fun τ : ℍ => ModularForm.discriminant τ ^ n) * ModularForm.discriminant := by
        ext τ
        simp [pow_succ]
      rw [hpow]
      convert hmul using 1
      push_cast
      ring_nf

/-- Every integral discriminant gauge is killed by the Serre derivative at weight `12m`. -/
theorem serreDerivative_discriminantGauge (m : ℤ) :
    serreDerivative ((gaugeWeight m : ℤ) : ℂ) (discriminantGauge m) = 0 := by
  cases m with
  | ofNat n =>
      -- Unfold the relevant function application or subtype coercion to its scalar form.
      change serreDerivative (((12 * (n : ℤ) : ℤ) : ℂ))
        (fun τ : ℍ => ModularForm.discriminant τ ^ (n : ℤ)) = 0
      -- Specify the scalar equality or domain membership used by this conversion.
      rw [show (fun τ : ℍ => ModularForm.discriminant τ ^ (n : ℤ)) =
          fun τ : ℍ => ModularForm.discriminant τ ^ n by ext τ; simp]
      convert discriminant_pow_serreDerivative_zero n using 1
      push_cast
      ring_nf
  | negSucc n =>
      have hpow := discriminant_pow_mdifferentiable (n + 1)
      have hnz : ∀ τ : ℍ, ModularForm.discriminant τ ^ (n + 1) ≠ 0 :=
        fun τ => pow_ne_zero _ (ModularForm.discriminant_ne_zero τ)
      have hzero := discriminant_pow_serreDerivative_zero (n + 1)
      have hinv := serreDerivative_inv_zero (12 * ((n + 1 : ℕ) : ℂ)) hpow hnz hzero
      -- Unfold the relevant function application or subtype coercion to its scalar form.
      change serreDerivative (((12 * Int.negSucc n : ℤ) : ℂ))
        (fun τ : ℍ => ModularForm.discriminant τ ^ Int.negSucc n) = 0
      -- Specify the scalar equality or domain membership used by this conversion.
      rw [show (fun τ : ℍ => ModularForm.discriminant τ ^ Int.negSucc n) =
          (fun τ : ℍ => ModularForm.discriminant τ ^ (n + 1))⁻¹ by
            ext τ
            simp only [zpow_negSucc, Pi.inv_apply]]
      convert hinv using 1
      push_cast
      ring_nf

/-- A supplied sequence is the changing-weight Serre jet starting at integral weight `k`. -/
def IsSerreJet (k : ℤ) (J : ℕ → ℍ → ℂ) : Prop :=
  ∀ n, J (n + 1) = serreDerivative (((k + 2 * (n : ℤ) : ℤ) : ℂ)) (J n)

theorem IsSerreJet.mdifferentiable {k : ℤ} {J : ℕ → ℍ → ℂ}
    (hJ0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0)) (hJ : IsSerreJet k J) :
    ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J n) := by
  intro n
  induction n with
  | zero => exact hJ0
  | succ n ih =>
      rw [hJ]
      exact serreDerivative_mdifferentiable _ ih

/-- Multiplying every jet by `Δ^m` shifts the initial weight by exactly `12m`. -/
theorem isSerreJet_discriminantGauge_mul {k : ℤ} (m : ℤ) {J : ℕ → ℍ → ℂ}
    (hJ0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0)) (hJ : IsSerreJet k J) :
    IsSerreJet (k + gaugeWeight m) (fun n => discriminantGauge m * J n) := by
  intro n
  have hg := discriminantGauge_mdifferentiable m
  have hj := hJ.mdifferentiable hJ0 n
  have hmul := serreDerivative_mul (((gaugeWeight m : ℤ) : ℂ))
    (((k + 2 * (n : ℤ) : ℤ) : ℂ)) hg hj
  rw [serreDerivative_discriminantGauge, zero_mul, zero_add] at hmul
  -- Unfold the relevant function application or subtype coercion to its scalar form.
  change discriminantGauge m * J (n + 1) =
    serreDerivative (((k + gaugeWeight m + 2 * (n : ℤ) : ℤ) : ℂ))
      (discriminantGauge m * J n)
  rw [hJ n]
  rw [← hmul]
  congr 2
  simp only [gaugeWeight]
  push_cast
  ring

/-- The `j`-th transported jet is pointwise `Δ^m` times the original `j`-th jet. -/
theorem discriminantGauge_jet_eq (m : ℤ) (J : ℕ → ℍ → ℂ) (j : ℕ) :
    (fun n => discriminantGauge m * J n) j = discriminantGauge m * J j := rfl

theorem discriminantGauge_add (m n : ℤ) :
    discriminantGauge (m + n) = discriminantGauge m * discriminantGauge n := by
  ext τ
  exact zpow_add₀ (ModularForm.discriminant_ne_zero τ) m n

@[simp] theorem discriminantGauge_zero : discriminantGauge 0 = 1 := by
  ext τ
  simp [discriminantGauge]

theorem discriminantGauge_mul_neg (m : ℤ) :
    discriminantGauge m * discriminantGauge (-m) = 1 := by
  rw [← discriminantGauge_add, add_neg_cancel, discriminantGauge_zero]

theorem discriminantGauge_neg_mul (m : ℤ) :
    discriminantGauge (-m) * discriminantGauge m = 1 := by
  rw [← discriminantGauge_add, neg_add_cancel, discriminantGauge_zero]

/-- Multiplication of every coordinate by `Δ^m`, as a linear equivalence on jet sequences. -/
def discriminantGaugeJetLinearEquiv (m : ℤ) :
    (ℕ → ℍ → ℂ) ≃ₗ[ℂ] (ℕ → ℍ → ℂ) where
  toFun J n := discriminantGauge m * J n
  invFun J n := discriminantGauge (-m) * J n
  left_inv J := by
    funext n τ
    have h := congrFun (discriminantGauge_neg_mul m) τ
    simpa [mul_assoc] using congrArg (fun z : ℂ => z * J n τ) h
  right_inv J := by
    funext n τ
    have h := congrFun (discriminantGauge_mul_neg m) τ
    simpa [mul_assoc] using congrArg (fun z : ℂ => z * J n τ) h
  map_add' J K := by
    funext n τ
    simp [mul_add]
  map_smul' c J := by
    funext n τ
    simp [mul_left_comm]

@[simp] theorem discriminantGaugeJetLinearEquiv_apply (m : ℤ) (J : ℕ → ℍ → ℂ)
    (j : ℕ) (τ : ℍ) :
    discriminantGaugeJetLinearEquiv m J j τ = discriminantGauge m τ * J j τ := by
  rfl

@[simp] theorem discriminantGaugeJetLinearEquiv_symm_apply (m : ℤ) (J : ℕ → ℍ → ℂ)
    (j : ℕ) (τ : ℍ) :
    (discriminantGaugeJetLinearEquiv m).symm J j τ =
      discriminantGauge (-m) τ * J j τ := by
  rfl

/-- The full monic expression with arbitrary scalar lower coefficients. -/
@[expose] public def monicSerreOperator (s : ℕ) (b : Fin s → ℍ → ℂ)
    (J : ℕ → ℍ → ℂ) : ℍ → ℂ :=
  J s + ∑ j : Fin s, b j * J j.val

/-- Integral discriminant gauge multiplication conjugates the full monic expression. -/
theorem monicSerreOperator_discriminantGauge (m : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : ℕ → ℍ → ℂ) :
    monicSerreOperator s b ((discriminantGaugeJetLinearEquiv m) J) =
      discriminantGauge m * monicSerreOperator s b J := by
  ext τ
  simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
  have hcoord (n : ℕ) :
      ((discriminantGaugeJetLinearEquiv m) J) n τ =
        discriminantGauge m τ * J n τ := rfl
  rw [hcoord]
  simp_rw [hcoord]
  rw [mul_add, Finset.mul_sum]
  apply congrArg (discriminantGauge m τ * J s τ + ·)
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Vanishing of the full monic equation is preserved by the forward gauge. -/
theorem monicSerreOperator_eq_zero_iff (m : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : ℕ → ℍ → ℂ) :
    monicSerreOperator s b ((discriminantGaugeJetLinearEquiv m) J) = 0 ↔
      monicSerreOperator s b J = 0 := by
  rw [monicSerreOperator_discriminantGauge]
  constructor
  · intro h
    ext τ
    have hτ := congrFun h τ
    exact (mul_eq_zero.mp hτ).resolve_left (discriminantGauge_ne_zero m τ)
  · intro h
    rw [h]
    simp

/-- A holomorphic changing-weight Serre jet satisfying the monic equation. -/
def IsHolomorphicMonicSolution (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ)
    (J : ℕ → ℍ → ℂ) : Prop :=
  (∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J n)) ∧
    IsSerreJet k J ∧ monicSerreOperator s b J = 0

/-- The zero jet is a holomorphic monic solution. -/
theorem isHolomorphicMonicSolution_zero (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ) :
    IsHolomorphicMonicSolution k s b 0 := by
  refine ⟨fun _ => mdifferentiable_const, ?_, ?_⟩
  · intro n
    have hD : normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
      -- Unfold the relevant function application or subtype coercion to its scalar form.
      change normalizedDerivOfComplex (fun _ => (0 : ℂ)) = 0
      exact normalizedDerivOfComplex_const 0
    ext τ
    simp [serreDerivative_apply, congrFun hD τ]
  · ext τ
    simp [monicSerreOperator]

/-- Holomorphic monic solutions are closed under addition. -/
theorem IsHolomorphicMonicSolution.add {k : ℤ} {s : ℕ} {b : Fin s → ℍ → ℂ}
    {J K : ℕ → ℍ → ℂ} (hJ : IsHolomorphicMonicSolution k s b J)
    (hK : IsHolomorphicMonicSolution k s b K) :
    IsHolomorphicMonicSolution k s b (J + K) := by
  refine ⟨fun n => (hJ.1 n).add (hK.1 n), ?_, ?_⟩
  · intro n
    -- Unfold the relevant function application or subtype coercion to its scalar form.
    change J (n + 1) + K (n + 1) =
      serreDerivative (((k + 2 * (n : ℤ) : ℤ) : ℂ)) (J n + K n)
    rw [serreDerivative_add _ (hJ.1 n) (hK.1 n), ← hJ.2.1 n, ← hK.2.1 n]
  · ext τ
    have hJτ := congrFun hJ.2.2 τ
    have hKτ := congrFun hK.2.2 τ
    simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
      Pi.zero_apply] at hJτ hKτ ⊢
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    calc
      J s τ + K s τ + ((∑ x, b x τ * J x.val τ) + ∑ x, b x τ * K x.val τ) =
          (J s τ + ∑ x, b x τ * J x.val τ) +
            (K s τ + ∑ x, b x τ * K x.val τ) := by ring
      _ = 0 := by rw [hJτ, hKτ, add_zero]

/-- Holomorphic monic solutions are closed under scalar multiplication. -/
theorem IsHolomorphicMonicSolution.smul {k : ℤ} {s : ℕ} {b : Fin s → ℍ → ℂ}
    (c : ℂ) {J : ℕ → ℍ → ℂ} (hJ : IsHolomorphicMonicSolution k s b J) :
    IsHolomorphicMonicSolution k s b (c • J) := by
  refine ⟨fun n => (hJ.1 n).const_smul c, ?_, ?_⟩
  · intro n
    -- Unfold the relevant function application or subtype coercion to its scalar form.
    change c • J (n + 1) =
      serreDerivative (((k + 2 * (n : ℤ) : ℤ) : ℂ)) (c • J n)
    rw [serreDerivative_smul _ _ (hJ.1 n), ← hJ.2.1 n]
  · ext τ
    have hJτ := congrFun hJ.2.2 τ
    simp only [monicSerreOperator, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Finset.sum_apply, Pi.mul_apply, Pi.zero_apply] at hJτ ⊢
    calc
      c * J s τ + ∑ j : Fin s, b j τ * (c * J j.val τ) =
          c * (J s τ + ∑ j : Fin s, b j τ * J j.val τ) := by
            rw [mul_add, Finset.mul_sum]
            apply congrArg (c * J s τ + ·)
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = 0 := by rw [hJτ, mul_zero]

/-- Holomorphic changing-weight Serre jets annihilated by the full monic expression. -/
def holomorphicMonicSolutionSpace (k : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) : Submodule ℂ (ℕ → ℍ → ℂ) where
  carrier := {J | IsHolomorphicMonicSolution k s b J}
  zero_mem' := isHolomorphicMonicSolution_zero k s b
  add_mem' hJ hK := hJ.add hK
  smul_mem' c _ hJ := hJ.smul c

@[simp] theorem mem_holomorphicMonicSolutionSpace_iff (k : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : ℕ → ℍ → ℂ) :
    J ∈ holomorphicMonicSolutionSpace k s b ↔ IsHolomorphicMonicSolution k s b J := Iff.rfl

/-- Multiplication by `Δ^m` is a linear equivalence of the actual holomorphic kernels. -/
def discriminantGaugeSolutionEquiv (k m : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) :
    holomorphicMonicSolutionSpace k s b ≃ₗ[ℂ]
      holomorphicMonicSolutionSpace (k + gaugeWeight m) s b where
  toFun J := ⟨discriminantGaugeJetLinearEquiv m J, by
    constructor
    · intro n
      exact (discriminantGauge_mdifferentiable m).mul (J.property.1 n)
    · exact ⟨isSerreJet_discriminantGauge_mul m (J.property.1 0) J.property.2.1,
        (monicSerreOperator_eq_zero_iff m s b J).2 J.property.2.2⟩⟩
  invFun J := ⟨discriminantGaugeJetLinearEquiv (-m) J, by
    constructor
    · intro n
      exact (discriminantGauge_mdifferentiable (-m)).mul (J.property.1 n)
    · constructor
      · change IsSerreJet k (fun n => discriminantGauge (-m) * (J : ℕ → ℍ → ℂ) n)
        have hjet := isSerreJet_discriminantGauge_mul (-m) (J.property.1 0) J.property.2.1
        simpa [gaugeWeight] using hjet
      · exact (monicSerreOperator_eq_zero_iff (-m) s b J).2 J.property.2.2⟩
  left_inv J := by
    apply Subtype.ext
    exact (discriminantGaugeJetLinearEquiv m).left_inv J
  right_inv J := by
    apply Subtype.ext
    exact (discriminantGaugeJetLinearEquiv m).right_inv J
  map_add' J K := by
    apply Subtype.ext
    exact (discriminantGaugeJetLinearEquiv m).map_add J K
  map_smul' c J := by
    apply Subtype.ext
    exact (discriminantGaugeJetLinearEquiv m).map_smul c J

@[simp] theorem discriminantGaugeSolutionEquiv_apply (k m : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : holomorphicMonicSolutionSpace k s b) (j : ℕ) (τ : ℍ) :
    ((discriminantGaugeSolutionEquiv k m s b J :
      holomorphicMonicSolutionSpace (k + gaugeWeight m) s b) : ℕ → ℍ → ℂ) j τ =
      discriminantGauge m τ * (J : ℕ → ℍ → ℂ) j τ := by
  rfl

@[simp] theorem discriminantGaugeSolutionEquiv_symm_apply (k m : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : holomorphicMonicSolutionSpace (k + gaugeWeight m) s b)
    (j : ℕ) (τ : ℍ) :
    (((discriminantGaugeSolutionEquiv k m s b).symm J :
      holomorphicMonicSolutionSpace k s b) : ℕ → ℍ → ℂ) j τ =
      discriminantGauge (-m) τ * (J : ℕ → ℍ → ℂ) j τ := by
  rfl

/-- The discriminant gauge has its actual integral modular weight for every integral power. -/
theorem discriminantGauge_slash (m : ℤ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    discriminantGauge m ∣[gaugeWeight m] γ = discriminantGauge m := by
  have hΔ : ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant := by
    rw [ModularForm.SL_slash]
    exact CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩
  -- Unfold the relevant function application or subtype coercion to its scalar form.
  change (ModularForm.discriminant ^ m) ∣[gaugeWeight m] γ =
    ModularForm.discriminant ^ m
  -- Specify the scalar equality or domain membership used by this conversion.
  rw [show gaugeWeight m = m * 12 by simp [gaugeWeight, mul_comm],
    ModularForm.zpow_slash_SL2, hΔ]

/-- The scalar slash law is transported from weight `k` to weight `k+12m`. -/
theorem discriminantGauge_mul_slash (m k : ℤ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (f : ℍ → ℂ) :
    (discriminantGauge m * f) ∣[k + gaugeWeight m] γ =
      discriminantGauge m * (f ∣[k] γ) := by
  rw [add_comm, ModularForm.mul_slash_SL2, discriminantGauge_slash]

theorem scalar_slash_transport (m k : ℤ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (c : ℂ) (f : ℍ → ℂ)
    (hf : f ∣[k] γ = c • f) :
    (discriminantGauge m * f) ∣[k + gaugeWeight m] γ =
      c • (discriminantGauge m * f) := by
  rw [discriminantGauge_mul_slash, hf]
  ext τ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-- A finite coordinate slash law is transported without rebuilding its automorphic carrier. -/
theorem finite_slash_transport {r : ℕ} (m k : ℤ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (ρ : Matrix (Fin r) (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, F i ∣[k] γ = fun τ => ∑ j, ρ i j * F j τ) (i : Fin r) :
    (discriminantGauge m * F i) ∣[k + gaugeWeight m] γ =
      fun τ => ∑ j, ρ i j * (discriminantGauge m * F j) τ := by
  rw [discriminantGauge_mul_slash, hF i]
  ext τ
  simp only [Pi.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The unit in the native product expansion `Δ(q)=q·u(q)`. -/
@[expose] public def discriminantCuspUnit (q : ℂ) : ℂ :=
  ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24

theorem discriminant_cuspFunction_eq_q_mul_unit :
    Set.EqOn (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant)
      (fun q => q * discriminantCuspUnit q) (Metric.ball 0 1) := by
  simpa only [discriminantCuspUnit] using ModularForm.discriminant_cuspFunction_eqOn

theorem discriminantCuspUnit_differentiableOn :
    DifferentiableOn ℂ discriminantCuspUnit (Metric.ball 0 1) := by
  intro q hq
  exact differentiableOn_tprod_one_sub_pow_pow 24 q hq

@[simp] theorem discriminantCuspUnit_zero : discriminantCuspUnit 0 = 1 := by
  simp [discriminantCuspUnit]

theorem discriminantCuspUnit_differentiableAt_zero :
    DifferentiableAt ℂ discriminantCuspUnit 0 :=
  (discriminantCuspUnit_differentiableOn 0 (Metric.mem_ball_self one_pos)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- The discriminant cusp unit is analytic at the origin. -/
theorem discriminantCuspUnit_analyticAt_zero :
    AnalyticAt ℂ discriminantCuspUnit 0 :=
  DifferentiableOn.analyticAt discriminantCuspUnit_differentiableOn
    (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)

theorem discriminantCuspUnit_zpow_differentiableAt_zero (m : ℤ) :
    DifferentiableAt ℂ (fun q => discriminantCuspUnit q ^ m) 0 := by
  exact discriminantCuspUnit_differentiableAt_zero.zpow (Or.inl (by simp))

/-- Algebraic transport of a punctured `q`-germ by the actual discriminant cusp unit. -/
theorem cuspGauge_mul_laurentFactor (m n : ℤ) (q v : ℂ) (hq : q ≠ 0) :
    (q * discriminantCuspUnit q) ^ m * (q ^ n * v) =
      q ^ (n + m) * (discriminantCuspUnit q ^ m * v) := by
  rw [mul_zpow, zpow_add₀ hq]
  ring

/-- The leading coefficient is unchanged because the discriminant cusp unit is normalized to one. -/
theorem cuspGauge_leadingCoefficient (m : ℤ) (v : ℂ → ℂ) :
    discriminantCuspUnit 0 ^ m * v 0 = v 0 := by
  simp

/-- A convergent punctured Laurent germ with a specified nonzero leading coefficient. -/
def HasLaurentLeadingGerm (F : ℂ → ℂ) (n : ℤ) (c : ℂ) : Prop :=
  ∃ unit : ℂ → ℂ, AnalyticAt ℂ unit 0 ∧ unit 0 = c ∧ c ≠ 0 ∧
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), F q = q ^ n * unit q

/-- The actual cusp action by `Δ^m` in the native `q·unit` coordinate. -/
@[expose] public def cuspGaugeAction (m : ℤ) (F : ℂ → ℂ) (q : ℂ) : ℂ :=
  (q * discriminantCuspUnit q) ^ m * F q

/-- A shifted convergent cusp germ acquires leading integer `n+m` with the same coefficient. -/
theorem HasLaurentLeadingGerm.cuspGaugeAction {F : ℂ → ℂ} {n : ℤ} {c : ℂ}
    (hF : HasLaurentLeadingGerm F n c) (m : ℤ) :
    HasLaurentLeadingGerm (cuspGaugeAction m F) (n + m) c := by
  rcases hF with ⟨v, hv, hv0, hc, hF⟩
  refine ⟨fun q => discriminantCuspUnit q ^ m * v q,
    (discriminantCuspUnit_analyticAt_zero.zpow (by simp)).mul hv, ?_, hc, ?_⟩
  · simp [hv0]
  · filter_upwards [hF, self_mem_nhdsWithin] with q hqF hq
    have hq0 : q ≠ 0 := by simpa using hq
    -- Unfold the relevant function application or subtype coercion to its scalar form.
    change (q * discriminantCuspUnit q) ^ m * F q =
      q ^ (n + m) * (discriminantCuspUnit q ^ m * v q)
    rw [hqF, cuspGauge_mul_laurentFactor m n q (v q) hq0]

/-- The actual shifted exponent and the integral leading index both increase by `m`. -/
theorem shiftedExponent_add_gauge (r : ℂ) (n m : ℤ) :
    ((n + m : ℤ) : ℂ) + r = (n : ℂ) + r + m := by
  push_cast
  ring

/-- The upper-half-plane point corresponding to a nonzero width-one cusp parameter. -/
def widthOneCuspPoint (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : ℍ :=
  ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq hq0⟩

@[simp] theorem qParam_widthOneCuspPoint (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Function.Periodic.qParam 1 (widthOneCuspPoint q hq hq0) = q :=
  Function.Periodic.qParam_right_inv one_ne_zero hq0

/-- Actual upper-half-plane functions represented by shifted convergent width-one cusp germs. -/
def HasActualShiftedConvergentCuspJet (n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ)
    (v : ℕ → ℂ → ℂ) : Prop :=
  (∀ j, AnalyticAt ℂ (v j) 0) ∧
    ∀ j, ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
    J j (widthOneCuspPoint q hq hq0) =
      Complex.exp (2 * Real.pi * Complex.I * r *
        (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n * v j q

/-- Disc-wide representatives specialize to the local analytic cusp-jet interface. -/
theorem HasActualShiftedConvergentCuspJet.of_disc {n : ℤ} {r : ℂ}
    {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ} (hv : ∀ j, AnalyticAt ℂ (v j) 0)
    (hrep : ∀ j q (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      J j (widthOneCuspPoint q hq hq0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n * v j q) :
    HasActualShiftedConvergentCuspJet n r J v :=
  ⟨hv, fun j => Filter.Eventually.of_forall (hrep j)⟩

/-- A local punctured identity holds in ordinary neighborhoods of sufficiently small nonzero
points. This is the neighborhood information needed when differentiating a germ identity. -/
private theorem eventually_nhds_of_eventually_nhdsNE {P : ℂ → Prop}
    (hP : ∀ᶠ q in 𝓝[≠] (0 : ℂ), P q) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ᶠ z in 𝓝 q, P z := by
  rcases Metric.mem_nhdsWithin_iff.mp hP with ⟨ε, hε, hPε⟩
  have hballNhds : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ Metric.ball 0 ε :=
    Metric.ball_mem_nhds (0 : ℂ) hε
  have hball : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Metric.ball 0 ε :=
    hballNhds.filter_mono nhdsWithin_le_nhds
  filter_upwards [hball, self_mem_nhdsWithin] with q hq hq0
  have hne : q ≠ 0 := by simpa using hq0
  filter_upwards [Metric.isOpen_ball.mem_nhds hq, eventually_ne_nhds hne] with z hz hz0
  exact hPε ⟨hz, by simpa using hz0⟩

private def cuspPrefactor (n : ℤ) (r q : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r * Function.Periodic.invQParam 1 q) * q ^ n

/-- The common logarithmic derivative of the width-one cusp coordinate. -/
private theorem hasDerivAt_invQParam_one {q : ℂ} (hq : q ∈ Complex.slitPlane) :
    HasDerivAt (Function.Periodic.invQParam 1)
      ((2 * Real.pi * Complex.I)⁻¹ * q⁻¹) q := by
  have hfun : Function.Periodic.invQParam 1 =
    fun z ↦ (2 * Real.pi * Complex.I)⁻¹ * Complex.log z := by
    funext z
    simp [Function.Periodic.invQParam, div_eq_mul_inv]
  rw [hfun]
  exact (Complex.hasDerivAt_log hq).const_mul ((2 * Real.pi * Complex.I)⁻¹)

private theorem hasDerivAt_cuspPrefactor (n : ℤ) (r : ℂ) {q : ℂ}
    (hq : q ∈ Complex.slitPlane) :
    HasDerivAt (cuspPrefactor n r)
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hinv := hasDerivAt_invQParam_one hq
  have hcomp := (Complex.hasDerivAt_exp _).comp q
    (hinv.const_mul (2 * Real.pi * Complex.I * r))
  have hexp : HasDerivAt
      (fun z ↦ Complex.exp (2 * Real.pi * Complex.I * r * Function.Periodic.invQParam 1 z))
      (r * Complex.exp (2 * Real.pi * Complex.I * r *
        Function.Periodic.invQParam 1 q) * q⁻¹) q := by
    convert hcomp using 1
    · rfl
    · field_simp [Complex.two_pi_I_ne_zero]
  have hpow := hasDerivAt_zpow n q (Or.inl hq0)
  convert hexp.mul hpow using 1
  · rfl
  · change ((n : ℂ) + r) *
      (Complex.exp (2 * Real.pi * Complex.I * r * Function.Periodic.invQParam 1 q) * q ^ n) *
        q⁻¹ = _
    rw [zpow_sub_one₀ hq0]
    ring

private def rawCuspPullback (F : ℍ → ℂ) (q : ℂ) : ℂ :=
  F (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q))

private theorem hasDerivAt_rawCuspPullback {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) F) {q : ℂ}
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    HasDerivAt (rawCuspPullback F)
      (deriv (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q) *
        ((2 * Real.pi * Complex.I)⁻¹ * q⁻¹)) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have him : 0 < (Function.Periodic.invQParam 1 q).im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one Real.zero_lt_one hq1 hq0
  have hdiff : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex)
      (Function.Periodic.invQParam 1 q) := by
    have hdiff' := UpperHalfPlane.mdifferentiableAt_iff.mp
      (hF (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him] at hdiff'
    exact hdiff'
  have hinv := hasDerivAt_invQParam_one hq
  exact hdiff.hasDerivAt.comp q hinv

private theorem euler_rawCuspPullback {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) F) {q : ℂ}
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    q * deriv (rawCuspPullback F) q =
      normalizedDerivOfComplex F (widthOneCuspPoint q hq1 (Complex.slitPlane_ne_zero hq)) := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  rw [(hasDerivAt_rawCuspPullback hF hq hq1).deriv, normalizedDerivOfComplex]
  have hpoint : ((widthOneCuspPoint q hq1 hq0 : ℍ) : ℂ) =
      Function.Periodic.invQParam 1 q := rfl
  rw [hpoint]
  -- Unfold the relevant function application or subtype coercion to its scalar form.
  change q * (_ * ((2 * ↑Real.pi * Complex.I)⁻¹ * q⁻¹)) =
    (2 * ↑Real.pi * Complex.I)⁻¹ * _
  field_simp [hq0, Complex.two_pi_I_ne_zero]

private theorem deriv_rawCuspPullback_eq_prefactor_mul
    {n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ}
    (j : ℕ) {q : ℂ} (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1)
    (hnear : ∀ᶠ z in 𝓝 q, ∀ (hz : ‖z‖ < 1) (hz0 : z ≠ 0),
      J j (widthOneCuspPoint z hz hz0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (widthOneCuspPoint z hz hz0 : ℂ)) * z ^ n * v j z) :
    deriv (rawCuspPullback (J j)) q = deriv (fun z ↦ cuspPrefactor n r z * v j z) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hball : ∀ᶠ z in nhds q, z ∈ Metric.ball (0 : ℂ) 1 :=
    -- Specify the scalar equality or domain membership used by this conversion.
    Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : ℂ) 1 by simpa using hq1)
  have hne : ∀ᶠ z in nhds q, z ≠ 0 := eventually_ne_nhds hq0
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hball, hne, hnear] with z hzmem hz0 hzrep
  have hz : ‖z‖ < 1 := by simpa using hzmem
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one Real.zero_lt_one hz hz0
  have hpoint : UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 z) =
      widthOneCuspPoint z hz hz0 := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    rfl
  rw [rawCuspPullback, hpoint, hzrep hz hz0]
  rfl

/-- The native weight-two Eisenstein series represented by an analytic width-one cusp germ. -/
def HasActualE2CuspGerm (e : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ e 0 ∧
    (∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      EisensteinSeries.E2 (widthOneCuspPoint q hq hq0) = e q) ∧ e 0 = 1

/-- A disc-wide Eisenstein representative supplies the local germ interface. -/
theorem HasActualE2CuspGerm.of_disc {e : ℂ → ℂ} (he : AnalyticAt ℂ e 0)
    (hrep : ∀ q (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      EisensteinSeries.E2 (widthOneCuspPoint q hq hq0) = e q) (he0 : e 0 = 1) :
    HasActualE2CuspGerm e := ⟨he, Filter.Eventually.of_forall hrep, he0⟩

private theorem shifted_serre_recurrence_on_slit
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {e : ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (hJ0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0)) (hserre : IsSerreJet k J)
    (j : ℕ) {q : ℂ} (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1)
    (hnear : ∀ᶠ z in 𝓝 q, ∀ (hz : ‖z‖ < 1) (hz0 : z ≠ 0),
      J j (widthOneCuspPoint z hz hz0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (widthOneCuspPoint z hz hz0 : ℂ)) * z ^ n * v j z)
    (hnext : ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      J (j + 1) (widthOneCuspPoint q hq hq0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n * v (j + 1) q)
    (heq : ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      EisensteinSeries.E2 (widthOneCuspPoint q hq hq0) = e q)
    (hvq : DifferentiableAt ℂ (v j) q) :
    v (j + 1) q = q * deriv (v j) q +
      (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e q) * v j q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hmd := hserre.mdifferentiable hJ0 j
  have hraw := euler_rawCuspPullback hmd hq hq1
  rw [deriv_rawCuspPullback_eq_prefactor_mul j hq hq1 hnear] at hraw
  have hpderiv : deriv (fun z ↦ cuspPrefactor n r z * v j z) q =
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) * v j q +
        cuspPrefactor n r q * deriv (v j) q := by
    -- Unfold the relevant function application or subtype coercion to its scalar form.
    change deriv (cuspPrefactor n r * v j) q = _
    exact ((hasDerivAt_cuspPrefactor n r hq).mul hvq.hasDerivAt).deriv
  rw [hpderiv] at hraw
  have hstep := congrFun (hserre j) (widthOneCuspPoint q hq1 hq0)
  rw [hnext hq1 hq0, serreDerivative_apply,
    Filter.Eventually.self_of_nhds hnear hq1 hq0, heq hq1 hq0] at hstep
  have hstep' : cuspPrefactor n r q * v (j + 1) q =
      normalizedDerivOfComplex (J j) (widthOneCuspPoint q hq1 hq0) -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e q *
          (cuspPrefactor n r q * v j q) := by
    simpa only [cuspPrefactor, widthOneCuspPoint, div_eq_mul_inv] using hstep
  have hpref : cuspPrefactor n r q ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero n hq0)
  apply (mul_left_cancel₀ hpref)
  rw [mul_add, hstep', ← hraw]
  dsimp only [cuspPrefactor]
  field_simp [hq0]
  ring

private theorem shifted_serre_recurrence_at_zero
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {e : ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (hJ0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0)) (hserre : IsSerreJet k J)
    (hgerm : HasActualShiftedConvergentCuspJet n r J v) (he : HasActualE2CuspGerm e)
    (j : ℕ) :
    v (j + 1) 0 =
      (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12) * v j 0 := by
  let R : ℂ → ℂ := fun q ↦ q * deriv (v j) q +
    (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e q) * v j q
  have hq : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
  have hqNE : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hq, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (ne_of_gt hx : x ≠ 0)
  have hR : ContinuousAt R 0 := by
    dsimp only [R]
    exact (continuousAt_id.mul (hgerm.1 j).deriv.continuousAt).add
      ((continuousAt_const.sub (continuousAt_const.mul he.1.continuousAt)).mul
        (hgerm.1 j).continuousAt)
  have heq : (fun x : ℝ ↦ v (j + 1) (x : ℂ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun x : ℝ ↦ R (x : ℂ) := by
    have hpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
    have hball : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖(x : ℂ)‖ < 1 := by
      simpa [dist_eq_norm] using
        hq.eventually (Metric.ball_mem_nhds (0 : ℂ) Real.zero_lt_one)
    have han : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), AnalyticAt ℂ (v j) (x : ℂ) :=
      hq.eventually (hgerm.1 j).eventually_analyticAt
    have hnear := hqNE.eventually (eventually_nhds_of_eventually_nhdsNE (hgerm.2 j))
    have hnext := hqNE.eventually (hgerm.2 (j + 1))
    have heq := hqNE.eventually he.2.1
    filter_upwards [hpos, hball, han, hnear, hnext, heq] with x hx hx1 hxan hxnear hxnext hxeq
    have hslit : (x : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl (by simpa using hx)
    exact shifted_serre_recurrence_on_slit hJ0 hserre j hslit hx1 hxnear hxnext hxeq
      hxan.differentiableAt
  have hleft := (hgerm.1 (j + 1)).continuousAt.tendsto.comp hq
  have hright := hR.tendsto.comp hq
  have hzero := tendsto_nhds_unique (hleft.congr' heq) hright
  simpa [R, he.2.2] using hzero

/-- The native product formula identifies the actual discriminant with `q` times its cusp unit. -/
theorem discriminant_eq_qParam_mul_unit (τ : ℍ) :
    ModularForm.discriminant τ = Function.Periodic.qParam 1 τ *
      discriminantCuspUnit (Function.Periodic.qParam 1 τ) := by
  simpa [discriminantCuspUnit, ModularForm.eta_q] using
    ModularForm.discriminant_eq_q_prod τ

/-- Actual shifted convergent cusp germs acquire the integral leading shift under `Δ^m`. -/
theorem HasActualShiftedConvergentCuspJet.discriminantGauge
    {n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ}
    (hJ : HasActualShiftedConvergentCuspJet n r J v) (m : ℤ) :
    HasActualShiftedConvergentCuspJet (n + m) r
      (fun j => discriminantGauge m * J j)
      (fun j q => discriminantCuspUnit q ^ m * v j q) := by
  constructor
  · intro j
    exact (discriminantCuspUnit_analyticAt_zero.zpow (by simp)).mul (hJ.1 j)
  · intro j
    filter_upwards [hJ.2 j] with q hrep
    intro hq hq0
    -- Unfold the relevant function application or subtype coercion to its scalar form.
    change DiscriminantGaugeConjugacy.discriminantGauge m
      (widthOneCuspPoint q hq hq0) *
      J j (widthOneCuspPoint q hq hq0) = _
    rw [hrep hq hq0]
    -- Unfold the relevant function application or subtype coercion to its scalar form.
    change ModularForm.discriminant (widthOneCuspPoint q hq hq0) ^ m * _ = _
    rw [discriminant_eq_qParam_mul_unit, qParam_widthOneCuspPoint]
    -- Specify the scalar equality or domain membership used by this conversion.
    rw [show (q * discriminantCuspUnit q) ^ m *
        (Complex.exp (2 * Real.pi * Complex.I * r *
          (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n * v j q) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (widthOneCuspPoint q hq hq0 : ℂ)) *
          ((q * discriminantCuspUnit q) ^ m * (q ^ n * v j q)) by ring]
    rw [cuspGauge_mul_laurentFactor m n q (v j q) hq0]
    ring

/-- Actual Serre jets represented by analytic cusp germs, including the native `E₂` germ. -/
def HasActualShiftedSerreCuspJet (k n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ)
    (e : ℂ → ℂ) (v : ℕ → ℂ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0) ∧ IsSerreJet k J ∧
    HasActualShiftedConvergentCuspJet n r J v ∧ HasActualE2CuspGerm e

/-- Translating a finite Laurent principal part by an integral gauge keeps it finite. -/
theorem finite_principalPart_shift (m : ℤ) {S : Set ℤ} (hS : S.Finite) :
    {n | n < 0 ∧ n ∈ (fun j : ℤ => j + m) '' S}.Finite := by
  exact ((hS.image fun j : ℤ => j + m).subset fun _ hn => hn.2)

/-- At gauge zero every jet, equation, and order is literally unchanged. -/
@[simp] theorem discriminantGaugeJetLinearEquiv_zero_apply (J : ℕ → ℍ → ℂ) :
    discriminantGaugeJetLinearEquiv 0 J = J := by
  funext n τ
  simp [discriminantGaugeJetLinearEquiv]

/-- The required negative-gauge consumer: `Δ⁻¹·Δ` is the actual weight-zero constant one. -/
theorem discriminantGauge_neg_one_mul_discriminant :
    discriminantGauge (-1) * ModularForm.discriminant = 1 := by
  ext τ
  simp [discriminantGauge, ModularForm.discriminant_ne_zero τ]

/-- The native equation `∂₁₂Δ=0` and the gauge `m=-1` give the constant weight-zero solution. -/
theorem discriminant_to_constant_solution :
    serreDerivative 0 (discriminantGauge (-1) * ModularForm.discriminant) = 0 := by
  rw [discriminantGauge_neg_one_mul_discriminant, serreDerivative_one]

/-- Gauging the constant solution back by `m=1` recovers the discriminant. -/
theorem constant_solution_to_discriminant : discriminantGauge 1 * 1 = ModularForm.discriminant := by
  ext τ
  simp [discriminantGauge]

/-- The polynomial contributed by the first `j` changing-weight Serre steps. -/
@[expose] public def serreIndicialFactor (k : ℤ) (j : ℕ) (X : ℂ) : ℂ :=
  ∏ t ∈ Finset.range j, (X - ((k + 2 * (t : ℤ) : ℤ) : ℂ) / 12)

/-- The indicial polynomial of a monic Serre equation from its cusp coefficient values. -/
@[expose] public def serreIndicialPolynomial (k : ℤ) (s : ℕ)
    (b0 : Fin s → ℂ) (X : ℂ) : ℂ :=
  serreIndicialFactor k s X + ∑ j : Fin s, b0 j * serreIndicialFactor k j.val X

theorem serreIndicialFactor_shift (k m : ℤ) (j : ℕ) (X : ℂ) :
    serreIndicialFactor (k + gaugeWeight m) j (X + m) = serreIndicialFactor k j X := by
  apply Finset.prod_congr rfl
  intro t _
  simp only [gaugeWeight]
  push_cast
  ring

theorem serreIndicialFactor_succ (k : ℤ) (j : ℕ) (X : ℂ) :
    serreIndicialFactor k (j + 1) X =
      serreIndicialFactor k j X * (X - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12) := by
  simp [serreIndicialFactor, Finset.prod_range_succ]

/-- The actual Serre jet and its analytic cusp germs determine every leading coefficient. -/
theorem HasActualShiftedSerreCuspJet.value_zero
    {k n : ℤ} {r c : ℂ} {J : ℕ → ℍ → ℂ} {e : ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (hJ : HasActualShiftedSerreCuspJet k n r J e v)
    (hv0 : v 0 0 = c) (j : ℕ) :
    v j 0 = serreIndicialFactor k j ((n : ℂ) + r) * c := by
  induction j with
  | zero => simpa [serreIndicialFactor] using hv0
  | succ j ih =>
      rw [shifted_serre_recurrence_at_zero hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2 j,
        ih, serreIndicialFactor_succ]
      ring

/-- The indicial polynomial translates by the same integer as the actual gauge conjugacy. -/
theorem serreIndicialPolynomial_shift (k m : ℤ) (s : ℕ)
    (b0 : Fin s → ℂ) (X : ℂ) :
    serreIndicialPolynomial (k + gaugeWeight m) s b0 (X + m) =
      serreIndicialPolynomial k s b0 X := by
  simp only [serreIndicialPolynomial, serreIndicialFactor_shift]

/-- The order-two specialization, with completely arbitrary constant lower coefficients. -/
theorem serreIndicialPolynomial_two_shift (k m : ℤ) (b0 b1 X : ℂ) :
    serreIndicialPolynomial (k + gaugeWeight m) 2 ![b0, b1] (X + m) =
      serreIndicialPolynomial k 2 ![b0, b1] X :=
  serreIndicialPolynomial_shift k m 2 ![b0, b1] X

/-- Cusp-holomorphic lower coefficients evaluated on actual width-one cusp coordinates. -/
def HasActualCuspCoefficientGerms {s : ℕ} (b : Fin s → ℍ → ℂ)
    (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ) : Prop :=
  (∀ j, AnalyticAt ℂ (β j) 0) ∧ (∀ j, β j 0 = b0 j) ∧
    ∀ j, ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      b j (widthOneCuspPoint q hq hq0) = β j q

/-- Disc-wide coefficient representatives specialize to the local coefficient-germ interface. -/
theorem HasActualCuspCoefficientGerms.of_disc {s : ℕ} {b : Fin s → ℍ → ℂ}
    {b0 : Fin s → ℂ} {β : Fin s → ℂ → ℂ}
    (hβ : ∀ j, AnalyticAt ℂ (β j) 0) (hβ0 : ∀ j, β j 0 = b0 j)
    (hrep : ∀ j q (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      b j (widthOneCuspPoint q hq hq0) = β j q) :
    HasActualCuspCoefficientGerms b b0 β :=
  ⟨hβ, hβ0, fun j => Filter.Eventually.of_forall (hrep j)⟩

/-- The actual monic equation becomes the corresponding punctured analytic cusp equation. -/
private theorem actual_cusp_monic_eq_zero {n : ℤ} {r : ℂ} {s : ℕ}
    {b : Fin s → ℍ → ℂ} {β : Fin s → ℂ → ℂ}
    {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ}
    (heq : monicSerreOperator s b J = 0) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hs : J s (widthOneCuspPoint q hq hq0) =
      Complex.exp (2 * Real.pi * Complex.I * r *
        (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n * v s q)
    (hj : ∀ j : Fin s, J j.val (widthOneCuspPoint q hq hq0) =
      Complex.exp (2 * Real.pi * Complex.I * r *
        (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n * v j.val q)
    (hb : ∀ j : Fin s, b j (widthOneCuspPoint q hq hq0) = β j q) :
    v s q + ∑ j : Fin s, β j q * v j.val q = 0 := by
  have heqτ := congrFun heq (widthOneCuspPoint q hq hq0)
  simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
    Pi.zero_apply] at heqτ
  have hpref : Complex.exp
      (2 * Real.pi * Complex.I * r * (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero n hq0)
  apply (mul_eq_zero.mp ?_).resolve_left hpref
  calc
    Complex.exp (2 * Real.pi * Complex.I * r *
          (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n *
        (v s q + ∑ j : Fin s, β j q * v j.val q) =
        J s (widthOneCuspPoint q hq hq0) +
          ∑ j : Fin s, b j (widthOneCuspPoint q hq hq0) *
            J j.val (widthOneCuspPoint q hq hq0) := by
      rw [hs]
      simp_rw [hj, hb]
      rw [mul_add, Finset.mul_sum]
      apply congrArg
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := heqτ

/-- An actual shifted convergent Serre jet solving the full equation satisfies its indicial test. -/
theorem indicial_eq_zero_of_actual_cusp_solution (k n : ℤ) (r : ℂ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ)
    (J : ℕ → ℍ → ℂ) (e : ℂ → ℂ) (v : ℕ → ℂ → ℂ) (c : ℂ)
    (hJ : HasActualShiftedSerreCuspJet k n r J e v)
    (hv0 : v 0 0 = c) (hc : c ≠ 0)
    (hb : HasActualCuspCoefficientGerms b b0 β)
    (heq : monicSerreOperator s b J = 0) :
    serreIndicialPolynomial k s b0 ((n : ℂ) + r) = 0 := by
  let E : ℂ → ℂ := fun q => v s q + ∑ j : Fin s, β j q * v j.val q
  have hEcont : ContinuousAt E 0 := by
    apply ContinuousAt.add (hJ.2.2.1.1 s).continuousAt
    have hsum (S : Finset (Fin s)) :
        ContinuousAt (fun q => ∑ j ∈ S, β j q * v j.val q) 0 := by
      induction S using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)
      | @insert j S hj ih =>
          simp only [Finset.sum_insert hj]
          exact ((hb.1 j).continuousAt.mul (hJ.2.2.1.1 j).continuousAt).add ih
    simpa using hsum Finset.univ
  have hEpunc : E =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
    have hballNhds : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ Metric.ball 0 1 :=
      Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
    have hball : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Metric.ball 0 1 :=
      hballNhds.filter_mono nhdsWithin_le_nhds
    have hjs : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ j : Fin s,
        ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
          J j.val (widthOneCuspPoint q hq hq0) =
            Complex.exp (2 * Real.pi * Complex.I * r *
              (widthOneCuspPoint q hq hq0 : ℂ)) * q ^ n * v j.val q :=
      Filter.eventually_all.mpr (fun j => hJ.2.2.1.2 j.val)
    have hbs : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ j : Fin s,
        ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
          b j (widthOneCuspPoint q hq hq0) = β j q :=
      Filter.eventually_all.mpr hb.2.2
    filter_upwards [hball, self_mem_nhdsWithin, hJ.2.2.1.2 s, hjs, hbs]
      with q hq hq0 hs hjs hbs
    have hq1 : ‖q‖ < 1 := by simpa using hq
    have hne : q ≠ 0 := by simpa using hq0
    exact actual_cusp_monic_eq_zero heq hq1 hne (hs hq1 hne)
      (fun j => hjs j hq1 hne) (fun j => hbs j hq1 hne)
  have hEfull : E =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
    (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hEcont
      continuousAt_const).1 hEpunc
  have hE0 : E 0 = 0 := hEfull.eq_of_nhds
  have hfactor (j : ℕ) := hJ.value_zero hv0 j
  simp only [E, hb.2.1, hfactor] at hE0
  have hmul : serreIndicialPolynomial k s b0 ((n : ℂ) + r) * c = 0 := by
    rw [serreIndicialPolynomial, add_mul, Finset.sum_mul]
    convert hE0 using 1
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (mul_eq_zero.mp hmul).resolve_right hc

end TauCeti.DiscriminantGaugeConjugacy

end
end

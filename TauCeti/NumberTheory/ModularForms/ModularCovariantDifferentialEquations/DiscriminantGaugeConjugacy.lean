/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
public import TauCeti.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable

/-!
# Integral discriminant gauges for modular differential equations

Multiplication by an integral power of the modular discriminant conjugates changing-weight
Serre jets.  Negative powers are allowed because the discriminant has no zero on the upper
half-plane. The resulting linear equivalence acts on every coordinate of the holomorphic
kernel of an arbitrary full monic Serre operator, with inverse multiplication by the opposite
integer power.

At the width-one cusp, the native `E₂` germ is constructed from Mathlib's Fourier expansion.
Starting with the analytic germ of the actual solution, the changing-weight Serre recurrence
constructs the subsequent germs and determines the indicial polynomial. Multiplication by Δ^m
shifts its integral leading index and indicial variable by m, preserving the leading coefficient.
No boundedness or cuspidality claim is made for negative powers.
-/

public section
noncomputable section

open UpperHalfPlane ModularForm Derivative TauCeti.ModularForm TauCeti.SerreDerivative
open scoped BigOperators Manifold Topology

namespace TauCeti.DiscriminantGaugeConjugacy

/-- The nowhere-vanishing scalar gauge given by an integral power of the discriminant. -/
def discriminantGauge (m : ℤ) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ m

/-- The discriminant gauge has weight `12m`. -/
def gaugeWeight (m : ℤ) : ℤ := 12 * m

@[simp] theorem discriminantGauge_apply (m : ℤ) (τ : ℍ) :
    discriminantGauge m τ = ModularForm.discriminant τ ^ m := by rfl

/-- The scalar discriminant gauge is the pointwise integer power as a function. -/
theorem discriminantGauge_eq_zpow (m : ℤ) :
    discriminantGauge m = ModularForm.discriminant ^ m := by
  funext τ
  rfl

@[simp] theorem gaugeWeight_def (m : ℤ) : gaugeWeight m = 12 * m := by rfl

theorem discriminantGauge_ne_zero (m : ℤ) (τ : ℍ) : discriminantGauge m τ ≠ 0 :=
  zpow_ne_zero m (ModularForm.discriminant_ne_zero τ)

private theorem discriminant_pow_mdifferentiable (n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (fun τ : ℍ => ModularForm.discriminant τ ^ n) :=
  CuspForm.discriminant.holo'.pow n

/-- Every integral discriminant gauge is holomorphic on the upper half-plane. -/
theorem discriminantGauge_mdifferentiable (m : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (discriminantGauge m) := by
  cases m with
  | ofNat n =>
      unfold discriminantGauge
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
        discriminant_pow_mdifferentiable n
  | negSucc n =>
      have hpow := discriminant_pow_mdifferentiable (n + 1)
      have hnz : ∀ τ : ℍ, ModularForm.discriminant τ ^ (n + 1) ≠ 0 :=
        fun τ => pow_ne_zero _ (ModularForm.discriminant_ne_zero τ)
      unfold discriminantGauge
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
      unfold gaugeWeight discriminantGauge
      -- `Int.ofNat n` is the integer cast of `n`; give the cast form to the zpow rewrite.
      change serreDerivative (((12 * (n : ℤ) : ℤ) : ℂ))
        (fun τ : ℍ => ModularForm.discriminant τ ^ (n : ℤ)) = 0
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
      unfold gaugeWeight discriminantGauge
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

theorem isSerreJet_iff (k : ℤ) (J : ℕ → ℍ → ℂ) :
    IsSerreJet k J ↔ ∀ n, J (n + 1) =
      serreDerivative (((k + 2 * (n : ℤ) : ℤ) : ℂ)) (J n) := by rfl

/-- Holomorphy of the initial entry propagates through every changing-weight Serre step. -/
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
  dsimp only
  rw [hJ n]
  rw [← hmul]
  congr 2
  simp only [gaugeWeight]
  push_cast
  ring

/-- Adding integral gauge exponents multiplies their scalar gauge functions. -/
theorem discriminantGauge_add (m n : ℤ) :
    discriminantGauge (m + n) = discriminantGauge m * discriminantGauge n := by
  ext τ
  exact zpow_add₀ (ModularForm.discriminant_ne_zero τ) m n

@[simp] theorem discriminantGauge_zero : discriminantGauge 0 = 1 := by
  ext τ
  simp [discriminantGauge]

/-- The first positive discriminant gauge is the discriminant itself. -/
@[simp] theorem discriminantGauge_one :
    discriminantGauge 1 = ModularForm.discriminant := by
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
    discriminantGaugeJetLinearEquiv m J j τ = ModularForm.discriminant τ ^ m * J j τ := by
  rfl

@[simp] theorem discriminantGaugeJetLinearEquiv_symm_apply (m : ℤ) (J : ℕ → ℍ → ℂ)
    (j : ℕ) (τ : ℍ) :
    (discriminantGaugeJetLinearEquiv m).symm J j τ =
      ModularForm.discriminant τ ^ (-m) * J j τ := by
  rfl

/-- The full monic expression with arbitrary scalar lower coefficients. -/
def monicSerreOperator (s : ℕ) (b : Fin s → ℍ → ℂ)
    (J : ℕ → ℍ → ℂ) : ℍ → ℂ :=
  J s + ∑ j : Fin s, b j * J j.val

@[simp] theorem monicSerreOperator_apply (s : ℕ) (b : Fin s → ℍ → ℂ)
    (J : ℕ → ℍ → ℂ) (τ : ℍ) :
    monicSerreOperator s b J τ = J s τ + ∑ j : Fin s, b j τ * J j.val τ := by
  simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]

/-- Integral discriminant gauge multiplication conjugates the full monic expression. -/
theorem monicSerreOperator_discriminantGauge (m : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : ℕ → ℍ → ℂ) :
    monicSerreOperator s b ((discriminantGaugeJetLinearEquiv m) J) =
      discriminantGauge m * monicSerreOperator s b J := by
  ext τ
  simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
  simp only [discriminantGaugeJetLinearEquiv_apply, discriminantGauge_apply]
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

theorem isHolomorphicMonicSolution_iff (k : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : ℕ → ℍ → ℂ) :
    IsHolomorphicMonicSolution k s b J ↔
      (∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J n)) ∧
        IsSerreJet k J ∧ monicSerreOperator s b J = 0 := by rfl

/-- The zero jet is a holomorphic monic solution. -/
theorem isHolomorphicMonicSolution_zero (k : ℤ) (s : ℕ) (b : Fin s → ℍ → ℂ) :
    IsHolomorphicMonicSolution k s b 0 := by
  refine ⟨fun _ => mdifferentiable_const, ?_, ?_⟩
  · intro n
    have hD : normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
      simpa only [Pi.zero_def] using normalizedDerivOfComplex_const (0 : ℂ)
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
    simp only [Pi.add_apply]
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
    simp only [Pi.smul_apply]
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
    J ∈ holomorphicMonicSolutionSpace k s b ↔ IsHolomorphicMonicSolution k s b J := by rfl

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
      · -- The equivalence coercion evaluates its coordinatewise `toFun`; cancel weights afterward.
        change IsSerreJet k (fun n => discriminantGauge (-m) * (J : ℕ → ℍ → ℂ) n)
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
      ModularForm.discriminant τ ^ m * (J : ℕ → ℍ → ℂ) j τ := by
  rfl

@[simp] theorem discriminantGaugeSolutionEquiv_symm_apply (k m : ℤ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (J : holomorphicMonicSolutionSpace (k + gaugeWeight m) s b)
    (j : ℕ) (τ : ℍ) :
    (((discriminantGaugeSolutionEquiv k m s b).symm J :
      holomorphicMonicSolutionSpace k s b) : ℕ → ℍ → ℂ) j τ =
      ModularForm.discriminant τ ^ (-m) * (J : ℕ → ℍ → ℂ) j τ := by
  rfl

/-- The discriminant gauge has its actual integral modular weight for every integral power. -/
theorem discriminantGauge_slash (m : ℤ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    discriminantGauge m ∣[gaugeWeight m] γ = discriminantGauge m := by
  have hΔ : ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant := by
    rw [ModularForm.SL_slash]
    exact CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩
  rw [discriminantGauge_eq_zpow]
  rw [show gaugeWeight m = m * 12 by simp [gaugeWeight, mul_comm],
    ModularForm.zpow_slash_SL2, hΔ]

/-- The scalar slash law is transported from weight `k` to weight `k+12m`. -/
theorem discriminantGauge_mul_slash (m k : ℤ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (f : ℍ → ℂ) :
    (discriminantGauge m * f) ∣[k + gaugeWeight m] γ =
      discriminantGauge m * (f ∣[k] γ) := by
  rw [add_comm, ModularForm.mul_slash_SL2, discriminantGauge_slash]

/-- An integral discriminant gauge preserves the scalar multiplier and shifts the slash weight. -/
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

/-- Algebraic transport of a punctured `q`-germ by the actual discriminant cusp unit. -/
theorem cuspGauge_mul_laurentFactor (m n : ℤ) (q v : ℂ) (hq : q ≠ 0) :
    (q * discriminantCuspUnit q) ^ m * (q ^ n * v) =
      q ^ (n + m) * (discriminantCuspUnit q ^ m * v) := by
  rw [mul_zpow, zpow_add₀ hq]
  ring

/-- A convergent punctured Laurent germ with a specified nonzero leading coefficient. -/
def HasLaurentLeadingGerm (F : ℂ → ℂ) (n : ℤ) (c : ℂ) : Prop :=
  ∃ unit : ℂ → ℂ, AnalyticAt ℂ unit 0 ∧ unit 0 = c ∧ c ≠ 0 ∧
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), F q = q ^ n * unit q

theorem hasLaurentLeadingGerm_iff (F : ℂ → ℂ) (n : ℤ) (c : ℂ) :
    HasLaurentLeadingGerm F n c ↔ ∃ unit : ℂ → ℂ,
      AnalyticAt ℂ unit 0 ∧ unit 0 = c ∧ c ≠ 0 ∧
        ∀ᶠ q in 𝓝[≠] (0 : ℂ), F q = q ^ n * unit q := by rfl

/-- The actual cusp action by `Δ^m` in the native `q·unit` coordinate. -/
def cuspGaugeAction (m : ℤ) (F : ℂ → ℂ) (q : ℂ) : ℂ :=
  (q * discriminantCuspUnit q) ^ m * F q

@[simp] theorem cuspGaugeAction_apply (m : ℤ) (F : ℂ → ℂ) (q : ℂ) :
    cuspGaugeAction m F q = (q * discriminantCuspUnit q) ^ m * F q := by rfl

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
    rw [cuspGaugeAction_apply]
    rw [hqF, cuspGauge_mul_laurentFactor m n q (v q) hq0]

/-- Actual upper-half-plane functions represented by shifted convergent width-one cusp germs. -/
def HasActualShiftedConvergentCuspJet (n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ)
    (v : ℕ → ℂ → ℂ) : Prop :=
  (∀ j, AnalyticAt ℂ (v j) 0) ∧
    ∀ j, ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
    J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq hq0) =
      Complex.exp (2 * Real.pi * Complex.I * r *
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v j q

theorem hasActualShiftedConvergentCuspJet_iff (n : ℤ) (r : ℂ)
    (J : ℕ → ℍ → ℂ) (v : ℕ → ℂ → ℂ) :
    HasActualShiftedConvergentCuspJet n r J v ↔ (∀ j, AnalyticAt ℂ (v j) 0) ∧
      ∀ j, ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
        J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0) =
            Complex.exp (2 * Real.pi * Complex.I * r *
              (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
                1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v j q := by rfl

/-- Disc-wide representatives specialize to the local analytic cusp-jet interface. -/
theorem HasActualShiftedConvergentCuspJet.of_disc {n : ℤ} {r : ℂ}
    {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ} (hv : ∀ j, AnalyticAt ℂ (v j) 0)
    (hrep : ∀ j q (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq hq0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v j q) :
    HasActualShiftedConvergentCuspJet n r J v :=
  ⟨hv, fun j => Filter.Eventually.of_forall (hrep j)⟩

private def cuspPrefactor (n : ℤ) (r q : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r * Function.Periodic.invQParam 1 q) * q ^ n

private theorem hasDerivAt_cuspPrefactor (n : ℤ) (r : ℂ) {q : ℂ}
    (hq : q ∈ Complex.slitPlane) :
    HasDerivAt (cuspPrefactor n r)
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hinv := TauCeti.UpperHalfPlane.hasDerivAt_invQParam_one hq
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
  · unfold cuspPrefactor
    rw [zpow_sub_one₀ hq0]
    ring

private theorem deriv_rawCuspPullback_eq_prefactor_mul
    {n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ}
    (j : ℕ) {q : ℂ} (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1)
    (hnear : ∀ᶠ z in 𝓝 q, ∀ (hz : ‖z‖ < 1) (hz0 : z ≠ 0),
      J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one z hz hz0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one z hz hz0 : ℂ)) * z ^ n * v j z) :
    deriv (TauCeti.UpperHalfPlane.rawCuspPullback (J j)) q =
      deriv (fun z ↦ cuspPrefactor n r z * v j z) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hball : ∀ᶠ z in nhds q, z ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : ℂ) 1 by simpa using hq1)
  have hne : ∀ᶠ z in nhds q, z ≠ 0 := eventually_ne_nhds hq0
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hball, hne, hnear] with z hzmem hz0 hzrep
  have hz : ‖z‖ < 1 := by simpa using hzmem
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one Real.zero_lt_one hz hz0
  have hpoint : UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 z) =
      TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one z hz hz0 := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    exact (TauCeti.UpperHalfPlane.coe_invQParamUpperHalfPlaneOfNormLtOne
      1 zero_lt_one z hz hz0).symm
  rw [TauCeti.UpperHalfPlane.rawCuspPullback_apply, hpoint, hzrep hz hz0]
  simp only [TauCeti.UpperHalfPlane.coe_invQParamUpperHalfPlaneOfNormLtOne,
    cuspPrefactor]

/-- The native weight-two Eisenstein series represented by an analytic width-one cusp germ. -/
def HasActualE2CuspGerm (e : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ e 0 ∧
    (∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      EisensteinSeries.E2
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0) = e q) ∧ e 0 = 1

theorem hasActualE2CuspGerm_iff (e : ℂ → ℂ) :
    HasActualE2CuspGerm e ↔ AnalyticAt ℂ e 0 ∧
      (∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
        EisensteinSeries.E2
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0) = e q) ∧ e 0 = 1 := by rfl

/-- A disc-wide Eisenstein representative supplies the local germ interface. -/
theorem HasActualE2CuspGerm.of_disc {e : ℂ → ℂ} (he : AnalyticAt ℂ e 0)
    (hrep : ∀ q (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      EisensteinSeries.E2
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0) = e q) (he0 : e 0 = 1) :
    HasActualE2CuspGerm e := ⟨he, Filter.Eventually.of_forall hrep, he0⟩

/-- The native analytic width-one cusp germ of Mathlib's weight-two Eisenstein series. -/
def e2CuspGerm : ℂ → ℂ :=
  _root_.UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2

theorem e2CuspGerm_analyticAt_zero : AnalyticAt ℂ e2CuspGerm 0 := by
  unfold e2CuspGerm _root_.UpperHalfPlane.cuspFunction
  exact TauCeti.UpperHalfPlane.analyticAt_cuspFunction_zero_of_eventually_mdifferentiableAt
    zero_lt_one EisensteinSeries.E2_periodic
    (Filter.Eventually.of_forall fun z => E2_mdifferentiable z)
    EisensteinSeries.isBoundedAtImInfty_E2

@[simp] theorem e2CuspGerm_zero : e2CuspGerm 0 = 1 := by
  rw [e2CuspGerm,
    _root_.UpperHalfPlane.cuspFunction_apply_zero zero_lt_one
      e2CuspGerm_analyticAt_zero EisensteinSeries.E2_periodic]
  exact EisensteinSeries.tendsto_E2_atImInfty.limUnder_eq

/-- The cusp germ evaluates to `E₂` at the canonical width-one logarithmic lift. -/
theorem E2_invQParamUpperHalfPlaneOfNormLtOne_eq_e2CuspGerm
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    EisensteinSeries.E2
      (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq hq0) = e2CuspGerm q := by
  have him : 0 < (Function.Periodic.invQParam 1 q).im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq hq0
  have hpoint : _root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q) =
      TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq hq0 := by
    apply _root_.UpperHalfPlane.ext
    rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos him]
    exact (TauCeti.UpperHalfPlane.coe_invQParamUpperHalfPlaneOfNormLtOne
      1 zero_lt_one q hq hq0).symm
  rw [e2CuspGerm, _root_.UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
    Function.comp_apply, hpoint]

/-- The native germ has the A7 Fourier expansion `1 - 24 ∑ₙ₌₁ σ₁(n) qⁿ`. -/
theorem e2CuspGerm_eq_tsum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    e2CuspGerm q = 1 - 24 * ∑' n : ℕ+, ArithmeticFunction.sigma 1 n * q ^ (n : ℕ) := by
  rw [← E2_invQParamUpperHalfPlaneOfNormLtOne_eq_e2CuspGerm q hq hq0,
    EisensteinSeries.E2_eq_tsum_cexp]
  apply congrArg (fun z : ℂ => 1 - 24 * z)
  apply tsum_congr
  intro n
  congr 1
  have hqParam :=
    TauCeti.UpperHalfPlane.qParam_invQParamUpperHalfPlaneOfNormLtOne
      1 zero_lt_one q hq hq0
  simpa [Function.Periodic.qParam] using
    congrArg (fun z : ℂ => z ^ (n : ℕ)) hqParam

/-- The native `E₂` cusp expansion is a proved conclusion, not caller-supplied germ data. -/
theorem hasActualE2CuspGerm_e2CuspGerm : HasActualE2CuspGerm e2CuspGerm := by
  refine ⟨e2CuspGerm_analyticAt_zero, Filter.Eventually.of_forall ?_, e2CuspGerm_zero⟩
  intro q hq hq0
  exact E2_invQParamUpperHalfPlaneOfNormLtOne_eq_e2CuspGerm q hq hq0

/-- The analytic cusp germs forced by an initial germ and the changing-weight Serre recurrence. -/
def shiftedSerreCuspGerm (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => v₀
  | j + 1 => fun q => q * deriv (shiftedSerreCuspGerm k n r v₀ j) q +
      (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e2CuspGerm q) *
        shiftedSerreCuspGerm k n r v₀ j q

@[simp] theorem shiftedSerreCuspGerm_zero (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) :
    shiftedSerreCuspGerm k n r v₀ 0 = v₀ := by rfl

@[simp] theorem shiftedSerreCuspGerm_succ (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ)
    (j : ℕ) (q : ℂ) :
    shiftedSerreCuspGerm k n r v₀ (j + 1) q =
      q * deriv (shiftedSerreCuspGerm k n r v₀ j) q +
        (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e2CuspGerm q) *
          shiftedSerreCuspGerm k n r v₀ j q := by rfl

/-- Analyticity of the initial germ propagates to every germ forced by the Serre recurrence. -/
theorem shiftedSerreCuspGerm_analyticAt_zero {k n : ℤ} {r : ℂ} {v₀ : ℂ → ℂ}
    (hv₀ : AnalyticAt ℂ v₀ 0) :
    ∀ j, AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) 0 := by
  intro j
  induction j with
  | zero => simpa using hv₀
  | succ j ih =>
      change AnalyticAt ℂ (fun q =>
        q * deriv (shiftedSerreCuspGerm k n r v₀ j) q +
          (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e2CuspGerm q) *
            shiftedSerreCuspGerm k n r v₀ j q) 0
      exact (analyticAt_id.mul ih.deriv).add
        ((analyticAt_const.sub
          (analyticAt_const.mul e2CuspGerm_analyticAt_zero)).mul ih)

theorem shiftedSerreCuspGerm_succ_apply_zero
    (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) (j : ℕ) :
    shiftedSerreCuspGerm k n r v₀ (j + 1) 0 =
      (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12) *
        shiftedSerreCuspGerm k n r v₀ j 0 := by
  simp only [shiftedSerreCuspGerm_succ, zero_mul, zero_add, e2CuspGerm_zero, mul_one]

/-- Initial analytic cusp data for an actual Serre jet. All later germs are constructed rather
than supplied by the caller. -/
def HasActualShiftedInitialSerreCuspGerm (k n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ)
    (v₀ : ℂ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0) ∧ IsSerreJet k J ∧ AnalyticAt ℂ v₀ 0 ∧
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      J 0 (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq hq0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v₀ q

theorem hasActualShiftedInitialSerreCuspGerm_iff
    (k n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ) (v₀ : ℂ → ℂ) :
    HasActualShiftedInitialSerreCuspGerm k n r J v₀ ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0) ∧ IsSerreJet k J ∧ AnalyticAt ℂ v₀ 0 ∧
        ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
          J 0 (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0) =
            Complex.exp (2 * Real.pi * Complex.I * r *
              (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
                1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v₀ q := by rfl

/-- Every cusp germ forced by the actual initial datum is analytic at the cusp. -/
theorem HasActualShiftedInitialSerreCuspGerm.germs_analyticAt_zero
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasActualShiftedInitialSerreCuspGerm k n r J v₀) (j : ℕ) :
    AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) 0 :=
  shiftedSerreCuspGerm_analyticAt_zero hJ.2.2.1 j

/-- One actual Serre step has the cusp germ forced by the analytic recurrence. -/
private theorem shifted_serre_next_on_slit
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v : ℂ → ℂ}
    (hJ₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0)) (hserre : IsSerreJet k J)
    (j : ℕ) {q : ℂ} (hq : q ∈ Complex.slitPlane) (hq₁ : ‖q‖ < 1)
    (hnear : ∀ᶠ z in 𝓝 q, ∀ (hz : ‖z‖ < 1) (hz₀ : z ≠ 0),
      J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one z hz hz₀) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one z hz hz₀ : ℂ)) * z ^ n * v z)
    (hvq : DifferentiableAt ℂ v q) :
    J (j + 1) (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
      1 zero_lt_one q hq₁ (Complex.slitPlane_ne_zero hq)) =
      Complex.exp (2 * Real.pi * Complex.I * r *
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq₁ (Complex.slitPlane_ne_zero hq) : ℂ)) * q ^ n *
        (q * deriv v q +
          (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e2CuspGerm q) * v q) := by
  have hq₀ : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hmd := hserre.mdifferentiable hJ₀ j
  have hraw := TauCeti.UpperHalfPlane.euler_rawCuspPullback hmd hq hq₁
  have hderiv := deriv_rawCuspPullback_eq_prefactor_mul
    (v := fun _ => v) j hq hq₁ (by simpa using hnear)
  rw [hderiv] at hraw
  have hpderiv : deriv (fun z ↦ cuspPrefactor n r z * v z) q =
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) * v q +
        cuspPrefactor n r q * deriv v q := by
    exact ((hasDerivAt_cuspPrefactor n r hq).mul hvq.hasDerivAt).deriv
  rw [hpderiv] at hraw
  have hstep := congrFun (hserre j)
    (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
      1 zero_lt_one q hq₁ hq₀)
  rw [serreDerivative_apply, Filter.Eventually.self_of_nhds hnear hq₁ hq₀,
    E2_invQParamUpperHalfPlaneOfNormLtOne_eq_e2CuspGerm] at hstep
  have hstep' :
      J (j + 1) (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq₁ hq₀) =
        normalizedDerivOfComplex (J j)
            (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
              1 zero_lt_one q hq₁ hq₀) -
          ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e2CuspGerm q *
            (cuspPrefactor n r q * v q) := by
    simpa only [cuspPrefactor,
      TauCeti.UpperHalfPlane.coe_invQParamUpperHalfPlaneOfNormLtOne,
      div_eq_mul_inv] using hstep
  rw [hstep', ← hraw]
  dsimp only [cuspPrefactor]
  simp only [TauCeti.UpperHalfPlane.coe_invQParamUpperHalfPlaneOfNormLtOne]
  field_simp [hq₀]
  ring

/-- On the canonical logarithm branch, the actual Serre jet is represented by the recursively
constructed germs. This is derived from the single initial germ. -/
theorem HasActualShiftedInitialSerreCuspGerm.eventually_eq_shiftedSerreCuspGerm_on_slit
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasActualShiftedInitialSerreCuspGerm k n r J v₀) (j : ℕ) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq₁ : ‖q‖ < 1) (hq₀ : q ≠ 0),
      q ∈ Complex.slitPlane →
      J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq₁ hq₀) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq₁ hq₀ : ℂ)) * q ^ n *
          shiftedSerreCuspGerm k n r v₀ j q := by
  induction j with
  | zero =>
      filter_upwards [hJ.2.2.2] with q hq
      intro hq₁ hq₀ _
      simpa using hq hq₁ hq₀
  | succ j ih =>
      have hnear := eventually_nhdsNE_eventually_nhds_iff.mpr ih
      have han : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
          AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) q :=
        (hJ.germs_analyticAt_zero j).eventually_analyticAt.filter_mono nhdsWithin_le_nhds
      filter_upwards [hnear, han] with q hqnear hqan
      intro hq₁ hq₀ hqslit
      have hrep : ∀ᶠ z in 𝓝 q, ∀ (hz₁ : ‖z‖ < 1) (hz₀ : z ≠ 0),
          J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one z hz₁ hz₀) =
            Complex.exp (2 * Real.pi * Complex.I * r *
              (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
                1 zero_lt_one z hz₁ hz₀ : ℂ)) * z ^ n *
              shiftedSerreCuspGerm k n r v₀ j z := by
        filter_upwards [hqnear, Complex.isOpen_slitPlane.mem_nhds hqslit]
          with z hz hzslit
        intro hz₁ hz₀
        exact hz hz₁ hz₀ hzslit
      simpa only [shiftedSerreCuspGerm_succ] using
        shifted_serre_next_on_slit hJ.1 hJ.2.1 j hqslit hq₁ hrep hqan.differentiableAt

private theorem shifted_serre_recurrence_on_slit
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {e : ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (hJ0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0)) (hserre : IsSerreJet k J)
    (j : ℕ) {q : ℂ} (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1)
    (hnear : ∀ᶠ z in 𝓝 q, ∀ (hz : ‖z‖ < 1) (hz0 : z ≠ 0),
      J j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one z hz hz0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one z hz hz0 : ℂ)) * z ^ n * v j z)
    (hnext : ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      J (j + 1) (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq hq0) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v (j + 1) q)
    (heq : ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      EisensteinSeries.E2
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0) = e q)
    (hvq : DifferentiableAt ℂ (v j) q) :
    v (j + 1) q = q * deriv (v j) q +
      (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e q) * v j q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hmd := hserre.mdifferentiable hJ0 j
  have hraw := TauCeti.UpperHalfPlane.euler_rawCuspPullback hmd hq hq1
  rw [deriv_rawCuspPullback_eq_prefactor_mul j hq hq1 hnear] at hraw
  have hpderiv : deriv (fun z ↦ cuspPrefactor n r z * v j z) q =
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) * v j q +
        cuspPrefactor n r q * deriv (v j) q := by
    exact ((hasDerivAt_cuspPrefactor n r hq).mul hvq.hasDerivAt).deriv
  rw [hpderiv] at hraw
  have hstep := congrFun (hserre j)
    (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
      1 zero_lt_one q hq1 hq0)
  rw [hnext hq1 hq0, serreDerivative_apply,
    Filter.Eventually.self_of_nhds hnear hq1 hq0, heq hq1 hq0] at hstep
  have hstep' : cuspPrefactor n r q * v (j + 1) q =
      normalizedDerivOfComplex (J j)
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq1 hq0) -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 * e q *
          (cuspPrefactor n r q * v j q) := by
    simpa only [cuspPrefactor,
      TauCeti.UpperHalfPlane.coe_invQParamUpperHalfPlaneOfNormLtOne, div_eq_mul_inv] using hstep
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
    have hnear := hqNE.eventually (eventually_nhdsNE_eventually_nhds_iff.mpr (hgerm.2 j))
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
    simp only [Pi.mul_apply]
    rw [hrep hq hq0]
    rw [discriminantGauge_apply]
    rw [discriminant_eq_qParam_mul_unit,
      TauCeti.UpperHalfPlane.qParam_invQParamUpperHalfPlaneOfNormLtOne]
    rw [show (q * discriminantCuspUnit q) ^ m *
        (Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v j q) =
        Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq hq0 : ℂ)) *
          ((q * discriminantCuspUnit q) ^ m * (q ^ n * v j q)) by ring]
    rw [cuspGauge_mul_laurentFactor m n q (v j q) hq0]
    ring

/-- Actual Serre jets represented by analytic cusp germs; the `E₂` germ is supplied natively. -/
def HasActualShiftedSerreCuspJet (k n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ)
    (v : ℕ → ℂ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0) ∧ IsSerreJet k J ∧
    HasActualShiftedConvergentCuspJet n r J v

theorem hasActualShiftedSerreCuspJet_iff (k n : ℤ) (r : ℂ)
    (J : ℕ → ℍ → ℂ) (v : ℕ → ℂ → ℂ) :
    HasActualShiftedSerreCuspJet k n r J v ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0) ∧ IsSerreJet k J ∧
        HasActualShiftedConvergentCuspJet n r J v := by rfl

/-- At gauge zero the linear equivalence is the identity on jet sequences. -/
@[simp] theorem discriminantGaugeJetLinearEquiv_zero_apply (J : ℕ → ℍ → ℂ) :
    discriminantGaugeJetLinearEquiv 0 J = J := by
  funext n τ
  simp [discriminantGaugeJetLinearEquiv]

/-- Multiplying the discriminant by its inverse gives the constant one. -/
theorem discriminantGauge_neg_one_mul_discriminant :
    discriminantGauge (-1) * ModularForm.discriminant = 1 := by
  ext τ
  simp [discriminantGauge, ModularForm.discriminant_ne_zero τ]

/-- The Serre derivative at weight zero annihilates the constant function `Δ⁻¹·Δ = 1`. -/
theorem serreDerivative_zero_discriminantGauge_neg_one_mul_discriminant :
    serreDerivative 0 (discriminantGauge (-1) * ModularForm.discriminant) = 0 := by
  rw [discriminantGauge_neg_one_mul_discriminant, serreDerivative_one]

/-- The polynomial contributed by the first `j` changing-weight Serre steps. -/
def serreIndicialFactor (k : ℤ) (j : ℕ) (X : ℂ) : ℂ :=
  ∏ t ∈ Finset.range j, (X - ((k + 2 * (t : ℤ) : ℤ) : ℂ) / 12)

/-- The indicial polynomial of a monic Serre equation from its cusp coefficient values. -/
def serreIndicialPolynomial (k : ℤ) (s : ℕ)
    (b0 : Fin s → ℂ) (X : ℂ) : ℂ :=
  serreIndicialFactor k s X + ∑ j : Fin s, b0 j * serreIndicialFactor k j.val X

@[simp] theorem serreIndicialFactor_zero (k : ℤ) (X : ℂ) :
    serreIndicialFactor k 0 X = 1 := by simp [serreIndicialFactor]

theorem serreIndicialPolynomial_def (k : ℤ) (s : ℕ) (b0 : Fin s → ℂ) (X : ℂ) :
    serreIndicialPolynomial k s b0 X =
      serreIndicialFactor k s X + ∑ j : Fin s, b0 j * serreIndicialFactor k j.val X := by rfl

theorem serreIndicialFactor_shift (k m : ℤ) (j : ℕ) (X : ℂ) :
    serreIndicialFactor (k + gaugeWeight m) j (X + m) = serreIndicialFactor k j X := by
  apply Finset.prod_congr rfl
  intro t _
  simp only [gaugeWeight]
  push_cast
  ring

@[simp] theorem serreIndicialFactor_succ (k : ℤ) (j : ℕ) (X : ℂ) :
    serreIndicialFactor k (j + 1) X =
      serreIndicialFactor k j X * (X - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12) := by
  simp [serreIndicialFactor, Finset.prod_range_succ]

/-- The recursively constructed cusp germs have the expected indicial leading coefficients. -/
theorem shiftedSerreCuspGerm_apply_zero (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) (j : ℕ) :
    shiftedSerreCuspGerm k n r v₀ j 0 =
      serreIndicialFactor k j ((n : ℂ) + r) * v₀ 0 := by
  induction j with
  | zero => simp [serreIndicialFactor]
  | succ j ih =>
      rw [shiftedSerreCuspGerm_succ_apply_zero, ih, serreIndicialFactor_succ]
      ring

/-- The actual Serre jet and its analytic cusp germs determine every leading coefficient. -/
theorem HasActualShiftedSerreCuspJet.value_zero
    {k n : ℤ} {r c : ℂ} {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ}
    (hJ : HasActualShiftedSerreCuspJet k n r J v)
    (hv0 : v 0 0 = c) (j : ℕ) :
    v j 0 = serreIndicialFactor k j ((n : ℂ) + r) * c := by
  induction j with
  | zero => simpa [serreIndicialFactor] using hv0
  | succ j ih =>
      rw [shifted_serre_recurrence_at_zero hJ.1 hJ.2.1 hJ.2.2
        hasActualE2CuspGerm_e2CuspGerm j,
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
      b j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq hq0) = β j q

theorem hasActualCuspCoefficientGerms_iff {s : ℕ} (b : Fin s → ℍ → ℂ)
    (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ) :
    HasActualCuspCoefficientGerms b b0 β ↔
      (∀ j, AnalyticAt ℂ (β j) 0) ∧ (∀ j, β j 0 = b0 j) ∧
        ∀ j, ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
          b j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0) = β j q := by rfl

/-- Disc-wide coefficient representatives specialize to the local coefficient-germ interface. -/
theorem HasActualCuspCoefficientGerms.of_disc {s : ℕ} {b : Fin s → ℍ → ℂ}
    {b0 : Fin s → ℂ} {β : Fin s → ℂ → ℂ}
    (hβ : ∀ j, AnalyticAt ℂ (β j) 0) (hβ0 : ∀ j, β j 0 = b0 j)
    (hrep : ∀ j q (hq : ‖q‖ < 1) (hq0 : q ≠ 0),
      b j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq hq0) = β j q) :
    HasActualCuspCoefficientGerms b b0 β :=
  ⟨hβ, hβ0, fun j => Filter.Eventually.of_forall (hrep j)⟩

/-- The actual monic equation becomes the corresponding punctured analytic cusp equation. -/
private theorem actual_cusp_monic_eq_zero {n : ℤ} {r : ℂ} {s : ℕ}
    {b : Fin s → ℍ → ℂ} {β : Fin s → ℂ → ℂ}
    {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ}
    (heq : monicSerreOperator s b J = 0) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hs : J s (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq hq0) =
      Complex.exp (2 * Real.pi * Complex.I * r *
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v s q)
    (hj : ∀ j : Fin s,
      J j.val (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq hq0) =
      Complex.exp (2 * Real.pi * Complex.I * r *
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0 : ℂ)) * q ^ n * v j.val q)
    (hb : ∀ j : Fin s,
      b j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
        1 zero_lt_one q hq hq0) = β j q) :
    v s q + ∑ j : Fin s, β j q * v j.val q = 0 := by
  have heqτ := congrFun heq
    (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
      1 zero_lt_one q hq hq0)
  simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
    Pi.zero_apply] at heqτ
  have hpref : Complex.exp
      (2 * Real.pi * Complex.I * r *
        (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one q hq hq0 : ℂ)) * q ^ n ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero n hq0)
  apply (mul_eq_zero.mp ?_).resolve_left hpref
  calc
    Complex.exp (2 * Real.pi * Complex.I * r *
          (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one q hq hq0 : ℂ)) * q ^ n *
        (v s q + ∑ j : Fin s, β j q * v j.val q) =
        J s (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq hq0) +
          ∑ j : Fin s,
            b j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
                1 zero_lt_one q hq hq0) *
              J j.val (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
                1 zero_lt_one q hq hq0) := by
      rw [hs]
      simp_rw [hj, hb]
      rw [mul_add, Finset.mul_sum]
      apply congrArg
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := heqτ

private theorem actual_cusp_monic_eventually_zero_on_pos
    {k n : ℤ} {r : ℂ} {s : ℕ} {b : Fin s → ℍ → ℂ} {b₀ : Fin s → ℂ}
    {β : Fin s → ℂ → ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasActualShiftedInitialSerreCuspGerm k n r J v₀)
    (hb : HasActualCuspCoefficientGerms b b₀ β)
    (heq : monicSerreOperator s b J = 0) :
    (fun x : ℝ => shiftedSerreCuspGerm k n r v₀ s x +
      ∑ j : Fin s, β j x * shiftedSerreCuspGerm k n r v₀ j.val x) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] 0 := by
  have hq : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
  have hqNE : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hq, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (ne_of_gt hx : x ≠ 0)
  have hpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  have hball : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖(x : ℂ)‖ < 1 := by
    simpa [dist_eq_norm] using
      hq.eventually (Metric.ball_mem_nhds (0 : ℂ) Real.zero_lt_one)
  have hs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0),
      ∀ (hq₁ : ‖(x : ℂ)‖ < 1) (hq₀ : (x : ℂ) ≠ 0),
        (x : ℂ) ∈ Complex.slitPlane →
          J s (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
            1 zero_lt_one (x : ℂ) hq₁ hq₀) =
              Complex.exp (2 * Real.pi * Complex.I * r *
                (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
                  1 zero_lt_one (x : ℂ) hq₁ hq₀ : ℂ)) * (x : ℂ) ^ n *
                    shiftedSerreCuspGerm k n r v₀ s x :=
    hqNE.eventually (hJ.eventually_eq_shiftedSerreCuspGerm_on_slit s)
  have hjs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ j : Fin s,
      ∀ (hq₁ : ‖(x : ℂ)‖ < 1) (hq₀ : (x : ℂ) ≠ 0), (x : ℂ) ∈ Complex.slitPlane →
        J j.val (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one (x : ℂ) hq₁ hq₀) =
            Complex.exp (2 * Real.pi * Complex.I * r *
              (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
                1 zero_lt_one (x : ℂ) hq₁ hq₀ : ℂ)) * (x : ℂ) ^ n *
                  shiftedSerreCuspGerm k n r v₀ j.val x :=
    Filter.eventually_all.mpr (fun j => hqNE.eventually
      (hJ.eventually_eq_shiftedSerreCuspGerm_on_slit j.val))
  have hbs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ j : Fin s,
      ∀ (hq₁ : ‖(x : ℂ)‖ < 1) (hq₀ : (x : ℂ) ≠ 0),
        b j (TauCeti.UpperHalfPlane.invQParamUpperHalfPlaneOfNormLtOne
          1 zero_lt_one (x : ℂ) hq₁ hq₀) = β j x :=
    Filter.eventually_all.mpr (fun j => hqNE.eventually (hb.2.2 j))
  filter_upwards [hpos, hball, hs, hjs, hbs] with x hx hx₁ hs hjs hbs
  have hx₀ : (x : ℂ) ≠ 0 := by simpa using (ne_of_gt hx : x ≠ 0)
  have hslit : (x : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (by simpa using hx)
  exact actual_cusp_monic_eq_zero heq hx₁ hx₀ (hs hx₁ hx₀ hslit)
    (fun j => hjs j hx₁ hx₀ hslit) (fun j => hbs j hx₁ hx₀)

private theorem actual_cusp_monic_eq_zero_at_cusp
    {k n : ℤ} {r : ℂ} {s : ℕ} {b : Fin s → ℍ → ℂ} {b₀ : Fin s → ℂ}
    {β : Fin s → ℂ → ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasActualShiftedInitialSerreCuspGerm k n r J v₀)
    (hb : HasActualCuspCoefficientGerms b b₀ β)
    (heq : monicSerreOperator s b J = 0) :
    shiftedSerreCuspGerm k n r v₀ s 0 +
      ∑ j : Fin s, β j 0 * shiftedSerreCuspGerm k n r v₀ j.val 0 = 0 := by
  let E : ℂ → ℂ := fun q => shiftedSerreCuspGerm k n r v₀ s q +
    ∑ j : Fin s, β j q * shiftedSerreCuspGerm k n r v₀ j.val q
  have hEcont : ContinuousAt E 0 := by
    have hvcont (j : ℕ) : ContinuousAt (shiftedSerreCuspGerm k n r v₀ j) 0 :=
      (hJ.germs_analyticAt_zero j).continuousAt
    have hbcont (j : Fin s) : ContinuousAt (β j) 0 := (hb.1 j).continuousAt
    dsimp only [E]
    fun_prop
  have hq : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
  have hEpos : (fun x : ℝ => E x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] 0 := by
    simpa only [E] using actual_cusp_monic_eventually_zero_on_pos hJ hb heq
  have hleft := hEcont.tendsto.comp hq
  have hright : Filter.Tendsto (fun _ : ℝ => (0 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
  exact tendsto_nhds_unique (hleft.congr' hEpos) hright

/-- An actual Serre solution with one shifted convergent initial germ satisfies its indicial test;
the later germs are generated by the Serre recurrence. -/
theorem indicial_eq_zero_of_actual_cusp_solution (k n : ℤ) (r : ℂ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ)
    (J : ℕ → ℍ → ℂ) (v₀ : ℂ → ℂ) (c : ℂ)
    (hJ : HasActualShiftedInitialSerreCuspGerm k n r J v₀)
    (hv₀ : v₀ 0 = c) (hc : c ≠ 0)
    (hb : HasActualCuspCoefficientGerms b b0 β)
    (heq : monicSerreOperator s b J = 0) :
    serreIndicialPolynomial k s b0 ((n : ℂ) + r) = 0 := by
  have hE0 := actual_cusp_monic_eq_zero_at_cusp hJ hb heq
  have hfactor (j : ℕ) := shiftedSerreCuspGerm_apply_zero k n r v₀ j
  simp only [hb.2.1, hfactor] at hE0
  have hmul : serreIndicialPolynomial k s b0 ((n : ℂ) + r) * c = 0 := by
    rw [serreIndicialPolynomial, add_mul, Finset.sum_mul]
    rw [← hv₀]
    convert hE0 using 1
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (mul_eq_zero.mp hmul).resolve_right hc

end TauCeti.DiscriminantGaugeConjugacy

end
end

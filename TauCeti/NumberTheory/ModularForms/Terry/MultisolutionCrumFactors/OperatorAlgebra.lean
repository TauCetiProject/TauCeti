/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.Terry.MultisolutionCrumFactors.SerreCalculus

/-!
# Algebra of finite Serre operators

Identity and ordinary-derivative operators, first-order factors, left composition, order
raising, and composition monomials.

Roadmap: `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR #5007.
Accepted-files packet SHA256:
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
-/


open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

@[expose] public noncomputable section

namespace MultisolutionCrum

namespace SerreOperator

/-- The identity operator. -/
def identity : SerreOperator 0 where
  coeff _ := 1

@[simp]
theorem identity_apply (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : identity.apply k f z = f z := by
  simp [apply, identity]

@[simp]
theorem identity_isMonic : identity.IsMonic := by
  rfl

/-- Ordinary normalized second differentiation, expressed in the changing-weight Serre basis
starting at weight `k`. -/
def ordinarySecondDerivativeOperator (k : ℤ) : SerreOperator 2 where
  coeff := Fin.cases
    (fun z ↦ (k : ℂ) * 12⁻¹ *
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z +
      (k : ℂ) ^ 2 * 144⁻¹ * EisensteinSeries.E2 z ^ 2)
    (Fin.cases (fun z ↦ ((k : ℂ) + 1) * 6⁻¹ * EisensteinSeries.E2 z) (fun _ ↦ 1))

@[simp]
theorem ordinarySecondDerivativeOperator_coeff_zero (k : ℤ) :
    (ordinarySecondDerivativeOperator k).coeff 0 =
      fun z ↦ (k : ℂ) * 12⁻¹ *
          Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z +
        (k : ℂ) ^ 2 * 144⁻¹ * EisensteinSeries.E2 z ^ 2 := by
  rfl

@[simp]
theorem ordinarySecondDerivativeOperator_coeff_one (k : ℤ) :
    (ordinarySecondDerivativeOperator k).coeff 1 =
      fun z ↦ ((k : ℂ) + 1) * 6⁻¹ * EisensteinSeries.E2 z := by
  rfl

@[simp]
theorem ordinarySecondDerivativeOperator_coeff_two (k : ℤ) :
    (ordinarySecondDerivativeOperator k).coeff 2 = 1 := by
  rfl

theorem ordinarySecondDerivativeOperator_coeff_mdifferentiable (k : ℤ) (j : Fin 3) :
    MDiff ((ordinarySecondDerivativeOperator k).coeff j) := by
  fin_cases j
  · change MDiff (fun z : ℍ ↦ ((k : ℂ) * 12⁻¹ *
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z +
      (k : ℂ) ^ 2 * 144⁻¹ * EisensteinSeries.E2 z ^ 2 : ℂ))
    convert
      ((Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable).const_smul
        ((k : ℂ) * 12⁻¹)).add
      ((E2_mdifferentiable.pow 2).const_smul ((k : ℂ) ^ 2 * 144⁻¹)) using 1
  · change MDiff (fun z : ℍ ↦ (((k : ℂ) + 1) * 6⁻¹ * EisensteinSeries.E2 z : ℂ))
    convert E2_mdifferentiable.const_smul (((k : ℂ) + 1) * 6⁻¹) using 1
  · change MDiff (fun _ : ℍ ↦ (1 : ℂ))
    exact mdifferentiable_const

/-- The explicit Serre-basis operator above acts as ordinary normalized `D²`. -/
theorem ordinarySecondDerivativeOperator_apply (k : ℤ) (y : ℍ → ℂ) (hy : MDiff y)
    (z : ℍ) :
    (ordinarySecondDerivativeOperator k).apply k y z =
      Derivative.normalizedDerivOfComplex (Derivative.normalizedDerivOfComplex y) z := by
  let c : ℂ := (k : ℂ) * 12⁻¹
  have h1 : serreIterate k 1 y =
      Derivative.normalizedDerivOfComplex y - c • (EisensteinSeries.E2 * y) := by
    ext w
    simp only [serreIterate_succ, serreIterate_zero, Nat.cast_zero, mul_zero, add_zero,
      Derivative.serreDerivative_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, c]
    ring
  have hD1 : Derivative.normalizedDerivOfComplex (serreIterate k 1 y) =
      Derivative.normalizedDerivOfComplex (Derivative.normalizedDerivOfComplex y) -
        c • (Derivative.normalizedDerivOfComplex EisensteinSeries.E2 * y +
          EisensteinSeries.E2 * Derivative.normalizedDerivOfComplex y) := by
    rw [h1, Derivative.normalizedDerivOfComplex_sub _ _
      (Derivative.normalizedDerivOfComplex_mdifferentiable hy)
      ((E2_mdifferentiable.mul hy).const_smul c)]
    rw [Derivative.normalizedDerivOfComplex_smul c _ (E2_mdifferentiable.mul hy),
      Derivative.normalizedDerivOfComplex_mul EisensteinSeries.E2 y E2_mdifferentiable hy]
  have h2 : serreIterate k 2 y =
      Derivative.serreDerivative ((k : ℂ) + 2) (serreIterate k 1 y) := by
    simp
  rw [apply, Fin.sum_univ_three]
  rw [ordinarySecondDerivativeOperator_coeff_zero,
    ordinarySecondDerivativeOperator_coeff_one,
    ordinarySecondDerivativeOperator_coeff_two]
  simp only [Fin.val_zero, Fin.val_one, serreIterate_zero, Pi.one_apply, one_mul]
  rw [show (2 : Fin 3).val = 2 by rfl]
  rw [h2]
  simp only [Derivative.serreDerivative_apply]
  rw [congrFun hD1 z, congrFun h1 z]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [c]
  ring

/-- The monic first-order Darboux factor attached to a nonvanishing function. -/
def firstOrderFactor (k : ℤ) (g : ℍ → ℂ) : SerreOperator 1 where
  coeff := Fin.lastCases 1 (fun _ z ↦ -(serreIterate k 1 g z / g z))

@[simp]
theorem firstOrderFactor_apply (k : ℤ) (g y : ℍ → ℂ) (z : ℍ) :
    (firstOrderFactor k g).apply k y z =
      serreIterate k 1 y z - serreIterate k 1 g z / g z * y z := by
  rw [apply, Fin.sum_univ_two]
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl,
    show (1 : Fin 2) = Fin.last 1 by rfl]
  simp only [firstOrderFactor, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.val_castSucc, Fin.val_zero, Fin.val_last, serreIterate_zero, Pi.one_apply, one_mul]
  ring

/-- The Darboux factor attached to a pointwise nonzero function annihilates that function. -/
theorem firstOrderFactor_self_apply (k : ℤ) (g : ℍ → ℂ) (z : ℍ) (hg : g z ≠ 0) :
    (firstOrderFactor k g).apply k g z = 0 := by
  rw [firstOrderFactor_apply]
  field_simp
  ring

@[simp]
theorem firstOrderFactor_isMonic (k : ℤ) (g : ℍ → ℂ) :
    (firstOrderFactor k g).IsMonic := by
  rfl

/-- A Darboux coefficient is insensitive to a nonzero scalar character of its defining
function and transforms with weight two. -/
theorem firstOrderFactor_coeff_zero_slash_of_character (k : ℤ) (g : ℍ → ℂ)
    (hg : MDiff g) (γ : SL(2, ℤ)) (χ : ℂ) (hχ : χ ≠ 0)
    (hchar : g ∣[k] γ = χ • g) :
    (firstOrderFactor k g).coeff 0 ∣[(2 : ℤ)] γ = (firstOrderFactor k g).coeff 0 := by
  change (-(serreIterate k 1 g / g)) ∣[(2 : ℤ)] γ = -(serreIterate k 1 g / g)
  rw [SlashAction.neg_slash]
  congr 1
  rw [show (2 : ℤ) = (k + 2) - k by ring, ModularForm.div_slash_SL2]
  have hs := serreIterate_slash_equivariant k hg γ 1
  have hw : k + 2 * ((1 : ℕ) : ℤ) = k + 2 := by norm_num
  rw [hw] at hs
  rw [hs, hchar, serreIterate_smul k χ hg 1]
  ext z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.div_apply]
  field_simp

/-- Both coefficients of a character-defined monic Darboux factor have their expected scalar
weights: two for the constant coefficient and zero for the leading coefficient. -/
theorem firstOrderFactor_coeff_slash_of_character (k : ℤ) (g : ℍ → ℂ)
    (hg : MDiff g) (γ : SL(2, ℤ)) (χ : ℂ) (hχ : χ ≠ 0)
    (hchar : g ∣[k] γ = χ • g) :
    ∀ l : Fin 2,
      (firstOrderFactor k g).coeff l ∣[2 * (1 - (l : ℤ))] γ =
        (firstOrderFactor k g).coeff l := by
  intro l
  fin_cases l
  · simpa using firstOrderFactor_coeff_zero_slash_of_character k g hg γ χ hχ hchar
  · change (1 : ℍ → ℂ) ∣[(0 : ℤ)] γ = 1
    exact ModularForm.is_invariant_one γ

/-- One changing-weight derivative of an operator application, expanded coefficient by
coefficient.  The two weights in each product add to the output weight `k + 2r`. -/
theorem serreIterate_one_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) :
    serreIterate (k + 2 * r) 1 (fun z ↦ L.apply k y z) =
      ∑ j : Fin (r + 1),
        (serreIterate (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) * serreIterate k j y +
          L.coeff j * serreIterate k ((j : ℕ) + 1) y) := by
  have happ : (fun z ↦ L.apply k y z) =
      ∑ j : Fin (r + 1), L.coeff j * serreIterate k j y := by
    funext z
    simp [apply]
  rw [happ]
  rw [serreIterate_sum Finset.univ]
  · refine Finset.sum_congr rfl ?_
    intro j _
    have hw : k + 2 * (r : ℤ) =
        2 * ((r - (j : ℕ) : ℕ) : ℤ) + (k + 2 * (j : ℤ)) := by
      omega
    rw [hw, serreIterate_one_mul]
    · rw [serreIterate_iterate k j 1 y]
    · exact hL j
    · exact serreIterate_mdifferentiable k hy j
  · intro j _
    exact (hL j).mul (serreIterate_mdifferentiable k hy j)

/-- One changing-weight derivative of an operator application, localized to an open subdomain. -/
theorem serreIterate_one_apply_on {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (hy : MDiff[U] y) : ∀ z ∈ U,
    serreIterate (k + 2 * r) 1 (fun w ↦ L.apply k y w) z =
      ∑ j : Fin (r + 1),
        (serreIterate (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) * serreIterate k j y +
          L.coeff j * serreIterate k ((j : ℕ) + 1) y) z := by
  have happ : (fun z ↦ L.apply k y z) =
      ∑ j : Fin (r + 1), L.coeff j * serreIterate k j y := by
    funext z
    simp [apply]
  intro z hz
  rw [happ]
  rw [serreIterate_sum_on_open Finset.univ (k + 2 * r)
    (fun j ↦ L.coeff j * serreIterate k j y) hU (fun j _hj ↦
      (hL j).mul (serreIterate_mdifferentiableOn k hU hy j)) 1 hz]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _hj
  have hw : k + 2 * (r : ℤ) =
      2 * ((r - (j : ℕ) : ℕ) : ℤ) + (k + 2 * (j : ℤ)) := by
    omega
  rw [hw, serreIterate_one_mul_at _ _ hU (hL j)
    (serreIterate_mdifferentiableOn k hU hy j) hz]
  rw [serreIterate_iterate k j 1 y]
  simp only [Pi.add_apply, Pi.mul_apply]

/-- Explicit action formula for left composition by a first-order Darboux factor. -/
theorem firstOrderFactor_comp_apply {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g y : ℍ → ℂ) (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) (z : ℍ) :
    (firstOrderFactor (k + 2 * r) g).apply (k + 2 * r) (fun w ↦ L.apply k y w) z =
      (∑ j : Fin (r + 1),
        (serreIterate (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) * serreIterate k j y +
          L.coeff j * serreIterate k ((j : ℕ) + 1) y) z) -
        serreIterate (k + 2 * r) 1 g z / g z * L.apply k y z := by
  rw [firstOrderFactor_apply, serreIterate_one_apply L k y hL hy]
  simp only [Finset.sum_apply]

/-- The same first-order composition formula with the logarithmic term distributed into every
coefficient. -/
theorem firstOrderFactor_comp_apply_sum {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g y : ℍ → ℂ) (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) (z : ℍ) :
    (firstOrderFactor (k + 2 * r) g).apply (k + 2 * r) (fun w ↦ L.apply k y w) z =
      ∑ j : Fin (r + 1),
        ((serreIterate (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) z -
            serreIterate (k + 2 * r) 1 g z / g z * L.coeff j z) *
            serreIterate k j y z +
          L.coeff j z * serreIterate k ((j : ℕ) + 1) y z) := by
  rw [firstOrderFactor_comp_apply L k g y hL hy]
  rw [apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- The distributed first-order composition formula on an open subdomain. -/
theorem firstOrderFactor_comp_apply_sum_on {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hL : ∀ j, MDiff[U] (L.coeff j)) (hy : MDiff[U] y) : ∀ z ∈ U,
    (firstOrderFactor (k + 2 * r) g).apply (k + 2 * r)
        (fun w ↦ L.apply k y w) z =
      ∑ j : Fin (r + 1),
        ((serreIterate (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) z -
            serreIterate (k + 2 * r) 1 g z / g z * L.coeff j z) *
            serreIterate k j y z +
          L.coeff j z * serreIterate k ((j : ℕ) + 1) y z) := by
  intro z hz
  rw [firstOrderFactor_apply, serreIterate_one_apply_on L k y hU hL hy z hz]
  rw [apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- The explicit order-`r+1` operator obtained by applying one pure Serre derivative on the
left of an order-`r` operator. -/
def serreLeftCompose {r : ℕ} (L : SerreOperator r) (_k : ℤ) : SerreOperator (r + 1) where
  coeff := Fin.lastCases (L.coeff (Fin.last r)) <|
    Fin.cases
      (serreIterate (2 * (r : ℤ)) 1 (L.coeff 0))
      (fun j z ↦ L.coeff j.castSucc z +
        serreIterate (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ) z)

@[simp]
theorem serreLeftCompose_coeff_last {r : ℕ} (L : SerreOperator r) (k : ℤ) :
    (serreLeftCompose L k).coeff (Fin.last (r + 1)) = L.coeff (Fin.last r) := by
  simp [serreLeftCompose]

@[simp]
theorem serreLeftCompose_coeff_zero {r : ℕ} (L : SerreOperator r) (k : ℤ) :
    (serreLeftCompose L k).coeff 0 = serreIterate (2 * (r : ℤ)) 1 (L.coeff 0) := by
  rw [show (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc by rfl]
  simp only [serreLeftCompose, Fin.lastCases_castSucc, Fin.cases_zero]

theorem serreLeftCompose_coeff_succ {r : ℕ} (L : SerreOperator r) (k : ℤ) (j : Fin r) :
    (serreLeftCompose L k).coeff j.succ.castSucc =
      fun z ↦ L.coeff j.castSucc z +
        serreIterate (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ) z := by
  rw [show j.succ.castSucc = (j.succ : Fin (r + 1)).castSucc by
    apply Fin.ext
    rfl]
  simp only [serreLeftCompose, Fin.lastCases_castSucc, Fin.cases_succ]

/-- Pure left Serre composition has the expected semantic action. -/
theorem serreLeftCompose_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) (z : ℍ) :
    (serreLeftCompose L k).apply k y z =
      serreIterate (k + 2 * r) 1 (fun w ↦ L.apply k y w) z := by
  rw [serreIterate_one_apply L k y hL hy]
  simp only [Finset.sum_apply]
  rw [apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [sum_add_shift]
  rw [show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) by rfl,
    serreLeftCompose_coeff_zero]
  simp only [serreLeftCompose_coeff_succ, serreLeftCompose_coeff_last, Fin.val_zero,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last, Nat.sub_zero]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Pure left Serre composition has the expected semantic action on an open subdomain. -/
theorem serreLeftCompose_apply_on {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (hy : MDiff[U] y) : ∀ z ∈ U,
    (serreLeftCompose L k).apply k y z =
      serreIterate (k + 2 * r) 1 (fun w ↦ L.apply k y w) z := by
  intro z hz
  rw [serreIterate_one_apply_on L k y hU hL hy z hz]
  rw [apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [sum_add_shift]
  rw [show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) by rfl,
    serreLeftCompose_coeff_zero]
  simp only [serreLeftCompose_coeff_succ, serreLeftCompose_coeff_last, Fin.val_zero,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last, Nat.sub_zero]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- Pure left Serre composition preserves holomorphic coefficients. -/
theorem serreLeftCompose_coeff_mdifferentiable {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (hL : ∀ j, MDiff (L.coeff j)) : ∀ j, MDiff ((serreLeftCompose L k).coeff j) := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa using hL (Fin.last r)
  · refine Fin.cases ?_ (fun l ↦ ?_) i
    · simpa using serreIterate_mdifferentiable (2 * (r : ℤ)) (hL 0) 1
    · rw [serreLeftCompose_coeff_succ]
      exact (hL l.castSucc).add <|
        serreIterate_mdifferentiable
          (2 * ((r - ((l : ℕ) + 1) : ℕ) : ℤ)) (hL l.succ) 1

/-- Pure left Serre composition preserves the standard coefficient weights while increasing
the operator order by one. -/
theorem serreLeftCompose_coeffCovariantAt {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (hL : ∀ j, MDiff (L.coeff j)) (γ : SL(2, ℤ))
    (hcov : L.CoeffCovariantAt (r : ℤ) γ) :
    (serreLeftCompose L k).CoeffCovariantAt ((r + 1 : ℕ) : ℤ) γ := by
  intro q
  refine Fin.lastCases ?_ (fun i ↦ ?_) q
  · rw [serreLeftCompose_coeff_last]
    convert hcov (Fin.last r) using 1; simp only [Fin.val_last]
    ring_nf
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [show (Fin.castSucc 0 : Fin (r + 2)) = 0 by rfl,
        serreLeftCompose_coeff_zero]
      have hzero := serreIterate_one_slash_eq_of_slash_eq (2 * (r : ℤ))
        (hL 0) γ (hcov 0)
      have hwzero :
          2 * (((r + 1 : ℕ) : ℤ) - ((0 : Fin (r + 2)) : ℤ)) =
            2 * (r : ℤ) + 2 := by
        simp
        ring
      rw [hwzero]
      exact hzero
    · rw [serreLeftCompose_coeff_succ]
      have hj : (j : ℕ) + 1 ≤ r := j.isLt
      have hsub :
          ((r - ((j : ℕ) + 1) : ℕ) : ℤ) = (r : ℤ) - ((j : ℤ) + 1) := by
        rw [Nat.cast_sub hj]
        push_cast
        rfl
      have hfirst :
          L.coeff j.castSucc ∣[2 * ((r : ℤ) - (j : ℤ))] γ = L.coeff j.castSucc := by
        convert hcov j.castSucc using 1; simp only [Fin.val_castSucc]
      have hnext :
          L.coeff j.succ ∣[2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)] γ =
            L.coeff j.succ := by
        convert hcov j.succ using 1; simp only [Fin.val_succ]
        rw [hsub]
        push_cast
        rfl
      have hder := serreIterate_one_slash_eq_of_slash_eq
        (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) (hL j.succ) γ hnext
      have hw :
          2 * ((((r + 1 : ℕ) : ℤ)) - (j.succ.castSucc : ℤ)) =
            2 * ((r : ℤ) - (j : ℤ)) := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        push_cast
        ring
      rw [hw]
      apply add_slash_eq_of_slash_eq hfirst
      convert hder using 1
      rw [hsub]
      ring_nf

/-- Pure left Serre composition preserves coefficient weights on an invariant open domain. -/
theorem serreLeftCompose_coeffCovariantOn {r : ℕ} (L : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (γ : SL(2, ℤ)) (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hcov : L.CoeffCovariantOn U (r : ℤ) γ) :
    (serreLeftCompose L k).CoeffCovariantOn U ((r + 1 : ℕ) : ℤ) γ := by
  intro q
  refine Fin.lastCases ?_ (fun i ↦ ?_) q
  · simpa [serreLeftCompose_coeff_last] using hcov (Fin.last r)
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro z hz
      rw [show (Fin.castSucc 0 : Fin (r + 2)) = 0 by rfl,
        serreLeftCompose_coeff_zero]
      have hs := serreIterate_slash_equivariantOn
        (2 * (r : ℤ)) hU (hL 0) γ hγU 1
      have heq := serreIterate_eqOn_of_eqOn_open
        (2 * (r : ℤ)) hU (hcov 0) 1
      rw [show 2 * ((((r + 1 : ℕ) : ℤ)) - ((0 : Fin (r + 2)) : ℤ)) =
        2 * (r : ℤ) + 2 by simp; ring]
      convert (hs hz).trans (heq hz) using 1; norm_num
    · intro z hz
      rw [serreLeftCompose_coeff_succ]
      have hj : (j : ℕ) + 1 ≤ r := j.isLt
      have hsub : ((r - ((j : ℕ) + 1) : ℕ) : ℤ) =
          (r : ℤ) - ((j : ℤ) + 1) := by
        rw [Nat.cast_sub hj]
        push_cast
        rfl
      have hfirst := hcov j.castSucc
      have hnext : Set.EqOn
          (L.coeff j.succ ∣[2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)] γ)
          (L.coeff j.succ) U := by
        intro w hwU
        have hweight : 2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ) =
            2 * ((r : ℤ) - (j.succ : ℤ)) := by
          rw [hsub]
          simp only [Fin.val_succ]
          push_cast
          ring
        rw [hweight]
        exact hcov j.succ hwU
      have hs := serreIterate_slash_equivariantOn
        (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) hU (hL j.succ) γ hγU 1
      have heq := serreIterate_eqOn_of_eqOn_open
        (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) hU hnext 1
      have hw : 2 * ((((r + 1 : ℕ) : ℤ)) - (j.succ.castSucc : ℤ)) =
          2 * ((r : ℤ) - (j : ℤ)) := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        push_cast
        ring
      have hsecond : Set.EqOn
          (serreIterate (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ) ∣[
            2 * ((r : ℤ) - (j : ℤ))] γ)
          (serreIterate (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ)) U := by
        intro w hwU
        convert (hs hwU).trans (heq hwU) using 1
        rw [hsub]
        ring_nf
      rw [hw]
      exact add_slash_eqOn_of_slash_eqOn hfirst hsecond hz

/-- Pure left Serre composition preserves coefficient holomorphy on an open subdomain. -/
theorem serreLeftCompose_coeff_mdifferentiableOn {r : ℕ} (L : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j)) :
    ∀ j, MDiff[U] ((serreLeftCompose L k).coeff j) := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa using hL (Fin.last r)
  · refine Fin.cases ?_ (fun l ↦ ?_) i
    · simpa using serreIterate_mdifferentiableOn (2 * (r : ℤ)) hU (hL 0) 1
    · rw [serreLeftCompose_coeff_succ]
      exact (hL l.castSucc).add <|
        serreIterate_mdifferentiableOn
          (2 * ((r - ((l : ℕ) + 1) : ℕ) : ℤ)) hU (hL l.succ) 1

/-- Pure left composition preserves coefficientwise equality on an open subdomain. -/
theorem serreLeftCompose_coeff_eqOn {r : ℕ} (L M : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hLM : ∀ j, Set.EqOn (L.coeff j) (M.coeff j) U) :
    ∀ j, Set.EqOn ((serreLeftCompose L k).coeff j)
      ((serreLeftCompose M k).coeff j) U := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa using hLM (Fin.last r)
  · refine Fin.cases ?_ (fun l ↦ ?_) i
    · simpa using serreIterate_eqOn_of_eqOn_open (2 * (r : ℤ)) hU (hLM 0) 1
    · intro z hz
      rw [serreLeftCompose_coeff_succ, serreLeftCompose_coeff_succ]
      change L.coeff l.castSucc z +
          serreIterate (2 * ((r - ((l : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff l.succ) z =
        M.coeff l.castSucc z +
          serreIterate (2 * ((r - ((l : ℕ) + 1) : ℕ) : ℤ)) 1 (M.coeff l.succ) z
      rw [hLM l.castSucc hz,
        serreIterate_eqOn_of_eqOn_open
          (2 * ((r - ((l : ℕ) + 1) : ℕ) : ℤ)) hU (hLM l.succ) 1 hz]

@[simp]
theorem serreLeftCompose_isMonic {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (hL : L.IsMonic) : (serreLeftCompose L k).IsMonic := by
  simpa [IsMonic] using hL

/-- Iterated pure Serre composition on the left. -/
def serreLeftIterate {r : ℕ} (L : SerreOperator r) (k : ℤ) :
    (n : ℕ) → SerreOperator (r + n)
  | 0 => by simpa using L
  | n + 1 => by
      simpa [Nat.add_assoc] using serreLeftCompose (serreLeftIterate L k n) k

/-- Every coefficient of an iterated pure left composition remains holomorphic. -/
theorem serreLeftIterate_coeff_mdifferentiable {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (hL : ∀ j, MDiff (L.coeff j)) :
    ∀ n j, MDiff ((serreLeftIterate L k n).coeff j) := by
  intro n
  induction n with
  | zero =>
      intro j
      simpa [serreLeftIterate] using hL j
  | succ n ih =>
      intro j
      simpa [serreLeftIterate, Nat.add_assoc] using
        serreLeftCompose_coeff_mdifferentiable (serreLeftIterate L k n) k ih j

/-- Iterated pure left Serre composition gives coefficient weight `2(r+n-j)` at stage `n`. -/
theorem serreLeftIterate_coeffCovariantAt {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (hL : ∀ j, MDiff (L.coeff j)) (γ : SL(2, ℤ))
    (hcov : L.CoeffCovariantAt (r : ℤ) γ) :
    ∀ n, (serreLeftIterate L k n).CoeffCovariantAt ((r + n : ℕ) : ℤ) γ := by
  intro n
  induction n with
  | zero => simpa [serreLeftIterate] using hcov
  | succ n ih =>
      simpa [serreLeftIterate, Nat.add_assoc] using
        serreLeftCompose_coeffCovariantAt (serreLeftIterate L k n) k
          (serreLeftIterate_coeff_mdifferentiable L k hL n) γ ih

/-- Every coefficient of an iterated pure left composition remains holomorphic on an open
subdomain. -/
theorem serreLeftIterate_coeff_mdifferentiableOn {r : ℕ} (L : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j)) :
    ∀ n j, MDiff[U] ((serreLeftIterate L k n).coeff j) := by
  intro n
  induction n with
  | zero =>
      intro j
      simpa [serreLeftIterate] using hL j
  | succ n ih =>
      intro j
      simpa [serreLeftIterate, Nat.add_assoc] using
        serreLeftCompose_coeff_mdifferentiableOn
          (serreLeftIterate L k n) k hU ih j

/-- Iterated pure left composition preserves coefficient weights on an invariant open domain. -/
theorem serreLeftIterate_coeffCovariantOn {r : ℕ} (L : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (γ : SL(2, ℤ)) (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hcov : L.CoeffCovariantOn U (r : ℤ) γ) :
    ∀ n, (serreLeftIterate L k n).CoeffCovariantOn U ((r + n : ℕ) : ℤ) γ := by
  intro n
  induction n with
  | zero => simpa [serreLeftIterate] using hcov
  | succ n ih =>
      simpa [serreLeftIterate, Nat.add_assoc] using
        serreLeftCompose_coeffCovariantOn (serreLeftIterate L k n) k hU
          (serreLeftIterate_coeff_mdifferentiableOn L k hU hL n) γ hγU ih

/-- Iterated pure left composition preserves coefficientwise equality on an open subdomain. -/
theorem serreLeftIterate_coeff_eqOn {r : ℕ} (L M : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hLM : ∀ j, Set.EqOn (L.coeff j) (M.coeff j) U) :
    ∀ n j, Set.EqOn ((serreLeftIterate L k n).coeff j)
      ((serreLeftIterate M k n).coeff j) U := by
  intro n
  induction n with
  | zero =>
      intro j
      simpa [serreLeftIterate] using hLM j
  | succ n ih =>
      intro j
      simpa [serreLeftIterate, Nat.add_assoc] using
        serreLeftCompose_coeff_eqOn
          (serreLeftIterate L k n) (serreLeftIterate M k n) k hU ih j

/-- Iterated pure left composition represents the corresponding changing-weight Serre iterate
of the original operator application. -/
theorem serreLeftIterate_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) : ∀ n,
    (fun z ↦ (serreLeftIterate L k n).apply k y z) =
      serreIterate (k + 2 * r) n (fun z ↦ L.apply k y z) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext z
      rw [show (serreLeftIterate L k (n + 1)) =
          serreLeftCompose (serreLeftIterate L k n) k by
        simp [serreLeftIterate]]
      rw [serreLeftCompose_apply _ k y
        (serreLeftIterate_coeff_mdifferentiable L k hL n) hy]
      rw [ih]
      rw [show k + 2 * ((r + n : ℕ) : ℤ) = (k + 2 * r) + 2 * n by omega,
        serreIterate_iterate]

/-- Iterated pure left composition has its expected semantic action on an open subdomain. -/
theorem serreLeftIterate_apply_on {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (hy : MDiff[U] y) : ∀ n,
    Set.EqOn (fun z ↦ (serreLeftIterate L k n).apply k y z)
      (serreIterate (k + 2 * r) n (fun z ↦ L.apply k y z)) U := by
  intro n
  induction n with
  | zero => intro z _hz; rfl
  | succ n ih =>
      intro z hz
      rw [show (serreLeftIterate L k (n + 1)) =
          serreLeftCompose (serreLeftIterate L k n) k by
        simp [serreLeftIterate]]
      change (serreLeftCompose (serreLeftIterate L k n) k).apply k y z = _
      rw [serreLeftCompose_apply_on _ k y hU
        (serreLeftIterate_coeff_mdifferentiableOn L k hU hL n) hy z hz]
      rw [show k + 2 * ((r + n : ℕ) : ℤ) = (k + 2 * r) + 2 * n by omega]
      have hlocal := serreIterate_eqOn_of_eqOn_open
        ((k + 2 * r) + 2 * n) hU ih 1 hz
      rw [hlocal]
      rw [serreIterate_iterate]

/-- Iterated pure left composition preserves monicity. -/
theorem serreLeftIterate_isMonic {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (hL : L.IsMonic) : ∀ n, (serreLeftIterate L k n).IsMonic := by
  intro n
  induction n with
  | zero => simpa [serreLeftIterate] using hL
  | succ n ih =>
      simpa [serreLeftIterate, Nat.add_assoc] using
        serreLeftCompose_isMonic (serreLeftIterate L k n) k ih

/-- Pure left Serre iteration preserves the top coefficient without requiring it to be one. -/
theorem serreLeftIterate_coeff_last {r : ℕ} (L : SerreOperator r) (k : ℤ) :
    ∀ n, (serreLeftIterate L k n).coeff (Fin.last (r + n)) = L.coeff (Fin.last r) := by
  intro n
  induction n with
  | zero => simp [serreLeftIterate]
  | succ n ih =>
      rw [show serreLeftIterate L k (n + 1) =
          serreLeftCompose (serreLeftIterate L k n) k by
        simp [serreLeftIterate]]
      have hidx : Fin.last (r + (n + 1)) = Fin.last ((r + n) + 1) := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [hidx, serreLeftCompose_coeff_last, ih]

/-- Regard an operator as one order higher by adjoining a zero top coefficient. -/
def raiseOrder {r : ℕ} (L : SerreOperator r) : SerreOperator (r + 1) where
  coeff := Fin.lastCases 0 L.coeff

@[simp]
theorem raiseOrder_coeff_castSucc {r : ℕ} (L : SerreOperator r) (j : Fin (r + 1)) :
    (raiseOrder L).coeff j.castSucc = L.coeff j := by
  simp [raiseOrder]

@[simp]
theorem raiseOrder_coeff_last {r : ℕ} (L : SerreOperator r) :
    (raiseOrder L).coeff (Fin.last (r + 1)) = 0 := by
  simp [raiseOrder]

/-- Raising the formal order by a zero coefficient does not change semantic action. -/
@[simp]
theorem raiseOrder_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ) (z : ℍ) :
    (raiseOrder L).apply k y z = L.apply k y z := by
  rw [apply, Fin.sum_univ_castSucc]
  simp only [raiseOrder_coeff_castSucc, Fin.val_castSucc, raiseOrder_coeff_last,
    Pi.zero_apply, zero_mul, add_zero]
  rfl

/-- Iterated formal order raising. -/
def raiseOrderIterate {r : ℕ} (L : SerreOperator r) :
    (n : ℕ) → SerreOperator (r + n)
  | 0 => by simpa using L
  | n + 1 => by simpa [Nat.add_assoc] using raiseOrder (raiseOrderIterate L n)

@[simp]
theorem raiseOrderIterate_apply {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (y : ℍ → ℂ) (z : ℍ) : ∀ n,
    (raiseOrderIterate L n).apply k y z = L.apply k y z := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa [raiseOrderIterate, Nat.add_assoc] using ih

/-- Raising formal order preserves holomorphy of every coefficient. -/
theorem raiseOrderIterate_coeff_mdifferentiable {r : ℕ} (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) : ∀ n j,
    MDiff ((raiseOrderIterate L n).coeff j) := by
  intro n
  induction n with
  | zero =>
      intro j
      simpa [raiseOrderIterate] using hL j
  | succ n ih =>
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [show raiseOrderIterate L (n + 1) = raiseOrder (raiseOrderIterate L n) by
          simp [raiseOrderIterate]]
        have hidx :
            (Fin.last (r + (n + 1)) : Fin ((r + n) + 2)) = Fin.last ((r + n) + 1) := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [hidx, raiseOrder_coeff_last]
        exact mdifferentiable_const
      · simpa [raiseOrderIterate, Nat.add_assoc] using ih i

/-- Exact coefficient formula for zero-padding: old coefficients are retained and every newly
adjoined coefficient is zero. -/
theorem raiseOrderIterate_coeff {r : ℕ} (L : SerreOperator r) : ∀ n
    (j : Fin (r + n + 1)),
    (raiseOrderIterate L n).coeff j =
      if h : (j : ℕ) < r + 1 then L.coeff ⟨j, h⟩ else 0 := by
  intro n
  induction n with
  | zero =>
      intro j
      simp only [raiseOrderIterate]
      split
      · congr 1
      · omega
  | succ n ih =>
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [show raiseOrderIterate L (n + 1) = raiseOrder (raiseOrderIterate L n) by
          simp [raiseOrderIterate]]
        have hidx :
            (Fin.last (r + (n + 1)) : Fin ((r + n) + 2)) = Fin.last ((r + n) + 1) := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [hidx, raiseOrder_coeff_last]
        have hnot : ¬r + n + 1 < r + 1 := by omega
        simp only [Fin.val_last]
        rw [dite_eq_right hnot]
      · rw [show raiseOrderIterate L (n + 1) = raiseOrder (raiseOrderIterate L n) by
          simp [raiseOrderIterate]]
        have hidx :
            (i.castSucc : Fin (r + (n + 1) + 1)) =
              (i.castSucc : Fin ((r + n) + 2)) := by
          apply Fin.ext
          rfl
        rw [hidx, raiseOrder_coeff_castSucc, ih]
        rfl

/-- A zero-padded coefficient strictly beyond the original order is zero. -/
theorem raiseOrderIterate_coeff_eq_zero_of_le {r n : ℕ} (L : SerreOperator r)
    (j : Fin (r + n + 1)) (hj : r + 1 ≤ (j : ℕ)) :
    (raiseOrderIterate L n).coeff j = 0 := by
  rw [raiseOrderIterate_coeff]
  rw [dite_eq_right]
  omega

/-- A zero-padded coefficient within the original order is unchanged. -/
theorem raiseOrderIterate_coeff_eq_of_lt {r n : ℕ} (L : SerreOperator r)
    (j : Fin (r + n + 1)) (hj : (j : ℕ) < r + 1) :
    (raiseOrderIterate L n).coeff j = L.coeff ⟨j, hj⟩ := by
  rw [raiseOrderIterate_coeff]
  rw [dite_eq_left]

/-- Zero-padding changes only the formal order, not the declared coefficient weights. -/
theorem raiseOrderIterate_coeffCovariantAt {r n : ℕ} (L : SerreOperator r) (t : ℤ)
    (γ : SL(2, ℤ)) (hcov : L.CoeffCovariantAt t γ) :
    (raiseOrderIterate L n).CoeffCovariantAt t γ := by
  intro j
  rw [raiseOrderIterate_coeff]
  split
  · exact hcov ⟨j, ‹(j : ℕ) < r + 1›⟩
  · simp

/-- Zero-padding preserves declared coefficient weights on a subdomain. -/
theorem raiseOrderIterate_coeffCovariantOn {r n : ℕ} (L : SerreOperator r)
    {U : Set ℍ} (t : ℤ) (γ : SL(2, ℤ)) (hcov : L.CoeffCovariantOn U t γ) :
    (raiseOrderIterate L n).CoeffCovariantOn U t γ := by
  intro j z hz
  rw [raiseOrderIterate_coeff]
  split
  · exact hcov ⟨j, ‹(j : ℕ) < r + 1›⟩ hz
  · simp

/-- Zero-padding preserves coefficientwise equality on any subdomain. -/
theorem raiseOrderIterate_coeff_eqOn {r : ℕ} (L M : SerreOperator r) {U : Set ℍ}
    (hLM : ∀ j, Set.EqOn (L.coeff j) (M.coeff j) U) :
    ∀ n j, Set.EqOn ((raiseOrderIterate L n).coeff j)
      ((raiseOrderIterate M n).coeff j) U := by
  intro n j z hz
  rw [raiseOrderIterate_coeff, raiseOrderIterate_coeff]
  split
  · exact hLM _ hz
  · rfl

/-- Transport an operator along an equality of formal orders. -/
def orderCast {r s : ℕ} (h : r = s) (L : SerreOperator r) : SerreOperator s := h ▸ L

@[simp]
theorem orderCast_apply {r s : ℕ} (h : r = s) (L : SerreOperator r) (k : ℤ)
    (y : ℍ → ℂ) (z : ℍ) : (orderCast h L).apply k y z = L.apply k y z := by
  subst s
  rfl

/-- Transporting formal order preserves coefficient holomorphy. -/
theorem orderCast_coeff_mdifferentiable {r s : ℕ} (h : r = s) (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) : ∀ j, MDiff ((orderCast h L).coeff j) := by
  subst s
  exact hL

theorem orderCast_coeff_last {r s : ℕ} (h : r = s) (L : SerreOperator r) :
    (orderCast h L).coeff (Fin.last s) = L.coeff (Fin.last r) := by
  subst s
  rfl

@[simp]
theorem orderCast_coeff {r s : ℕ} (h : r = s) (L : SerreOperator r) (j : Fin (s + 1)) :
    (orderCast h L).coeff j =
      L.coeff (Fin.cast (congrArg (· + 1) h.symm) j) := by
  subst s
  rfl

/-- Transporting an operator's formal order preserves any declared coefficient covariance. -/
theorem orderCast_coeffCovariantAt {r s : ℕ} (h : r = s) (L : SerreOperator r)
    (t : ℤ) (γ : SL(2, ℤ)) (hcov : L.CoeffCovariantAt t γ) :
    (orderCast h L).CoeffCovariantAt t γ := by
  subst s
  exact hcov

/-- Transporting formal order preserves local coefficient covariance. -/
theorem orderCast_coeffCovariantOn {r s : ℕ} (h : r = s) (L : SerreOperator r)
    {U : Set ℍ} (t : ℤ) (γ : SL(2, ℤ)) (hcov : L.CoeffCovariantOn U t γ) :
    (orderCast h L).CoeffCovariantOn U t γ := by
  subst s
  exact hcov

theorem orderCast_isMonic {r s : ℕ} (h : r = s) (L : SerreOperator r)
    (hL : L.IsMonic) : (orderCast h L).IsMonic := by
  subst s
  exact hL

/-- Any positive amount of formal order raising has zero top coefficient. -/
theorem raiseOrderIterate_coeff_last_of_pos {r n : ℕ} (L : SerreOperator r) (hn : 0 < n) :
    (raiseOrderIterate L n).coeff (Fin.last (r + n)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [show raiseOrderIterate L (m + 1) = raiseOrder (raiseOrderIterate L m) by
    simp [raiseOrderIterate]]
  have hidx :
      (Fin.last (r + (m + 1)) : Fin ((r + m) + 2)) = Fin.last ((r + m) + 1) := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  rw [hidx, raiseOrder_coeff_last]

/-- The common-order representative of the `a`-th pure left derivative of an order-`r`
operator, padded by zero top coefficients to total order `r+d`. -/
def composeMonomial {r d : ℕ} (R : SerreOperator r) (k : ℤ) (a : Fin (d + 1)) :
    SerreOperator (r + d) :=
  orderCast (by
  have ha : (a : ℕ) ≤ d := Nat.le_of_lt_succ a.isLt
  omega) (raiseOrderIterate (serreLeftIterate R k a) (d - (a : ℕ)))

/-- A padded composition monomial has the expected semantic action. -/
theorem composeMonomial_apply {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (a : Fin (d + 1)) (y : ℍ → ℂ) (hR : ∀ j, MDiff (R.coeff j)) (hy : MDiff y)
    (z : ℍ) :
    (composeMonomial R k a).apply k y z =
      serreIterate (k + 2 * r) a (fun w ↦ R.apply k y w) z := by
  rw [composeMonomial, orderCast_apply, raiseOrderIterate_apply]
  exact congrFun (serreLeftIterate_apply R k y hR hy a) z

/-- A padded composition monomial has its expected semantic action on an open subdomain. -/
theorem composeMonomial_apply_on {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (a : Fin (d + 1)) (y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hR : ∀ j, MDiff[U] (R.coeff j)) (hy : MDiff[U] y) : ∀ z ∈ U,
    (composeMonomial R k a).apply k y z =
      serreIterate (k + 2 * r) a (fun w ↦ R.apply k y w) z := by
  intro z hz
  rw [composeMonomial, orderCast_apply, raiseOrderIterate_apply]
  exact serreLeftIterate_apply_on R k y hU hR hy a hz

/-- Composition-monomial coefficients depend only on the coefficient germs of the right factor. -/
theorem composeMonomial_coeff_eqOn {r d : ℕ} (R S : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hRS : ∀ j, Set.EqOn (R.coeff j) (S.coeff j) U)
    (a : Fin (d + 1)) : ∀ l,
    Set.EqOn ((composeMonomial R k a).coeff l) ((composeMonomial S k a).coeff l) U := by
  intro l
  rw [composeMonomial, composeMonomial, orderCast_coeff, orderCast_coeff]
  apply raiseOrderIterate_coeff_eqOn
  exact serreLeftIterate_coeff_eqOn R S k hU hRS a

/-- Every coefficient of a padded composition monomial is holomorphic. -/
theorem composeMonomial_coeff_mdifferentiable {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (hR : ∀ j, MDiff (R.coeff j)) (a : Fin (d + 1)) :
    ∀ j, MDiff ((composeMonomial R k a).coeff j) := by
  intro j
  rw [composeMonomial]
  apply orderCast_coeff_mdifferentiable
  exact raiseOrderIterate_coeff_mdifferentiable (serreLeftIterate R k a)
    (serreLeftIterate_coeff_mdifferentiable R k hR a) (d - (a : ℕ))

/-- The `a`-th composition monomial has declared coefficient weight `2(r+a-j)`;
zero-padding to the common order `r+d` does not alter this weight. -/
theorem composeMonomial_coeffCovariantAt {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (hR : ∀ j, MDiff (R.coeff j)) (γ : SL(2, ℤ))
    (hcov : R.CoeffCovariantAt (r : ℤ) γ) (a : Fin (d + 1)) :
    (composeMonomial R k a).CoeffCovariantAt ((r + (a : ℕ) : ℕ) : ℤ) γ := by
  rw [composeMonomial]
  apply orderCast_coeffCovariantAt
  apply raiseOrderIterate_coeffCovariantAt
  exact serreLeftIterate_coeffCovariantAt R k hR γ hcov a

/-- A padded composition monomial has its declared coefficient weights on an invariant open
domain. -/
theorem composeMonomial_coeffCovariantOn {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hR : ∀ j, MDiff[U] (R.coeff j))
    (γ : SL(2, ℤ)) (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hcov : R.CoeffCovariantOn U (r : ℤ) γ) (a : Fin (d + 1)) :
    (composeMonomial R k a).CoeffCovariantOn U ((r + (a : ℕ) : ℕ) : ℤ) γ := by
  rw [composeMonomial]
  apply orderCast_coeffCovariantOn
  apply raiseOrderIterate_coeffCovariantOn
  exact serreLeftIterate_coeffCovariantOn R k hU hR γ hγU hcov a

/-- Every nonfinal composition monomial has zero coefficient at the common top order. -/
theorem composeMonomial_coeff_last_eq_zero {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (a : Fin d) : (composeMonomial R k a.castSucc).coeff (Fin.last (r + d)) = 0 := by
  rw [composeMonomial, orderCast_coeff_last]
  apply raiseOrderIterate_coeff_last_of_pos
  simp only [Fin.val_castSucc]
  omega

/-- The final composition monomial is monic whenever the right factor is monic. -/
theorem composeMonomial_last_isMonic {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (hR : R.IsMonic) : (composeMonomial R k (Fin.last d)).IsMonic := by
  rw [composeMonomial]
  apply orderCast_isMonic
  have hzero : d - (Fin.last d : ℕ) = 0 := by simp
  rw [hzero]
  simpa [raiseOrderIterate] using serreLeftIterate_isMonic R k hR d

/-- The coefficient index of total derivative order `r+a` inside an order-`r+d` composition. -/
def compIndex (r : ℕ) {d : ℕ} (a : Fin (d + 1)) : Fin (r + d + 1) :=
  ⟨r + (a : ℕ), by omega⟩

/-- The canonical inclusion of the coefficient indices strictly below the right-factor order. -/
def lowIndex {r d : ℕ} (j : Fin r) : Fin (r + d + 1) := ⟨j, by omega⟩

/-- Split all coefficient indices into the part below `r` and the part `r, ..., r+d`. -/
theorem sum_low_high {r d : ℕ} (g : Fin (r + d + 1) → ℂ) :
    (∑ l, g l) = (∑ j : Fin r, g (lowIndex j)) +
      ∑ a : Fin (d + 1), g (compIndex r a) := by
  let e : Fin r ⊕ Fin (d + 1) ≃ Fin (r + d + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  calc
    (∑ l, g l) = ∑ x : Fin r ⊕ Fin (d + 1), g (e x) :=
      (Equiv.sum_comp e g).symm
    _ = (∑ j : Fin r, g (e (Sum.inl j))) +
        ∑ a : Fin (d + 1), g (e (Sum.inr a)) := Fintype.sum_sum_type _
    _ = (∑ j : Fin r, g (lowIndex j)) +
        ∑ a : Fin (d + 1), g (compIndex r a) := by
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _hj
        congr 1
      · apply Finset.sum_congr rfl
        intro a _ha
        congr 1

/-- A lower quotient monomial cannot contribute to a strictly higher total derivative order. -/
theorem composeMonomial_coeff_compIndex_eq_zero_of_lt {r d : ℕ} (R : SerreOperator r)
    (k : ℤ) (a b : Fin (d + 1)) (hba : b < a) :
    (composeMonomial R k b).coeff (compIndex r a) = 0 := by
  rw [composeMonomial, orderCast_coeff]
  apply raiseOrderIterate_coeff_eq_zero_of_le
  simp only [Fin.val_cast, compIndex]
  omega

/-- Every quotient monomial has diagonal coefficient equal to the top coefficient of its right
factor; no global monicity assumption is needed. -/
theorem composeMonomial_coeff_compIndex_self_eq_last {r d : ℕ} (R : SerreOperator r)
    (k : ℤ) (a : Fin (d + 1)) :
    (composeMonomial R k a).coeff (compIndex r a) = R.coeff (Fin.last r) := by
  have hord : r + (a : ℕ) + (d - (a : ℕ)) = r + d := by
    have ha : (a : ℕ) ≤ d := Nat.le_of_lt_succ a.isLt
    omega
  change (orderCast hord (raiseOrderIterate (serreLeftIterate R k a)
    (d - (a : ℕ)))).coeff (compIndex r a) = R.coeff (Fin.last r)
  rw [orderCast_coeff]
  have hlt :
      ((Fin.cast (congrArg (· + 1) hord.symm) (compIndex r a) :
        Fin (r + (a : ℕ) + (d - (a : ℕ)) + 1)) : ℕ) <
        r + (a : ℕ) + 1 := by
    simp only [Fin.val_cast, compIndex]
    omega
  rw [raiseOrderIterate_coeff_eq_of_lt _ _ hlt]
  have hidx :
      (⟨Fin.cast (congrArg (· + 1) hord.symm) (compIndex r a), hlt⟩ :
        Fin (r + (a : ℕ) + 1)) = Fin.last (r + (a : ℕ)) := by
    apply Fin.ext
    simp only [Fin.val_cast, compIndex, Fin.val_last]
  rw [hidx]
  exact serreLeftIterate_coeff_last R k a

/-- For a monic right factor, every quotient monomial has diagonal coefficient one. -/
theorem composeMonomial_coeff_compIndex_self {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (hR : R.IsMonic) (a : Fin (d + 1)) :
    (composeMonomial R k a).coeff (compIndex r a) = 1 := by
  rw [composeMonomial_coeff_compIndex_self_eq_last R k a]
  exact hR


end SerreOperator

end MultisolutionCrum

end

end TauCeti

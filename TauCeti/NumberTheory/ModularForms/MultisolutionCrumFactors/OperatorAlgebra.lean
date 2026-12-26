/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.MultisolutionCrumFactors.SerreCalculus
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.Derivative.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Algebra of finite Serre operators

Identity and ordinary-derivative operators, first-order factors, left composition, order
raising, and composition monomials. Zero-padding places all composition monomials at a
common formal order. Their triangular coefficient identities support finite right division
and the construction of quotient operators in multisolution Crum factorization.

-/

open Matrix UpperHalfPlane TauCeti.ModularForm
open _root_.Derivative
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

public noncomputable section

namespace MultisolutionCrum

namespace SerreOperator

/-- The identity operator. -/
def identity : SerreOperator 0 where
  coeff _ := 1

@[simp]
theorem identity_coeff (j : Fin 1) : identity.coeff j = 1 := (rfl)

@[simp]
theorem identity_apply (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : identity.apply k f z = f z := by
  simp [ apply_apply, identity]

@[simp]
theorem identity_isMonic : identity.IsMonic :=
  (isMonic_iff _).mpr (identity_coeff _)

/-- Ordinary normalized second differentiation, expressed in the changing-weight Serre basis
starting at weight `k`. -/
def ordinarySecondDerivativeOperator (k : ℤ) : SerreOperator 2 where
  coeff := Fin.cases
    (fun z ↦ (k : ℂ) * 12⁻¹ *
        normalizedDerivOfComplex EisensteinSeries.E2 z +
      (k : ℂ) ^ 2 * 144⁻¹ * EisensteinSeries.E2 z ^ 2)
    (Fin.cases (fun z ↦ ((k : ℂ) + 1) * 6⁻¹ * EisensteinSeries.E2 z) (fun _ ↦ 1))

@[simp]
theorem ordinarySecondDerivativeOperator_coeff_zero (k : ℤ) :
    (ordinarySecondDerivativeOperator k).coeff 0 =
      fun z ↦ (k : ℂ) * 12⁻¹ *
          normalizedDerivOfComplex EisensteinSeries.E2 z +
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

/-- Ordinary normalized second differentiation is monic in the Serre basis. -/
@[simp]
theorem ordinarySecondDerivativeOperator_isMonic (k : ℤ) :
    (ordinarySecondDerivativeOperator k).IsMonic :=
  (isMonic_iff _).mpr (ordinarySecondDerivativeOperator_coeff_two k)

theorem ordinarySecondDerivativeOperator_coeff_mdifferentiable (k : ℤ) (j : Fin 3) :
    MDiff ((ordinarySecondDerivativeOperator k).coeff j) := by
  match j with
  | 0 =>
    rw [ordinarySecondDerivativeOperator_coeff_zero]
    convert
      ((normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable).const_smul
        ((k : ℂ) * 12⁻¹)).add
      ((E2_mdifferentiable.pow 2).const_smul ((k : ℂ) ^ 2 * 144⁻¹)) using 1
  | 1 =>
    rw [ordinarySecondDerivativeOperator_coeff_one]
    convert E2_mdifferentiable.const_smul (((k : ℂ) + 1) * 6⁻¹) using 1
  | 2 =>
    rw [ordinarySecondDerivativeOperator_coeff_two]
    exact mdifferentiable_const

/-- Expand the derivative of the first Serre iterate at a holomorphic germ. -/
private theorem normalizedDerivOfComplex_serreIter_one (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hy : MDiff[U] y) {z : ℍ} (hz : z ∈ U) :
    normalizedDerivOfComplex (serreIter k 1 y) z =
      normalizedDerivOfComplex (normalizedDerivOfComplex y) z -
        ((k : ℂ) * 12⁻¹) * (normalizedDerivOfComplex EisensteinSeries.E2 z * y z +
          EisensteinSeries.E2 z * normalizedDerivOfComplex y z) := by
  have hyz : MDiffAt y z := hy.mdifferentiableAt (hU.mem_nhds hz)
  have hDy : MDiffAt (normalizedDerivOfComplex y) z := by
    apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    apply (SerreDerivative.analyticAt_normalizedDerivOfComplex_comp_ofComplex z.im_pos
      (Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((TauCeti.UpperHalfPlane.differentiableOn_comp_ofComplex_image
          hy).eventually_differentiableAt
          ((UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU).mem_nhds
            ⟨z, hz, rfl⟩)))).differentiableAt
  let c : ℂ := (k : ℂ) * 12⁻¹
  have h1 : serreIter k 1 y =
      normalizedDerivOfComplex y - c • (EisensteinSeries.E2 * y) := by
    ext w
    simp only [serreIter_succ, serreIter_zero, Nat.cast_zero, mul_zero, add_zero,
      serreDerivative_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, c]
    ring
  have hD1 : normalizedDerivOfComplex (serreIter k 1 y) z =
      normalizedDerivOfComplex (normalizedDerivOfComplex y) z -
        c * (normalizedDerivOfComplex EisensteinSeries.E2 z * y z +
          EisensteinSeries.E2 z * normalizedDerivOfComplex y z) := by
    rw [h1]
    have hE : DifferentiableAt ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
      UpperHalfPlane.mdifferentiableAt_iff.mp E2_mdifferentiable.mdifferentiableAt
    have hY := UpperHalfPlane.mdifferentiableAt_iff.mp hyz
    have hD := UpperHalfPlane.mdifferentiableAt_iff.mp hDy
    change (2 * Real.pi * Complex.I)⁻¹ *
      deriv ((normalizedDerivOfComplex y ∘ UpperHalfPlane.ofComplex) -
        fun w ↦ c * ((EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) *
          (y ∘ UpperHalfPlane.ofComplex)) w) (z : ℂ) = _
    rw [deriv_sub hD ((hE.mul hY).const_mul c),
      deriv_const_mul c (hE.mul hY), deriv_mul hE hY]
    simp only [normalizedDerivOfComplex, Function.comp_apply, UpperHalfPlane.ofComplex_apply]
    ring
  exact hD1

/-- On an open domain where its input is holomorphic, the Serre-basis operator acts as
ordinary normalized second differentiation. -/
theorem ordinarySecondDerivativeOperator_apply_eqOn (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hy : MDiff[U] y) :
    Set.EqOn (fun z ↦
      (ordinarySecondDerivativeOperator k).apply k y z)
      (normalizedDerivOfComplex (normalizedDerivOfComplex y)) U := by
  intro z hz
  dsimp only
  let c : ℂ := (k : ℂ) * 12⁻¹
  have h1 : serreIter k 1 y =
      normalizedDerivOfComplex y - c • (EisensteinSeries.E2 * y) := by
    ext w
    simp only [serreIter_succ, serreIter_zero, Nat.cast_zero, mul_zero, add_zero,
      serreDerivative_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, c]
    ring
  have hD1 := normalizedDerivOfComplex_serreIter_one k y hU hy hz
  have h2 : serreIter k 2 y =
      serreDerivative ((k : ℂ) + 2) (serreIter k 1 y) := by
    rw [show serreIter k 2 y = serreIter k (1 + 1) y from rfl, serreIter_succ]
    congr 1
    push_cast
    ring
  rw [ apply_apply, Fin.sum_univ_three]
  rw [ordinarySecondDerivativeOperator_coeff_zero,
    ordinarySecondDerivativeOperator_coeff_one,
    ordinarySecondDerivativeOperator_coeff_two]
  simp only [Fin.val_zero, Fin.val_one, serreIter_zero, Pi.one_apply, one_mul]
  -- The numeral index has value two; no operator definition is unfolded here.
  rw [show (2 : Fin 3).val = 2 by rfl]
  rw [h2]
  simp only [serreDerivative_apply]
  rw [hD1, congrFun h1 z]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [c]
  ring

/-- Globally holomorphic inputs give the ordinary normalized second derivative. -/
theorem ordinarySecondDerivativeOperator_apply (k : ℤ) (y : ℍ → ℂ) (hy : MDiff y)
    (z : ℍ) :
    (ordinarySecondDerivativeOperator k).apply k y z =
      normalizedDerivOfComplex (normalizedDerivOfComplex y) z :=
  ordinarySecondDerivativeOperator_apply_eqOn k y isOpen_univ
    (mdifferentiableOn_univ.mpr hy) (Set.mem_univ z)

/-- The monic first-order Darboux factor attached to a nonvanishing function. -/
def firstOrderFactor (k : ℤ) (g : ℍ → ℂ) : SerreOperator 1 where
  coeff := Fin.lastCases 1 (fun _ z ↦ -(serreIter k 1 g z / g z))

@[simp]
theorem firstOrderFactor_coeff_zero (k : ℤ) (g : ℍ → ℂ) :
    (firstOrderFactor k g).coeff 0 = fun z ↦ -(serreIter k 1 g z / g z) := (rfl)

@[simp]
theorem firstOrderFactor_coeff_last (k : ℤ) (g : ℍ → ℂ) :
    (firstOrderFactor k g).coeff (Fin.last 1) = 1 := by
  simp only [firstOrderFactor, Fin.lastCases_last]

@[simp]
theorem firstOrderFactor_apply (k : ℤ) (g y : ℍ → ℂ) (z : ℍ) :
    (firstOrderFactor k g).apply k y z =
      serreIter k 1 y z - serreIter k 1 g z / g z * y z := by
  rw [apply_apply, Fin.sum_univ_two, firstOrderFactor_coeff_zero]
  rw [show (1 : Fin 2) = Fin.last 1 from Fin.ext rfl, firstOrderFactor_coeff_last]
  simp only [Fin.val_zero, Fin.val_last, serreIter_zero, Pi.one_apply, one_mul]
  ring

/-- The Darboux factor attached to a pointwise nonzero function annihilates that function. -/
theorem firstOrderFactor_self_apply (k : ℤ) (g : ℍ → ℂ) (z : ℍ) (hg : g z ≠ 0) :
    (firstOrderFactor k g).apply k g z = 0 := by
  rw [firstOrderFactor_apply]
  field_simp
  ring

@[simp]
theorem firstOrderFactor_isMonic (k : ℤ) (g : ℍ → ℂ) :
    (firstOrderFactor k g).IsMonic :=
  (isMonic_iff _).mpr (firstOrderFactor_coeff_last k g)

/-- On an open domain, a nonzero scalar character cancels from the Darboux
coefficient, which transforms with weight two. -/
theorem firstOrderFactor_coeff_zero_slash_eqOn_of_character (k : ℤ) {g : ℍ → ℂ}
    {U : Set ℍ} (hU : IsOpen U) (hg : MDiff[U] g) (γ : SL(2, ℤ))
    (χ : ℂ) (hχ : χ ≠ 0)
    (hchar : Set.EqOn (g ∣[k] γ) (χ • g) U) :
    Set.EqOn ((firstOrderFactor k g).coeff 0 ∣[(2 : ℤ)] γ)
      ((firstOrderFactor k g).coeff 0) U := by
  have hcoeff : (firstOrderFactor k g).coeff 0 = -(serreIter k 1 g / g) := by
    rw [firstOrderFactor_coeff_zero]
    rfl
  rw [hcoeff, SlashAction.neg_slash,
    show (2 : ℤ) = (k + 2) - k by ring, ModularForm.div_slash_SL2]
  intro z hz
  have hsg : MDiffAt (g ∣[k] γ) z :=
    ((hg.mdifferentiableAt (hU.mem_nhds hz)).const_smul χ).congr_of_eventuallyEq
      (hchar.eventuallyEq_of_mem (hU.mem_nhds hz))
  have hgtrans : MDiffAt g (γ • z) := by
    have hinv : MDiffAt ((g ∣[k] γ) ∣[k] γ⁻¹) (γ • z) := by
      rw [ModularForm.SL_slash]
      apply MDifferentiableAt.slash
      rw [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
        Matrix.SpecialLinearGroup.mapGL_smul, inv_smul_smul]
      exact hsg
    simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] using hinv
  have hs : (serreIter k 1 g ∣[k + 2] γ) z = serreIter k 1 (g ∣[k] γ) z := by
    simpa only [serreIter_succ, serreIter_zero, Nat.cast_zero, mul_zero, add_zero] using
      (serreDerivative_slash_equivariant_at (k := k) hgtrans)
  have heq := serreIter_eqOn_of_eqOn k hU hchar 1 hz
  change -((serreIter k 1 g ∣[k + 2] γ) z / (g ∣[k] γ) z) =
    -(serreIter k 1 g z / g z)
  rw [hs, heq, hchar hz, serreIter_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  exact mul_div_mul_left _ _ hχ

/-- A global scalar character cancels from the Darboux coefficient, including the zero
character, which forces the defining function to vanish. -/
theorem firstOrderFactor_coeff_zero_slash_of_character (k : ℤ) (g : ℍ → ℂ)
    (hg : MDiff g) (γ : SL(2, ℤ)) (χ : ℂ) (hchar : g ∣[k] γ = χ • g) :
    (firstOrderFactor k g).coeff 0 ∣[(2 : ℤ)] γ = (firstOrderFactor k g).coeff 0 := by
  by_cases hχ : χ ≠ 0
  · exact (Set.eqOn_univ _ _).mp (firstOrderFactor_coeff_zero_slash_eqOn_of_character k
      isOpen_univ (mdifferentiableOn_univ.mpr hg) γ χ hχ (fun _ _ ↦ congrFun hchar _))
  · have hχ0 : χ = 0 := not_ne_iff.mp hχ
    have hg0 : g = 0 := (SlashAction.slash_eq_zero_iff k γ g).mp (by simpa [hχ0] using hchar)
    rw [hg0, firstOrderFactor_coeff_zero]
    simp only [serreIter_zero_fun, Pi.zero_apply, zero_div, neg_zero]
    exact SlashAction.zero_slash _ _

/-- A character-defined monic Darboux factor is coefficient-covariant of order one: weight two
for the constant coefficient and weight zero for the leading coefficient. -/
theorem firstOrderFactor_coeffCovariant_of_character (k : ℤ) (g : ℍ → ℂ)
    (hg : MDiff g) (γ : SL(2, ℤ)) (χ : ℂ)
    (hchar : g ∣[k] γ = χ • g) :
    (firstOrderFactor k g).CoeffCovariant 1 γ := by
  rw [coeffCovariant_iff]
  intro l
  refine Fin.lastCases ?_ (fun j ↦ ?_) l
  · simpa only [firstOrderFactor_coeff_last, Fin.val_last, Nat.cast_one,
      sub_self, mul_zero] using ModularForm.is_invariant_one γ
  · have hj : j.castSucc = (0 : Fin 2) := by
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_zero]
      omega
    simpa only [hj, Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] using
      firstOrderFactor_coeff_zero_slash_of_character k g hg γ χ hchar

/-- A character-defined Darboux factor is coefficient-covariant on an open domain. -/
theorem firstOrderFactor_coeffCovariantOn_of_character (k : ℤ) {g : ℍ → ℂ}
    {U : Set ℍ} (hU : IsOpen U) (hg : MDiff[U] g) (γ : SL(2, ℤ))
    (χ : ℂ) (hχ : χ ≠ 0)
    (hchar : Set.EqOn (g ∣[k] γ) (χ • g) U) :
    (firstOrderFactor k g).CoeffCovariantOn U 1 γ := by
  rw [coeffCovariantOn_iff]
  intro l
  refine Fin.lastCases ?_ (fun j ↦ ?_) l
  · intro z _
    simpa only [firstOrderFactor_coeff_last, Fin.val_last, Nat.cast_one,
      sub_self, mul_zero] using congrFun (ModularForm.is_invariant_one γ) z
  · have hj : j.castSucc = (0 : Fin 2) := Fin.ext (by simp)
    simpa only [hj, Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] using
      firstOrderFactor_coeff_zero_slash_eqOn_of_character k hU hg γ χ hχ hchar

/-- The coefficients of the Darboux factor of `g` are holomorphic on an open set `U` where `g`
is holomorphic and nonvanishing. -/
theorem firstOrderFactor_coeff_mdifferentiableOn (k : ℤ) {g : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hg : MDiff[U] g) (hg₀ : ∀ z ∈ U, g z ≠ 0) (j : Fin 2) :
    MDiff[U] ((firstOrderFactor k g).coeff j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [firstOrderFactor_coeff_last]
    exact mdifferentiableOn_const
  · have hi : i.castSucc = (0 : Fin 2) := Fin.ext (by simp)
    rw [hi, firstOrderFactor_coeff_zero]
    exact ((mdifferentiableOn_serreIter k hU hg 1).div hg hg₀).neg

/-- The coefficients of the Darboux factor of a holomorphic nowhere-vanishing `g` are
holomorphic. -/
theorem firstOrderFactor_coeff_mdifferentiable (k : ℤ) {g : ℍ → ℂ} (hg : MDiff g)
    (hg₀ : ∀ z, g z ≠ 0) (j : Fin 2) :
    MDiff ((firstOrderFactor k g).coeff j) := by
  rw [← mdifferentiableOn_univ]
  exact firstOrderFactor_coeff_mdifferentiableOn k isOpen_univ
    (mdifferentiableOn_univ.mpr hg) (fun z _ ↦ hg₀ z) j

/-- One changing-weight derivative of an operator application, localized to an open subdomain. -/
theorem serreIter_one_apply_eqOn {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (hy : MDiff[U] y) :
    Set.EqOn (serreIter (k + 2 * r) 1 (fun w ↦ L.apply k y w))
      (fun z ↦ ∑ j : Fin (r + 1),
        (serreIter (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) * serreIter k j y +
          L.coeff j * serreIter k ((j : ℕ) + 1) y) z) U := by
  have happ : (fun z ↦ L.apply k y z) =
      ∑ j : Fin (r + 1), L.coeff j * serreIter k j y := apply_eq_sum L k _
  intro z hz
  rw [happ]
  rw [serreIter_sum_eqOn Finset.univ (k + 2 * r)
    (fun j ↦ L.coeff j * serreIter k j y) hU (fun j _hj ↦
      (hL j).mul (mdifferentiableOn_serreIter k hU hy j)) 1 hz]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _hj
  have hw : k + 2 * (r : ℤ) =
      2 * ((r - (j : ℕ) : ℕ) : ℤ) + (k + 2 * (j : ℤ)) := by
    omega
  rw [hw, serreIter_one_mul_at _ _
    ((hL j).mdifferentiableAt (hU.mem_nhds hz))
    ((mdifferentiableOn_serreIter k hU hy j).mdifferentiableAt (hU.mem_nhds hz))]
  rw [serreIter_serreIter k j 1 y]
  simp only [Pi.add_apply, Pi.mul_apply]

/-- One changing-weight derivative of an operator application, expanded coefficient by
coefficient.  The two weights in each product add to the output weight `k + 2r`. -/
theorem serreIter_one_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) :
    serreIter (k + 2 * r) 1 (fun z ↦ L.apply k y z) =
      ∑ j : Fin (r + 1),
        (serreIter (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) * serreIter k j y +
          L.coeff j * serreIter k ((j : ℕ) + 1) y) := by
  rw [← Set.eqOn_univ]
  intro z hz
  simpa only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply] using
    serreIter_one_apply_eqOn L k y isOpen_univ
      (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) (mdifferentiableOn_univ.mpr hy) hz

/-- Applying the Darboux factor of `g` at weight `k + 2r` after `L`, expanded coefficient by
coefficient in the Serre iterates of `y`, at points of an open set `U` on which the coefficients
of `L` and the input `y` are holomorphic. -/
theorem firstOrderFactor_comp_apply_sum_eqOn {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hL : ∀ j, MDiff[U] (L.coeff j)) (hy : MDiff[U] y) :
    Set.EqOn (fun z ↦ (firstOrderFactor (k + 2 * r) g).apply (k + 2 * r)
        (fun w ↦ L.apply k y w) z)
      (fun z ↦ ∑ j : Fin (r + 1),
        ((serreIter (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) z -
            serreIter (k + 2 * r) 1 g z / g z * L.coeff j z) *
            serreIter k j y z +
          L.coeff j z * serreIter k ((j : ℕ) + 1) y z)) U := by
  intro z hz
  dsimp only
  rw [firstOrderFactor_apply, serreIter_one_apply_eqOn L k y hU hL hy hz]
  rw [ apply_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- Applying the Darboux factor of `g` at weight `k + 2r` after `L`, expanded coefficient by
coefficient in the Serre iterates of `y`, for globally holomorphic coefficients and input. -/
theorem firstOrderFactor_comp_apply_sum {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g y : ℍ → ℂ) (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) (z : ℍ) :
    (firstOrderFactor (k + 2 * r) g).apply (k + 2 * r) (fun w ↦ L.apply k y w) z =
      ∑ j : Fin (r + 1),
        ((serreIter (2 * ((r - (j : ℕ) : ℕ) : ℤ)) 1 (L.coeff j) z -
            serreIter (k + 2 * r) 1 g z / g z * L.coeff j z) *
            serreIter k j y z +
          L.coeff j z * serreIter k ((j : ℕ) + 1) y z) := by
  exact firstOrderFactor_comp_apply_sum_eqOn L k g y isOpen_univ
    (fun j ↦ mdifferentiableOn_univ.mpr (hL j))
    (mdifferentiableOn_univ.mpr hy) (Set.mem_univ z)

/-- The explicit order-`r+1` operator obtained by applying one pure Serre derivative on the
left of an order-`r` operator. -/
def serreLeftCompose {r : ℕ} (L : SerreOperator r) : SerreOperator (r + 1) where
  coeff := Fin.lastCases (L.coeff (Fin.last r)) <|
    Fin.cases
      (serreIter (2 * (r : ℤ)) 1 (L.coeff 0))
      (fun j z ↦ L.coeff j.castSucc z +
        serreIter (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ) z)

@[simp]
theorem serreLeftCompose_coeff_last {r : ℕ} (L : SerreOperator r) :
    (serreLeftCompose L).coeff (Fin.last (r + 1)) = L.coeff (Fin.last r) := by
  simp [serreLeftCompose]

@[simp]
theorem serreLeftCompose_coeff_zero {r : ℕ} (L : SerreOperator r) :
    (serreLeftCompose L).coeff 0 = serreIter (2 * (r : ℤ)) 1 (L.coeff 0) := by
  rw [← Fin.castSucc_zero]
  simp only [serreLeftCompose, Fin.lastCases_castSucc, Fin.cases_zero]

@[simp]
theorem serreLeftCompose_coeff_succ {r : ℕ} (L : SerreOperator r) (j : Fin r) :
    (serreLeftCompose L).coeff j.castSucc.succ =
      fun z ↦ L.coeff j.castSucc z +
        serreIter (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ) z := by
  rw [← Fin.castSucc_succ]
  simp only [serreLeftCompose, Fin.lastCases_castSucc, Fin.cases_succ]

/-- Pure left Serre composition has the expected semantic action on an open subdomain. -/
theorem serreLeftCompose_apply_eqOn {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (hy : MDiff[U] y) :
    Set.EqOn (fun z ↦ (serreLeftCompose L).apply k y z)
      (serreIter (k + 2 * r) 1 (fun w ↦ L.apply k y w)) U := by
  intro z hz
  dsimp only
  rw [serreIter_one_apply_eqOn L k y hU hL hy hz]
  rw [ apply_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [Fin.sum_add_shift]
  rw [Fin.castSucc_zero,
    serreLeftCompose_coeff_zero]
  simp only [Fin.castSucc_succ, serreLeftCompose_coeff_succ, serreLeftCompose_coeff_last,
    Fin.val_zero,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last, Nat.sub_zero]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- Pure left Serre composition has the expected semantic action. -/
theorem serreLeftCompose_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) (z : ℍ) :
    (serreLeftCompose L).apply k y z =
      serreIter (k + 2 * r) 1 (fun w ↦ L.apply k y w) z := by
  exact serreLeftCompose_apply_eqOn L k y isOpen_univ (fun j ↦ mdifferentiableOn_univ.mpr (hL j))
    (mdifferentiableOn_univ.mpr hy) (Set.mem_univ z)

/-- Cast the successor-index subtraction used in coefficient weights. -/
private theorem cast_sub_succ {r : ℕ} (j : Fin r) :
    ((r - ((j : ℕ) + 1) : ℕ) : ℤ) = (r : ℤ) - ((j : ℤ) + 1) := by
  rw [Nat.cast_sub j.isLt]
  push_cast
  rfl

/-- Pure left Serre composition preserves coefficient weights on an invariant open domain. -/
theorem serreLeftCompose_coeffCovariantOn {r : ℕ} (L : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (γ : SL(2, ℤ)) (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hcov : L.CoeffCovariantOn U (r : ℤ) γ) :
    (serreLeftCompose L).CoeffCovariantOn U ((r + 1 : ℕ) : ℤ) γ := by
  rw [coeffCovariantOn_iff] at hcov ⊢
  intro q
  refine Fin.lastCases ?_ (fun i ↦ ?_) q
  · simpa [serreLeftCompose_coeff_last] using hcov (Fin.last r)
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : Set.EqOn (L.coeff 0 ∣[2 * (r : ℤ)] γ) (L.coeff 0) U := by
        simpa using hcov 0
      rw [Fin.castSucc_zero, serreLeftCompose_coeff_zero,
        show 2 * ((((r + 1 : ℕ) : ℤ)) - ((0 : Fin (r + 2)) : ℤ)) = 2 * (r : ℤ) + 2 by
          simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring]
      exact serreIter_one_slash_eqOn_of_slash_eqOn _ hU (hL 0) hγU h0
    · intro z hz
      rw [Fin.castSucc_succ, serreLeftCompose_coeff_succ]
      have hsub := cast_sub_succ j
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
      have hw : 2 * ((((r + 1 : ℕ) : ℤ)) - (j.castSucc.succ : ℤ)) =
          2 * ((r : ℤ) - (j : ℤ)) := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        push_cast
        ring
      have hsecond := serreIter_one_slash_eqOn_of_slash_eqOn _ hU (hL j.succ) hγU hnext
      rw [show 2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ) + 2 = 2 * ((r : ℤ) - (j : ℤ)) by
        rw [hsub]; ring] at hsecond
      rw [hw]
      exact add_slash_eqOn_of_slash_eqOn hfirst hsecond hz

/-- Pure left Serre composition preserves the standard coefficient weights while increasing
the operator order by one. -/
theorem serreLeftCompose_coeffCovariant {r : ℕ} (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) (γ : SL(2, ℤ))
    (hcov : L.CoeffCovariant (r : ℤ) γ) :
    (serreLeftCompose L).CoeffCovariant ((r + 1 : ℕ) : ℤ) γ := by
  exact (coeffCovariantOn_univ_iff _ _ _).mp
    (serreLeftCompose_coeffCovariantOn L isOpen_univ
      (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) γ (Set.mapsTo_univ _ Set.univ)
      ((coeffCovariantOn_univ_iff _ _ _).mpr hcov))

/-- Pure left Serre composition preserves coefficient holomorphy on an open subdomain. -/
theorem serreLeftCompose_coeff_mdifferentiableOn {r : ℕ} (L : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j)) :
    ∀ j, MDiff[U] ((serreLeftCompose L).coeff j) := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa using hL (Fin.last r)
  · refine Fin.cases ?_ (fun l ↦ ?_) i
    · simpa using mdifferentiableOn_serreIter (2 * (r : ℤ)) hU (hL 0) 1
    · rw [Fin.castSucc_succ, serreLeftCompose_coeff_succ]
      exact (hL l.castSucc).add <|
        mdifferentiableOn_serreIter
          (2 * ((r - ((l : ℕ) + 1) : ℕ) : ℤ)) hU (hL l.succ) 1

/-- Pure left Serre composition preserves holomorphic coefficients. -/
theorem serreLeftCompose_coeff_mdifferentiable {r : ℕ} (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) : ∀ j, MDiff ((serreLeftCompose L).coeff j) := by
  intro j
  rw [← mdifferentiableOn_univ]
  exact serreLeftCompose_coeff_mdifferentiableOn L isOpen_univ
    (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) j

/-- Pure left composition preserves coefficientwise equality on an open subdomain. -/
theorem serreLeftCompose_coeff_eqOn {r : ℕ} (L M : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hLM : ∀ j, Set.EqOn (L.coeff j) (M.coeff j) U) :
    ∀ j, Set.EqOn ((serreLeftCompose L).coeff j)
      ((serreLeftCompose M).coeff j) U := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa using hLM (Fin.last r)
  · refine Fin.cases ?_ (fun l ↦ ?_) i
    · simpa using serreIter_eqOn_of_eqOn (2 * (r : ℤ)) hU (hLM 0) 1
    · intro z hz
      rw [Fin.castSucc_succ, serreLeftCompose_coeff_succ, serreLeftCompose_coeff_succ]
      dsimp only
      rw [hLM l.castSucc hz,
        serreIter_eqOn_of_eqOn
          (2 * ((r - ((l : ℕ) + 1) : ℕ) : ℤ)) hU (hLM l.succ) 1 hz]

@[simp]
theorem serreLeftCompose_isMonic {r : ℕ} (L : SerreOperator r)
    (hL : L.IsMonic) : (serreLeftCompose L).IsMonic := by
  simpa [ isMonic_iff] using hL

/-- Transport an operator along an equality of formal orders. -/
def orderCast {r s : ℕ} (h : r = s) (L : SerreOperator r) : SerreOperator s := h ▸ L

@[simp]
theorem orderCast_apply {r s : ℕ} (h : r = s) (L : SerreOperator r) (k : ℤ)
    (y : ℍ → ℂ) (z : ℍ) : (orderCast h L).apply k y z = L.apply k y z := by
  subst s
  rfl

/-- Transport of the formal order preserves local coefficient holomorphy. -/
theorem orderCast_coeff_mdifferentiableOn {r s : ℕ} (h : r = s) (L : SerreOperator r)
    {U : Set ℍ} (hL : ∀ j, MDiff[U] (L.coeff j)) :
    ∀ j, MDiff[U] ((orderCast h L).coeff j) := by
  subst s
  exact hL

/-- Transporting formal order preserves coefficient holomorphy. -/
theorem orderCast_coeff_mdifferentiable {r s : ℕ} (h : r = s) (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) : ∀ j, MDiff ((orderCast h L).coeff j) := by
  intro j
  rw [← mdifferentiableOn_univ]
  exact orderCast_coeff_mdifferentiableOn h L
    (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) j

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
theorem orderCast_coeffCovariant {r s : ℕ} (h : r = s) (L : SerreOperator r)
    (t : ℤ) (γ : SL(2, ℤ)) (hcov : L.CoeffCovariant t γ) :
    (orderCast h L).CoeffCovariant t γ := by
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

/-- Iterated pure Serre composition on the left. -/
def serreLeftIterate {r : ℕ} (L : SerreOperator r) :
    (n : ℕ) → SerreOperator (r + n)
  | 0 => orderCast (by omega) L
  | n + 1 => orderCast (by omega) (serreLeftCompose (serreLeftIterate L n))

/-- Pure left iteration starts at the given operator. -/
@[simp]
theorem serreLeftIterate_zero {r : ℕ} (L : SerreOperator r) :
    serreLeftIterate L 0 = L := by
  simp [serreLeftIterate, orderCast]

/-- The canonical successor equation for pure left iteration. -/
@[simp]
theorem serreLeftIterate_succ {r : ℕ} (L : SerreOperator r) (n : ℕ) :
    serreLeftIterate L (n + 1) = serreLeftCompose (serreLeftIterate L n) := by
  simp [serreLeftIterate, orderCast]

/-- Every coefficient of an iterated pure left composition remains holomorphic on an open
subdomain. -/
theorem serreLeftIterate_coeff_mdifferentiableOn {r : ℕ} (L : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j)) :
    ∀ n j, MDiff[U] ((serreLeftIterate L n).coeff j) := by
  intro n
  induction n with
  | zero =>
      intro j
      simpa only [serreLeftIterate_zero] using hL j
  | succ n ih =>
      intro j
      simpa only [serreLeftIterate_succ] using
        serreLeftCompose_coeff_mdifferentiableOn
          (serreLeftIterate L n) hU ih j

/-- Every coefficient of an iterated pure left composition remains holomorphic. -/
theorem serreLeftIterate_coeff_mdifferentiable {r : ℕ} (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) :
    ∀ n j, MDiff ((serreLeftIterate L n).coeff j) := by
  intro n j
  rw [← mdifferentiableOn_univ]
  exact serreLeftIterate_coeff_mdifferentiableOn L isOpen_univ
    (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) n j

/-- Iterated pure left composition preserves coefficient weights on an invariant open domain. -/
theorem serreLeftIterate_coeffCovariantOn {r : ℕ} (L : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (γ : SL(2, ℤ)) (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hcov : L.CoeffCovariantOn U (r : ℤ) γ) :
    ∀ n, (serreLeftIterate L n).CoeffCovariantOn U ((r + n : ℕ) : ℤ) γ := by
  intro n
  induction n with
  | zero => simpa only [serreLeftIterate_zero, Nat.add_zero] using hcov
  | succ n ih =>
      simpa only [serreLeftIterate_succ, Nat.add_assoc] using
        serreLeftCompose_coeffCovariantOn (serreLeftIterate L n) hU
          (serreLeftIterate_coeff_mdifferentiableOn L hU hL n) γ hγU ih

/-- Iterated pure left Serre composition gives coefficient weight `2(r+n-j)` at stage `n`. -/
theorem serreLeftIterate_coeffCovariant {r : ℕ} (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) (γ : SL(2, ℤ))
    (hcov : L.CoeffCovariant (r : ℤ) γ) :
    ∀ n, (serreLeftIterate L n).CoeffCovariant ((r + n : ℕ) : ℤ) γ := by
  intro n
  exact (coeffCovariantOn_univ_iff _ _ _).mp
    (serreLeftIterate_coeffCovariantOn L isOpen_univ
      (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) γ (Set.mapsTo_univ _ Set.univ)
      ((coeffCovariantOn_univ_iff _ _ _).mpr hcov) n)

/-- Iterated pure left composition preserves coefficientwise equality on an open subdomain. -/
theorem serreLeftIterate_coeff_eqOn {r : ℕ} (L M : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hLM : ∀ j, Set.EqOn (L.coeff j) (M.coeff j) U) :
    ∀ n j, Set.EqOn ((serreLeftIterate L n).coeff j)
      ((serreLeftIterate M n).coeff j) U := by
  intro n
  induction n with
  | zero =>
      intro j
      simpa only [serreLeftIterate_zero] using hLM j
  | succ n ih =>
      intro j
      simpa only [serreLeftIterate_succ] using
        serreLeftCompose_coeff_eqOn
          (serreLeftIterate L n) (serreLeftIterate M n) hU ih j

/-- Iterated pure left composition has its expected semantic action on an open subdomain. -/
theorem serreLeftIterate_apply_eqOn {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hL : ∀ j, MDiff[U] (L.coeff j))
    (hy : MDiff[U] y) : ∀ n,
    Set.EqOn (fun z ↦ (serreLeftIterate L n).apply k y z)
      (serreIter (k + 2 * r) n (fun z ↦ L.apply k y z)) U := by
  intro n
  induction n with
  | zero =>
      intro z _hz
      simp only [serreLeftIterate_zero, serreIter_zero]
  | succ n ih =>
      intro z hz
      dsimp only
      rw [serreLeftIterate_succ]
      simp only [serreLeftCompose_apply_eqOn _ k y hU
        (serreLeftIterate_coeff_mdifferentiableOn L hU hL n) hy hz]
      rw [show k + 2 * ((r + n : ℕ) : ℤ) = (k + 2 * r) + 2 * n by omega]
      have hlocal := serreIter_eqOn_of_eqOn
        ((k + 2 * r) + 2 * n) hU ih 1 hz
      rw [hlocal]
      rw [serreIter_serreIter]

/-- Iterated pure left composition represents the corresponding changing-weight Serre iterate
of the original operator application. -/
theorem serreLeftIterate_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (y : ℍ → ℂ)
    (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) : ∀ n,
    (fun z ↦ (serreLeftIterate L n).apply k y z) =
      serreIter (k + 2 * r) n (fun z ↦ L.apply k y z) := by
  intro n
  rw [← Set.eqOn_univ]
  exact serreLeftIterate_apply_eqOn L k y isOpen_univ (fun j ↦ mdifferentiableOn_univ.mpr (hL j))
    (mdifferentiableOn_univ.mpr hy) n

/-- Pure left Serre iteration preserves the top coefficient without requiring it to be one. -/
@[simp]
theorem serreLeftIterate_coeff_last {r : ℕ} (L : SerreOperator r) :
    ∀ n, (serreLeftIterate L n).coeff (Fin.last (r + n)) = L.coeff (Fin.last r) := by
  intro n
  induction n with
  | zero => simp [serreLeftIterate, orderCast]
  | succ n ih =>
      rw [serreLeftIterate_succ]
      have hidx : Fin.last (r + (n + 1)) = Fin.last ((r + n) + 1) := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [hidx, serreLeftCompose_coeff_last, ih]

/-- Iterated pure left composition preserves monicity. -/
theorem serreLeftIterate_isMonic {r : ℕ} (L : SerreOperator r)
    (hL : L.IsMonic) : ∀ n, (serreLeftIterate L n).IsMonic := by
  intro n
  simpa only [ isMonic_iff, serreLeftIterate_coeff_last] using hL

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
  rw [ apply_apply, Fin.sum_univ_castSucc]
  simp only [raiseOrder_coeff_castSucc, Fin.val_castSucc, raiseOrder_coeff_last,
    Pi.zero_apply, zero_mul, add_zero]
  exact (apply_apply L k y z).symm

/-- Iterated formal order raising. -/
def raiseOrderIterate {r : ℕ} (L : SerreOperator r) :
    (n : ℕ) → SerreOperator (r + n)
  | 0 => orderCast (by omega) L
  | n + 1 => orderCast (by omega) (raiseOrder (raiseOrderIterate L n))

/-- Zero-padding starts at the given operator. -/
@[simp]
theorem raiseOrderIterate_zero {r : ℕ} (L : SerreOperator r) :
    raiseOrderIterate L 0 = L := by
  simp [raiseOrderIterate, orderCast]

/-- The canonical successor equation for zero-padding. -/
@[simp]
theorem raiseOrderIterate_succ {r : ℕ} (L : SerreOperator r) (n : ℕ) :
    raiseOrderIterate L (n + 1) = raiseOrder (raiseOrderIterate L n) := by
  simp [raiseOrderIterate, orderCast]

@[simp]
theorem raiseOrderIterate_apply {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (y : ℍ → ℂ) (z : ℍ) : ∀ n,
    (raiseOrderIterate L n).apply k y z = L.apply k y z := by
  intro n
  induction n with
  | zero => simp only [raiseOrderIterate_zero]
  | succ n ih =>
      simpa only [raiseOrderIterate_succ, raiseOrder_apply] using ih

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
      simp only [raiseOrderIterate_zero]
      split
      · congr 1
      · omega
  | succ n ih =>
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [raiseOrderIterate_succ]
        -- Identify the definitionally equal successor-index presentations before rewriting.
        have hidx :
            (Fin.last (r + (n + 1)) : Fin ((r + n) + 2)) = Fin.last ((r + n) + 1) := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [hidx, raiseOrder_coeff_last]
        have hnot : ¬r + n + 1 < r + 1 := by omega
        simp only [Fin.val_last]
        rw [dite_eq_right hnot]
      · rw [raiseOrderIterate_succ]
        -- Identify the definitionally equal successor-index presentations before rewriting.
        have hidx :
            (i.castSucc : Fin (r + (n + 1) + 1)) =
              (i.castSucc : Fin ((r + n) + 2)) := by
          apply Fin.ext
          rfl
        rw [hidx, raiseOrder_coeff_castSucc, ih]
        rfl

/-- Zero-padding preserves coefficient holomorphy on any subset. -/
theorem raiseOrderIterate_coeff_mdifferentiableOn {r : ℕ} (L : SerreOperator r)
    {U : Set ℍ} (hL : ∀ j, MDiff[U] (L.coeff j)) (n : ℕ) (j : Fin (r + n + 1)) :
    MDiff[U] ((raiseOrderIterate L n).coeff j) := by
  rw [raiseOrderIterate_coeff]
  split
  · exact hL _
  · exact mdifferentiable_const.mdifferentiableOn

/-- Raising formal order preserves holomorphy of every coefficient. -/
theorem raiseOrderIterate_coeff_mdifferentiable {r : ℕ} (L : SerreOperator r)
    (hL : ∀ j, MDiff (L.coeff j)) (n : ℕ) (j : Fin (r + n + 1)) :
    MDiff ((raiseOrderIterate L n).coeff j) := by
  rw [← mdifferentiableOn_univ]
  exact raiseOrderIterate_coeff_mdifferentiableOn L
    (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) n j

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

/-- Zero-padding preserves declared coefficient weights on a subdomain. -/
theorem raiseOrderIterate_coeffCovariantOn {r n : ℕ} (L : SerreOperator r)
    {U : Set ℍ} (t : ℤ) (γ : SL(2, ℤ)) (hcov : L.CoeffCovariantOn U t γ) :
    (raiseOrderIterate L n).CoeffCovariantOn U t γ := by
  rw [coeffCovariantOn_iff] at hcov ⊢
  intro j z hz
  rw [raiseOrderIterate_coeff]
  split
  · exact hcov ⟨j, ‹(j : ℕ) < r + 1›⟩ hz
  · simp

/-- Zero-padding changes only the formal order, not the declared coefficient weights. -/
theorem raiseOrderIterate_coeffCovariant {r n : ℕ} (L : SerreOperator r) (t : ℤ)
    (γ : SL(2, ℤ)) (hcov : L.CoeffCovariant t γ) :
    (raiseOrderIterate L n).CoeffCovariant t γ := by
  exact (coeffCovariantOn_univ_iff _ _ _).mp
    (raiseOrderIterate_coeffCovariantOn L t γ ((coeffCovariantOn_univ_iff _ _ _).mpr hcov))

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

/-- Any positive amount of formal order raising has zero top coefficient. -/
theorem raiseOrderIterate_coeff_last_of_pos {r n : ℕ} (L : SerreOperator r) (hn : 0 < n) :
    (raiseOrderIterate L n).coeff (Fin.last (r + n)) = 0 := by
  apply raiseOrderIterate_coeff_eq_zero_of_le
  simp only [Fin.val_last]
  omega

/-- The common-order representative of the `a`-th pure left derivative of an order-`r`
operator, padded by zero top coefficients to total order `r+d`. -/
def composeMonomial {r d : ℕ} (R : SerreOperator r) (a : Fin (d + 1)) :
    SerreOperator (r + d) :=
  orderCast (by
  have ha : (a : ℕ) ≤ d := Nat.le_of_lt_succ a.isLt
  omega) (raiseOrderIterate (serreLeftIterate R a) (d - (a : ℕ)))

/-- Coefficients of a common-order monomial are the iterated coefficients below its
actual order, and zero above it. -/
theorem composeMonomial_coeff {r d : ℕ} (R : SerreOperator r) (a : Fin (d + 1))
    (j : Fin (r + d + 1)) :
    (composeMonomial R a).coeff j =
      if hj : (j : ℕ) < r + (a : ℕ) + 1 then
        (serreLeftIterate R a).coeff ⟨j, hj⟩ else 0 := by
  rw [composeMonomial, orderCast_coeff, raiseOrderIterate_coeff]
  simp only [Fin.val_cast]

/-- A padded composition monomial has its expected semantic action on an open subdomain. -/
theorem composeMonomial_apply_eqOn {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (a : Fin (d + 1)) (y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hR : ∀ j, MDiff[U] (R.coeff j)) (hy : MDiff[U] y) :
    Set.EqOn (fun z ↦ (composeMonomial R a).apply k y z)
      (serreIter (k + 2 * r) a (fun w ↦ R.apply k y w)) U := by
  intro z hz
  dsimp only
  rw [composeMonomial, orderCast_apply, raiseOrderIterate_apply]
  exact serreLeftIterate_apply_eqOn R k y hU hR hy a hz

/-- A padded composition monomial has the expected semantic action. -/
theorem composeMonomial_apply {r d : ℕ} (R : SerreOperator r) (k : ℤ)
    (a : Fin (d + 1)) (y : ℍ → ℂ) (hR : ∀ j, MDiff (R.coeff j)) (hy : MDiff y)
    (z : ℍ) :
    (composeMonomial R a).apply k y z =
      serreIter (k + 2 * r) a (fun w ↦ R.apply k y w) z := by
  exact composeMonomial_apply_eqOn R k a y isOpen_univ
    (fun j ↦ mdifferentiableOn_univ.mpr (hR j)) (mdifferentiableOn_univ.mpr hy) (Set.mem_univ z)

/-- Composition-monomial coefficients depend only on the coefficient germs of the right factor. -/
theorem composeMonomial_coeff_eqOn {r d : ℕ} (R S : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hRS : ∀ j, Set.EqOn (R.coeff j) (S.coeff j) U)
    (a : Fin (d + 1)) : ∀ l,
    Set.EqOn ((composeMonomial R a).coeff l) ((composeMonomial S a).coeff l) U := by
  intro l
  rw [composeMonomial, composeMonomial, orderCast_coeff, orderCast_coeff]
  apply raiseOrderIterate_coeff_eqOn
  exact serreLeftIterate_coeff_eqOn R S hU hRS a

/-- Padded monomial coefficients remain holomorphic on the original open domain. -/
theorem composeMonomial_coeff_mdifferentiableOn {r d : ℕ} (R : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hR : ∀ j, MDiff[U] (R.coeff j))
    (a : Fin (d + 1)) : ∀ j, MDiff[U] ((composeMonomial R a).coeff j) := by
  intro j
  rw [composeMonomial]
  apply orderCast_coeff_mdifferentiableOn
  exact fun q ↦ raiseOrderIterate_coeff_mdifferentiableOn (serreLeftIterate R a)
    (serreLeftIterate_coeff_mdifferentiableOn R hU hR a) (d - (a : ℕ)) q

/-- Every coefficient of a padded composition monomial is holomorphic. -/
theorem composeMonomial_coeff_mdifferentiable {r d : ℕ} (R : SerreOperator r)
    (hR : ∀ j, MDiff (R.coeff j)) (a : Fin (d + 1)) :
    ∀ j, MDiff ((composeMonomial R a).coeff j) := by
  intro j
  rw [← mdifferentiableOn_univ]
  exact composeMonomial_coeff_mdifferentiableOn R isOpen_univ
    (fun j ↦ mdifferentiableOn_univ.mpr (hR j)) a j

/-- A padded composition monomial has its declared coefficient weights on an invariant open
domain. -/
theorem composeMonomial_coeffCovariantOn {r d : ℕ} (R : SerreOperator r)
    {U : Set ℍ} (hU : IsOpen U) (hR : ∀ j, MDiff[U] (R.coeff j))
    (γ : SL(2, ℤ)) (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hcov : R.CoeffCovariantOn U (r : ℤ) γ) (a : Fin (d + 1)) :
    (composeMonomial R a).CoeffCovariantOn U ((r + (a : ℕ) : ℕ) : ℤ) γ := by
  rw [composeMonomial]
  apply orderCast_coeffCovariantOn
  apply raiseOrderIterate_coeffCovariantOn
  exact serreLeftIterate_coeffCovariantOn R hU hR γ hγU hcov a

/-- The `a`-th composition monomial has declared coefficient weight `2(r+a-j)`;
zero-padding to the common order `r+d` does not alter this weight. -/
theorem composeMonomial_coeffCovariant {r d : ℕ} (R : SerreOperator r)
    (hR : ∀ j, MDiff (R.coeff j)) (γ : SL(2, ℤ))
    (hcov : R.CoeffCovariant (r : ℤ) γ) (a : Fin (d + 1)) :
    (composeMonomial R a).CoeffCovariant ((r + (a : ℕ) : ℕ) : ℤ) γ := by
  exact (coeffCovariantOn_univ_iff _ _ _).mp
    (composeMonomial_coeffCovariantOn R isOpen_univ
      (fun j ↦ mdifferentiableOn_univ.mpr (hR j)) γ (Set.mapsTo_univ _ Set.univ)
      ((coeffCovariantOn_univ_iff _ _ _).mpr hcov) a)

/-- A lower quotient monomial cannot contribute to a strictly higher total derivative order. -/
theorem composeMonomial_coeff_natAdd_eq_zero_of_lt {r d : ℕ} (R : SerreOperator r)
    (a b : Fin (d + 1)) (hba : b < a) :
    (composeMonomial R b).coeff (Fin.natAdd r a) = 0 := by
  rw [composeMonomial, orderCast_coeff]
  apply raiseOrderIterate_coeff_eq_zero_of_le
  simp only [Fin.val_cast, Fin.val_natAdd]
  omega

/-- Every quotient monomial has diagonal coefficient equal to the top coefficient of its right
factor. -/
theorem composeMonomial_coeff_natAdd_self_eq_last {r d : ℕ} (R : SerreOperator r)
    (a : Fin (d + 1)) :
    (composeMonomial R a).coeff (Fin.natAdd r a) = R.coeff (Fin.last r) := by
  rw [composeMonomial_coeff]
  have hlt : (Fin.natAdd r a : Fin (r + d + 1)).val < r + (a : ℕ) + 1 := by
    simp only [Fin.val_natAdd]
    omega
  rw [dite_eq_left hlt]
  have hidx : (⟨(Fin.natAdd r a : Fin (r + d + 1)).val, hlt⟩ :
      Fin (r + (a : ℕ) + 1)) = Fin.last (r + (a : ℕ)) := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_last]
  rw [hidx]
  exact serreLeftIterate_coeff_last R a

/-- For a monic right factor, every quotient monomial has diagonal coefficient one. -/
theorem composeMonomial_coeff_natAdd_self {r d : ℕ} (R : SerreOperator r)
    (hR : R.IsMonic) (a : Fin (d + 1)) :
    (composeMonomial R a).coeff (Fin.natAdd r a) = 1 := by
  rw [composeMonomial_coeff_natAdd_self_eq_last R a]
  exact (isMonic_iff R).mp hR

/-- Every nonfinal composition monomial has zero coefficient at the common top order. -/
theorem composeMonomial_coeff_last_eq_zero {r d : ℕ} (R : SerreOperator r)
    (a : Fin d) : (composeMonomial R a.castSucc).coeff (Fin.last (r + d)) = 0 := by
  have hlast : Fin.natAdd r (Fin.last d) = Fin.last (r + d) := by
    apply Fin.ext
    simp
  rw [← hlast]
  exact composeMonomial_coeff_natAdd_eq_zero_of_lt R (Fin.last d) a.castSucc
    (by simpa only [Fin.lt_def, Fin.val_castSucc, Fin.val_last] using a.isLt)

/-- The final composition monomial is monic whenever the right factor is monic. -/
theorem composeMonomial_last_isMonic {r d : ℕ} (R : SerreOperator r)
    (hR : R.IsMonic) : (composeMonomial R (Fin.last d)).IsMonic := by
  rw [isMonic_iff]
  have hlast : Fin.natAdd r (Fin.last d) = Fin.last (r + d) := by
    apply Fin.ext
    simp
  rw [← hlast]
  exact composeMonomial_coeff_natAdd_self R hR (Fin.last d)

end SerreOperator

end MultisolutionCrum

end

end TauCeti

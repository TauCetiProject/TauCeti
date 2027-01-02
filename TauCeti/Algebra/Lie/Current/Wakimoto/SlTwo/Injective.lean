/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Wakimoto.SlTwo.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Lie.Current.Vacuum.StandardMonomial
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Grading
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.AlgebraicIndependent.Basic

/-!
# Injectivity of the Wakimoto homomorphism of `sl₂`

The Wakimoto homomorphism `w : V_κ(sl₂) → M ⊗ π` (`TauCeti.CurrentAlgebra.slTwoWakimotoHom`) sends
the currents of `sl₂` at level `k` to the fields

`e(z) = β(z)`, `h(z) = -2 :γ(z)β(z): + b(z)`, `f(z) = -:γ(z)²β(z): + k ∂γ(z) + γ(z) b(z)`

of a beta-gamma system tensored with the Heisenberg vertex algebra of one boson. This file proves
that `w` is injective at every level (`TauCeti.CurrentAlgebra.slTwoWakimotoHom_injective`). So the
affine vertex algebra of `sl₂` is a vertex subalgebra of a free field algebra. At the critical level
`k = -2` the center of `V_κ(sl₂)` is mapped to the commutative Heisenberg factor `π₀`, and it
follows that the resulting homomorphism of differential algebras is an embedding
(`TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom_injective`).

**Method.** Filter `M ⊗ π` by the degree in the boson `b`. A creation mode of `e` acts as
multiplication by a beta variable, of degree `0`. A creation mode of `h` acts, up to operators which
preserve the filtration, as multiplication by a boson variable, and a creation mode of `f` as the
corresponding mode of `:γ(z) b(z):`. Both raise the degree by one. The states of `V_κ(sl₂)` are
linear combinations of ordered monomials `e ⋯ e f ⋯ f h ⋯ h |0⟩` in the creation modes
(`TauCeti.CurrentAlgebra.span_range_standardMonomial_smul_vacuum`). The beta variables enter such a
monomial last, so that only the creation modes of `γ(z)` contribute to the leading component of its
image. That component is the product of the symbols

`β₋₁₋ⱼ` for `e`,  `∑ᵢ γ₋ᵢ b₋₁₋₍ⱼ₋ᵢ₎` for `f`,  `b₋₁₋ⱼ` for `h`,

which are the coefficients of `β₊(z)`, `γ₊(z) b₊(z)` and `b₊(z)`, where `β₊(z)`, `γ₊(z)` and `b₊(z)`
are the power series of the creation modes. These coefficients are algebraically independent, since
`γ₊(z)` is the quotient of `γ₊(z) b₊(z)` by `b₊(z)` once the variable `b₋₁` is inverted. Hence the
images of the ordered monomials are linearly independent.

The symbols do not involve the level, and nothing has to be inverted in the ground ring. As in the
construction of `w`, the ground ring is a commutative ring `R` such that the additive groups of `R`
and of `V_κ(sl₂)` are torsion-free.

## Main results

* `TauCeti.CurrentAlgebra.slTwoWakimotoHom_injective`: the Wakimoto homomorphism of `sl₂` is
  injective at every level.
* `TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom_injective`: at the critical level it embeds the
  center in the Heisenberg factor.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  Proposition 7.1.1 for the injectivity of the Wakimoto homomorphism and Lemma 7.1.2 for the center.
  The proof there compares the associated graded algebras of the Poincaré--Birkhoff--Witt filtration
  and of a filtration of the free field algebra; for `sl₂` the filtration by the degree in the boson
  suffices.
-/

public section

noncomputable section

open scoped VertexOperator TensorProduct LaurentSeries
open MvPolynomial VertexOperator TauCeti.BetaGamma TauCeti.SymmetricAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)
open TensorProduct.AlgebraTensorModule (smul_eq_lsmul_rTensor)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R : Type*} [CommRing R]

local notation "𝔐" => MvPolynomial (Unit × (ℕ ⊕ ℕ)) R
local notation "𝔼" => MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R

/-! ### The symbols of the currents -/

/-- The boson variable `b₋₁₋ⱼ` of the Fock space. -/
private abbrev bosonVar (j : ℕ) : HeisenbergFockSpace R R :=
  SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single j 1)

/-- The symbols of the creation modes of `e`, `f` and `h`, for the filtration of the free field
algebra by the degree in the boson: `β₋₁₋ⱼ`, the coefficient `∑ᵢ γ₋ᵢ b₋₁₋₍ⱼ₋ᵢ₎` of the product of
the creation parts of `γ(z)` and `b(z)`, and `b₋₁₋ⱼ`. -/
private def symbol (x : Fin 3 × ℕ) : 𝔼 :=
  ![X ((), Sum.inl x.2) ⊗ₜ 1,
    ∑ i ∈ Finset.range (x.2 + 1), X ((), Sum.inr i) ⊗ₜ bosonVar (x.2 - i),
    1 ⊗ₜ bosonVar x.2] x.1

private theorem symbol_zero (j : ℕ) : symbol (R := R) (0, j) = X ((), Sum.inl j) ⊗ₜ 1 := (rfl)

private theorem symbol_one (j : ℕ) : symbol (R := R) (1, j) =
    ∑ i ∈ Finset.range (j + 1), X ((), Sum.inr i) ⊗ₜ bosonVar (j - i) := (rfl)

private theorem symbol_two (j : ℕ) : symbol (R := R) (2, j) = 1 ⊗ₜ bosonVar j := (rfl)

/-- The degrees of the symbols in the boson. -/
private def symbolDegree (x : Fin 3 × ℕ) : ℕ := ![0, 1, 1] x.1

/-- The symbols are algebraically independent: over the localization at `b₋₁`, the creation part of
`γ(z)` is the quotient of the series of the symbols of `f` by the creation part of `b(z)`. -/
private theorem algebraicIndependent_symbol_of_isLocalization {T : Type*} [CommRing T] [Algebra R T]
    [Algebra (MvPolynomial (Fin 3 × ℕ) R) T] [IsScalarTower R (MvPolynomial (Fin 3 × ℕ) R) T]
    [IsLocalization.Away (X (2, 0) : MvPolynomial (Fin 3 × ℕ) R) T] :
    AlgebraicIndependent R (symbol (R := R)) := by
  let A := MvPolynomial (Fin 3 × ℕ) R
  have hinj : Function.Injective (algebraMap A T) :=
    IsLocalization.injective (M := Submonoid.powers (X (2, 0) : A)) T
      (Submonoid.powers_le.2 isRegular_X.mem_nonZeroDivisors)
  let g (i : Fin 3) : PowerSeries T := PowerSeries.mk fun n ↦ algebraMap A T (X (i, n))
  have hu : IsUnit (PowerSeries.constantCoeff (g 2)) := by
    simpa [g] using IsLocalization.Away.algebraMap_isUnit (S := T) (X (2, 0) : A)
  let q : PowerSeries T := g 1 * PowerSeries.invOfUnit (g 2) hu.unit
  have hq : q * g 2 = g 1 := by
    rw [mul_assoc, PowerSeries.invOfUnit_mul _ _ hu.unit_spec.symm, mul_one]
  let ψ : 𝔼 →ₐ[R] T := Algebra.TensorProduct.productMap
    (aeval fun i ↦ Sum.elim (fun n ↦ algebraMap A T (X (0, n))) (fun n ↦ q.coeff n) i.2)
    (SymmetricAlgebra.lift (Finsupp.linearCombination R fun n ↦ algebraMap A T (X (2, n))))
  have h : ψ ∘ symbol = IsScalarTower.toAlgHom R A T ∘ X := by
    funext ⟨i, n⟩
    fin_cases i
    · simp [symbol, ψ]
    · have h := congrArg (PowerSeries.coeff n) hq
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i q * PowerSeries.coeff j (g 2))] at h
      simpa [symbol, ψ, g] using h
    · simp [symbol, ψ]
  refine .of_comp ψ ?_
  rw [h]
  exact (algebraicIndependent_X _ R).map' hinj

private theorem algebraicIndependent_symbol : AlgebraicIndependent R (symbol (R := R)) :=
  algebraicIndependent_symbol_of_isLocalization
    (T := Localization.Away (X (2, 0) : MvPolynomial (Fin 3 × ℕ) R))

/-! ### Multiplication by the free field variables -/

private theorem X_inl_tmul_one_mul (j : ℕ) (x : 𝔼) : (X ((), Sum.inl j) ⊗ₜ 1 : 𝔼) * x =
    ((betaField (R := R) ())[[-(j : ℤ) - 1]]).rTensor _ x := by
  rw [Algebra.TensorProduct.tmul_one_mul_eq_smul, smul_eq_lsmul_rTensor,
    Algebra.lsmul_eq_mulLeft]
  congr 2
  refine LinearMap.ext fun p ↦ ?_
  rw [LinearMap.mulLeft_apply, ncoeff_neg_natCast_sub_one_betaField_apply]

private theorem X_inr_tmul_one_mul (j : ℕ) (x : 𝔼) : (X ((), Sum.inr j) ⊗ₜ 1 : 𝔼) * x =
    ((gammaField (R := R) ())[[-(j : ℤ) - 1]]).rTensor _ x := by
  rw [Algebra.TensorProduct.tmul_one_mul_eq_smul, smul_eq_lsmul_rTensor,
    Algebra.lsmul_eq_mulLeft]
  congr 2
  refine LinearMap.ext fun p ↦ ?_
  rw [LinearMap.mulLeft_apply, ncoeff_neg_natCast_sub_one_gammaField_apply]

private theorem X_inr_tmul_bosonVar_mul (i j : ℕ) (x : 𝔼) :
    (X ((), Sum.inr i) ⊗ₜ bosonVar j : 𝔼) * x =
      ((gammaField (R := R) ())[[-(i : ℤ) - 1]]).rTensor _ ((1 ⊗ₜ bosonVar j : 𝔼) * x) := by
  rw [← X_inr_tmul_one_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem one_tmul_bosonVar_mul (B : LinearMap.BilinForm R R) (j : ℕ) (x : 𝔼) :
    (1 ⊗ₜ bosonVar j : 𝔼) * x =
      (HeisenbergFockSpace.modeOperator B (-(j : ℤ) - 1) 1).lTensor 𝔐 x := by
  rw [HeisenbergFockSpace.modeOperator_neg_natCast_sub_one, LinearMap.lTensor_def,
    ← LinearMap.mulLeft_one, ← LinearMap.mulLeft_tmul, LinearMap.mulLeft_apply]

/-- If a nonnegative mode of `γ(z)`, which differentiates in the beta variables, kills `p`, then it
kills the product of a symbol of `f` or `h` with `p`. -/
private theorem ncoeff_gammaField_rTensor_symbol_mul {x : Fin 3 × ℕ} (hx : x.1 ≠ 0) (i : ℕ) {p : 𝔼}
    (hp : ((gammaField (R := R) ())[[(i : ℤ)]]).rTensor _ p = 0) :
    ((gammaField (R := R) ())[[(i : ℤ)]]).rTensor _ (symbol x * p) = 0 := by
  have hb (j : ℕ) : ((gammaField (R := R) ())[[(i : ℤ)]]).rTensor _ ((1 ⊗ₜ bosonVar j : 𝔼) * p) =
      0 := by
    rw [one_tmul_bosonVar_mul 0, ← LinearMap.lTensor_rTensor_comm, hp, map_zero]
  obtain ⟨m, j⟩ := x
  fin_cases m
  · simp at hx
  · have h (m : ℕ) : ((gammaField (R := R) ())[[(i : ℤ)]]).rTensor _
        ((X ((), Sum.inr m) ⊗ₜ bosonVar (j - m) : 𝔼) * p) = 0 := by
      have hc : (gammaField (R := R) ())[[(i : ℤ)]] ∘ₗ (gammaField (R := R) ())[[-(m : ℤ) - 1]] =
          (gammaField (R := R) ())[[-(m : ℤ) - 1]] ∘ₗ (gammaField (R := R) ())[[(i : ℤ)]] := by
        refine LinearMap.ext fun q ↦ ?_
        simp only [LinearMap.comp_apply, ncoeff_gammaField]
        exact gammaMode_comm ..
      rw [X_inr_tmul_bosonVar_mul, ← LinearMap.rTensor_comp_apply, hc,
        LinearMap.rTensor_comp_apply, hb, map_zero]
    rw [Fin.mk_one, symbol_one, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun m _ ↦ h m
  · simpa [symbol_two] using hb j

/-! ### The degree in the boson -/

/-- The component of degree `d` in the boson of a state of the free field algebra. -/
private def bosonComponent (d : ℕ) : 𝔼 →ₗ[R] 𝔼 :=
  (homogeneousComponent (homogeneousSubmodule R (ℕ →₀ R)) d).lTensor 𝔐

private theorem bosonComponent_tmul (d : ℕ) (p : 𝔐) (q : HeisenbergFockSpace R R) :
    bosonComponent d (p ⊗ₜ q) =
      p ⊗ₜ (DirectSum.decompose (homogeneousSubmodule R (ℕ →₀ R)) q d : SymmetricAlgebra R _) := by
  rw [bosonComponent, LinearMap.lTensor_tmul, homogeneousComponent_apply]

private theorem bosonComponent_one (d : ℕ) :
    bosonComponent d (1 : 𝔼) = if d = 0 then 1 else 0 := by
  rw [Algebra.TensorProduct.one_def, bosonComponent_tmul]
  split_ifs with h
  · rw [h, DirectSum.decompose_of_mem_same _ SetLike.GradedOne.one_mem]
  · rw [DirectSum.decompose_of_mem_ne _ SetLike.GradedOne.one_mem (Ne.symm h),
      TensorProduct.tmul_zero]

/-- The operators of the beta-gamma system preserve the degree in the boson. -/
private theorem bosonComponent_rTensor (d : ℕ) (T : Module.End R 𝔐) (p : 𝔼) :
    bosonComponent d (T.rTensor _ p) = T.rTensor _ (bosonComponent d p) := by
  rw [bosonComponent, LinearMap.lTensor_rTensor_comm]

/-- The negative modes of the boson raise the degree by one. -/
private theorem bosonComponent_lTensor_neg (B : LinearMap.BilinForm R R) (d j : ℕ) (p : 𝔼) :
    bosonComponent (d + 1)
        ((HeisenbergFockSpace.modeOperator B (-(j : ℤ) - 1) 1).lTensor 𝔐 p) =
      (HeisenbergFockSpace.modeOperator B (-(j : ℤ) - 1) 1).lTensor 𝔐 (bosonComponent d p) := by
  induction p with
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul p q =>
    simp only [LinearMap.lTensor_tmul, bosonComponent_tmul,
      HeisenbergFockSpace.modeOperator_neg_natCast_sub_one_apply]
    rw [add_comm d, DirectSum.coe_decompose_mul_add_of_left_mem _
      (ι_mem_homogeneousSubmodule R (ℕ →₀ R) _)]

/-- The nonnegative modes of the boson lower the degree by one. -/
private theorem bosonComponent_lTensor_natCast (B : LinearMap.BilinForm R R) (d n : ℕ) (p : 𝔼) :
    bosonComponent d ((HeisenbergFockSpace.modeOperator B (n : ℤ) 1).lTensor 𝔐 p) =
      (HeisenbergFockSpace.modeOperator B (n : ℤ) 1).lTensor 𝔐 (bosonComponent (d + 1) p) := by
  rcases n with _ | n
  · simp
  induction p with
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul p q =>
    simp only [Nat.cast_succ, LinearMap.lTensor_tmul, bosonComponent_tmul,
      HeisenbergFockSpace.modeOperator_natCast_add_one_apply,
      HeisenbergFockSpace.annihilation_eq_pderiv,
      SymmetricAlgebra.coe_decompose_pderiv]

/-- The component of degree `D + 1` of a creation mode of `:γ(z) b(z):` on a state without component
of degree `D + 2`, whose component of degree `D` is killed by the nonnegative modes of `γ(z)`: it is
the product of the symbol with the component of degree `D`. -/
private theorem bosonComponent_normalOrder_gammaField_bosonField (B : LinearMap.BilinForm R R)
    {D : ℕ} {p : 𝔼} (hp : bosonComponent (D + 1 + 1) p = 0)
    (hγ : ∀ i : ℕ, ((gammaField (R := R) ())[[(i : ℤ)]]).rTensor _ (bosonComponent D p) = 0)
    (j : ℕ) :
    bosonComponent (D + 1) (((normalOrder ((gammaField (R := R) ()).rTensor _)
        ((HeisenbergFockSpace.bosonField B (1 : R)).lTensor 𝔐))[[-(j : ℤ) - 1]]) p) =
      symbol (1, j) * bosonComponent D p := by
  obtain ⟨P, hP⟩ := ((HeisenbergFockSpace.bosonField B (1 : R)).lTensor
    𝔐).exists_forall_ncoeff_apply_eq_zero p
  obtain ⟨Q, hQ⟩ := ((gammaField (R := R) ()).rTensor
    (HeisenbergFockSpace R R)).exists_forall_ncoeff_apply_eq_zero p
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum _ _ _ _ (P := P + (j + 1)) (Q := Q)
    (fun i hi ↦ hP _ (by omega)) (fun i hi ↦ hQ _ (by omega)), map_add, map_sum, map_sum]
  simp only [ncoeff_rTensor, ncoeff_lTensor, HeisenbergFockSpace.ncoeff_bosonField]
  -- The annihilation part of `γ(z)` kills the component of degree `D`.
  have hright (i : ℕ) : bosonComponent (D + 1) ((HeisenbergFockSpace.modeOperator B
      (-(j : ℤ) - 1 - i - 1) 1).lTensor 𝔐
        (((gammaField (R := R) ())[[(i : ℤ)]]).rTensor _ p)) = 0 := by
    rw [show -(j : ℤ) - 1 - i - 1 = -((j + i + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      bosonComponent_lTensor_neg, bosonComponent_rTensor, hγ, map_zero]
  -- The creation part of `γ(z)` contributes through the creation modes of the boson only.
  have hleft (i : ℕ) : bosonComponent (D + 1) (((gammaField (R := R) ())[[
      -(i : ℤ) - 1]]).rTensor _ ((HeisenbergFockSpace.modeOperator B
        (-(j : ℤ) - 1 + i) 1).lTensor 𝔐 p)) = if i < j + 1 then
          (X ((), Sum.inr i) ⊗ₜ bosonVar (j - i)) * bosonComponent D p else 0 := by
    split_ifs with hi
    · rw [show -(j : ℤ) - 1 + i = -((j - i : ℕ) : ℤ) - 1 by omega, bosonComponent_rTensor,
        bosonComponent_lTensor_neg, ← one_tmul_bosonVar_mul, ← X_inr_tmul_bosonVar_mul]
    · rw [show -(j : ℤ) - 1 + i = ((i - j - 1 : ℕ) : ℤ) by omega, bosonComponent_rTensor,
        bosonComponent_lTensor_natCast, hp, map_zero, map_zero]
  have hfilter : (Finset.range (P + (j + 1))).filter (· < j + 1) = Finset.range (j + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_eq_zero fun i _ ↦ hright i, add_zero, Finset.sum_congr rfl fun i _ ↦ hleft i,
    ← Finset.sum_filter, hfilter, ← Finset.sum_mul, ← symbol_one]

/-- The state `p` has degree at most `d` in the boson, with leading component `q`. -/
private def HasLeadingComponent (d : ℕ) (p q : 𝔼) : Prop :=
  ∀ D, d ≤ D → bosonComponent D p = if D = d then q else 0

/-! ### The leading components of the modes of the currents -/

variable [HasUniqueDiv R]

/-- The modes of the Wakimoto currents of the standard basis `e`, `f`, `h`. -/
private abbrev currentMode (k : R) (i : Fin 3) (n : ℤ) : Module.End R 𝔼 :=
  ((slTwoWakimotoAlgebra k).field (slTwoWakimotoCurrent k (slFinTwoBasis R i)))[[n]]

variable {k : R} {d : ℕ} {p q : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R}

private theorem HasLeadingComponent.currentMode_zero (h : HasLeadingComponent d p q) (j : ℕ) :
    HasLeadingComponent d (currentMode k 0 (-(j : ℤ) - 1) p) (symbol (0, j) * q) := by
  intro D hD
  rw [currentMode, slFinTwoBasis_zero,
    slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_single_zero_one, ncoeff_rTensor,
    bosonComponent_rTensor, h D hD, symbol_zero, X_inl_tmul_one_mul]
  split_ifs <;> simp

private theorem HasLeadingComponent.currentMode_two (h : HasLeadingComponent d p q) (j : ℕ) :
    HasLeadingComponent (d + 1) (currentMode k 2 (-(j : ℤ) - 1) p) (symbol (2, j) * q) := by
  intro D hD
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rw [currentMode, slFinTwoBasis_two,
    slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_singleSubSingle]
  -- The term with `:γ(z)β(z):` preserves the degree, so only the boson contributes.
  have h0 : bosonComponent (D + 1) p = 0 := by rw [h _ (by omega), ite_eq_right (by omega)]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, ncoeff_rTensor, ncoeff_lTensor, HeisenbergFockSpace.ncoeff_bosonField,
    bosonComponent_rTensor, h0, map_zero, smul_zero, zero_add]
  rw [bosonComponent_lTensor_neg, ← one_tmul_bosonVar_mul, ← symbol_two, h D (by omega)]
  simp only [add_left_inj]
  split_ifs <;> simp

private theorem HasLeadingComponent.currentMode_one (h : HasLeadingComponent d p q)
    (hq : ∀ i : ℕ, ((gammaField (R := R) ())[[(i : ℤ)]]).rTensor _ q = 0) (j : ℕ) :
    HasLeadingComponent (d + 1) (currentMode k 1 (-(j : ℤ) - 1) p) (symbol (1, j) * q) := by
  intro D hD
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rw [currentMode, slFinTwoBasis_one,
    slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_single_one_zero]
  -- The terms without the boson preserve the degree, so only `:γ(z)b(z):` contributes.
  have h0 : bosonComponent (D + 1) p = 0 := by rw [h _ (by omega), ite_eq_right (by omega)]
  simp only [map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, ncoeff_rTensor,
    bosonComponent_rTensor, h0, map_zero, neg_zero, smul_zero, zero_add]
  rw [bosonComponent_normalOrder_gammaField_bosonField, h D (by omega)]
  · simp only [add_left_inj]
    split_ifs <;> simp
  · rw [h _ (by omega), ite_eq_right (by omega)]
  · intro i
    rw [h D (by omega)]
    split_ifs
    · exact hq i
    · simp

/-- The leading component of an ordered product of creation modes of the currents, in which the
modes of `f` and `h` stand to the right of those of `e`, is the product of the symbols. If no mode
of `e` occurs, this product is killed by the nonnegative modes of `γ(z)`. -/
private theorem hasLeadingComponent_prod {l : List (Fin 3 ×ₗ ℕ)} (hl : l.Pairwise (· ≤ ·)) :
    HasLeadingComponent (l.map fun x ↦ symbolDegree (ofLex x)).sum
        ((l.map fun x ↦ currentMode k (ofLex x).1 (-((ofLex x).2 : ℤ) - 1)).prod (1 : 𝔼))
        (l.map fun x ↦ symbol (ofLex x)).prod ∧
      ((∀ x ∈ l, (ofLex x).1 ≠ 0) → ∀ i : ℕ, ((gammaField (R := R) ())[[(i : ℤ)]]).rTensor
        (HeisenbergFockSpace R R) (l.map fun x ↦ symbol (ofLex x)).prod = 0) := by
  induction l with
  | nil =>
    refine ⟨fun D _ ↦ by simpa using bosonComponent_one D, fun _ i ↦ ?_⟩
    simp [Algebra.TensorProduct.one_def, -ncoeff_gammaField, ncoeff_natCast_gammaField_apply]
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 hl
    obtain ⟨ih, ih'⟩ := ih hl
    simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_apply_eq_comp]
    refine ⟨?_, fun h i ↦ ncoeff_gammaField_rTensor_symbol_mul (h x List.mem_cons_self) i
      (ih' (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) i)⟩
    obtain ⟨⟨m, j⟩, rfl⟩ := toLex.surjective x
    fin_cases m
    · simpa [symbolDegree] using ih.currentMode_zero (k := k) j
    · have h := ih.currentMode_one (k := k) (ih' fun y hy h0 ↦ by
        simpa [h0] using Prod.Lex.monotone_fst _ _ (hx y hy)) j
      simpa [symbolDegree, add_comm] using h
    · simpa [symbolDegree, add_comm] using ih.currentMode_two j

/-- The products of creation modes of the currents, ordered with the modes of `e` on the left, send
the vacuum to linearly independent states of the free field algebra. -/
private theorem linearIndependent_prod_currentMode (k : R) :
    LinearIndependent R fun α : (Fin 3 ×ₗ ℕ) →₀ ℕ ↦ ((α.toMultiset.sort (· ≤ ·)).map fun x ↦
      currentMode k (ofLex x).1 (-((ofLex x).2 : ℤ) - 1)).prod (1 : 𝔼) := by
  have hlead (α : (Fin 3 ×ₗ ℕ) →₀ ℕ) :=
    (hasLeadingComponent_prod (k := k) (Multiset.pairwise_sort α.toMultiset (· ≤ ·))).1
  refine .of_linearIndepOn_of_not_lt bosonComponent
    (fun α ↦ ((α.toMultiset.sort (· ≤ ·)).map fun x ↦ symbolDegree (ofLex x)).sum)
    (fun D α hα hlt ↦ by rw [hlead α D (not_lt.1 hlt), ite_eq_right (Ne.symm hα)]) fun D ↦ ?_
  -- On the monomials of degree `D`, the leading components are the monomials in the symbols.
  refine (((algebraicIndependent_symbol (R := R)).comp _
    ofLex.injective).linearIndependent_prod_pow.linearIndepOn _).congr fun α hα ↦ ?_
  simp only
  rw [hlead α D (Set.mem_ofPred.1 hα).le, ite_eq_left (Set.mem_ofPred.1 hα).symm,
    ← standardMonomial_def, standardMonomial_eq_prod, Function.comp_def]

/-! ### Injectivity -/

variable {Φ : LinearMap.BilinForm R (LieAlgebra.SpecialLinear.sl (Fin 2) R)}
  {hΦ : Φ.lieInvariant (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {hΦs : Φ.IsSymm} {a : R}
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

local notation "c" => twoCocycleOfBilinear R (LieAlgebra.SpecialLinear.sl (Fin 2) R) Φ hΦ hΦs

private theorem slTwoWakimotoHom_prod_smul_vacuum
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (l : List (Fin 3 ×ₗ ℕ)) :
    slTwoWakimotoHom hΦ hΦs k hk ((l.map fun x ↦ envelopingι c a
      (HahnSeries.single (-((ofLex x).2 : ℤ) - 1) (1 : R) ⊗ₜ[R]
        slFinTwoBasis R (ofLex x).1)).prod • vacuum Φ hΦ hΦs a) =
      (l.map fun x ↦ currentMode k (ofLex x).1 (-((ofLex x).2 : ℤ) - 1)).prod (1 : 𝔼) := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul, mul_apply_eq_comp]
    rw [slTwoWakimotoHom_envelopingι_single_smul, ih]

variable (hΦ hΦs) in
/-- **The Wakimoto homomorphism of `sl₂` is injective** (Frenkel, Proposition 7.1.1 for `sl₂`), at
every level `k`, including the critical level `k = -2`: the affine vertex algebra of `sl₂` is a
vertex subalgebra of the free field algebra `M ⊗ π`. -/
theorem slTwoWakimotoHom_injective (k : R)
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) :
    Function.Injective (slTwoWakimotoHom hΦ hΦs k hk) := by
  refine LinearMap.injective_of_linearIndependent
    (f := (slTwoWakimotoHom hΦ hΦs k hk).toLinearMap)
    (span_range_standardMonomial_smul_vacuum (slFinTwoBasis R).span_eq.ge
      (ofLex (α := Fin 3 × ℕ)).surjective) ?_
  simpa only [Function.comp_def, FormalVertexAxioms.Hom.coe_toLinearMap, standardMonomial_def,
    slTwoWakimotoHom_prod_smul_vacuum] using linearIndependent_prod_currentMode k

variable (hΦ hΦs) in
/-- **The Wakimoto homomorphism embeds the critical center of `sl₂` in the Heisenberg factor**: the
homomorphism of algebras `TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom` from the center of the
affine vertex algebra of `sl₂` at the critical level to the Fock space `π₀` is injective. -/
theorem slTwoWakimotoCenterHom_injective
    (hk : a • Φ = -((-2 : R) • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) :
    Function.Injective (slTwoWakimotoCenterHom hΦ hΦs hk) := fun x y hxy ↦ by
  refine Subtype.ext (slTwoWakimotoHom_injective hΦ hΦs (-2) hk ?_)
  rw [← one_tmul_slTwoWakimotoCenterHom hk x, ← one_tmul_slTwoWakimotoCenterHom hk y, hxy]

end TauCeti.CurrentAlgebra

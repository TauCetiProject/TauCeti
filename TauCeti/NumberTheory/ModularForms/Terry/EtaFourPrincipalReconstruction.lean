/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
public import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Principal-part reconstruction for the eta-four character

The fourth power of the Dedekind eta function has weight two and character
`gamma ↦ etaMultiplier gamma ^ 4`. Division by this nowhere-vanishing function identifies
weakly holomorphic forms with this character with level-one weakly holomorphic modular
functions. Consequently every such form is uniquely `eta ^ 4 * P(j)`.

The cusp coordinate used after division by `eta ^ 4` has integer index `n`; the corresponding
actual exponent of the original form is `n + 1 / 6`. In particular index zero belongs to the
augmented principal key even though its actual exponent is positive. Omitting it leaves the
one-dimensional kernel spanned by `eta ^ 4`.
-/

public section

open Complex Polynomial UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Real UpperHalfPlane

namespace TauCeti.ModularForm

/-- The actual weight-two eta-four function. -/
noncomputable abbrev etaFour : ℍ → ℂ := fun τ ↦ η τ ^ (4 : ℤ)

/-- A weakly holomorphic weight-two function with eta-multiplier character `epsilon ^ 4`.
The cusp condition is imposed on the canonical eta-four gauge, whose period is one. -/
structure IsEtaFourWeakForm (f : ℍ → ℂ) : Prop where
  mdiff : MDiff f
  slash_eq : ∀ γ : SL(2, ℤ), f ∣[(2 : ℤ)] γ =
    etaMultiplier γ ^ (4 : ℤ) • f
  meromorphicAt_gauge : MeromorphicAt
    (cuspFunction 1 fun τ ↦ f τ / etaFour τ) 0

/-- The eta-four gauge of an actual function. -/
noncomputable abbrev etaFourGauge (f : ℍ → ℂ) : ℍ → ℂ := fun τ ↦ f τ / etaFour τ

/-- The eta-four gauge reconstructs the original function pointwise. -/
theorem etaFour_mul_gauge (f : ℍ → ℂ) (τ : ℍ) :
    etaFour τ * etaFourGauge f τ = f τ := by
  calc
    etaFour τ * etaFourGauge f τ = f τ * (etaFour τ / etaFour τ) := by
      simp only [etaFourGauge]
      ring
    _ = f τ := by
      rw [div_self (zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)), mul_one]

/-- `etaFour` itself is an actual weak form with the eta-four character. -/
theorem isEtaFourWeakForm_etaFour : IsEtaFourWeakForm etaFour where
  mdiff := by
    exact TauCeti.ModularForm.mdifferentiable_eta_zpow 4
  slash_eq γ := by
    change (fun τ : ℍ ↦ η τ ^ (2 * (2 : ℤ))) ∣[(2 : ℤ)] γ =
      etaMultiplier γ ^ (2 * (2 : ℤ)) • fun τ : ℍ ↦ η τ ^ (2 * (2 : ℤ))
    exact eta_zpow_two_mul_slash 2 γ
  meromorphicAt_gauge := by
    have h : (fun τ : ℍ ↦ etaFour τ / etaFour τ) = fun _ ↦ 1 := by
      funext τ
      exact div_self (zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos))
    rw [h]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_const 1

namespace IsEtaFourWeakForm

/-- Division by eta-four is holomorphic on the upper half-plane. -/
theorem gauge_mdiff {f : ℍ → ℂ} (hf : IsEtaFourWeakForm f) : MDiff (etaFourGauge f) := by
  exact hf.mdiff.div (TauCeti.ModularForm.mdifferentiable_eta_zpow 4)
    fun τ ↦ zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)

/-- Division by eta-four removes both the weight and the character. -/
theorem gauge_invariant {f : ℍ → ℂ} (hf : IsEtaFourWeakForm f)
    (γ : SL(2, ℤ)) (τ : ℍ) : etaFourGauge f (γ • τ) = etaFourGauge f τ := by
  change f (γ • τ) / η (γ • τ : ℍ) ^ (2 * (2 : ℤ)) =
    f τ / η τ ^ (2 * (2 : ℤ))
  rw [div_eta_smul_zpow_two_mul f γ τ 2]
  have h := congrFun (hf.slash_eq γ) τ
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [h]
  norm_num
  field_simp [etaMultiplier_ne_zero]

/-- Every actual eta-four weak form is eta-four times a polynomial in `j`. -/
theorem exists_aeval_j_eq {f : ℍ → ℂ} (hf : IsEtaFourWeakForm f) :
    ∃ P : ℂ[X], ∀ τ, etaFour τ * aeval (j τ) P = f τ := by
  obtain ⟨P, hP⟩ := TauCeti.ModularForm.exists_aeval_j_eq
    hf.gauge_mdiff hf.gauge_invariant hf.meromorphicAt_gauge
    (fun n _ ↦ ⟨(UpperHalfPlane.laurentQExpansion 1 (etaFourGauge f)).coeff n, rfl⟩)
  exact ⟨P, fun τ ↦ by rw [hP, etaFour_mul_gauge]⟩

/-- The polynomial representing an eta-four weak form is unique. -/
theorem aeval_j_unique {f : ℍ → ℂ} {P Q : ℂ[X]}
    (hP : ∀ τ, etaFour τ * aeval (j τ) P = f τ)
    (hQ : ∀ τ, etaFour τ * aeval (j τ) Q = f τ) : P = Q := by
  apply TauCeti.ModularForm.aeval_j_injective (R := ℂ) (by
    intro x y h
    simpa using h)
  funext τ
  exact mul_left_cancel₀ (zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos))
    ((hP τ).trans (hQ τ).symm)

end IsEtaFourWeakForm

/-- The eta-four function has constant gauge one. Thus it has zero negative polar part but is
nonzero, which is the promised kernel when index zero is omitted. -/
theorem etaFourGauge_etaFour : etaFourGauge etaFour = 1 := by
  funext τ
  exact div_self (zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos))

/-- The actual eta-four function is not the zero function. -/
theorem etaFour_ne_zero_function : etaFour ≠ 0 := by
  intro h
  have := congrFun h UpperHalfPlane.I
  apply zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos)
  exact this

/-! ### The integral principal basis -/

/-- The integral Laurent coefficient of a polynomial in `j`. The value is canonical because
the integer-to-complex map is injective. -/
noncomputable def etaFourIntegralLaurentCoeff (P : ℤ[X]) (n : ℤ) : ℤ :=
  Classical.choose (Polynomial.laurentQExpansion_aeval_j_coeff_mem P n)

/-- Coercing the chosen integral coefficient recovers the analytic Laurent coefficient. -/
theorem intCast_etaFourIntegralLaurentCoeff (P : ℤ[X]) (n : ℤ) :
    (etaFourIntegralLaurentCoeff P n : ℂ) =
      (UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) P)).coeff n := by
  exact Classical.choose_spec (Polynomial.laurentQExpansion_aeval_j_coeff_mem P n)

/-- The canonical integral polynomial `B n`. It starts with `B 0 = 1`; at stage `n + 1`,
the already constructed basis elements remove all coefficients from `q⁰` through `q⁻ⁿ` in
`jⁿ⁺¹`. This is the augmented principal basis, including index zero. -/
private noncomputable def etaFourPrincipalPolynomialAux : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => X ^ (n + 1) - ∑ k : Fin (n + 1),
      C (etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ)) *
        etaFourPrincipalPolynomialAux k
termination_by n => n
decreasing_by omega

/-- Data consisting of the unique triangular recursion used to construct the augmented
principal basis. Packaging the recursion makes its defining equations available across module
boundaries without exposing the implementation of well-founded recursion. -/
structure EtaFourPrincipalData where
  /-- The integral polynomial at augmented principal index `n`. -/
  polynomial : ℕ → ℤ[X]
  zero_eq : polynomial 0 = 1
  succ_eq : ∀ n, polynomial (n + 1) = X ^ (n + 1) - ∑ k : Fin (n + 1),
    C (etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ)) * polynomial k

/-- The triangular recursion has a solution. -/
theorem etaFourPrincipalData_nonempty : Nonempty EtaFourPrincipalData := by
  refine ⟨⟨etaFourPrincipalPolynomialAux, ?_, ?_⟩⟩
  · rw [etaFourPrincipalPolynomialAux]
  · intro n
    rw [etaFourPrincipalPolynomialAux]

/-- The canonical data obtained from the triangular recursion. -/
noncomputable def etaFourPrincipalData : EtaFourPrincipalData :=
  Classical.choice etaFourPrincipalData_nonempty

/-- The canonical integral polynomial `B n`. -/
noncomputable def etaFourPrincipalPolynomial (n : ℕ) : ℤ[X] :=
  etaFourPrincipalData.polynomial n

@[simp]
theorem etaFourPrincipalPolynomial_zero : etaFourPrincipalPolynomial 0 = 1 :=
  etaFourPrincipalData.zero_eq

/-- The defining triangular step for the principal polynomials. -/
theorem etaFourPrincipalPolynomial_succ (n : ℕ) :
    etaFourPrincipalPolynomial (n + 1) = X ^ (n + 1) - ∑ k : Fin (n + 1),
      C (etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ)) *
        etaFourPrincipalPolynomial k :=
  etaFourPrincipalData.succ_eq n

/-- The first nonconstant basis polynomial is `j - 744`. This statement is intentionally
expressed through the canonical Laurent coefficient, so it does not duplicate the numerical
coefficient computation in the `j`-expansion API. -/
theorem etaFourPrincipalPolynomial_one :
    etaFourPrincipalPolynomial 1 =
      X - C (etaFourIntegralLaurentCoeff X 0) := by
  rw [show 1 = 0 + 1 by omega, etaFourPrincipalPolynomial_succ]
  simp

/-- Each `B n` is monic of degree exactly `n`. -/
theorem etaFourPrincipalPolynomial_monic_natDegree (n : ℕ) :
    (etaFourPrincipalPolynomial n).Monic ∧
      (etaFourPrincipalPolynomial n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ n =>
          rw [etaFourPrincipalPolynomial_succ]
          let Q : ℤ[X] := ∑ k : Fin (n + 1),
            C (etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ)) *
              etaFourPrincipalPolynomial k
          have hQ : Q.natDegree ≤ n := by
            exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
              (natDegree_C_mul_le _ _).trans (by
                rw [(ih k k.isLt).2]
                omega)
          have hQlt : Q.natDegree < (X ^ (n + 1) : ℤ[X]).natDegree := by
            simpa using hQ
          have hQdegree : Q.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
            degree_le_natDegree.trans_lt (by
              exact_mod_cast hQ.trans_lt (Nat.lt_succ_self n))
          exact ⟨monic_X_pow_sub (by simpa [Q] using hQdegree),
            natDegree_sub_eq_left_of_natDegree_lt hQlt |>.trans (natDegree_X_pow _)⟩

/-! ### Actual forms and finite reconstruction -/

/-- Multiplying any complex polynomial in `j` by eta-four produces a weak form with the
eta-four character. -/
theorem isEtaFourWeakForm_mul_aeval_j (P : ℂ[X]) :
    IsEtaFourWeakForm (fun τ ↦ etaFour τ * aeval (j τ) P) where
  mdiff := (TauCeti.ModularForm.mdifferentiable_eta_zpow 4).mul
    (Polynomial.mdifferentiable_aeval_j P)
  slash_eq γ := by
    funext τ
    have hη := congrFun (isEtaFourWeakForm_etaFour.slash_eq γ) τ
    simp only [_root_.ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at hη ⊢
    rw [j_smul_SL2Z]
    set d : ℂ := UpperHalfPlane.denom
      (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ ^ (-2 : ℤ)
    change etaFour (γ • τ) * aeval (j τ) P * d =
      etaMultiplier γ ^ (4 : ℤ) * (etaFour τ * aeval (j τ) P)
    change etaFour (γ • τ) * d = etaMultiplier γ ^ (4 : ℤ) * etaFour τ at hη
    calc
      _ = (etaFour (γ • τ) * d) * aeval (j τ) P := by ring
      _ = (etaMultiplier γ ^ (4 : ℤ) * etaFour τ) * aeval (j τ) P := by rw [hη]
      _ = _ := by ring
  meromorphicAt_gauge := by
    have h : (fun τ : ℍ ↦
        etaFour τ * aeval (j τ) P / etaFour τ) = fun τ ↦ aeval (j τ) P := by
      funext τ
      calc
        etaFour τ * aeval (j τ) P / etaFour τ =
            aeval (j τ) P * (etaFour τ / etaFour τ) := by ring
        _ = aeval (j τ) P := by
          rw [div_self (zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)), mul_one]
    rw [h]
    exact Polynomial.meromorphicAt_cuspFunction_aeval_j P

/-- The actual eta-four form attached to the canonical principal polynomial `B n`. -/
noncomputable def etaFourPrincipalForm (n : ℕ) : ℍ → ℂ := fun τ ↦
  etaFour τ * aeval (j τ) ((etaFourPrincipalPolynomial n).map (Int.castRingHom ℂ))

/-- Every canonical principal form has the eta-four transformation character. -/
theorem isEtaFourWeakForm_principalForm (n : ℕ) :
    IsEtaFourWeakForm (etaFourPrincipalForm n) :=
  isEtaFourWeakForm_mul_aeval_j _

/-- The polynomial implementing the explicit `N + 1`-term reconstruction from augmented
principal data indexed by `0, …, N`. -/
noncomputable def etaFourReconstructionPolynomial (N : ℕ) (c : Fin (N + 1) → ℂ) :
    ℂ[X] := ∑ r, C (c r) * (etaFourPrincipalPolynomial r).map (Int.castRingHom ℂ)

/-- The eta-four form reconstructed from the `N + 1` augmented principal coefficients. -/
noncomputable def etaFourReconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) :
    ℍ → ℂ := fun τ ↦ etaFour τ *
      aeval (j τ) (etaFourReconstructionPolynomial N c)

/-- Finite principal reconstruction always produces an actual weak eta-four form. -/
theorem isEtaFourWeakForm_reconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) :
    IsEtaFourWeakForm (etaFourReconstruction N c) :=
  isEtaFourWeakForm_mul_aeval_j _

/-- Reconstruction is visibly the sum of the `N + 1` principal forms. -/
theorem etaFourReconstruction_apply (N : ℕ) (c : Fin (N + 1) → ℂ) (τ : ℍ) :
    etaFourReconstruction N c τ = ∑ r, c r * etaFourPrincipalForm r τ := by
  unfold etaFourReconstruction etaFourReconstructionPolynomial etaFourPrincipalForm
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, aeval_C, Algebra.algebraMap_self_apply]
  exact mul_left_comm _ _ _

/-- Every principal polynomial has integral coefficients by construction. -/
theorem etaFourPrincipalPolynomial_intCoeffs (n : ℕ) :
    ∃ P : ℤ[X], P = etaFourPrincipalPolynomial n :=
  ⟨etaFourPrincipalPolynomial n, rfl⟩

/-- The integral Laurent coefficient of `j ^ N` vanishes strictly below `q ^ (-N)`. -/
theorem etaFourIntegralLaurentCoeff_X_pow_of_lt (N r : ℕ) (hNr : N < r) :
    etaFourIntegralLaurentCoeff (X ^ N) (-(r : ℤ)) = 0 := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ ↦ (z : ℂ)))
  rw [intCast_etaFourIntegralLaurentCoeff, Int.cast_zero,
    Polynomial.laurentQExpansion_aeval_j]
  simp only [eval₂_pow, eval₂_X]
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [HahnSeries.orderTop_pow, orderTop_laurentQExpansion_j]
  change ((-(r : ℤ) : ℤ) : WithTop ℤ) < N • (((-1 : ℤ) : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul]
  omega

/-- The leading integral Laurent coefficient of `j ^ N`, at `q ^ (-N)`, is one. -/
theorem etaFourIntegralLaurentCoeff_X_pow_self (N : ℕ) :
    etaFourIntegralLaurentCoeff (X ^ N) (-(N : ℤ)) = 1 := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ ↦ (z : ℂ)))
  rw [intCast_etaFourIntegralLaurentCoeff, Int.cast_one,
    Polynomial.laurentQExpansion_aeval_j]
  simp only [eval₂_pow, eval₂_X]
  have horderTop : (UpperHalfPlane.laurentQExpansion 1 j ^ N).orderTop =
      ((-(N : ℤ) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_pow, orderTop_laurentQExpansion_j]
    change N • (((-1 : ℤ) : ℤ) : WithTop ℤ) = ((-(N : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul]
    omega
  have hne : UpperHalfPlane.laurentQExpansion 1 j ^ N ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, horderTop]
    exact WithTop.coe_ne_top
  have horder : (UpperHalfPlane.laurentQExpansion 1 j ^ N).order = -(N : ℤ) := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, horderTop]
  rw [← horder, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_pow,
    leadingCoeff_laurentQExpansion_j, one_pow]

/-- Taking an integral Laurent coefficient commutes with the defining triangular step. -/
theorem etaFourIntegralLaurentCoeff_principal_succ (n : ℕ) (z : ℤ) :
    etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial (n + 1)) z =
      etaFourIntegralLaurentCoeff (X ^ (n + 1)) z - ∑ k : Fin (n + 1),
        etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ) *
          etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial k) z := by
  apply (Int.cast_injective : Function.Injective (fun a : ℤ ↦ (a : ℂ)))
  rw [intCast_etaFourIntegralLaurentCoeff, etaFourPrincipalPolynomial_succ,
    Polynomial.laurentQExpansion_aeval_j]
  simp only [eval₂_sub, HahnSeries.coeff_sub, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, intCast_etaFourIntegralLaurentCoeff,
    Polynomial.laurentQExpansion_aeval_j]
  congr 1
  change (((Polynomial.eval₂RingHom
    (HahnSeries.C.comp (algebraMap ℤ ℂ)) (UpperHalfPlane.laurentQExpansion 1 j))
      (∑ k : Fin (n + 1),
        C (etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ)) *
          etaFourPrincipalPolynomial k)).coeff z) = _
  rw [map_sum, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  simp only [Polynomial.coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
  change (HahnSeries.C
      ((etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ) : ℂ)) *
      eval₂ (HahnSeries.C.comp (algebraMap ℤ ℂ))
        (UpperHalfPlane.laurentQExpansion 1 j) (etaFourPrincipalPolynomial k)).coeff z = _
  rw [intCast_etaFourIntegralLaurentCoeff,
    Polynomial.laurentQExpansion_aeval_j]
  simp only [eval₂_pow, eval₂_X]
  simp

/-- A polynomial of degree strictly less than `r` has no `q ^ (-r)` term after evaluation at
`j`. -/
theorem etaFourIntegralLaurentCoeff_eq_zero_of_natDegree_lt (P : ℤ[X]) (r : ℕ)
    (hdeg : P.natDegree < r) : etaFourIntegralLaurentCoeff P (-(r : ℤ)) = 0 := by
  rcases eq_or_ne P 0 with rfl | hP
  · apply (Int.cast_injective : Function.Injective (fun a : ℤ ↦ (a : ℂ)))
    rw [intCast_etaFourIntegralLaurentCoeff, Int.cast_zero,
      Polynomial.laurentQExpansion_aeval_j]
    simp
  · apply (Int.cast_injective : Function.Injective (fun a : ℤ ↦ (a : ℂ)))
    rw [intCast_etaFourIntegralLaurentCoeff, Int.cast_zero,
      Polynomial.laurentQExpansion_aeval_j, ← eval₂_map]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    have hx : (UpperHalfPlane.laurentQExpansion 1 j).orderTop < 0 := by
      rw [orderTop_laurentQExpansion_j]
      exact WithTop.coe_lt_coe.mpr (by norm_num)
    have hmap : P.map (algebraMap ℤ ℂ) ≠ 0 := by
      intro h
      apply hP
      apply Polynomial.map_injective (algebraMap ℤ ℂ)
        (RingHom.injective_int (algebraMap ℤ ℂ))
      simpa using h
    rw [TauCeti.LaurentSeries.orderTop_eval₂_C hx hmap,
      Polynomial.natDegree_map_eq_of_injective
        (RingHom.injective_int (algebraMap ℤ ℂ)),
      orderTop_laurentQExpansion_j]
    change ((-(r : ℤ) : ℤ) : WithTop ℤ) <
      P.natDegree • (((-1 : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul]
    omega

/-- The canonical polynomial `B n` has no Laurent terms below `q ^ (-n)`. -/
theorem etaFourIntegralLaurentCoeff_principal_of_lt (n r : ℕ) (h : n < r) :
    etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial n) (-(r : ℤ)) = 0 := by
  apply etaFourIntegralLaurentCoeff_eq_zero_of_natDegree_lt
  rw [(etaFourPrincipalPolynomial_monic_natDegree n).2]
  exact h

/-- Earlier principal polynomials do not contribute at the new diagonal index. -/
private theorem etaFourPrincipal_diagonal_sum_eq_zero (n : ℕ) :
    (∑ k : Fin (n + 1),
        etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ) *
          etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial k)
            (-((n + 1 : ℕ) : ℤ))) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [etaFourIntegralLaurentCoeff_principal_of_lt k (n + 1) k.isLt, mul_zero]

/-- Kronecker coefficients collapse the triangular correction sum to its selected term. -/
private theorem etaFourPrincipal_triangular_sum_eq (n r : ℕ) (hlt : r < n + 1)
    (hcoeff : ∀ k : Fin (n + 1),
      etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial k) (-(r : ℤ)) =
        if (k : ℕ) = r then 1 else 0) :
    (∑ k : Fin (n + 1),
        etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(k : ℕ) : ℤ) *
          etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial k) (-(r : ℤ))) =
      etaFourIntegralLaurentCoeff (X ^ (n + 1)) (-(r : ℤ)) := by
  let kr : Fin (n + 1) := ⟨r, hlt⟩
  refine (Fintype.sum_eq_single kr ?_).trans ?_
  · intro b hb
    have hbval : (b : ℕ) ≠ r := by
      intro hbr
      apply hb
      exact Fin.ext hbr
    simp [hcoeff, hbval]
  · have hdiag :
        etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial r) (-(r : ℤ)) = 1 := by
      simpa [kr] using hcoeff kr
    rw [hdiag, mul_one]

/-- The coefficients at all nonpositive indices of the canonical principal polynomials form the
Kronecker basis. -/
theorem etaFourIntegralLaurentCoeff_principal (n r : ℕ) :
    etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial n) (-(r : ℤ)) =
      if r = n then 1 else 0 := by
  revert r
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro r
      by_cases hr : r ≤ n
      swap
      · have hnr : n < r := Nat.lt_of_not_ge hr
        rw [etaFourIntegralLaurentCoeff_principal_of_lt n r hnr]
        simp [Nat.ne_of_gt hnr]
      cases n with
      | zero =>
          have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
          subst r
          simpa [etaFourPrincipalPolynomial_zero] using
            etaFourIntegralLaurentCoeff_X_pow_self 0
      | succ n =>
          by_cases hself : r = n + 1
          · subst r
            rw [etaFourIntegralLaurentCoeff_principal_succ,
              etaFourIntegralLaurentCoeff_X_pow_self]
            rw [etaFourPrincipal_diagonal_sum_eq_zero, sub_zero]
            simp
          · have hlt : r < n + 1 := lt_of_le_of_ne hr hself
            have hcoeff (k : Fin (n + 1)) :
                etaFourIntegralLaurentCoeff (etaFourPrincipalPolynomial k) (-(r : ℤ)) =
                  if (k : ℕ) = r then 1 else 0 := by
              simpa [eq_comm] using ih k k.isLt r
            rw [etaFourIntegralLaurentCoeff_principal_succ]
            rw [etaFourPrincipal_triangular_sum_eq n r hlt hcoeff, sub_self]
            simp [hself]

/-- The analytic Laurent coefficient of a complex polynomial evaluated at `j`. -/
noncomputable def etaFourPolynomialLaurentCoeff (P : ℂ[X]) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) P)).coeff n

/-- Mapping an integral polynomial to the complex numbers preserves its chosen Laurent
coefficient. -/
theorem etaFourPolynomialLaurentCoeff_map_int (P : ℤ[X]) (n : ℤ) :
    etaFourPolynomialLaurentCoeff (P.map (Int.castRingHom ℂ)) n =
      (etaFourIntegralLaurentCoeff P n : ℂ) := by
  rw [etaFourPolynomialLaurentCoeff]
  have hfun :
      (fun τ : ℍ ↦ aeval (j τ) (P.map (Int.castRingHom ℂ))) =
        fun τ ↦ aeval (j τ) P := by
    funext τ
    simp [aeval_def, Polynomial.eval_map]
  rw [hfun, ← intCast_etaFourIntegralLaurentCoeff]

/-- Over the complex numbers, the canonical principal polynomials have coefficient one exactly
at their own augmented index and zero at every other nonpositive index. -/
theorem etaFourPolynomialLaurentCoeff_principal (n r : ℕ) :
    etaFourPolynomialLaurentCoeff
        ((etaFourPrincipalPolynomial n).map (Int.castRingHom ℂ)) (-(r : ℤ)) =
      if n = r then 1 else 0 := by
  rw [etaFourPolynomialLaurentCoeff_map_int]
  rw [etaFourIntegralLaurentCoeff_principal]
  simp [eq_comm]

/-- The augmented Laurent coordinates of the reconstruction polynomial are exactly its input
coordinates. -/
theorem etaFourPolynomialLaurentCoeff_reconstruction (N : ℕ)
    (c : Fin (N + 1) → ℂ) (r : Fin (N + 1)) :
    etaFourPolynomialLaurentCoeff (etaFourReconstructionPolynomial N c) (-(r : ℕ) : ℤ) =
      c r := by
  rw [etaFourPolynomialLaurentCoeff, Polynomial.laurentQExpansion_aeval_j,
    etaFourReconstructionPolynomial]
  change (((Polynomial.eval₂RingHom
      (HahnSeries.C.comp (algebraMap ℂ ℂ))
      (UpperHalfPlane.laurentQExpansion 1 j))
        (∑ k : Fin (N + 1),
          C (c k) * (etaFourPrincipalPolynomial k).map (Int.castRingHom ℂ))).coeff
            (-(r : ℕ) : ℤ)) = c r
  rw [map_sum, HahnSeries.coeff_sum]
  have hterm (k : Fin (N + 1)) :
      ((Polynomial.eval₂RingHom (HahnSeries.C.comp (algebraMap ℂ ℂ))
          (UpperHalfPlane.laurentQExpansion 1 j))
          (C (c k) * (etaFourPrincipalPolynomial k).map (Int.castRingHom ℂ))).coeff
            (-(r : ℕ) : ℤ) =
        c k * etaFourPolynomialLaurentCoeff
          ((etaFourPrincipalPolynomial k).map (Int.castRingHom ℂ)) (-(r : ℕ) : ℤ) := by
    change (eval₂ (HahnSeries.C.comp (algebraMap ℂ ℂ))
        (UpperHalfPlane.laurentQExpansion 1 j)
        (C (c k) * (etaFourPrincipalPolynomial k).map (Int.castRingHom ℂ))).coeff
          (-(r : ℕ) : ℤ) = _
    rw [eval₂_mul, eval₂_C, ← Polynomial.laurentQExpansion_aeval_j]
    simp [etaFourPolynomialLaurentCoeff]
  rw [Fintype.sum_eq_single r]
  · rw [hterm, etaFourPolynomialLaurentCoeff_principal]
    simp
  · intro k hkr
    have hkval : (k : ℕ) ≠ (r : ℕ) := by
      intro h
      apply hkr
      exact Fin.ext h
    rw [hterm, etaFourPolynomialLaurentCoeff_principal]
    simp [hkval]

/-- Distinct augmented input data give distinct reconstruction polynomials. -/
theorem etaFourReconstructionPolynomial_injective (N : ℕ) :
    Function.Injective (etaFourReconstructionPolynomial N) := by
  intro c d h
  funext r
  rw [← etaFourPolynomialLaurentCoeff_reconstruction N c r,
    ← etaFourPolynomialLaurentCoeff_reconstruction N d r, h]

/-- Distinct augmented input data also give distinct actual eta-four forms. -/
theorem etaFourReconstruction_injective (N : ℕ) :
    Function.Injective (etaFourReconstruction N) := by
  intro c d h
  apply etaFourReconstructionPolynomial_injective N
  apply IsEtaFourWeakForm.aeval_j_unique (f := etaFourReconstruction N c)
  · intro τ
    rfl
  · intro τ
    change etaFourReconstruction N d τ = etaFourReconstruction N c τ
    exact congrFun h.symm τ

/-- The polynomial reconstruction as a complex-linear map. -/
noncomputable def etaFourReconstructionPolynomialLinearMap (N : ℕ) :
    (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ[X] where
  toFun := etaFourReconstructionPolynomial N
  map_add' c d := by
    simp [etaFourReconstructionPolynomial, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [etaFourReconstructionPolynomial, Algebra.smul_def, Finset.mul_sum, mul_assoc]

/-- The augmented eta-four reconstruction space has dimension exactly `N + 1`. -/
theorem finrank_etaFourReconstructionPolynomial_range (N : ℕ) :
    Module.finrank ℂ (LinearMap.range (etaFourReconstructionPolynomialLinearMap N)) = N + 1 := by
  rw [LinearMap.finrank_range_of_inj]
  · simp
  · exact etaFourReconstructionPolynomial_injective N

/-- The integral polynomial reconstructed from integral augmented principal data. -/
noncomputable def etaFourIntegralReconstructionPolynomial (N : ℕ)
    (c : Fin (N + 1) → ℤ) : ℤ[X] :=
  ∑ r, C (c r) * etaFourPrincipalPolynomial r

/-- Integral reconstruction commutes with extension of coefficients to the complex numbers. -/
theorem etaFourIntegralReconstructionPolynomial_map (N : ℕ)
    (c : Fin (N + 1) → ℤ) :
    (etaFourIntegralReconstructionPolynomial N c).map (Int.castRingHom ℂ) =
      etaFourReconstructionPolynomial N fun r ↦ (c r : ℂ) := by
  rw [etaFourIntegralReconstructionPolynomial, etaFourReconstructionPolynomial]
  change (Polynomial.mapRingHom (Int.castRingHom ℂ))
      (∑ r, C (c r) * etaFourPrincipalPolynomial r) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp

/-- Every gauged Laurent coefficient reconstructed from integral augmented data is integral. -/
theorem etaFourReconstructionPolynomial_intData_coeff_mem (N : ℕ)
    (c : Fin (N + 1) → ℤ) (z : ℤ) :
    etaFourPolynomialLaurentCoeff
        (etaFourReconstructionPolynomial N fun r ↦ (c r : ℂ)) z ∈
      (algebraMap ℤ ℂ).range := by
  rw [← etaFourIntegralReconstructionPolynomial_map]
  rw [etaFourPolynomialLaurentCoeff]
  have hfun :
      (fun τ : ℍ ↦ aeval (j τ)
        ((etaFourIntegralReconstructionPolynomial N c).map (Int.castRingHom ℂ))) =
        fun τ ↦ aeval (j τ) (etaFourIntegralReconstructionPolynomial N c) := by
    funext τ
    simp [aeval_def, Polynomial.eval_map]
  rw [hfun]
  exact Polynomial.laurentQExpansion_aeval_j_coeff_mem
    (etaFourIntegralReconstructionPolynomial N c) z

/-! ### Complete pole-cutoff reconstruction -/

/-- Laurent coefficients of evaluated polynomials respect subtraction. -/
theorem etaFourPolynomialLaurentCoeff_sub (P Q : ℂ[X]) (z : ℤ) :
    etaFourPolynomialLaurentCoeff (P - Q) z =
      etaFourPolynomialLaurentCoeff P z - etaFourPolynomialLaurentCoeff Q z := by
  simp only [etaFourPolynomialLaurentCoeff, map_sub]
  change (UpperHalfPlane.laurentQExpansion 1
      ((fun τ ↦ aeval (j τ) P) - fun τ ↦ aeval (j τ) Q)).coeff z = _
  rw [UpperHalfPlane.laurentQExpansion_sub
    (Polynomial.meromorphicAt_cuspFunction_aeval_j P)
    (Polynomial.meromorphicAt_cuspFunction_aeval_j Q), HahnSeries.coeff_sub]

/-- The coefficient at the lowest exponent of a nonzero polynomial in `j` is its leading
coefficient. -/
theorem etaFourPolynomialLaurentCoeff_neg_natDegree (P : ℂ[X]) :
    etaFourPolynomialLaurentCoeff P (-(P.natDegree : ℤ)) = P.leadingCoeff := by
  by_cases hP : P = 0
  · simp [hP, etaFourPolynomialLaurentCoeff]
  have hx : (UpperHalfPlane.laurentQExpansion 1 j).orderTop < 0 := by
    rw [orderTop_laurentQExpansion_j]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have horderTop :
      (eval₂ HahnSeries.C (UpperHalfPlane.laurentQExpansion 1 j) P).orderTop =
        ((-(P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [TauCeti.LaurentSeries.orderTop_eval₂_C hx hP, orderTop_laurentQExpansion_j]
    norm_num [nsmul_eq_mul]
  have hne : eval₂ HahnSeries.C (UpperHalfPlane.laurentQExpansion 1 j) P ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, horderTop]
    exact WithTop.coe_ne_top
  have horder :
      (eval₂ HahnSeries.C (UpperHalfPlane.laurentQExpansion 1 j) P).order =
        -(P.natDegree : ℤ) := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, horderTop]
  rw [etaFourPolynomialLaurentCoeff, Polynomial.laurentQExpansion_aeval_j, ← horder]
  change (eval₂ HahnSeries.C (UpperHalfPlane.laurentQExpansion 1 j) P).coeff
      (eval₂ HahnSeries.C (UpperHalfPlane.laurentQExpansion 1 j) P).order = _
  rw [← HahnSeries.leadingCoeff_eq,
    TauCeti.LaurentSeries.leadingCoeff_eval₂_C hx, leadingCoeff_laurentQExpansion_j,
    one_pow, mul_one]

/-- Every finite reconstruction polynomial has degree at most its pole cutoff. -/
theorem etaFourReconstructionPolynomial_natDegree_le (N : ℕ) (c : Fin (N + 1) → ℂ) :
    (etaFourReconstructionPolynomial N c).natDegree ≤ N := by
  rw [etaFourReconstructionPolynomial]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    (etaFourPrincipalPolynomial_monic_natDegree r).2]
  exact Nat.le_of_lt_succ r.isLt

/-- The augmented Laurent coordinates reconstruct every polynomial of degree at most `N`. -/
theorem etaFourReconstructionPolynomial_coordinates (N : ℕ) (P : ℂ[X])
    (hPdeg : P.natDegree ≤ N) :
    etaFourReconstructionPolynomial N
        (fun r ↦ etaFourPolynomialLaurentCoeff P (-(r : ℕ) : ℤ)) = P := by
  let Q := etaFourReconstructionPolynomial N
      (fun r ↦ etaFourPolynomialLaurentCoeff P (-(r : ℕ) : ℤ)) - P
  have hQdeg : Q.natDegree ≤ N := by
    simpa [Q] using Polynomial.natDegree_sub_le_of_le
      (etaFourReconstructionPolynomial_natDegree_le N
        (fun r ↦ etaFourPolynomialLaurentCoeff P (-(r : ℕ) : ℤ))) hPdeg
  by_contra hne
  have hcoeff := etaFourPolynomialLaurentCoeff_reconstruction N
    (fun r ↦ etaFourPolynomialLaurentCoeff P (-(r : ℕ) : ℤ))
    ⟨Q.natDegree, Nat.lt_succ_iff.mpr hQdeg⟩
  have hQne : Q ≠ 0 := by
    intro hQ
    apply hne
    exact sub_eq_zero.mp (by simpa [Q] using hQ)
  have hz : etaFourPolynomialLaurentCoeff Q (-(Q.natDegree : ℤ)) = 0 := by
    change etaFourPolynomialLaurentCoeff
      (etaFourReconstructionPolynomial N
        (fun r ↦ etaFourPolynomialLaurentCoeff P (-(r : ℕ) : ℤ)) - P)
          (-(Q.natDegree : ℤ)) = 0
    rw [etaFourPolynomialLaurentCoeff_sub, hcoeff, sub_self]
  rw [etaFourPolynomialLaurentCoeff_neg_natDegree Q] at hz
  exact (Polynomial.leadingCoeff_ne_zero.mpr hQne) hz

/-- The analytic pole-order cutoff on the eta-four gauge. The actual eta-four exponents are
obtained by adding `1 / 6` to these integral gauge indices. -/
def HasEtaFourPoleAtMost (f : ℍ → ℂ) (N : ℕ) : Prop :=
  ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 (etaFourGauge f)) 0

/-- Dividing a reconstructed form by eta-four recovers its polynomial in `j`. -/
theorem etaFourGauge_reconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) :
    etaFourGauge (etaFourReconstruction N c) =
      fun τ ↦ aeval (j τ) (etaFourReconstructionPolynomial N c) := by
  funext τ
  change etaFour τ * aeval (j τ) (etaFourReconstructionPolynomial N c) / etaFour τ = _
  exact mul_div_cancel_left₀ _
    (zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos))

/-- Every reconstructed form satisfies the corresponding analytic pole cutoff. -/
theorem hasEtaFourPoleAtMost_reconstruction (N : ℕ) (c : Fin (N + 1) → ℂ) :
    HasEtaFourPoleAtMost (etaFourReconstruction N c) N := by
  let P := etaFourReconstructionPolynomial N c
  have hPdeg : P.natDegree ≤ N := etaFourReconstructionPolynomial_natDegree_le N c
  have hmer : MeromorphicAt (cuspFunction 1 fun τ ↦ aeval (j τ) P) 0 :=
    Polynomial.meromorphicAt_cuspFunction_aeval_j P
  rw [HasEtaFourPoleAtMost, etaFourGauge_reconstruction]
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hmer,
    Polynomial.laurentQExpansion_aeval_j]
  change ((-N : ℤ) : WithTop ℤ) ≤
    (eval₂ HahnSeries.C (UpperHalfPlane.laurentQExpansion 1 j) P).orderTop
  by_cases hP : P = 0
  · simp [hP]
  · rw [TauCeti.LaurentSeries.orderTop_eval₂_C (by
      rw [orderTop_laurentQExpansion_j]
      exact WithTop.coe_lt_coe.mpr (by norm_num)) hP, orderTop_laurentQExpansion_j]
    change ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤
      P.natDegree • (((-1 : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    omega

/-- Every actual eta-four form with pole order at most `N` has unique augmented principal
coordinates, including index zero. -/
theorem existsUnique_etaFourReconstruction_of_poleAtMost {f : ℍ → ℂ}
    (hf : IsEtaFourWeakForm f) (N : ℕ) (hN : HasEtaFourPoleAtMost f N) :
    ∃! c : Fin (N + 1) → ℂ, etaFourReconstruction N c = f := by
  obtain ⟨P, hPdeg, hP⟩ := TauCeti.ModularForm.exists_natDegree_le_and_aeval_j_eq
    hf.gauge_mdiff hf.gauge_invariant hf.meromorphicAt_gauge hN
    (fun n _ ↦ ⟨(UpperHalfPlane.laurentQExpansion 1 (etaFourGauge f)).coeff n, rfl⟩)
  let c : Fin (N + 1) → ℂ :=
    fun r ↦ etaFourPolynomialLaurentCoeff P (-(r : ℕ) : ℤ)
  refine ⟨c, ?_, ?_⟩
  · funext τ
    rw [etaFourReconstruction, etaFourReconstructionPolynomial_coordinates N P hPdeg,
      hP, etaFour_mul_gauge]
  · intro d hd
    exact etaFourReconstruction_injective N (hd.trans (by
      funext τ
      rw [etaFourReconstruction, etaFourReconstructionPolynomial_coordinates N P hPdeg,
        hP, etaFour_mul_gauge]))

/-- The analytic pole-cutoff eta-four space is exactly the finite reconstruction family. -/
theorem hasEtaFourPoleAtMost_iff_exists_reconstruction {f : ℍ → ℂ}
    (hf : IsEtaFourWeakForm f) (N : ℕ) :
    HasEtaFourPoleAtMost f N ↔ ∃ c : Fin (N + 1) → ℂ, etaFourReconstruction N c = f := by
  constructor
  · intro hN
    exact (existsUnique_etaFourReconstruction_of_poleAtMost hf N hN).exists
  · rintro ⟨c, rfl⟩
    exact hasEtaFourPoleAtMost_reconstruction N c

/-- The integral gauge index `n` corresponds to actual eta-four exponent `n + 1 / 6`. -/
def etaFourActualExponent (n : ℤ) : ℚ := n + 1 / 6

/-- Gauge index zero is the first positive actual eta-four exponent. -/
theorem etaFourActualExponent_zero : etaFourActualExponent 0 = 1 / 6 := by
  norm_num [etaFourActualExponent]

/-- The analytic unit in the ordinary cusp coordinate `q`. -/
noncomputable def etaFourQUnit (q : ℂ) : ℂ := eulerFunction q ^ 4

/-- The eta-four q-unit is analytic at the origin. -/
theorem analyticAt_etaFourQUnit_zero : AnalyticAt ℂ etaFourQUnit 0 :=
  TauCeti.analyticAt_eulerFunction_zero.pow 4

/-- The eta-four q-unit has constant value one. -/
@[simp]
theorem etaFourQUnit_zero : etaFourQUnit 0 = 1 := by
  simp [etaFourQUnit]

/-- The Taylor series of the eta-four q-unit is the fourth power of the pentagonal series. -/
theorem taylorSeries_etaFourQUnit :
    TauCeti.taylorSeries etaFourQUnit 0 = PowerSeries.pentagonalSeries ℂ ^ 4 := by
  change TauCeti.taylorSeries ((eulerFunction : ℂ → ℂ) ^ 4) 0 = _
  rw [TauCeti.taylorSeries_pow TauCeti.analyticAt_eulerFunction_zero,
    TauCeti.taylorSeries_eulerFunction]

/-- The Taylor series of the eta-four q-unit is obtained from an integral power series. -/
theorem taylorSeries_etaFourQUnit_eq_map_int :
    TauCeti.taylorSeries etaFourQUnit 0 =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ ^ 4) := by
  rw [taylorSeries_etaFourQUnit, map_pow]
  congr 1
  ext n
  have hℤ := PowerSeries.coeff_pentagonalSeries_mul_eq_extend ℤ n (fun _ ↦ 1)
  have hℂ := PowerSeries.coeff_pentagonalSeries_mul_eq_extend ℂ n (fun _ ↦ 1)
  simp only [mul_one] at hℤ hℂ
  rw [PowerSeries.coeff_map, hℤ, hℂ,
    Function.apply_extend ⇑(Int.castRingHom ℂ)]
  simp [Function.comp_def, Int.coe_negOnePow, Pi.zero_def]

/-- Every Taylor coefficient of the eta-four q-unit is an integer. -/
theorem etaFourQUnit_taylorCoeff_mem_intCast (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries etaFourQUnit 0) ∈
      (algebraMap ℤ ℂ).range := by
  rw [taylorSeries_etaFourQUnit_eq_map_int, PowerSeries.coeff_map]
  exact ⟨PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ ^ 4), rfl⟩

/-- The analytic unit multiplying the fractional leading factor of eta-four. -/
noncomputable def etaFourAnalyticUnit (τ : ℍ) : ℂ :=
  (∏' n : ℕ, (1 - _root_.ModularForm.eta_q n τ)) ^ 4

/-- The upper-half-plane eta-four unit is the q-unit evaluated at the ordinary cusp coordinate. -/
theorem etaFourAnalyticUnit_eq_qUnit (τ : ℍ) :
    etaFourAnalyticUnit τ = etaFourQUnit (Function.Periodic.qParam 1 τ) := by
  rw [etaFourAnalyticUnit, etaFourQUnit, eulerFunction_eq_tprod
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)]

/-- The actual eta-four function is `q^(1/6)` times its nonvanishing analytic unit. -/
theorem etaFour_eq_qParam_mul_analyticUnit (τ : ℍ) :
    etaFour τ = Function.Periodic.qParam 24 τ ^ 4 * etaFourAnalyticUnit τ := by
  simp [etaFour, etaFourAnalyticUnit, _root_.ModularForm.eta, mul_pow]

/-- The eta-four analytic unit never vanishes on the upper half-plane. -/
theorem etaFourAnalyticUnit_ne_zero (τ : ℍ) : etaFourAnalyticUnit τ ≠ 0 := by
  rw [← mul_ne_zero_iff_left (show Function.Periodic.qParam 24 τ ^ 4 ≠ 0 by
    exact pow_ne_zero _ (Complex.exp_ne_zero _)), ← etaFour_eq_qParam_mul_analyticUnit]
  exact zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)

/-- Augmented coordinates supported at index zero. -/
def etaFourConstantCoordinates (N : ℕ) (a : ℂ) : Fin (N + 1) → ℂ :=
  fun r ↦ if (r : ℕ) = 0 then a else 0

/-- Index-zero data reconstruct exactly a scalar multiple of eta-four. -/
theorem etaFourReconstruction_constantCoordinates (N : ℕ) (a : ℂ) :
    etaFourReconstruction N (etaFourConstantCoordinates N a) = a • etaFour := by
  have hcoords : (fun r : Fin (N + 1) ↦
      etaFourPolynomialLaurentCoeff (C a) (-(r : ℕ) : ℤ)) =
      etaFourConstantCoordinates N a := by
    funext r
    by_cases hr : (r : ℕ) = 0
    · simp [etaFourPolynomialLaurentCoeff, etaFourConstantCoordinates, hr]
    · have hrz : -((r : ℕ) : ℤ) ≠ 0 := by exact neg_ne_zero.mpr (by exact_mod_cast hr)
      simp [etaFourPolynomialLaurentCoeff, etaFourConstantCoordinates, hr, hrz]
  have hpoly := etaFourReconstructionPolynomial_coordinates N (C a) (by simp)
  rw [hcoords] at hpoly
  funext τ
  rw [etaFourReconstruction, hpoly]
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A reconstruction is a scalar multiple of eta-four exactly when only its augmented index-zero
coordinate remains. -/
theorem etaFourReconstruction_eq_smul_etaFour_iff (N : ℕ)
    (c : Fin (N + 1) → ℂ) (a : ℂ) :
    etaFourReconstruction N c = a • etaFour ↔ c = etaFourConstantCoordinates N a := by
  rw [← etaFourReconstruction_constantCoordinates N a]
  exact etaFourReconstruction_injective N |>.eq_iff

/-- The kernel created by forgetting augmented index zero is exactly `ℂ · etaFour`. -/
theorem etaFour_polarPart_kernel (N : ℕ) (c : Fin (N + 1) → ℂ) :
    (∀ r : Fin N, etaFourPolynomialLaurentCoeff (etaFourReconstructionPolynomial N c)
        (-((r : ℕ) + 1 : ℤ)) = 0) ↔
      ∃ a : ℂ, etaFourReconstruction N c = a • etaFour := by
  constructor
  · intro hpolar
    refine ⟨c 0, (etaFourReconstruction_eq_smul_etaFour_iff N c (c 0)).2 ?_⟩
    funext r
    by_cases hr : (r : ℕ) = 0
    · have : r = 0 := Fin.ext hr
      subst r
      simp [etaFourConstantCoordinates]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr
      have hkN : k < N := by omega
      have h := hpolar ⟨k, hkN⟩
      let s : Fin (N + 1) := ⟨k + 1, by omega⟩
      have hs := etaFourPolynomialLaurentCoeff_reconstruction N c s
      have hzero : c s = 0 := by
        rw [← hs]
        simpa [s] using h
      have hrs : r = s := Fin.ext (by simpa [s] using hk)
      rw [hrs, hzero]
      simp [etaFourConstantCoordinates, s]
  · rintro ⟨a, ha⟩ r
    have hc := (etaFourReconstruction_eq_smul_etaFour_iff N c a).1 ha
    let s : Fin (N + 1) := ⟨(r : ℕ) + 1, by omega⟩
    have hs := etaFourPolynomialLaurentCoeff_reconstruction N c s
    calc
      etaFourPolynomialLaurentCoeff (etaFourReconstructionPolynomial N c)
          (-((r : ℕ) + 1 : ℤ)) = c s := by simpa [s] using hs
      _ = 0 := by simp [hc, etaFourConstantCoordinates, s]

end TauCeti.ModularForm

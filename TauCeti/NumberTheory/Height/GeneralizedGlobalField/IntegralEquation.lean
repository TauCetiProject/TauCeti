/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Monic
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.NormalizedHeight
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.BaseChange
import TauCeti.RingTheory.MvPolynomial.Abv.IntegralEquation

/-!
# Heights and integral equations over the ratios of the coordinates

Let `K` be a generalized global field, `x = (x i)` and `y = (y j)` finite tuples in an algebraic
extension `Ω` of `K`, with `x ≠ 0`, and suppose that for each `i` with `x i ≠ 0` the quotient
`y j / x i` is a root of a monic polynomial `P i j` whose coefficients are polynomials over `K` in
the ratios `x l / x i`. Then `h_K (y) ≤ h_K (x) + C`, with a constant `C` that depends only on the
`P i j` (`Height.GeneralizedGlobalField.exists_normalizedHeight_le_add_of_monic`). This is the sum
over the places of the bound `TauCeti.exists_iSup_abv_le_of_monic` at one absolute value. The local
bound has a trivial constant at all but finitely many nonarchimedean places of `K`, and at all
places above them.

For two finite families of sections of a line bundle on a proper scheme over `K`, the first without
common zero, the coordinates of a point with respect to the two families satisfy such equations, and
those with respect to the first family are not all zero.

## References

* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open Polynomial Finset

namespace Height.GeneralizedGlobalField

open Module AdmissibleAbsValues

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {ι κ : Type*} [Finite ι] [Finite κ]

/-- **Global comparison from integral equations.** Let `P i j` be finitely many monic polynomials
over `K[X_l : l ∈ ι]`. There is a constant `C` such that `h_K (y) ≤ h_K (x) + C` for all tuples
`x ≠ 0` and `y` over `Ω` for which `y j / x i` is a root of `P i j` at the ratios `x l / x i`
whenever `x i ≠ 0`. -/
theorem exists_normalizedHeight_le_add_of_monic (P : ι → κ → (MvPolynomial ι K)[X])
    (hP : ∀ i j, (P i j).Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ι → Ω} {y : κ → Ω}, x ≠ 0 →
      (∀ i j, x i ≠ 0 → (P i j).eval₂ (MvPolynomial.aeval fun l ↦ x l / x i : _ →ₐ[K] Ω).toRingHom
        (y j / x i) = 0) →
      normalizedHeight K y ≤ normalizedHeight K x + C := by
  obtain ⟨S, N, h1S, hN, hloc⟩ := TauCeti.exists_iSup_abv_le_of_monic P hP
  let c : S → K := Subtype.val
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  refine ⟨totalWeight K * Real.log N + logHeight c,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN')) (logHeight_nonneg _),
    fun {x y} hx h ↦ ?_⟩
  -- Descend both tuples to a common finite extension `F` of `K`.
  obtain ⟨F, _, z, hz⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := K)
    (Sum.elim x y) fun _ ↦ Algebra.IsIntegral.isIntegral _
  obtain ⟨u, v, rfl⟩ : ∃ (u : ι → F) (v : κ → F), z = Sum.elim u v :=
    ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
  obtain rfl : F.val ∘ u = x := funext fun i ↦ congrFun hz (.inl i)
  obtain rfl : F.val ∘ v = y := funext fun j ↦ congrFun hz (.inr j)
  have hu : u ≠ 0 := by
    rintro rfl
    exact hx (funext fun _ ↦ map_zero F.val)
  -- The equations hold in `F`.
  have hF (i : ι) (j : κ) (hi : u i ≠ 0) :
      (P i j).eval₂ (MvPolynomial.aeval fun l ↦ u l / u i : _ →ₐ[K] F).toRingHom
        (v j / u i) = 0 := by
    apply F.val.toRingHom.injective
    rw [map_zero, Polynomial.hom_eval₂]
    have h := h i j (by simpa using hi)
    convert h using 2
    · refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun l ↦ ?_
      · simp
      · simp
    · simp
  -- Multiply the local estimates in `F`.
  have key : letI := extendAbsValues K F
      logHeight v ≤ totalWeight F * Real.log N + logHeight (algebraMap K F ∘ c) + logHeight u := by
    let := extendAbsValues K F
    have hc : algebraMap K F ∘ c ≠ 0 := fun h0 ↦ by
      simpa [c] using congrFun h0 ⟨1, h1S⟩
    have h := mulHeight_le_of_forall_iSup_le
      (fun p : S × ι ↦ (algebraMap K F ∘ c) p.1 * u p.2) v hN' (p := 1)
      (fun w _ ↦ by simpa [c] using (hloc w hu hF).1)
      (fun w hw ↦ by simpa [c] using (hloc w hu hF).2 (isNonarchimedean w hw))
    rw [pow_one, mulHeight_fun_mul_eq hc hu] at h
    have h' := Real.log_le_log (mulHeight_pos _) h
    rwa [Real.log_mul (pow_ne_zero _ (zero_lt_one.trans_le hN').ne')
        (mul_ne_zero (mulHeight_ne_zero _) (mulHeight_ne_zero _)), Real.log_pow,
      Real.log_mul (mulHeight_ne_zero _) (mulHeight_ne_zero _), ← add_assoc] at h'
  rw [logHeight_algebraMap, totalWeight_extendAbsValues, Nat.cast_mul] at key
  have hpos : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr finrank_pos
  rw [normalizedHeight_algHom_comp K F F.val, normalizedHeight_algHom_comp K F F.val,
    inv_mul_le_iff₀ hpos, mul_add, mul_inv_cancel_left₀ hpos.ne']
  linarith

end Height.GeneralizedGlobalField

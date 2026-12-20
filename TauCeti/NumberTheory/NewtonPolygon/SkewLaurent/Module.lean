/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PrincipalIdealDomain.Cyclic
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.PrincipalIdeal
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Newton polygon invariants for cyclic skew Laurent presentations

For a coefficient action preserving the valuation, the Newton slope multiplicities
of nonzero skew Laurent operators are independent of their cyclic presentations
(`newtonSlopeMultiplicity_eq_of_quotientEquiv`) and additive in short exact sequences
(`newtonSlopeMultiplicity_eq_add_of_exact`). The proof reduces the image of the cyclic
generator by division and uses `Submodule.quotSpanSingletonEquivOfMulEq` to descend
on support width.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1 and Theorem 2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public noncomputable section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

/-! ### Presentation independence and short exact additivity -/

section PresentationIndependence

variable {K : Type*} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

private theorem exists_reduced_image_of_quotientEquiv
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0) (hnu : ¬ IsUnit Q)
    (φ : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    ∃ A B : D, A ≠ 0 ∧ B ≠ 0 ∧ A.degWidth < Q.degWidth ∧ P * A = B * Q ∧
      φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
  obtain ⟨A₀, hA₀⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
  obtain ⟨u, hmonic, hwin, h₀⟩ := exists_unit_mul_monic hQ
  obtain ⟨q, A, hqA, hAwin⟩ :=
    exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic hwin h₀.isUnit A₀
  have hφ1 : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
    rw [← hA₀, Submodule.Quotient.eq, hqA, add_sub_cancel_right]
    exact Ideal.mem_span_singleton'.mpr ⟨q * (u : D), mul_assoc _ _ _⟩
  have hA0 : A ≠ 0 := by
    intro hz; rw [hz, Submodule.Quotient.mk_zero] at hφ1
    have h1P : (Submodule.Quotient.mk 1 : D ⧸ Ideal.span {P}) = 0 :=
      φ.injective (by simpa using hφ1)
    have : Subsingleton (D ⧸ Ideal.span {P}) := Submodule.Quotient.subsingleton_iff.mpr
      (Ideal.eq_top_of_isUnit_mem _ ((Submodule.Quotient.mk_eq_zero _).mp h1P) isUnit_one)
    exact hnu (Submodule.subsingleton_quotient_span_singleton_iff.mp φ.symm.toEquiv.subsingleton)
  have hQpos : 0 < Q.degWidth :=
    Nat.pos_of_ne_zero fun hz ↦ hnu (isUnit_iff_ne_zero_and_degWidth_eq_zero.mpr ⟨hQ, hz⟩)
  have hPAmem : P * A ∈ Ideal.span {Q} := by
    rw [← Submodule.Quotient.mk_eq_zero]
    rw [← TauCeti.map_quotient_mk_eq_mk_mul φ hφ1 P,
      (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self P), map_zero]
  obtain ⟨B, hBQ⟩ := Ideal.mem_span_singleton'.mp hPAmem
  have hB0 : B ≠ 0 := by intro hz; rw [hz, zero_mul] at hBQ; exact mul_ne_zero hP hA0 hBQ.symm
  exact ⟨A, B, hA0, hB0, degWidth_lt_of_window_zero hQpos hAwin, hBQ.symm, hφ1⟩

/-- Presentation independence: isomorphic cyclic quotients by nonzero skew Laurent operators
have identical Newton slope multiplicities at every geometric slope
when the action preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_of_quotientEquiv
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  suffices h : ∀ (n : ℕ) {P Q : D}, Q.degWidth = n → P ≠ 0 → Q ≠ 0 →
      Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) →
      ∀ σ : ℝ, P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ from
    h Q.degWidth rfl hP hQ ⟨e⟩ σ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro P Q hn hP hQ ⟨e⟩ σ
    by_cases hQu : IsUnit Q
    · have hsubQ : Subsingleton (D ⧸ Ideal.span {Q}) :=
        Submodule.subsingleton_quotient_span_singleton_of_isUnit hQu
      have hPu : IsUnit P :=
        Submodule.subsingleton_quotient_span_singleton_iff.mp e.toEquiv.subsingleton
      rw [newtonSlopeMultiplicity_eq_zero_of_isUnit hv hPu,
        newtonSlopeMultiplicity_eq_zero_of_isUnit hv hQu]
    · obtain ⟨A, B, hA, hB, hdeg, hPA, hφ1⟩ :=
        exists_reduced_image_of_quotientEquiv hP hQ hQu e
      have hBA := ih A.degWidth (by omega) rfl hB hA
        ⟨Submodule.quotSpanSingletonEquivOfMulEq (fun _ _ h ↦ mul_right_cancel₀ hQ h)
          hPA e hφ1⟩ σ
      have hmul := congrArg (fun X : D ↦ X.newtonSlopeMultiplicity v σ) hPA
      rw [newtonSlopeMultiplicity_mul hv hP hA, newtonSlopeMultiplicity_mul hv hB hQ, hBA] at hmul
      omega

/-- Newton slope multiplicities of cyclic skew Laurent presentations are additive in short
exact sequences when the action preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_add_of_exact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M' M M'' : Type*} [AddCommGroup M'] [Module D M']
    [AddCommGroup M] [Module D M] [AddCommGroup M''] [Module D M'']
    {i : M' →ₗ[D] M} {p : M →ₗ[D] M''}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    {P' P P'' : D} (hP' : P' ≠ 0) (hP : P ≠ 0) (hP'' : P'' ≠ 0)
    (e' : (D ⧸ Ideal.span {P'}) ≃ₗ[D] M')
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] M)
    (e'' : (D ⧸ Ideal.span {P''}) ≃ₗ[D] M'') (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ =
      P'.newtonSlopeMultiplicity v σ + P''.newtonSlopeMultiplicity v σ := by
  obtain ⟨R, Q, hR, hQ, hPRQ, ⟨ψ'⟩, ⟨ψ''⟩⟩ :=
    IsPrincipalIdealRing.exists_factor_presentations_of_exact hi hp hex hP e
  rw [hPRQ, newtonSlopeMultiplicity_mul hv hR hQ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv hR hP' (ψ'.trans e'.symm) σ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv hQ hP'' (ψ''.trans e''.symm) σ]

end PresentationIndependence

end SkewMonoidAlgebra

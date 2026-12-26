/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PrincipalIdealDomain.Cyclic
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.PrincipalIdeal
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Newton polygon invariants for cyclic skew Laurent presentations

For a coefficient action preserving the valuation, the Newton slope multiplicities
of skew Laurent operators are independent of their cyclic presentations
(`newtonSlopeMultiplicity_eq_of_quotientEquiv`) and additive in short exact sequences
when the middle term is presented by a nonzero operator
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

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

/-- Presentation independence: isomorphic cyclic quotients by skew Laurent operators
have identical Newton slope multiplicities at every geometric slope
when the action preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_of_quotientEquiv
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  by_cases hP : P = 0
  · subst P
    rw [e.eq_zero_of_quotient_span_singleton_zero_equiv]
  by_cases hQ : Q = 0
  · subst Q
    rw [e.symm.eq_zero_of_quotient_span_singleton_zero_equiv]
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
        exists_reduced_image_of_quotientEquiv hQ hQu e
      have hBA := ih A.degWidth (by omega) rfl hB hA
        ⟨Submodule.quotSpanSingletonEquivOfMulEq (fun _ _ h ↦ mul_right_cancel₀ hQ h)
          hPA e hφ1⟩ σ
      have hmul := congrArg (fun X : D ↦ X.newtonSlopeMultiplicity v σ) hPA
      rw [newtonSlopeMultiplicity_mul hv hP hA, newtonSlopeMultiplicity_mul hv hB hQ, hBA] at hmul
      omega

/-- Newton slope multiplicities of cyclic skew Laurent presentations are additive in short
exact sequences when the action preserves the valuation and the middle term is presented by
a nonzero operator. -/
theorem newtonSlopeMultiplicity_eq_add_of_exact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M' M M'' : Type*} [AddCommGroup M'] [Module D M']
    [AddCommGroup M] [Module D M] [AddCommGroup M''] [Module D M'']
    {i : M' →ₗ[D] M} {p : M →ₗ[D] M''}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    {P' P P'' : D} (hP : P ≠ 0)
    (e' : (D ⧸ Ideal.span {P'}) ≃ₗ[D] M')
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] M)
    (e'' : (D ⧸ Ideal.span {P''}) ≃ₗ[D] M'') (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ =
      P'.newtonSlopeMultiplicity v σ + P''.newtonSlopeMultiplicity v σ := by
  obtain ⟨R, Q, hR, hQ, hPRQ, ⟨ψ'⟩, ⟨ψ''⟩⟩ :=
    IsPrincipalIdealRing.exists_factor_presentations_of_exact hi hp hex hP e
  rw [hPRQ, newtonSlopeMultiplicity_mul hv hR hQ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv (ψ'.trans e'.symm) σ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv (ψ''.trans e''.symm) σ]

end PresentationIndependence

end SkewMonoidAlgebra

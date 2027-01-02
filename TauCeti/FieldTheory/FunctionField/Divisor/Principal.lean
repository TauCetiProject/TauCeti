/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
-- Proof-only: an intermediate field algebraic over an algebraically closed base is trivial.
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Principal divisors of an algebraic function field

The **principal divisor** of a nonzero function `z` of an algebraic function field `F / k` is the
finite formal sum

`div z = ∑_P ord_P z · P`

of its zeros and poles, weighted by their orders.  It is a finite sum because a function of an
algebraic function field has only finitely many zeros and poles
(`TauCeti.Place.finite_setOf_ord_ne_zero`), and it is additive in `z` because `ord_P` is.  This
file constructs it, splits it into its zero and pole divisors, and characterizes the functions
with trivial divisor as the constants.  It is Stichtenoth, *Algebraic Function Fields and
Codes*, 2nd ed., Definition 1.4.2.  Its consequences for Riemann–Roch spaces are
`TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal`.

The formal side is not rebuilt: the group `Divisor k F` and its degree are
`TauCeti.FieldTheory.FunctionField.Divisor.Basic`, and the passage from a family of order
functions to principal divisors, the subgroup they form, and linear equivalence is the
existing `TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem` API.  What is new here is the
order system of the places of a function field, and the function-field statements that need
the places themselves.

## Main definitions

* `TauCeti.Place.orderSystem`: the places of `F / k` with their order functions, as an
  `OrderSystem` on `Additive Fˣ`.  Its finiteness condition is Stichtenoth, Corollary 1.3.4.
* `TauCeti.Divisor.principal` and `TauCeti.Divisor.principalHom`: `div z` for `z : Fˣ`, and its
  packaging as a group homomorphism `Additive Fˣ →+ Divisor k F` (Definition 1.4.2).
* `TauCeti.Divisor.unitsAlgebraicClosureEquivKer`: the kernel of the divisor map as the nonzero
  constants.
* `TauCeti.Divisor.zeros` and `TauCeti.Divisor.poles`: the zero divisor `(z)₀ = (div z)⁺` and
  the pole divisor `(z)_∞ = (div z)⁻` (Definition 1.4.2).

## Main results

* `TauCeti.Divisor.degree_principal_eq_finsum`: `deg(div z) = Σ_P ord_P(z) deg(P)`, the sum over
  all places, of which only finitely many contribute.
* `TauCeti.Divisor.zeros_sub_poles`: `div z = (z)₀ - (z)_∞`, with both parts effective.
* `TauCeti.Divisor.poles_pow`: `(zⁿ)_∞ = n (z)_∞`.
* `TauCeti.Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg`: a function with a single pole,
  of order `n` at `P`, has pole divisor `nP`.
* `TauCeti.Divisor.principal_eq_zero_iff_mem_algebraicClosure`: `div z = 0` exactly when `z` is
  a constant, and `TauCeti.Divisor.principal_eq_zero_iff`: over an exact constant field, exactly
  when `z ∈ kˣ`.
* `TauCeti.Divisor.natCard_ker_principalHom`: the functions with trivial divisor are one fewer
  than the elements of the full constant field.
* `TauCeti.Divisor.exists_units_algebraMap_mul_of_principal_eq`: over an exact constant field,
  two functions with the same divisor differ by a constant, and
  `TauCeti.Divisor.exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed`: likewise over an
  algebraically closed one.
* `TauCeti.Divisor.linearlyEquivalent_iff`: two divisors are linearly equivalent exactly when
  their difference is the divisor of a function (Definition 1.4.3).
* `TauCeti.Divisor.mem_principalSubgroup_iff` and
  `TauCeti.Divisor.divisorClass_eq_zero_iff`: the principal-subgroup and trivial-class predicates
  in terms of the divisor of a function.

## Implementation notes

`div` is defined on `Fˣ`, not on `F` with a nonzero hypothesis, so its multiplicativity is packaged
as the group homomorphism `Additive Fˣ →+ Divisor k F`.  For a nonzero `f : F` the divisor is
`div (Units.mk0 f hf)`, and `TauCeti.Divisor.coeff_principal` reads its coefficients back as orders
of the underlying function.

The function-field hypothesis `IsFunctionField k F` is an explicit argument rather than a
typeclass, following the rest of this directory; it is what makes the support finite, so it
cannot be avoided in the definition.  Since it is a `Prop`, two spellings of it give the same
divisor.

The degree of a principal divisor is **not** computed here: `deg (div z) = 0` is the product
formula (Stichtenoth, Theorem 1.4.11), which needs `deg (z)₀ = [F : k(z)]` and is separate work.
Everything in this file is independent of it.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.4.

## Provenance

`exists_units_algebraMap_mul_of_principal_eq` corresponds to `const_of_projectiveDivisorOf_eq_zero`
in AINTLIB's `HasseWeil/HasseBound/WeilPairing/Constancy.lean`, which states it for plane curves.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place

/-- **The places of an algebraic function field, as an order system.**  The points are the
places, the group is `Additive Fˣ`, and the order at a place is `ord_P`.  The finiteness
condition is Stichtenoth, Corollary 1.3.4: a function has finitely many zeros and poles. -/
noncomputable def orderSystem (hF : IsFunctionField k F) :
    WeilDivisor.OrderSystem (Place k F) (Additive Fˣ) where
  ord P := P.ordAddMonoidHom
  finite_support z := by
    refine (finite_setOf_ord_ne_zero hF ((Additive.toMul z : Fˣ) : F)).subset fun P hP => ?_
    -- `ordAddMonoidHom` lives in `Place/Basic.lean` with an unexposed body, so this goes through
    -- its application lemma rather than through definitional unfolding.
    have hz : P.ordAddMonoidHom z = P.ord ((Additive.toMul z : Fˣ) : F) := by
      simpa using ordAddMonoidHom_apply P (Additive.toMul z)
    simpa only [Function.mem_support, Set.mem_ofPred_eq, hz] using hP

@[simp]
theorem orderSystem_ord (hF : IsFunctionField k F) (P : Place k F) (z : Fˣ) :
    (orderSystem hF).ord P (Additive.ofMul z) = P.ord (z : F) := by
  rw [orderSystem, ordAddMonoidHom_apply]

end Place

namespace Divisor

/-! ### The principal divisor -/

/-- **The principal-divisor homomorphism** `div : Fˣ →+ Divisor k F` of an algebraic function
field, in its additivized form (Stichtenoth, Definition 1.4.2). -/
noncomputable def principalHom (hF : IsFunctionField k F) :
    Additive Fˣ →+ Divisor k F :=
  (Place.orderSystem hF).principalDivisor

/-- **The principal divisor** `div z = ∑_P ord_P z · P` of a nonzero function (Stichtenoth,
Definition 1.4.2). -/
noncomputable def principal (hF : IsFunctionField k F) (z : Fˣ) : Divisor k F :=
  principalHom hF (Additive.ofMul z)

@[simp]
theorem principalHom_ofMul (hF : IsFunctionField k F) (z : Fˣ) :
    principalHom hF (Additive.ofMul z) = principal hF z := by
  rw [principal]

theorem principalHom_apply (hF : IsFunctionField k F) (z : Additive Fˣ) :
    principalHom hF z = principal hF (Additive.toMul z) := by
  rw [← principalHom_ofMul, ofMul_toMul]

/-- The coefficient of a place in `div z` is the order of `z` there. -/
@[simp]
theorem coeff_principal (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (principal hF z).coeff P = P.ord (z : F) := by
  rw [principal, principalHom, WeilDivisor.OrderSystem.coeff_principalDivisor,
    Place.orderSystem_ord]

theorem mem_support_principal_iff (hF : IsFunctionField k F) {z : Fˣ} {P : Place k F} :
    P ∈ (principal hF z).support ↔ P.ord (z : F) ≠ 0 := by
  rw [WeilDivisor.mem_support_iff, coeff_principal]

/-- The degree of `div z` is `Σ_P ord_P(z) deg(P)`, the sum over all places `P`, of which only the
finitely many in the support of `div z` contribute. -/
theorem degree_principal_eq_finsum (hF : IsFunctionField k F) (z : Fˣ) :
    degree (principal hF z) = ∑ᶠ P : Place k F, P.ord (z : F) * P.degree := by
  simp only [degree_eq_finsum, coeff_principal]

@[simp]
theorem principal_one (hF : IsFunctionField k F) : principal hF (1 : Fˣ) = 0 :=
  map_zero (principalHom hF)

theorem principal_mul (hF : IsFunctionField k F) (y z : Fˣ) :
    principal hF (y * z) = principal hF y + principal hF z :=
  map_add (principalHom hF) (Additive.ofMul y) (Additive.ofMul z)

@[simp]
theorem principal_inv (hF : IsFunctionField k F) (z : Fˣ) :
    principal hF z⁻¹ = -principal hF z :=
  map_neg (principalHom hF) (Additive.ofMul z)

theorem principal_div (hF : IsFunctionField k F) (y z : Fˣ) :
    principal hF (y / z) = principal hF y - principal hF z :=
  map_sub (principalHom hF) (Additive.ofMul y) (Additive.ofMul z)

/-- A function and its negative have the same divisor. -/
@[simp]
theorem principal_neg (hF : IsFunctionField k F) (z : Fˣ) :
    principal hF (-z) = principal hF z :=
  WeilDivisor.ext fun P => by
    rw [coeff_principal, coeff_principal, Units.val_neg, P.ord_neg]

theorem principal_zpow (hF : IsFunctionField k F) (z : Fˣ) (n : ℤ) :
    principal hF (z ^ n) = n • principal hF z := by
  rw [principal, ofMul_zpow, map_zsmul, principalHom_ofMul]

/-- The principal-divisor homomorphism of the order system of the places of `F / k` is
`TauCeti.Divisor.principalHom`. -/
theorem orderSystem_principalDivisor (hF : IsFunctionField k F) :
    (Place.orderSystem hF).principalDivisor = principalHom hF := by
  rw [principalHom]

/-- The principal divisor of a function is the principal divisor of the order system of the
places of `F / k`. -/
theorem principalDivisor_eq (hF : IsFunctionField k F) (z : Additive Fˣ) :
    (Place.orderSystem hF).principalDivisor z = principal hF (Additive.toMul z) := by
  rw [principal, principalHom, ofMul_toMul]

/-- A divisor belongs to the principal subgroup exactly when it is the divisor of a nonzero
function. -/
theorem mem_principalSubgroup_iff (hF : IsFunctionField k F) {D : Divisor k F} :
    D ∈ (Place.orderSystem hF).principalSubgroup ↔ ∃ z : Fˣ, principal hF z = D := by
  rw [WeilDivisor.OrderSystem.mem_principalSubgroup]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨Additive.toMul z, by rwa [← principalDivisor_eq]⟩
  · rintro ⟨z, hz⟩
    exact ⟨Additive.ofMul z, by rwa [principalDivisor_eq, toMul_ofMul]⟩

/-- A divisor has trivial divisor class exactly when it is the divisor of a nonzero function. -/
theorem divisorClass_eq_zero_iff (hF : IsFunctionField k F) {D : Divisor k F} :
    (Place.orderSystem hF).divisorClass D = 0 ↔ ∃ z : Fˣ, principal hF z = D := by
  rw [WeilDivisor.OrderSystem.divisorClass_eq_zero_iff, mem_principalSubgroup_iff hF]

/-- **Linear equivalence, in terms of functions**: two divisors are linearly equivalent exactly
when their difference is the divisor of a function.  This is the multiplicative reading of
`TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.LinearlyEquivalent` for the order system of
places (Stichtenoth, Definition 1.4.3). -/
theorem linearlyEquivalent_iff (hF : IsFunctionField k F) {A B : Divisor k F} :
    (Place.orderSystem hF).LinearlyEquivalent A B ↔ ∃ z : Fˣ, principal hF z = A - B := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff, mem_principalSubgroup_iff hF]

/-- The divisor of a function algebraic over the constants is trivial: such a function has
neither zeros nor poles. -/
theorem principal_eq_zero_of_isAlgebraic (hF : IsFunctionField k F) {z : Fˣ}
    (hz : IsAlgebraic k (z : F)) : principal hF z = 0 :=
  WeilDivisor.ext fun P => by
    rw [coeff_principal, P.ord_eq_zero_of_isAlgebraic hz, WeilDivisor.coeff_zero]

/-- **A function has trivial divisor exactly when it is a constant.**  One direction is that
constants are units at every place; the other is that a function lying in every valuation ring
is algebraic over `k` (`TauCeti.Place.mem_algebraicClosure_iff_forall_mem_integers`). -/
theorem principal_eq_zero_iff_mem_algebraicClosure (hF : IsFunctionField k F) (z : Fˣ) :
    principal hF z = 0 ↔ (z : F) ∈ algebraicClosure k F := by
  refine ⟨fun h => ?_, fun h => principal_eq_zero_of_isAlgebraic hF (mem_algebraicClosure_iff.mp h)⟩
  rw [Place.mem_algebraicClosure_iff_forall_mem_integers hF]
  intro P
  have hP : (principal hF z).coeff P = 0 := by rw [h, WeilDivisor.coeff_zero]
  rw [coeff_principal] at hP
  exact P.mem_integers_iff_ord_nonneg.mpr hP.ge

/-- **The functions with trivial divisor are the nonzero constants**: the kernel of
`div : Fˣ → Div(F)` has one element fewer than the full constant field of `F`. -/
theorem natCard_ker_principalHom (hF : IsFunctionField k F) :
    Nat.card (principalHom hF).ker = Nat.card (algebraicClosure k F) - 1 := by
  rw [← Nat.card_units]
  exact Nat.card_congr
    { toFun z := Units.mk0 ⟨((Additive.toMul (z : Additive Fˣ) : Fˣ) : F),
          (principal_eq_zero_iff_mem_algebraicClosure hF _).mp <| by
            rw [← principalHom_apply]
            exact z.property⟩
        (Units.ne_zero _ ∘ congrArg Subtype.val)
      invFun u := ⟨Additive.ofMul (Units.map (algebraMap (algebraicClosure k F) F : _ →* F) u), by
          rw [AddMonoidHom.mem_ker, principalHom_ofMul,
            principal_eq_zero_iff_mem_algebraicClosure]
          exact (u : algebraicClosure k F).property⟩
      left_inv z := by ext; simp
      right_inv u := by ext; simp }

/-- **The kernel of the divisor map consists of the nonzero constants**, that is, the nonzero
elements of the algebraic closure of `k` in `F`. -/
noncomputable def unitsAlgebraicClosureEquivKer (hF : IsFunctionField k F) :
    Additive (algebraicClosure k F)ˣ ≃+ (principalHom hF).ker :=
  .ofBijective ((Units.map (algebraMap (algebraicClosure k F) F).toMonoidHom).toAdditive.codRestrict
      (principalHom hF).ker fun c ↦ by
        rw [AddMonoidHom.mem_ker, principalHom_apply, principal_eq_zero_iff_mem_algebraicClosure]
        exact c.toMul.val.property)
    ⟨(AddMonoidHom.injective_codRestrict _ _ _).mpr
        (Units.map_injective (algebraMap (algebraicClosure k F) F).injective), fun ⟨z, hz⟩ ↦ by
      rw [AddMonoidHom.mem_ker, principalHom_apply,
        principal_eq_zero_iff_mem_algebraicClosure] at hz
      exact ⟨.ofMul (Units.mk0 ⟨z.toMul, hz⟩ (Subtype.coe_ne_coe.mp z.toMul.ne_zero)),
        Subtype.ext (Units.ext rfl)⟩⟩

/-- The element of the kernel given by a nonzero constant `c` is `c`, as a function. -/
@[simp]
theorem coe_unitsAlgebraicClosureEquivKer_apply (hF : IsFunctionField k F)
    (c : Additive (algebraicClosure k F)ˣ) :
    (((unitsAlgebraicClosureEquivKer hF c : Additive Fˣ).toMul : Fˣ) : F) = c.toMul.val := (rfl)

/-- **Stichtenoth, Definition 1.4.2**, over an exact constant field: `div z = 0` exactly when
`z ∈ kˣ`.  This is where exactness of the constant field enters — over `ℝ ⊆ ℂ(x)` the function
`i` has trivial divisor without being a constant of `ℝ`. -/
theorem principal_eq_zero_iff (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (z : Fˣ) : principal hF z = 0 ↔ ∃ c : k, algebraMap k F c = (z : F) := by
  rw [principal_eq_zero_iff_mem_algebraicClosure hF,
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hex]
  simp [IntermediateField.mem_bot]

/-! ### The zero divisor and the pole divisor -/

/-- **The zero divisor** `(z)₀ = (div z)⁺` of a nonzero function (Stichtenoth,
Definition 1.4.2): its zeros, with multiplicities. -/
noncomputable def zeros (hF : IsFunctionField k F) (z : Fˣ) : Divisor k F :=
  (principal hF z)⁺

/-- **The pole divisor** `(z)_∞ = (div z)⁻` of a nonzero function (Stichtenoth,
Definition 1.4.2): its poles, with multiplicities. -/
noncomputable def poles (hF : IsFunctionField k F) (z : Fˣ) : Divisor k F :=
  (principal hF z)⁻

@[simp]
theorem coeff_zeros (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (zeros hF z).coeff P = P.ord (z : F) ⊔ 0 := by
  rw [zeros, WeilDivisor.coeff_posPart, coeff_principal]

@[simp]
theorem coeff_poles (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (poles hF z).coeff P = -P.ord (z : F) ⊔ 0 := by
  rw [poles, WeilDivisor.coeff_negPart, coeff_principal]

/-- A function algebraic over the constants has no poles. -/
theorem poles_eq_zero_of_isAlgebraic (hF : IsFunctionField k F) {z : Fˣ}
    (hz : IsAlgebraic k (z : F)) : poles hF z = 0 := by
  rw [poles, principal_eq_zero_of_isAlgebraic hF hz, negPart_zero]

/-- A function with a pole is transcendental over the base field. -/
theorem transcendental_of_poles_ne_zero (hF : IsFunctionField k F) {z : Fˣ}
    (h : poles hF z ≠ 0) : Transcendental k (z : F) :=
  fun hz ↦ h (poles_eq_zero_of_isAlgebraic hF hz)

/-- A function whose pole divisor has positive degree is transcendental over the base field. -/
theorem transcendental_of_degree_poles_pos (hF : IsFunctionField k F) {z : Fˣ}
    (h : 0 < degree (poles hF z)) : Transcendental k (z : F) :=
  transcendental_of_poles_ne_zero hF fun h0 ↦ by simp [h0] at h

/-- A place lies in the support of the zero divisor exactly when it is a zero of `z`. -/
theorem mem_support_zeros_iff (hF : IsFunctionField k F) {z : Fˣ} {P : Place k F} :
    P ∈ (zeros hF z).support ↔ 0 < P.ord (z : F) := by
  rw [WeilDivisor.mem_support_iff, coeff_zeros]
  omega

/-- A place lies in the support of the pole divisor exactly when it is a pole of `z`. -/
theorem mem_support_poles_iff (hF : IsFunctionField k F) {z : Fˣ} {P : Place k F} :
    P ∈ (poles hF z).support ↔ P.ord (z : F) < 0 := by
  rw [WeilDivisor.mem_support_iff, coeff_poles]
  omega

/-- A place is outside the support of the pole divisor of `z` exactly when `z` is regular
there. -/
theorem coeff_poles_eq_zero_iff (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (poles hF z).coeff P = 0 ↔ (z : F) ∈ P.integers := by
  rw [coeff_poles, P.mem_integers_iff_ord_nonneg]
  omega

/-- The function `z` has valuation `exp ((z)_∞(P))` at `P`, the largest pole order that its pole
divisor allows, exactly when `z⁻¹` is regular at `P`. -/
theorem valuation_eq_exp_coeff_poles_iff (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    P.valuation (z : F) = WithZero.exp ((poles hF z).coeff P) ↔ (z : F)⁻¹ ∈ P.integers := by
  rw [← neg_neg ((poles hF z).coeff P), ← P.ord_eq_iff_valuation_eq_exp_neg z.ne_zero,
    coeff_poles, P.mem_integers_iff_ord_nonneg, P.ord_inv]
  omega

@[simp]
theorem zeros_nonneg (hF : IsFunctionField k F) (z : Fˣ) : 0 ≤ zeros hF z :=
  posPart_nonneg _

@[simp]
theorem poles_nonneg (hF : IsFunctionField k F) (z : Fˣ) : 0 ≤ poles hF z :=
  negPart_nonneg _

/-- **The divisor of a function splits into its zeros and its poles**: `div z = (z)₀ - (z)_∞`. -/
theorem zeros_sub_poles (hF : IsFunctionField k F) (z : Fˣ) :
    zeros hF z - poles hF z = principal hF z :=
  posPart_sub_negPart (principal hF z)

/-- The pole divisor of a power of a function is the multiple of its pole divisor:
`(zⁿ)_∞ = n (z)_∞`. -/
@[simp]
theorem poles_pow (hF : IsFunctionField k F) (z : Fˣ) (n : ℕ) :
    poles hF (z ^ n) = n • poles hF z :=
  WeilDivisor.ext fun P => by
    rw [coeff_poles, WeilDivisor.coeff_nsmul, coeff_poles, Units.val_pow_eq_pow_val, P.ord_pow]
    rcases le_total 0 (P.ord (z : F)) with h | h
    · rw [max_eq_right (by nlinarith), max_eq_right (by omega), mul_zero]
    · rw [max_eq_left (by nlinarith), max_eq_left (by omega), mul_neg]

/-- The poles of a function are the zeros of its inverse. -/
theorem poles_eq_zeros_inv (hF : IsFunctionField k F) (z : Fˣ) :
    poles hF z = zeros hF z⁻¹ :=
  WeilDivisor.ext fun P => by rw [coeff_poles, coeff_zeros, Units.val_inv_eq_inv_val, P.ord_inv]

/-- **The pole divisor of a function with a single pole**: a function of order `-n` at `P`,
with `n : ℕ`, that is regular at every other place has pole divisor `nP`. -/
theorem poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (hF : IsFunctionField k F) {z : Fˣ}
    {P : Place k F} {n : ℕ} (hP : P.ord (z : F) = -(n : ℤ))
    (hQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord (z : F)) :
    poles hF z = (n : ℤ) • WeilDivisor.ofPoint P := by
  ext Q
  rcases eq_or_ne Q P with rfl | hQP
  · rw [coeff_poles, hP, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
    omega
  · rw [coeff_poles, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero]
    have := hQ Q hQP
    omega

/-- **Two functions with the same divisor differ by a constant of the base field**, over an exact
constant field. -/
theorem exists_units_algebraMap_mul_of_principal_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {y z : Fˣ}
    (h : principal hF y = principal hF z) :
    ∃ c : kˣ, (y : F) = algebraMap k F c * z := by
  have hdiv : principal hF (y / z) = 0 := by rw [principal_div, h, sub_self]
  obtain ⟨c₀, hc₀⟩ := (principal_eq_zero_iff hF hex (y / z)).1 hdiv
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    exact (Units.ne_zero (y / z)) (by rw [← hc₀, map_zero])
  refine ⟨Units.mk0 c₀ hc₀0, ?_⟩
  rw [Units.val_mk0, hc₀, Units.val_div_eq_div_val, div_mul_cancel₀]
  exact Units.ne_zero z

/-- **Two functions with the same divisor differ by a constant**, over an algebraically closed
constant field — which is exact, every element of `F` algebraic over `k` lying in `k`. This is the
form the divisor construction of the Weil pairing works under. -/
theorem exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed [IsAlgClosed k]
    (hF : IsFunctionField k F) {y z : Fˣ} (h : principal hF y = principal hF z) :
    ∃ c : kˣ, (y : F) = algebraMap k F c * z :=
  exists_units_algebraMap_mul_of_principal_eq hF
    (algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.1
      (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F))) h

/-- Zeros and poles never meet: no place is both. -/
theorem support_zeros_disjoint_poles (hF : IsFunctionField k F) (z : Fˣ) :
    Disjoint (zeros hF z).support (poles hF z).support :=
  WeilDivisor.support_posPart_disjoint_negPart _

end Divisor

end TauCeti

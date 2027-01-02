/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Fixed
public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.Perfect.Action
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Perfect.Basic

/-!
# Perfect fraction fields and residue fields, simple roots and imperfect fields

The fraction field of a perfect ring is perfect: `a / b = (a ^ (1 / p) / b ^ (1 / p)) ^ p`.
The same holds for its residue fields at prime ideals, and for the relative algebraic closure
of any subfield in a perfect field, since it is integrally closed there.

Over a perfect field irreducible polynomials are separable, so their roots in any domain over the
field are simple.

A field `k` of exponential characteristic `p` that is not perfect has prime characteristic `p`
and an element `t` that is not a `p`-th power. Such a witness supplies irreducible, purely
inseparable polynomials over imperfect fields: `T ^ p - t` is irreducible over `k`
(Mathlib's `irreducible_X_pow_sub_C_of_prime`), but it is the `p`-th power `(T - θ) ^ p` over a
field containing a `p`-th root `θ` of `t`. This is how counterexamples that need imperfectness are
built.

An imperfect field even has infinitely many classes of units modulo `p`-th powers: if `t` is not a
`p`-th power, the units `t + c ^ p` lie in pairwise distinct classes, as `1, t` are linearly
independent over the subfield of `p`-th powers. A field of exponential characteristic `p` whose
units have finitely many classes modulo `p`-th powers is therefore perfect. This is how
perfectness of residue fields is deduced from finiteness of power classes.

* `IsFractionRing.perfectRing`: the fraction field of a perfect ring is perfect.
* `Ideal.perfectRing_residueField`: the residue field of a perfect ring at a prime ideal is perfect.
* `TauCeti.FixedPoints.perfectField_subfield`: the fixed subfield of an action on a perfect field is
  perfect.
* `algebraicClosure.perfectField`: the relative algebraic closure of a subfield in a perfect field
  is perfect.
* `Irreducible.nodup_aroots`: an irreducible polynomial over a perfect field has no repeated roots.
* `Polynomial.derivative_eq_zero_iff_exists_pow_eq`: over a perfect ring of prime characteristic
  `p`, the polynomials with zero derivative are the `p`-th powers.
  `Polynomial.map_frobeniusEquiv_symm_contract_pow` gives the root by its coefficients.
* `TauCeti.prime_and_exists_forall_pow_ne_of_not_perfectField`: `p` is prime and some `t : k` is
  not a `p`-th power.
* `TauCeti.perfectField_of_finite_quotient_range_powMonoidHom`: a field of exponential
  characteristic `p` with finitely many classes of units modulo `p`-th powers is perfect.
-/

public section

open Polynomial

/-- **The fraction field of a perfect ring is perfect**: every `a / b` is the `p`-th power of
`a ^ (1 / p) / b ^ (1 / p)`. -/
theorem IsFractionRing.perfectRing (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : ℕ) [ExpChar R p] [PerfectRing R p] : PerfectRing K p :=
  have := expChar_of_injective_algebraMap (IsFractionRing.injective R K) p
  PerfectRing.ofSurjective _ p fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    refine ⟨algebraMap R K ((frobeniusEquiv R p).symm a) /
      algebraMap R K ((frobeniusEquiv R p).symm b), ?_⟩
    simp only [frobenius_def, div_pow, ← map_pow (algebraMap R K), frobeniusEquiv_symm_pow_p]

/-- The residue field of a perfect ring of exponential characteristic `p` at a prime ideal is
perfect. -/
instance Ideal.perfectRing_residueField {R : Type*} [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] (p : ℕ)
    [hp : ExpChar R p] [PerfectRing R p] : PerfectRing 𝔭.ResidueField p := by
  cases hp with
  | zero => exact PerfectRing.one _
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (R ⧸ 𝔭) p := TauCeti.charP_of_ringHom_of_prime (Ideal.Quotient.mk 𝔭) p
    have : PerfectRing (R ⧸ 𝔭) p := (inferInstance : 𝔭.IsPrime).isRadical.perfectRing_quotient p
    exact IsFractionRing.perfectRing (R ⧸ 𝔭) p

/-- **The fixed subfield of an action by ring endomorphisms on a perfect field is perfect.** -/
instance TauCeti.FixedPoints.perfectField_subfield {G F : Type*} [Monoid G] [Field F]
    [MulSemiringAction G F] [PerfectField F] : PerfectField (FixedPoints.subfield G F) := by
  obtain ⟨p, _⟩ := ExpChar.exists F
  have : PerfectRing F p := PerfectField.toPerfectRing p
  have h : (FixedPoints.subfield G F).toSubring = FixedPoints.subring F G :=
    SetLike.ext fun _ ↦ Iff.rfl
  have : PerfectRing (FixedPoints.subfield G F) p :=
    (RingEquiv.subringCongr h.symm).toMulEquiv.perfectRing p
  exact PerfectRing.toPerfectField _ p

/-- The relative algebraic closure `algebraicClosure F E` of `F` in a field `E` that is perfect
for `p` is perfect for `p`, being integrally closed in `E`. -/
instance algebraicClosure.perfectRing (F E : Type*) [Field F] [Field E] [Algebra F E] (p : ℕ)
    [PerfectRing E p] : PerfectRing (algebraicClosure F E) p :=
  have : IsIntegrallyClosedIn (algebraicClosure F E) E := .of_isIntegralClosure F
  IsIntegrallyClosedIn.perfectRing (algebraicClosure F E) E p

/-- The relative algebraic closure `algebraicClosure F E` of `F` in a perfect field `E` is
perfect. -/
instance algebraicClosure.perfectField (F E : Type*) [Field F] [Field E] [Algebra F E]
    [PerfectField E] : PerfectField (algebraicClosure F E) :=
  PerfectRing.toPerfectField _ (ringExpChar E)

/-- An irreducible polynomial over a perfect field has no repeated roots in any domain over that
field. -/
theorem Irreducible.nodup_aroots {F : Type*} [Field F] [PerfectField F] {P : F[X]}
    (hP : Irreducible P) (L : Type*) [CommRing L] [IsDomain L] [Algebra F L] :
    (P.aroots L).Nodup :=
  nodup_roots (PerfectField.separable_of_irreducible hP).map

namespace Polynomial

variable {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]
  {f : R[X]}

/-- Over a perfect ring of prime characteristic `p`, the derivative of a polynomial vanishes
exactly when the polynomial is a `p`-th power. -/
theorem derivative_eq_zero_iff_exists_pow_eq : derivative f = 0 ↔ ∃ h : R[X], h ^ p = f := by
  refine ⟨fun hf ↦ exists_pow_eq_of_derivative_eq_zero p hf fun n ↦
    ⟨(frobeniusEquiv R p).symm (f.coeff n), frobeniusEquiv_symm_pow_p ..⟩, ?_⟩
  rintro ⟨h, rfl⟩
  simp [derivative_pow]

/-- Over a perfect ring of prime characteristic `p`, a polynomial `f` with zero derivative is the
`p`-th power of the polynomial whose `i`-th coefficient is the `p`-th root of the coefficient of
`f` of index `i * p`. -/
theorem map_frobeniusEquiv_symm_contract_pow (hf : derivative f = 0) :
    ((contract p f).map ((frobeniusEquiv R p).symm : R →+* R)) ^ p = f := by
  obtain ⟨h, rfl⟩ := (derivative_eq_zero_iff_exists_pow_eq p).mp hf
  rw [← polynomial_expand_eq, ← map_frobenius_expand, map_expand,
    contract_expand (hp := (Fact.out : p.Prime).ne_zero)]

end Polynomial

namespace TauCeti

/-- An imperfect field `k` of exponential characteristic `p` has prime characteristic `p` and an
element `t` that is not a `p`-th power. -/
theorem prime_and_exists_forall_pow_ne_of_not_perfectField {k : Type*} [Field k] (p : ℕ)
    [ExpChar k p] (hk : ¬PerfectField k) : p.Prime ∧ ∃ t : k, ∀ b : k, b ^ p ≠ t := by
  -- Since `k` is not perfect, its Frobenius map is not surjective.
  obtain ⟨t, ht⟩ : ∃ t : k, ∀ b : k, b ^ p ≠ t := by
    by_contra! h
    have : PerfectRing k p := .ofSurjective k p fun t ↦ by simpa [frobenius_def] using h t
    exact hk (PerfectRing.toPerfectField k p)
  -- The exponential characteristic is then not `1`, so it is prime.
  exact ⟨(expChar_is_prime_or_one k p).resolve_right fun h ↦ ht t (by simp [h]), t, ht⟩

/-- A field of exponential characteristic `p` whose units have finitely many classes modulo `p`-th
powers is perfect. -/
theorem perfectField_of_finite_quotient_range_powMonoidHom {k : Type*} [Field k] (p : ℕ)
    [ExpChar k p] (h : Finite (kˣ ⧸ (powMonoidHom p : kˣ →* kˣ).range)) : PerfectField k := by
  by_contra hk
  obtain ⟨-, a, ha⟩ := prime_and_exists_forall_pow_ne_of_not_perfectField p hk
  -- No `a + c ^ p` vanishes, as `-c ^ p = (-c) ^ p`.
  have hne (c : k) : a + c ^ p ≠ 0 := fun h0 ↦
    ha (-c) (by rw [neg_pow, neg_one_pow_expChar]; linear_combination -h0)
  -- The units `a + c ^ p` lie in pairwise distinct classes, so `k` is finite, hence perfect.
  have hinj : Function.Injective fun c : k ↦
      (Units.mk0 (a + c ^ p) (hne c) : kˣ ⧸ (powMonoidHom p : kˣ →* kˣ).range) := by
    intro c d hcd
    obtain ⟨z, hz'⟩ := powMonoidHom_range_mk_eq_mk_iff_exists_pow_mul.1 hcd
    rw [Units.val_mk0, Units.val_mk0] at hz'
    -- If `z ≠ 1`, then `a = ((d - z c) / (z - 1)) ^ p`.
    have hz1 : (z : k) = 1 := by
      by_contra hz1
      refine ha ((d - z * c) / (z - 1)) ?_
      have h1 : (z : k) ^ p - 1 ≠ 0 := sub_ne_zero.2 fun h1 ↦
        hz1 (frobenius_inj k p (by simpa [frobenius_def] using h1))
      rw [div_pow, sub_pow_expChar, sub_pow_expChar, one_pow, mul_pow, div_eq_iff h1]
      linear_combination -hz'
    rw [hz1, one_pow, one_mul, add_right_inj] at hz'
    exact frobenius_inj k p (by simpa [frobenius_def] using hz')
  have : Finite k := Finite.of_injective _ hinj
  exact hk inferInstance

end TauCeti

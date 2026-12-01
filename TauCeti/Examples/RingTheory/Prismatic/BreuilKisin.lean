/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.WittVector.Frobenius

/-!
# Checks for the Breuil–Kisin prism

The Breuil–Kisin prism is `(W(k)⟦u⟧, (E))` for an Eisenstein polynomial `E`, with Frobenius lift
`φ = σ ∘ (u ↦ u ^ p)` applying the Witt vector Frobenius `σ` to the coefficients (main's
`TauCeti.DeltaRing.IsFrobeniusLift.powerSeries`). For `k = 𝔽_p` and `E = u - p` over `ℤ_p`:

* `u` is not in the image of `φ` (for any coefficient ring and any `σ`), so the prism is not
  perfect;
* the ideal `(E)` of `ℤ_p⟦u⟧` is not `(p)`;
* `ℤ_p⟦u⟧ ⧸ (u - p) ≃ ℤ_p` via `u ↦ p`, from Mathlib's Weierstrass division
  (`Polynomial.IsDistinguishedAt.algEquivQuotient`) and `Polynomial.quotientSpanXSubCAlgEquiv`.
-/

public section

open Polynomial IsLocalRing
open scoped PowerSeries

namespace TauCeti.Examples.BreuilKisin

variable (p : ℕ) [hp : Fact p.Prime]

/-- **`u` is not a Frobenius image**: for every ring endomorphism `σ` of a nontrivial ring `A`,
the coefficient of `u` in `σ(f(u ^ p))` vanishes, so `u` is not in the image of
`f ↦ σ(f(u ^ p))`. -/
theorem X_notMem_range_map_comp_expand {A : Type*} [CommRing A] [Nontrivial A] (σ : A →+* A) :
    PowerSeries.X ∉ Set.range
      ((PowerSeries.map σ).comp
        (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧).toRingHom) := by
  rintro ⟨f, hf⟩
  have h := congrArg (PowerSeries.coeff 1) hf
  rw [RingHom.comp_apply, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    PowerSeries.coeff_expand_of_not_dvd _ _ _ (Nat.Prime.not_dvd_one hp.out), map_zero,
    PowerSeries.coeff_one_X] at h
  exact zero_ne_one h

/-- The Breuil–Kisin Frobenius of `W(k)⟦u⟧` does not have `u` in its image. -/
example (k : Type*) [CommRing k] [Nontrivial k] [CharP k p] :
    PowerSeries.X ∉ Set.range ((PowerSeries.map (WittVector.frobenius (p := p) (R := k))).comp
      (PowerSeries.expand p hp.out.ne_zero : (WittVector p k)⟦X⟧ →ₐ[_] _).toRingHom) :=
  X_notMem_range_map_comp_expand p _

/-- The Eisenstein polynomial `E = u - p` over `ℤ_p`. -/
noncomputable abbrev E : ℤ_[p][X] := X - C (p : ℤ_[p])

/-- `u - p` is distinguished at the maximal ideal `(p)` of `ℤ_p`. -/
theorem isDistinguishedAt_E : (E p).IsDistinguishedAt (maximalIdeal ℤ_[p]) where
  mem {n} hn := by
    rw [natDegree_X_sub_C, Nat.lt_one_iff] at hn
    subst hn
    rw [PadicInt.maximalIdeal_eq_span_p]
    simp [E]
  monic := monic_X_sub_C _

/-- **`ℤ_p⟦u⟧ ⧸ (u - p) ≃ ℤ_p`** via `u ↦ p`. -/
noncomputable def quotientEquiv :
    (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((E p : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) ≃ₐ[ℤ_[p]] ℤ_[p] :=
  (isDistinguishedAt_E p).algEquivQuotient.symm.trans (quotientSpanXSubCAlgEquiv (p : ℤ_[p]))

/-- The isomorphism `ℤ_p⟦u⟧ ⧸ (u - p) ≃ ℤ_p` sends `u` to `p`. -/
theorem quotientEquiv_mk_X : quotientEquiv p (Ideal.Quotient.mk _ PowerSeries.X) = p := by
  have h : Ideal.Quotient.mk (Ideal.span {((E p : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) PowerSeries.X =
      (isDistinguishedAt_E p).algEquivQuotient (Ideal.Quotient.mk _ X) := by
    simp
  rw [quotientEquiv, AlgEquiv.trans_apply, h, AlgEquiv.symm_apply_apply,
    quotientSpanXSubCAlgEquiv_mk, eval_X]

/-- **`(u - p) ≠ (p)`** in `ℤ_p⟦u⟧`: the coefficient `1` of `u` in `u - p` is not divisible
by `p`. -/
theorem span_E_ne_span_p :
    Ideal.span {((E p : ℤ_[p][X]) : ℤ_[p]⟦X⟧)} ≠ Ideal.span {(p : ℤ_[p]⟦X⟧)} := by
  intro h
  have hmem : ((E p : ℤ_[p][X]) : ℤ_[p]⟦X⟧) ∈ Ideal.span {(p : ℤ_[p]⟦X⟧)} :=
    h ▸ Ideal.mem_span_singleton_self _
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have h1 := congrArg (PowerSeries.coeff 1) hg
  rw [← map_natCast (PowerSeries.C (R := ℤ_[p])), PowerSeries.coeff_C_mul] at h1
  simp only [E, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_sub,
    PowerSeries.coeff_one_X, PowerSeries.coeff_C, one_ne_zero, ite_false, sub_zero] at h1
  exact PadicInt.prime_p.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, h1.symm⟩)

end TauCeti.Examples.BreuilKisin

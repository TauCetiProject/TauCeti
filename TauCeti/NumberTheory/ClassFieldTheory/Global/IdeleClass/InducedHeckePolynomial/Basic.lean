/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius

/-!
# The Hecke polynomial of an induced character

Let `E/K` be an extension of number fields and `θ` a character of the idele class group of `E`. For
a finite place `v` of `K` this file defines the polynomial

`∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`,

where `u` runs over the places of `E` above `v`, `f(u ∣ v)` is the residue degree and `ϖ_u` is a
uniformizer at `u`. If `v` is unramified in `E` and `θ` is unramified above `v`, then this is the
characteristic polynomial of a Frobenius element at `v` on the representation of the Weil group of
`K` induced from `θ`, and for a Hecke character `θ` it is the polynomial whose roots are the Satake
parameters at `v` that the automorphic induction of `θ` to `GL_{[E : K]}` should have. The
definition only uses the values of `θ` at the classes of uniformizers, and it makes sense at every
place, but at the other places it has no such meaning.

## Main definitions

* `TauCeti.ClassFieldTheory.inducedHeckePolynomial K θ v`: the polynomial above.

## Main results

* `TauCeti.ClassFieldTheory.monic_inducedHeckePolynomial`: it is monic.
* `TauCeti.ClassFieldTheory.natDegree_inducedHeckePolynomial_eq_finrank_iff`: it has degree
  `[E : K]` exactly if `v` is unramified in `E`.

## References

* J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120, Chapter 3, §6, for automorphic induction.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Polynomial

namespace TauCeti.ClassFieldTheory

variable (K : Type*) {E : Type} [Field K] [Field E] [NumberField E] [Algebra K E]
  {A : Type*} [CommRing A] [TopologicalSpace A]

/-- **The Hecke polynomial at `v` of the induction of a character `θ` of `C_E`** to `K`: the product
of the polynomials `X ^ f(u ∣ v) - θ(ϖ_u)` over the places `u` of `E` above the finite place `v` of
`K`, where `f(u ∣ v)` is the residue degree and `ϖ_u` is a uniformizer at `u`, in the form of the
idele class `TauCeti.ClassFieldTheory.primeIdeleClass E u`. -/
def inducedHeckePolynomial (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) (v : HeightOneSpectrum (𝓞 K)) :
    A[X] :=
  ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
    (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : A))

variable {K} (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ)

/-- The definition of `TauCeti.ClassFieldTheory.inducedHeckePolynomial`. -/
theorem inducedHeckePolynomial_def (v : HeightOneSpectrum (𝓞 K)) :
    inducedHeckePolynomial K θ v =
      ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
        (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : A)) :=
  (rfl)

/-- The Hecke polynomial of an induced character is monic. -/
theorem monic_inducedHeckePolynomial (v : HeightOneSpectrum (𝓞 K)) :
    (inducedHeckePolynomial K θ v).Monic :=
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  finprod_induction Polynomial.Monic monic_one (fun _ _ ↦ .mul) fun _ ↦
    monic_X_pow_sub_C _ (Ideal.inertiaDeg_pos _ _).ne'

/-- **The degree of the Hecke polynomial of an induced character** at a place `v` is `[E : K]`
exactly if `v` is unramified in `E`. In general it is the sum of the residue degrees of the places
above `v`. -/
theorem natDegree_inducedHeckePolynomial_eq_finrank_iff [Nontrivial A]
    {v : HeightOneSpectrum (𝓞 K)} :
    (inducedHeckePolynomial K θ v).natDegree = Module.finrank K E ↔
      ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  have := Fintype.ofFinite {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal}
  have := v.isMaximal
  have hpos (u : HeightOneSpectrum (𝓞 E)) := Ideal.inertiaDeg_pos u.asIdeal (𝓞 K)
  rw [inducedHeckePolynomial, finprod_eq_prod_of_fintype, natDegree_prod_of_monic _ _ fun _ _ ↦
    monic_X_pow_sub_C _ (hpos _).ne', IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E,
    ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 E),
    ← (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 E) v).sum_comp]
  simp only [natDegree_X_pow_sub_C, HeightOneSpectrum.liesOverEquivPrimesOver_apply]
  rw [Finset.sum_eq_sum_iff_of_le fun u _ ↦
    Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)]
  simp [← Ideal.ramificationIdx_eq_one_iff (R := 𝓞 K), (hpos _).ne']

end TauCeti.ClassFieldTheory

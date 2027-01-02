/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.PrimeIdele
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic

/-!
# The Hecke polynomial of an induced character

Let `E/K` be an extension of number fields and `θ` a character of the idele class group of `E`. For
a finite place `v` of `K` this file defines the polynomial

`∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`,

where `u` runs over the places of `E` above `v`, `f(u ∣ v)` is the residue degree and `θ(ϖ_u)` is
the value of `θ` at the prime idele class `TauCeti.ClassFieldTheory.primeIdeleClass E u`, which is
the class of a chosen uniformizer `ϖ_u` at `u`. If `θ` is unramified at `u`, that is trivial on the
local units, then this value does not depend on the choice.

If `v` is unramified in `E` and `θ` is unramified above `v`, then this is the characteristic
polynomial of a Frobenius element at `v` on the representation of the Weil group of `K` induced from
`θ`, and for a Hecke character `θ` it is the polynomial whose roots are the Satake parameters at `v`
that the automorphic induction of `θ` to `GL_{[E : K]}` should have. The definition makes sense at
every place, but at the other places it has no such meaning, and it depends on the chosen
uniformizers where `θ` is ramified. It only uses the values of `θ`, so `θ` can be any homomorphism
from the idele class group to the units of a commutative ring.

For an automorphism `σ` of `E/K` the conjugate character `θ ∘ σ` is written `DomMulAct.mk σ • θ`,
with Mathlib's action of the field automorphisms on the homomorphisms out of the idele class
group.

## Main definitions

* `TauCeti.ClassFieldTheory.inducedHeckePolynomial K θ v`: the polynomial above.

## Main results

* `TauCeti.ClassFieldTheory.monic_inducedHeckePolynomial`,
  `TauCeti.ClassFieldTheory.isUnit_coeff_zero_inducedHeckePolynomial`: it is monic, and its constant
  coefficient is a unit.
* `TauCeti.ClassFieldTheory.map_inducedHeckePolynomial`: change of coefficients.
* `TauCeti.ClassFieldTheory.natDegree_inducedHeckePolynomial`: over a nontrivial ring, its degree is
  the sum of the residue degrees of the places above `v`.
* `TauCeti.ClassFieldTheory.natDegree_inducedHeckePolynomial_eq_finrank_iff`: over a nontrivial
  ring, it has degree `[E : K]` exactly if `v` is unramified in `E`.
* `TauCeti.ClassFieldTheory.inducedHeckePolynomial_domMulAct_mk_smul`: `θ ∘ σ` and `θ` have the
  same Hecke polynomial at every place `v` above which `θ` is unramified, for an automorphism `σ` of
  `E/K`.

## References

* J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120, Chapter 3, §6, for automorphic induction.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Polynomial TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction Pointwise

namespace TauCeti.ClassFieldTheory

variable (K : Type*) {E : Type*} [Field K] [Field E] [NumberField E] [Algebra K E]
  {A : Type*} [CommRing A]

/-- **The Hecke polynomial at `v` of the induction of a character `θ` of `C_E`** to `K`: the product
of the polynomials `X ^ f(u ∣ v) - θ(ϖ_u)` over the places `u` of `E` above the finite place `v` of
`K`, where `f(u ∣ v)` is the residue degree and `θ(ϖ_u)` is the value of `θ` at the class
`TauCeti.ClassFieldTheory.primeIdeleClass E u` of a chosen uniformizer at `u`. This value is
independent of the choice if `θ` is unramified at `u`
(`TauCeti.ClassFieldTheory.apply_ofAdicCompletion_eq_apply_primeIdeleClass`). -/
def inducedHeckePolynomial (θ : IdeleClassGroup (𝓞 E) E →* Aˣ) (v : HeightOneSpectrum (𝓞 K)) :
    A[X] :=
  ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
    (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : A))

variable {K} (θ : IdeleClassGroup (𝓞 E) E →* Aˣ)

/-- The definition of `TauCeti.ClassFieldTheory.inducedHeckePolynomial`. -/
theorem inducedHeckePolynomial_def (v : HeightOneSpectrum (𝓞 K)) :
    inducedHeckePolynomial K θ v =
      ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
        (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : A)) :=
  (rfl)

/-- **Change of coefficients**: the image of the Hecke polynomial of `θ` under a ring homomorphism
`f` is the Hecke polynomial of `f ∘ θ`. -/
@[simp]
theorem map_inducedHeckePolynomial {B : Type*} [CommRing B] (f : A →+* B)
    (v : HeightOneSpectrum (𝓞 K)) :
    (inducedHeckePolynomial K θ v).map f =
      inducedHeckePolynomial K ((Units.map (f : A →* B)).comp θ) v := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  rw [inducedHeckePolynomial_def, inducedHeckePolynomial_def, ← coe_mapRingHom,
    map_finprod (mapRingHom f) (Set.toFinite _)]
  simp

/-- The Hecke polynomial of an induced character is monic. -/
@[simp]
theorem monic_inducedHeckePolynomial (v : HeightOneSpectrum (𝓞 K)) :
    (inducedHeckePolynomial K θ v).Monic := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  rw [inducedHeckePolynomial_def]
  exact monic_finprod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ (Ideal.inertiaDeg_pos _ _).ne'

/-- The constant coefficient of the Hecke polynomial of an induced character is a unit, so its roots
in a field are nonzero. -/
theorem isUnit_coeff_zero_inducedHeckePolynomial (v : HeightOneSpectrum (𝓞 K)) :
    IsUnit ((inducedHeckePolynomial K θ v).coeff 0) := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  rw [inducedHeckePolynomial_def, ← constantCoeff_apply,
    map_finprod constantCoeff (Set.toFinite _)]
  refine finprod_induction IsUnit isUnit_one (fun _ _ ↦ .mul) fun u ↦ ?_
  simp [(Ideal.inertiaDeg_pos u.val.asIdeal (𝓞 K)).ne]

/-- **The degree of the Hecke polynomial of an induced character** at a place `v` is the sum of the
residue degrees of the places above `v`, for a nontrivial coefficient ring. -/
theorem natDegree_inducedHeckePolynomial [Nontrivial A] (v : HeightOneSpectrum (𝓞 K)) :
    (inducedHeckePolynomial K θ v).natDegree =
      ∑ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
        u.val.asIdeal.inertiaDeg (𝓞 K) := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  have := Fintype.ofFinite {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal}
  rw [inducedHeckePolynomial_def, finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype,
    natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ (Ideal.inertiaDeg_pos _ _).ne']
  simp only [natDegree_X_pow_sub_C]

/-- The Hecke polynomial of an induced character at a place `v` has the degree `[E : K]` exactly if
`v` is unramified in `E`, for a nontrivial coefficient ring. -/
theorem natDegree_inducedHeckePolynomial_eq_finrank_iff [Nontrivial A]
    {v : HeightOneSpectrum (𝓞 K)} :
    (inducedHeckePolynomial K θ v).natDegree = Module.finrank K E ↔
      Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  have := Fintype.ofFinite {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal}
  have := v.isMaximal
  have hpos (u : HeightOneSpectrum (𝓞 E)) := Ideal.inertiaDeg_pos u.asIdeal (𝓞 K)
  rw [natDegree_inducedHeckePolynomial, finsum_eq_sum_of_fintype,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E,
    ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 E),
    ← (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 E) v).sum_comp]
  simp only [HeightOneSpectrum.liesOverEquivPrimesOver_apply]
  rw [Finset.sum_eq_sum_iff_of_le fun u _ ↦
    Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)]
  have hiff : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal ↔ ∀ u : HeightOneSpectrum (𝓞 E),
      u.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal :=
    ⟨fun h u hu ↦ h _ u.isPrime hu, fun h P hP hPv ↦
      h ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩ hPv⟩
  simp [hiff, ← Ideal.ramificationIdx_eq_one_iff (R := 𝓞 K), (hpos _).ne']

/-- **Conjugate characters have the same Hecke polynomials**, as their inductions are isomorphic.
Here `σ` is an automorphism of `E/K`, and `θ` is unramified above `v`. -/
theorem inducedHeckePolynomial_domMulAct_mk_smul (σ : Gal(E/K)) {θ : IdeleClassGroup (𝓞 E) E →* Aˣ}
    {v : HeightOneSpectrum (𝓞 K)}
    (hθ : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
      ∀ x ∈ unitFiltration (u.adicCompletion E) 0,
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x) = 1) :
    inducedHeckePolynomial K (DomMulAct.mk σ • θ) v = inducedHeckePolynomial K θ v := by
  have hσ (u : HeightOneSpectrum (𝓞 E)) : u.asIdeal.LiesOver v.asIdeal ↔
      (MulAction.toPerm σ u).asIdeal.LiesOver v.asIdeal := by
    rw [MulAction.toPerm_apply, HeightOneSpectrum.asIdeal_smul, Ideal.liesOver_iff,
      Ideal.liesOver_iff, Ideal.under_smul]
  rw [inducedHeckePolynomial_def, inducedHeckePolynomial_def]
  -- Reindex the places above `v` by `u ↦ σ u`.
  refine finprod_eq_of_bijective _ ((MulAction.toPerm σ).subtypeEquiv hσ).bijective fun u ↦ ?_
  have h := (hσ u.val).1 u.property
  simp only [Equiv.subtypeEquiv_apply, MulAction.toPerm_apply] at h ⊢
  rw [DomMulAct.mk_smul_monoidHom_apply, apply_smul_primeIdeleClass σ u.val (hθ _ h),
    HeightOneSpectrum.asIdeal_smul, Ideal.inertiaDeg_smul]

end TauCeti.ClassFieldTheory

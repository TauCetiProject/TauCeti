/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Basic
public import TauCeti.NumberTheory.QuadraticOrder.CyclicQuotient

/-!
# Form ideals of cyclic quotient

Let `O` be the order of discriminant `D` in `ℚ(√D)` (`TauCeti.QuadraticOrder.toSubalgebra`). The
ideals `𝔫` of `O` with residue ring `O ⧸ 𝔫 ≃+* ℤ/N` are exactly the form ideals
`Nℤ + ((-b + √D)/2)ℤ` (`TauCeti.BinaryQuadraticForm.orderIdeal`) of the forms `(N, b, c)` of
discriminant `D`
(`TauCeti.BinaryQuadraticForm.nonempty_quotient_ringEquiv_zmod_iff_exists_orderIdeal`). These are
the Heegner forms of Gross: a form `(N, b, c)` of discriminant `D` exists exactly when
`b² ≡ D (mod 4 N)`, and its ideal is the level ideal of the Heegner points of discriminant `D` on
`X₀(N)`.

In the integral model `ℤ[ω]`, `ω = (D + √D)/2`, the form ideal of `(N, b, c)` is `(N, ω - r)` with
`r = (D + b)/2`, a root of the minimal polynomial of `ω` modulo `N`; this reduces the statement to
`QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff`. Through the form ideal, results about
forms apply to these ideals: for a primitive form the ideal is proper and invertible
(`TauCeti.BinaryQuadraticForm.IsPrimitive.fractionalIdeal_isUnit`).

## Main results

* `TauCeti.BinaryQuadraticForm.nonempty_quotient_ringEquiv_zmod_iff_exists_orderIdeal`: an ideal
  of the order of discriminant `D` has residue ring `ℤ/N` if and only if it is the form ideal of a
  form of discriminant `D` with leading coefficient `N`.

## References

* B. H. Gross, *Heegner points on X₀(N)*, in *Modular forms (Durham, 1983)*, Ellis Horwood, 1984,
  §§I.1–I.2.
* D. A. Cox, *Primes of the Form x² + ny²*, §7.
-/

public section

open QuadraticAlgebra

namespace TauCeti.BinaryQuadraticForm

variable {D : ℤ}

/-- **Membership in a form ideal in the basis `1, (D + √D)/2`.** The element
`m + n (D + √D)/2` lies in the form ideal of `f` exactly when `f.a ∣ m + n (D + f.b)/2`. -/
theorem smul_one_add_smul_generator_mem_orderIdeal_iff (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = D) (m n : ℤ) :
    m • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + n • QuadraticOrder.generator D ∈
        f.orderIdeal D hf ↔
      f.a ∣ m + n * ((D + f.b) / 2) := by
  rw [mem_orderIdeal_iff, generator_eq_idealGenerator_add f D hf]
  constructor
  · rintro ⟨m', n', h⟩
    have him := congrArg QuadraticAlgebra.im h
    have hre := congrArg QuadraticAlgebra.re h
    simp only [zsmul_eq_mul, im_add, im_mul, re_intCast, im_intCast, mul_zero, zero_mul,
      add_zero, idealGenerator_im, one_div, idealGenerator_re, zero_add, mul_one, smul_add,
      mul_eq_mul_right_iff, Int.cast_inj, inv_eq_zero, OfNat.ofNat_ne_zero, or_false, re_add,
      re_mul] at him hre
    subst him
    have hk : (m : ℚ) + n' * (((D + f.b) / 2 : ℤ) : ℚ) = f.a * m' := by linarith
    exact ⟨m', by exact_mod_cast hk⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, n, ?_⟩
    have htQ : ((m + n * ((D + f.b) / 2) : ℤ) : ℚ) = f.a * t := by exact_mod_cast ht
    push_cast at htQ
    ext <;> simp
    linarith

/-- Membership in a form ideal of an element of the order, in the coordinates of its preimage in the
integral model `ℤ[ω]`, `ω = (D + √D)/2`. -/
private theorem coe_equivToSubalgebra_mem_orderIdeal_iff (hD : D % 4 = 0 ∨ D % 4 = 1)
    (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D)
    (x : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    (QuadraticOrder.equivToSubalgebra D hD x : QuadraticAlgebra ℚ (D : ℚ) 0) ∈
        f.orderIdeal D hf ↔
      f.a ∣ x.re + x.im * ((D + f.b) / 2) := by
  rw [QuadraticOrder.coe_equivToSubalgebra_apply, QuadraticOrder.lift_apply,
    smul_one_add_smul_generator_mem_orderIdeal_iff]

/-- An ideal `I` of the order is the form ideal of `f` exactly when its preimage in the integral
model is `(N, ω - r)`, for `N = f.a` and `r = (D + f.b)/2`. -/
private theorem forall_mem_iff_coe_mem_orderIdeal_iff (hD : D % 4 = 0 ∨ D % 4 = 1) {N : ℕ}
    {I : Ideal (QuadraticOrder.toSubalgebra D hD)} (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = D) (ha : f.a = N) {r : ℤ} (hrf : (D + f.b) / 2 = r)
    (hr : (N : ℤ) ∣ r ^ 2 - D * r - (D - D ^ 2) / 4) :
    (∀ z : QuadraticOrder.toSubalgebra D hD,
        z ∈ I ↔ (z : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ f.orderIdeal D hf) ↔
      I.comap (QuadraticOrder.equivToSubalgebra D hD) =
        Ideal.span {(N : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D),
          ω - (r : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)} := by
  rw [(QuadraticOrder.equivToSubalgebra D hD).surjective.forall, Ideal.ext_iff]
  simp only [Ideal.mem_comap, mem_span_natCast_omega_sub_iff hr,
    coe_equivToSubalgebra_mem_orderIdeal_iff hD f hf, ha, hrf]

/-- **The ideals of cyclic quotient are the form ideals with leading coefficient `N`.** An ideal
`I` of the order of discriminant `D` has residue ring `ℤ/N` if and only if it is the form ideal
`Nℤ + ((-b + √D)/2)ℤ` of a form `(N, b, c)` of discriminant `D`. -/
theorem nonempty_quotient_ringEquiv_zmod_iff_exists_orderIdeal (hD : D % 4 = 0 ∨ D % 4 = 1)
    {N : ℕ} {I : Ideal (QuadraticOrder.toSubalgebra D hD)} :
    Nonempty (QuadraticOrder.toSubalgebra D hD ⧸ I ≃+* ZMod N) ↔
      ∃ (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D), f.a = N ∧
        ∀ z : QuadraticOrder.toSubalgebra D hD,
          z ∈ I ↔ (z : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ f.orderIdeal D hf := by
  set e := QuadraticOrder.equivToSubalgebra D hD
  have h4 := QuadraticOrder.parameter_discr D hD
  rw [QuadraticAlgebra.discr_def] at h4
  let eI : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D ⧸ I.comap e ≃+*
      QuadraticOrder.toSubalgebra D hD ⧸ I :=
    Ideal.quotientEquiv _ I e.toRingEquiv (Ideal.map_comap_of_surjective _ e.surjective I).symm
  have hI : Nonempty (QuadraticOrder.toSubalgebra D hD ⧸ I ≃+* ZMod N) ↔
      Nonempty (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D ⧸ I.comap e ≃+* ZMod N) :=
    ⟨fun ⟨φ⟩ ↦ ⟨eI.trans φ⟩, fun ⟨φ⟩ ↦ ⟨eI.symm.trans φ⟩⟩
  rw [hI, QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff]
  constructor
  · rintro ⟨r, ⟨k, hk⟩, hIr⟩
    have hf : (⟨N, 2 * r - D, k⟩ : BinaryQuadraticForm ℤ).discrim = D := by
      rw [discrim_def, discrim]
      linear_combination h4 + 4 * hk
    exact ⟨_, hf, rfl, (forall_mem_iff_coe_mem_orderIdeal_iff hD _ hf rfl (by dsimp; omega)
      ⟨k, hk⟩).mpr hIr⟩
  · rintro ⟨f, hf, ha, hIf⟩
    have hb : f.b % 2 = D % 2 := by rw [← discrim_emod_two, hf]
    have hrf : 2 * ((D + f.b) / 2) = D + f.b := by omega
    have hr : (N : ℤ) ∣ ((D + f.b) / 2) ^ 2 - D * ((D + f.b) / 2) - (D - D ^ 2) / 4 := by
      refine ⟨f.c, mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_⟩
      rw [discrim_def, discrim] at hf
      rw [← ha]
      linear_combination (2 * ((D + f.b) / 2) - D + f.b) * hrf + hf - h4
    exact ⟨_, hr, (forall_mem_iff_coe_mem_orderIdeal_iff hD f hf ha rfl hr).mp hIf⟩

end TauCeti.BinaryQuadraticForm

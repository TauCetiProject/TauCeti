/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Quotient.Ring
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Ideals of cyclic quotient in a quadratic order

Let `ℤ[ω] = QuadraticAlgebra ℤ a b`, so `ω² = a + b ω`, with minimal polynomial
`f = X² - b X - a` and discriminant `D = b² + 4 a`. This file describes the ideals `𝔫` of `ℤ[ω]`
whose residue ring is `ℤ/N` (`ℤ[ω] ⧸ 𝔫 ≃+* ZMod N`), for any `N : ℕ`. These are the level ideals of
Heegner points: a CM elliptic curve `ℂ/𝔟` with multiplication by the order, together with the
cyclic `N`-isogeny `ℂ/𝔟 → ℂ/𝔫⁻¹𝔟`, is a point of the modular curve `X₀(N)`, and the condition
`O/𝔫 ≅ ℤ/N` is what makes the kernel `𝔫⁻¹𝔟/𝔟` cyclic.

* A ring homomorphism `ℤ[ω] → ℤ/N` is the evaluation `ω ↦ u` at a root `u ∈ ℤ/N` of `f`
  (`QuadraticAlgebra.lift`), and it is surjective. Its kernel is `(N, ω - r)` for any integer `r`
  reducing to `u` (`QuadraticAlgebra.ker_lift_eq_span`).
* Hence the ideals with residue ring `ℤ/N` are exactly the ideals `(N, ω - r)` with `r` a root of
  `f` modulo `N` (`QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff`), the ideal depending
  only on `r` modulo `N` (`QuadraticAlgebra.span_natCast_omega_sub_eq_iff`). Taking kernels is a
  bijection from the roots of `f` in `ℤ/N` onto these ideals
  (`QuadraticAlgebra.zmodRootEquivIdeal`), since a ring homomorphism to `ℤ/N` is determined by its
  kernel.
* **The Heegner condition.** Such an ideal exists exactly when `D` is a square modulo `4 N`
  (`QuadraticAlgebra.exists_quotient_ringEquiv_zmod_iff`). For the order of discriminant `D` in
  `ℚ(√D)` (`TauCeti.QuadraticOrder.toSubalgebra`) this reads: some ideal has residue ring `ℤ/N`
  if and only if `D ≡ s² (mod 4 N)` for some integer `s`
  (`TauCeti.QuadraticOrder.exists_quotient_ringEquiv_zmod_iff`). In the order of discriminant `D`,
  `(N, ω - r)` is the form ideal `Nℤ + ((-s + √D)/2)ℤ` with `s = 2 r - D`; this description is
  `TauCeti.BinaryQuadraticForm.nonempty_quotient_ringEquiv_zmod_iff_exists_orderIdeal`.

For example, in `ℤ[i]` (`D = -4`) the ideal `(5, i + 2) = (2 + i)` has residue ring `ℤ/5`, while no
ideal has residue ring `ℤ/4`, since `-4` is not a square modulo `16`: the ideal `(2)` has norm `4`
but residue ring `𝔽₂[i]/(i + 1)²`, whose additive group is `(ℤ/2)²`.

## Main definitions

* `QuadraticAlgebra.quotientSpanNatCastOmegaSubEquiv`: `ℤ[ω] ⧸ (N, ω - r) ≃+* ZMod N` for a root
  `r` of `f` modulo `N`.
* `QuadraticAlgebra.zmodRootEquivIdeal`: the bijection from the roots of `f` in `ZMod N` onto the
  ideals of `ℤ[ω]` with residue ring `ZMod N`.

## Main results

* `QuadraticAlgebra.ker_lift_eq_span`: the kernel of `ω ↦ u` is `(N, ω - r)` when `r ≡ u`.
* `QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff`: the ideals with residue ring `ZMod N`
  are the ideals `(N, ω - r)` with `N ∣ r² - b r - a`.
* `QuadraticAlgebra.exists_quotient_ringEquiv_zmod_iff`: such an ideal exists if and only if
  `discr a b` is a square modulo `4 N`.
* `TauCeti.QuadraticOrder.exists_quotient_ringEquiv_zmod_iff`: the same for the order of
  discriminant `D`.

## References

* B. H. Gross, *Heegner points on X₀(N)*, in *Modular forms (Durham, 1983)*, Ellis Horwood, 1984,
  §§I.1–I.2.
* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84
  (1986), Chapter II, §1.
-/

public section

namespace QuadraticAlgebra

variable {a b : ℤ} {N : ℕ}

/-- A root `u` of `X² - b X - a` in `ZMod N` and an integer `r` reducing to it: `r` is a root of
`X² - b X - a` modulo `N`. -/
private theorem dvd_of_intCast_eq {u : ZMod N} (hu : u * u = a • 1 + b • u) {r : ℤ}
    (hr : (r : ZMod N) = u) : (N : ℤ) ∣ r ^ 2 - b * r - a := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hu
  push_cast
  rw [hr]
  linear_combination hu

/-- **The kernel of the evaluation at a root modulo `N`.** If `u ∈ ZMod N` is a root of
`X² - b X - a` and the integer `r` reduces to `u`, the kernel of `ω ↦ u` is `(N, ω - r)`. -/
theorem ker_lift_eq_span {u : ZMod N} (hu : u * u = a • 1 + b • u) {r : ℤ}
    (hr : (r : ZMod N) = u) :
    RingHom.ker (lift ⟨u, hu⟩ : QuadraticAlgebra ℤ a b →ₐ[ℤ] ZMod N) =
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  ext x
  rw [RingHom.mem_ker, mem_span_natCast_omega_sub_iff (dvd_of_intCast_eq hu hr),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [hr, zsmul_eq_mul]

/-- **The residue ring of `(N, ω - r)` is `ℤ/N`**, for a root `r` of `X² - b X - a` modulo `N`:
the class of `x` goes to `x.re + x.im r`. -/
noncomputable def quotientSpanNatCastOmegaSubEquiv {r : ℤ} (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    QuadraticAlgebra ℤ a b ⧸
        Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ≃+*
      ZMod N :=
  (Ideal.quotEquivOfEq (ker_lift_eq_span (intCast_mul_self_of_dvd hr) rfl).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (ZMod.ringHom_surjective (lift ⟨_, intCast_mul_self_of_dvd hr⟩).toRingHom)).toRingEquiv

/-- `quotientSpanNatCastOmegaSubEquiv` sends the class of `x` to `x.re + x.im r`. -/
@[simp]
theorem quotientSpanNatCastOmegaSubEquiv_mk {r : ℤ} (hr : (N : ℤ) ∣ r ^ 2 - b * r - a)
    (x : QuadraticAlgebra ℤ a b) :
    quotientSpanNatCastOmegaSubEquiv hr (Ideal.Quotient.mk _ x) =
      ((x.re + x.im * r : ℤ) : ZMod N) := by
  simp [quotientSpanNatCastOmegaSubEquiv, zsmul_eq_mul]

/-- **The ideals of `ℤ[ω]` with residue ring `ℤ/N`** are the ideals `(N, ω - r)` with `r` a root
of `X² - b X - a` modulo `N`. By `span_natCast_omega_sub_eq_iff`, `r` is unique modulo `N`. -/
theorem nonempty_quotient_ringEquiv_zmod_iff {I : Ideal (QuadraticAlgebra ℤ a b)} :
    Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N) ↔
      ∃ r : ℤ, (N : ℤ) ∣ r ^ 2 - b * r - a ∧
        I = Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, hI⟩ ↦ hI ▸ ⟨quotientSpanNatCastOmegaSubEquiv hr⟩⟩
  obtain ⟨f, rfl⟩ := Ideal.nonempty_quotient_ringEquiv_zmod_iff.mp h
  obtain ⟨⟨u, hu⟩, hf⟩ := lift.surjective f.toIntAlgHom
  have hr : ((ZMod.cast u : ℤ) : ZMod N) = u := ZMod.intCast_zmod_cast u
  refine ⟨ZMod.cast u, dvd_of_intCast_eq hu hr, ?_⟩
  rw [← ker_lift_eq_span hu hr, hf]
  -- `f.toIntAlgHom` is `f` regarded as a `ℤ`-algebra map, with the same kernel.
  rfl

/-- **The ideals with residue ring `ℤ/N` are the roots modulo `N`**: `u ↦ ker (ω ↦ u)` is a
bijection from the roots of `X² - b X - a` in `ZMod N` onto the ideals of `ℤ[ω]` with residue ring
`ZMod N`. The ideal of `u` is `(N, ω - r)` for any integer `r` reducing to `u`
(`ker_lift_eq_span`). -/
noncomputable def zmodRootEquivIdeal :
    {u : ZMod N // u * u = a • 1 + b • u} ≃
      {I : Ideal (QuadraticAlgebra ℤ a b) // Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N)} :=
  lift.trans ((RingHom.equivIntAlgHom (R := QuadraticAlgebra ℤ a b) (S := ZMod N)).symm.trans
    RingHom.zmodKerEquiv)

/-- The ideal of the root `u` is the kernel of the evaluation `ω ↦ u`. -/
@[simp]
theorem coe_zmodRootEquivIdeal_apply (u : {u : ZMod N // u * u = a • 1 + b • u}) :
    (zmodRootEquivIdeal u : Ideal (QuadraticAlgebra ℤ a b)) = RingHom.ker (lift u) := by
  rw [zmodRootEquivIdeal, Equiv.trans_apply, Equiv.trans_apply, RingHom.coe_zmodKerEquiv_apply]
  -- The ring homomorphism underlying `lift u` has the same kernel as `lift u`.
  rfl

/-- **The Heegner condition.** The quadratic order `ℤ[ω]` has an ideal with residue ring `ℤ/N`
if and only if its discriminant `b² + 4 a` is a square modulo `4 N`. -/
theorem exists_quotient_ringEquiv_zmod_iff :
    (∃ I : Ideal (QuadraticAlgebra ℤ a b), Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N)) ↔
      ∃ s : ℤ, (4 * N : ℤ) ∣ s ^ 2 - discr a b := by
  simp only [nonempty_quotient_ringEquiv_zmod_iff, discr_def]
  rw [show (b ^ 2 + 4 * a) = (-b) ^ 2 + 4 * a by ring, ← Int.exists_dvd_sq_add_mul_sub_iff]
  simp only [neg_mul, ← sub_eq_add_neg]
  exact ⟨fun ⟨_, r, hr, _⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨_, r, hr, rfl⟩⟩

end QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- **The Heegner condition for the order of discriminant `D`.** The order of discriminant `D` in
`ℚ(√D)` has an ideal with residue ring `ℤ/N` if and only if `D` is a square modulo `4 N`. -/
theorem exists_quotient_ringEquiv_zmod_iff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (N : ℕ) :
    (∃ I : Ideal (toSubalgebra D hD), Nonempty (toSubalgebra D hD ⧸ I ≃+* ZMod N)) ↔
      ∃ s : ℤ, (4 * N : ℤ) ∣ s ^ 2 - D := by
  have h := QuadraticAlgebra.exists_quotient_ringEquiv_zmod_iff (a := (D - D ^ 2) / 4) (b := D)
    (N := N)
  rw [parameter_discr D hD, Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff] at h
  rw [← h, Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.comp (equivToSubalgebra D hD).toRingHom⟩,
    fun ⟨f⟩ ↦ ⟨f.comp (equivToSubalgebra D hD).symm.toRingHom⟩⟩

end TauCeti.QuadraticOrder

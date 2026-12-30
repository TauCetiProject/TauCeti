/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Quotient.Ring
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.QuadraticAlgebra.Ideal
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.RingTheory.Ideal.Maps
import Mathlib.Tactic.LinearCombination

/-!
# Ideals of cyclic quotient in a quadratic order

Let `ℤ[ω] = QuadraticAlgebra ℤ a b`, so `ω² = a + b ω`, with minimal polynomial
`f = X² - b X - a` and discriminant `D = b² + 4 a`. This file describes the ideals `𝔫` of `ℤ[ω]`
whose residue ring is `ℤ/N` (`ℤ[ω] ⧸ 𝔫 ≃+* ZMod N`), for any `N : ℕ`. The invertible ideals among
them are the level ideals of Heegner points: a CM elliptic curve `ℂ/𝔟` with multiplication by the
order, together with the cyclic `N`-isogeny `ℂ/𝔟 → ℂ/𝔫⁻¹𝔟`, is a point of the modular curve
`X₀(N)`, and for invertible `𝔫` the condition `O/𝔫 ≅ ℤ/N` is what makes the kernel `𝔫⁻¹𝔟/𝔟`
cyclic. When `N` shares a factor with the conductor, some of these ideals may fail to be
invertible: in `ℤ[√-3]` (`D = -12`, conductor `2`) the ideal `(2, 1 + √-3)` of the non-primitive
form `(2, 2, 2)` has residue ring `ℤ/2` but is not invertible.

* For a root `r` of `f` modulo `N`, the ideal `(N, ω - r)` is the kernel of the evaluation
  `ℤ[ω] → ℤ/N`, `ω ↦ r` (`QuadraticAlgebra.ker_lift_eq_span`), so its residue ring is `ℤ/N`
  (`QuadraticAlgebra.quotientSpanNatCastOmegaSubEquiv`), `x ∈ (N, ω - r) ↔ N ∣ x.re + x.im r`
  (`QuadraticAlgebra.mem_span_natCast_omega_sub_iff`), and the ideal depends only on `r` modulo `N`
  (`QuadraticAlgebra.span_natCast_omega_sub_eq_iff`). For a prime `N` these ideals are maximal, and
  they are all the primes above `N` unless `f` has no root modulo `N`, when `(N)` is the only one;
  see `TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal`.
* A ring homomorphism `ℤ[ω] → ℤ/N` is the evaluation `ω ↦ u` at a root `u ∈ ℤ/N` of `f`
  (`QuadraticAlgebra.lift`), and it is surjective. Hence the ideals with residue ring `ℤ/N` are
  exactly the ideals `(N, ω - r)` with `r` a root of `f` modulo `N`
  (`QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff`). Taking kernels is a bijection from the
  roots of `f` in `ℤ/N` onto these ideals (`QuadraticAlgebra.zmodRootEquivIdeal`), since a ring
  homomorphism to `ℤ/N` is determined by its kernel.
* **Existence.** Such an ideal exists exactly when `D` is a square modulo `4 N`
  (`QuadraticAlgebra.exists_nonempty_quotient_ringEquiv_zmod_iff`). For the order of discriminant
  `D` in `ℚ(√D)` (`TauCeti.QuadraticOrder.toSubalgebra`) this reads: some ideal has residue ring
  `ℤ/N` if and only if `D ≡ s² (mod 4 N)` for some integer `s`
  (`TauCeti.QuadraticOrder.exists_nonempty_quotient_ringEquiv_zmod_iff`). When `N` is coprime to
  the conductor every such ideal is invertible, and this is the Heegner condition of Gross. In the
  order of discriminant `D`, `(N, ω - r)` is the form ideal `Nℤ + ((-s + √D)/2)ℤ` with
  `s = 2 r - D`; this description is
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
* `QuadraticAlgebra.map_span_natCast_sup_span_omega_sub`: `(N, ω - r)` is the extension of `(N)`
  from `ℤ` together with `ω - r`.
* `QuadraticAlgebra.mem_span_natCast_omega_sub_iff`: `x ∈ (N, ω - r) ↔ N ∣ x.re + x.im r`.
* `QuadraticAlgebra.card_quotient_span_natCast_omega_sub`: the norm of `(N, ω - r)` is `N`.
* `QuadraticAlgebra.span_natCast_omega_sub_eq_iff`: `(N, ω - s) = (N, ω - r) ↔ s ≡ r (mod N)`.
* `QuadraticAlgebra.span_natCast_omega_sub_eq_span_natCast_omega_sub_iff`: for `N` radical,
  `(N, ω - r) = (N, ω - (b - r)) ↔ N ∣ D`.
* `QuadraticAlgebra.exists_nonempty_quotient_ringEquiv_zmod_iff_exists_im_eq_one`: the residue ring
  of an ideal is `ZMod N` for some `N` if and only if the ideal contains an element with second
  coordinate `1`.
* `QuadraticAlgebra.nonempty_quotient_ringEquiv_zmod_iff`: the ideals with residue ring `ZMod N`
  are the ideals `(N, ω - r)` with `N ∣ r² - b r - a`.
* `QuadraticAlgebra.exists_nonempty_quotient_ringEquiv_zmod_iff`: such an ideal exists if and
  only if `discr a b` is a square modulo `4 N`.
* `TauCeti.QuadraticOrder.exists_nonempty_quotient_ringEquiv_zmod_iff`: the same for the order of
  discriminant `D`.

## References

* B. H. Gross, *Heegner points on X₀(N)*, in *Modular forms (Durham, 1983)*, Ellis Horwood, 1984,
  §§I.1–I.2.
* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84
  (1986), Chapter II, §1.
* D. A. Cox, *Primes of the Form x² + ny²*, §7.
-/

public section

namespace QuadraticAlgebra

variable {a b : ℤ} {N : ℕ} {r : ℤ}

/-- **Roots modulo `N`.** The image of an integer `r` in `ℤ/N` is a root of the defining relation
of `QuadraticAlgebra ℤ a b` exactly when `r` is a root of `X² - b X - a` modulo `N`. -/
theorem intCast_mul_self_eq_iff_dvd :
    (r : ZMod N) * r = a • (1 : ZMod N) + b • (r : ZMod N) ↔ (N : ℤ) ∣ r ^ 2 - b * r - a := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- **Evaluation at a root modulo `N`.** For an integer `r` whose image in `ZMod N` is a root of
`X² - b X - a`, the evaluation `ω ↦ r` sends `x` to `x.re + x.im r`. Not a simp lemma: its
left-hand side is not in simp normal form, since the generated simp lemma `lift_apply_apply`
rewrites it first. -/
theorem lift_intCast_apply (hu : (r : ZMod N) * r = a • 1 + b • (r : ZMod N))
    (x : QuadraticAlgebra ℤ a b) :
    (lift ⟨(r : ZMod N), hu⟩ : QuadraticAlgebra ℤ a b →ₐ[ℤ] ZMod N) x =
      ((x.re + x.im * r : ℤ) : ZMod N) := by
  simp [zsmul_eq_mul]

/-- Extending `(N)` from `ℤ` to `ℤ[ω]` and adjoining `ω - r` gives the two-generator ideal
`(N, ω - r)`. -/
theorem map_span_natCast_sup_span_omega_sub :
    (Ideal.span {(N : ℤ)}).map (algebraMap ℤ (QuadraticAlgebra ℤ a b)) ⊔
        Ideal.span {ω - algebraMap ℤ (QuadraticAlgebra ℤ a b) r} =
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  rw [Ideal.map_span_natCast, ← Ideal.span_union, Set.singleton_union]
  simp

/-- **Membership in `(N, ω - r)`.** For a root `r` of `X² - b X - a` modulo `N`, an element
`x` of `ℤ[ω]` lies in `(N, ω - r)` exactly when `N ∣ x.re + x.im r`, that is, when `x` vanishes
under `ω ↦ r` modulo `N`. -/
@[simp]
theorem mem_span_natCast_omega_sub_iff (hr : (N : ℤ) ∣ r ^ 2 - b * r - a)
    {x : QuadraticAlgebra ℤ a b} :
    x ∈ Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ↔
      (N : ℤ) ∣ x.re + x.im * r := by
  rw [← map_span_natCast_sup_span_omega_sub,
    mem_map_sup_span_omega_sub_iff (Ideal.mem_span_singleton.mpr hr), Ideal.mem_span_singleton]

/-- **The kernel of the evaluation at a root modulo `N`.** If `u ∈ ZMod N` is a root of
`X² - b X - a` and the integer `r` reduces to `u`, the kernel of `ω ↦ u` is `(N, ω - r)`. -/
theorem ker_lift_eq_span {u : ZMod N} (hu : u * u = a • 1 + b • u) (hr : (r : ZMod N) = u) :
    RingHom.ker (lift ⟨u, hu⟩ : QuadraticAlgebra ℤ a b →+* ZMod N) =
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  subst hr
  ext x
  rw [RingHom.mem_ker, RingHom.coe_coe, lift_intCast_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    mem_span_natCast_omega_sub_iff (intCast_mul_self_eq_iff_dvd.mp hu)]

/-- **The residue ring of `(N, ω - r)` is `ℤ/N`**, for a root `r` of `X² - b X - a` modulo `N`:
the class of `x` goes to `x.re + x.im r`. -/
noncomputable def quotientSpanNatCastOmegaSubEquiv (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    QuadraticAlgebra ℤ a b ⧸
        Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ≃+*
      ZMod N :=
  (Ideal.quotEquivOfEq (ker_lift_eq_span (intCast_mul_self_eq_iff_dvd.mpr hr) rfl).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (ZMod.ringHom_surjective
      (lift ⟨_, intCast_mul_self_eq_iff_dvd.mpr hr⟩).toRingHom)).toRingEquiv

/-- `quotientSpanNatCastOmegaSubEquiv` sends the class of `x` to `x.re + x.im r`. -/
@[simp]
theorem quotientSpanNatCastOmegaSubEquiv_mk (hr : (N : ℤ) ∣ r ^ 2 - b * r - a)
    (x : QuadraticAlgebra ℤ a b) :
    quotientSpanNatCastOmegaSubEquiv hr (Ideal.Quotient.mk _ x) =
      ((x.re + x.im * r : ℤ) : ZMod N) := by
  rw [quotientSpanNatCastOmegaSubEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.coe_toRingEquiv, Ideal.quotientKerAlgEquivOfSurjective_mk, lift_intCast_apply]

/-- The inverse of `quotientSpanNatCastOmegaSubEquiv` sends `(k : ZMod N)` to the class of `k`.
Not a simp lemma: `map_intCast` already rewrites both sides to the integer cast `k`. -/
theorem quotientSpanNatCastOmegaSubEquiv_symm_intCast (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) (k : ℤ) :
    (quotientSpanNatCastOmegaSubEquiv hr).symm (k : ZMod N) =
      Ideal.Quotient.mk _ (k : QuadraticAlgebra ℤ a b) := by
  rw [RingEquiv.symm_apply_eq, quotientSpanNatCastOmegaSubEquiv_mk]
  simp

/-- **The norm of `(N, ω - r)` is `N`.** For a root `r` of `X² - b X - a` modulo `N`, the
residue ring of `(N, ω - r)` is `ℤ/N`, so its `Nat.card` is `N`. For `N ≠ 0` this says that it
has exactly `N` elements; for `N = 0` the residue ring is `ℤ`, which is infinite. -/
@[simp]
theorem card_quotient_span_natCast_omega_sub (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    Nat.card (QuadraticAlgebra ℤ a b ⧸
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)}) = N :=
  (Nat.card_congr (quotientSpanNatCastOmegaSubEquiv hr).toEquiv).trans (Nat.card_zmod N)

/-- **Two roots give the same ideal iff they agree modulo `N`.** For a root `r` of
`X² - b X - a` modulo `N`, the ideals `(N, ω - s)` and `(N, ω - r)` coincide exactly when
`s ≡ r (mod N)`. When `N` is prime these ideals indexed by roots are maximal
(`isMaximal_span_natCast_omega_sub_iff`); see `isPrime_and_natCast_mem_iff` for the full
classification of primes above `N`. -/
theorem span_natCast_omega_sub_eq_iff (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) {s : ℤ} :
    Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (s : QuadraticAlgebra ℤ a b)} =
        Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ↔
      (N : ℤ) ∣ r - s := by
  rw [← map_span_natCast_sup_span_omega_sub, ← map_span_natCast_sup_span_omega_sub,
    map_sup_span_omega_sub_eq_iff (Ideal.mem_span_singleton.mpr hr), Ideal.mem_span_singleton]

/-- **When the two root ideals coincide.** For a radical modulus `N` and a root `r` of
`X² - b X - a` modulo `N`, the ideals `(N, ω - r)` and `(N, ω - (b - r))` coincide exactly when
`N` divides the discriminant `b² + 4a` of `X² - b X - a`. -/
theorem span_natCast_omega_sub_eq_span_natCast_omega_sub_iff
    (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) (hN : IsRadical (N : ℤ)) :
    Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} =
        Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - ((b - r : ℤ) : QuadraticAlgebra ℤ a b)} ↔
      (N : ℤ) ∣ b ^ 2 + 4 * a := by
  rw [← map_span_natCast_sup_span_omega_sub, ← map_span_natCast_sup_span_omega_sub,
    (isRadical_iff_span_singleton.mp hN).map_sup_span_omega_sub_eq_map_sup_span_omega_sub_iff
      (Ideal.mem_span_singleton.mpr hr), Ideal.mem_span_singleton]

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
  refine ⟨ZMod.cast u, intCast_mul_self_eq_iff_dvd.mp (by rwa [hr]), ?_⟩
  rw [← ker_lift_eq_span hu hr, hf]
  exact Ideal.ext fun x ↦ by
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.coe_coe, RingHom.toIntAlgHom_apply]

/-- **Ideals with cyclic residue ring.** The residue ring of an ideal `I` of `ℤ[ω]` is `ℤ/N` for
some `N` exactly when `I` contains an element with second coordinate `1`. -/
theorem exists_nonempty_quotient_ringEquiv_zmod_iff_exists_im_eq_one
    {I : Ideal (QuadraticAlgebra ℤ a b)} :
    (∃ N : ℕ, Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N)) ↔ ∃ y ∈ I, y.im = 1 := by
  refine ⟨fun ⟨N, h⟩ ↦ ?_, fun ⟨y, hy, hy1⟩ ↦ ?_⟩
  · obtain ⟨r, -, rfl⟩ := nonempty_quotient_ringEquiv_zmod_iff.mp h
    exact ⟨ω - (r : QuadraticAlgebra ℤ a b), Ideal.subset_span (by simp), by simp⟩
  · -- modulo `y` the generator `ω` is an integer, so every residue class contains an integer
    have hf : Function.Surjective (Int.castRingHom (QuadraticAlgebra ℤ a b ⧸ I)) := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨x.re - x.im * y.re, ?_⟩
      have hx : ((x.re - x.im * y.re : ℤ) : QuadraticAlgebra ℤ a b) - x = -(x.im * y) := by
        ext <;> simp [hy1]
      rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk I), Ideal.Quotient.eq, hx]
      exact neg_mem (I.mul_mem_left _ hy)
    exact ⟨_, ⟨(RingHom.quotientKerEquivOfSurjective hf).symm.trans <|
      (Ideal.quotEquivOfEq (Ideal.span_singleton_generator _).symm).trans <|
        Int.quotientSpanEquivZMod _⟩⟩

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
    (zmodRootEquivIdeal u : Ideal (QuadraticAlgebra ℤ a b)) =
      RingHom.ker (lift u : QuadraticAlgebra ℤ a b →+* ZMod N) := by
  simp [zmodRootEquivIdeal]

/-- The ideal of the reduction of a root `r` of `X² - b X - a` modulo `N` is `(N, ω - r)`. -/
theorem coe_zmodRootEquivIdeal_intCast (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    (zmodRootEquivIdeal ⟨(r : ZMod N), intCast_mul_self_eq_iff_dvd.mpr hr⟩ :
        Ideal (QuadraticAlgebra ℤ a b)) =
      Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  rw [coe_zmodRootEquivIdeal_apply, ker_lift_eq_span _ rfl]

/-- The root of the ideal `(N, ω - r)` is the reduction of `r` modulo `N`. -/
@[simp]
theorem coe_zmodRootEquivIdeal_symm_span (hr : (N : ℤ) ∣ r ^ 2 - b * r - a) :
    (zmodRootEquivIdeal.symm
        ⟨Ideal.span {(N : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)},
          ⟨quotientSpanNatCastOmegaSubEquiv hr⟩⟩ : ZMod N) = r := by
  rw [(Equiv.symm_apply_eq _).mpr (Subtype.ext (coe_zmodRootEquivIdeal_intCast hr).symm)]

/-- **Existence of an ideal with residue ring `ℤ/N`.** The quadratic order `ℤ[ω]` has an ideal
with residue ring `ℤ/N` if and only if its discriminant `b² + 4 a` is a square modulo `4 N`. When
`N` is coprime to the conductor these ideals are invertible, and this is Gross's Heegner
condition. -/
theorem exists_nonempty_quotient_ringEquiv_zmod_iff :
    (∃ I : Ideal (QuadraticAlgebra ℤ a b), Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N)) ↔
      ∃ s : ℤ, (4 * N : ℤ) ∣ s ^ 2 - discr a b := by
  simp only [nonempty_quotient_ringEquiv_zmod_iff, discr_def]
  rw [show (b ^ 2 + 4 * a) = (-b) ^ 2 + 4 * a by ring, ← Int.exists_dvd_sq_add_mul_sub_iff]
  simp only [neg_mul, ← sub_eq_add_neg]
  exact ⟨fun ⟨_, r, hr, _⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨_, r, hr, rfl⟩⟩

end QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- **Existence of an ideal with residue ring `ℤ/N` in the order of discriminant `D`.** The order
of discriminant `D` in `ℚ(√D)` has an ideal with residue ring `ℤ/N` if and only if `D` is a square
modulo `4 N`. When `N` is coprime to the conductor these ideals are invertible, and this is
Gross's Heegner condition. -/
theorem exists_nonempty_quotient_ringEquiv_zmod_iff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (N : ℕ) :
    (∃ I : Ideal (toSubalgebra D hD), Nonempty (toSubalgebra D hD ⧸ I ≃+* ZMod N)) ↔
      ∃ s : ℤ, (4 * N : ℤ) ∣ s ^ 2 - D := by
  have h := QuadraticAlgebra.exists_nonempty_quotient_ringEquiv_zmod_iff
    (a := (D - D ^ 2) / 4) (b := D) (N := N)
  rw [parameter_discr D hD, Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff] at h
  rw [← h, Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.comp (equivToSubalgebra D hD).toRingHom⟩,
    fun ⟨f⟩ ↦ ⟨f.comp (equivToSubalgebra D hD).symm.toRingHom⟩⟩

end TauCeti.QuadraticOrder

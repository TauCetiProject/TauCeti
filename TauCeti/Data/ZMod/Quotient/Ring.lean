/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing

/-!
# Quotient rings isomorphic to `ZMod n`

Mathlib's `Int.quotientSpanNatEquivZMod n` identifies `ℤ ⧸ (n)` with `ZMod n`. This file gives
the version for the powers `(p) ^ n` of a principal ideal, the residue rings of the `(p)`-adic
filtration of `ℤ`.

It also describes, in any commutative ring `R`, the ideals `I` with `R ⧸ I ≃+* ZMod n`. Every
ring homomorphism `R →+* ZMod n` is surjective (`ZMod.ringHom_surjective`), so its kernel is such
an ideal; conversely, such an ideal is the kernel of `R → R ⧸ I ≃+* ZMod n`. Since `ZMod n` has no
nontrivial ring automorphisms, a ring homomorphism to `ZMod n` is determined by its kernel, and
taking kernels is a bijection between `R →+* ZMod n` and these ideals. This is how the ideals of
cyclic quotient `ℤ/N` of a quadratic order are counted by the roots modulo `N` of its minimal
polynomial.

## Main definitions

* `Int.quotientSpanNatPowEquivZMod p n`: `ℤ ⧸ (p) ^ n ≃+* ZMod (p ^ n)`.
* `RingHom.zmodKerEquiv`: the bijection `f ↦ ker f` from `R →+* ZMod n` onto the ideals `I` of
  `R` with `R ⧸ I ≃+* ZMod n`.

## Main results

* `Int.quotientSpanNatPowEquivZMod_mk`: it sends the class of `k` to `(k : ZMod (p ^ n))`.
* `RingHom.ker_injective_zmod`: a ring homomorphism to `ZMod n` is determined by its kernel.
* `Ideal.nonempty_quotient_ringEquiv_zmod_iff`: `R ⧸ I ≃+* ZMod n` exactly when `I` is the kernel
  of a ring homomorphism `R →+* ZMod n`.
* `Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff`: some quotient of `R` is `ZMod n` exactly
  when there is a ring homomorphism `R →+* ZMod n`.
-/

public section

namespace Int

/-- The residue rings of the `(p)`-adic filtration of `ℤ`: `ℤ ⧸ (p) ^ n ≃+* ZMod (p ^ n)`. -/
noncomputable def quotientSpanNatPowEquivZMod (p n : ℕ) :
    ℤ ⧸ Ideal.span {(p : ℤ)} ^ n ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq (by rw [Ideal.span_singleton_pow, Nat.cast_pow])).trans
    (Int.quotientSpanNatEquivZMod (p ^ n))

/-- `Int.quotientSpanNatPowEquivZMod p n` sends the class of `k` to `(k : ZMod (p ^ n))`. Not a
simp lemma: `simp` already rewrites the class to a cast (`eq_intCast`) and pushes the ring
equivalence through it (`map_intCast`). -/
theorem quotientSpanNatPowEquivZMod_mk (p n : ℕ) (k : ℤ) :
    quotientSpanNatPowEquivZMod p n (Ideal.Quotient.mk _ k) = (k : ZMod (p ^ n)) := by
  simp

/-- The inverse of `Int.quotientSpanNatPowEquivZMod p n` sends `(k : ZMod (p ^ n))` to the class
of `k`. Not a simp lemma, for the same reason as `Int.quotientSpanNatPowEquivZMod_mk`. -/
theorem quotientSpanNatPowEquivZMod_symm_intCast (p n : ℕ) (k : ℤ) :
    (quotientSpanNatPowEquivZMod p n).symm (k : ZMod (p ^ n)) = Ideal.Quotient.mk _ k := by
  rw [RingEquiv.symm_apply_eq, quotientSpanNatPowEquivZMod_mk]

end Int

namespace RingHom

/-- **A ring homomorphism to `ZMod n` is determined by its kernel.** If `f` and `g` have the same
kernel, then `x - cast (f x)` lies in it, and `g (cast (f x)) = f x`. -/
theorem ker_injective_zmod {R : Type*} [Ring R] {n : ℕ} :
    Function.Injective (ker : (R →+* ZMod n) → Ideal R) := by
  intro f g h
  ext x
  have hx : x - ZMod.cast (f x) ∈ ker f := by simp [mem_ker]
  rw [h, mem_ker, map_sub, sub_eq_zero, ZMod.ringHom_map_cast] at hx
  exact hx.symm

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Ring homomorphisms to `ZMod n` are their kernels**: `f ↦ ker f` is a bijection from
`R →+* ZMod n` onto the ideals `I` of `R` with `R ⧸ I ≃+* ZMod n`. -/
noncomputable def zmodKerEquiv :
    (R →+* ZMod n) ≃ {I : Ideal R // Nonempty (R ⧸ I ≃+* ZMod n)} :=
  Equiv.ofBijective (fun f ↦ ⟨ker f, ⟨quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)⟩⟩)
    ⟨fun _ _ h ↦ ker_injective_zmod (congrArg Subtype.val h), fun ⟨I, ⟨e⟩⟩ ↦
      ⟨e.toRingHom.comp (Ideal.Quotient.mk I), Subtype.ext <|
        (ker_comp_of_injective (Ideal.Quotient.mk I) e.injective).trans Ideal.mk_ker⟩⟩

/-- `RingHom.zmodKerEquiv f` is the kernel of `f`. -/
@[simp]
theorem coe_zmodKerEquiv_apply (f : R →+* ZMod n) : (zmodKerEquiv f : Ideal R) = ker f :=
  (rfl)

end RingHom

namespace Ideal

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The ideals with quotient `ZMod n` are the kernels of the ring homomorphisms to `ZMod n`.** -/
theorem nonempty_quotient_ringEquiv_zmod_iff {I : Ideal R} :
    Nonempty (R ⧸ I ≃+* ZMod n) ↔ ∃ f : R →+* ZMod n, RingHom.ker f = I :=
  ⟨fun h ↦ ⟨RingHom.zmodKerEquiv.symm ⟨I, h⟩,
      congrArg Subtype.val (RingHom.zmodKerEquiv.apply_symm_apply ⟨I, h⟩)⟩,
    fun ⟨f, hf⟩ ↦ hf ▸ (RingHom.zmodKerEquiv f).property⟩

/-- **Some quotient of `R` is `ZMod n` exactly when there is a ring homomorphism
`R →+* ZMod n`.** -/
theorem exists_nonempty_quotient_ringEquiv_zmod_iff :
    (∃ I : Ideal R, Nonempty (R ⧸ I ≃+* ZMod n)) ↔ Nonempty (R →+* ZMod n) := by
  simp only [nonempty_quotient_ringEquiv_zmod_iff]
  exact ⟨fun ⟨_, f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨_, f, rfl⟩⟩

end Ideal

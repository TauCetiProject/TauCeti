/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Algebra.Algebra.Hom

/-!
# Kernels of algebra homomorphisms and of structure maps

An ideal `I` of `R` vanishes in an `R`-algebra `A` if it is contained in the kernel of the structure
map `R → A`. This holds if `I` is contained in a principal ideal whose generator vanishes in `A`. An
algebra homomorphism `A →ₐ[R] B` shows that the kernel of `R → A` is contained in the kernel of
`R → B`, so that an ideal which vanishes in `A` also vanishes in `B`.

Let `B` be an `R`-algebra whose structure map `R → B` is surjective, for instance `R` itself. An
algebra homomorphism `f : A →ₐ[R] B` is then determined by its kernel: if `f a` is the image of
`r : R`, then `a - r` lies in the kernel. Over a field `k`, the kernels of distinct homomorphisms
`A →ₐ[k] k` are distinct maximal ideals, so they are coprime.

## Main results

* `Ideal.le_ker_of_le_span_singleton`: an ideal contained in the principal ideal `(x)` lies in the
  kernel of every ring homomorphism that vanishes at `x`.
* `AlgHom.ker_algebraMap_le_ker_algebraMap`: the inclusion between the kernels of the structure maps
  of the source and the target of an algebra homomorphism.
* `AlgHom.ker_le_ker_iff_of_surjective` and `AlgHom.ker_injective_of_surjective`: an inclusion
  between kernels of algebra homomorphisms to an algebra onto which the base ring surjects
  forces equality of the homomorphisms.
* `AlgHom.isCoprime_ker`: distinct algebra homomorphisms to the base field have coprime kernels.
-/

public section

/-- If a ring homomorphism `f` vanishes at `x`, then every ideal contained in the principal ideal
`(x)` lies in the kernel of `f`. -/
theorem Ideal.le_ker_of_le_span_singleton {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    {I : Ideal R} {x : R} (hI : I ≤ span {x}) (hx : f x = 0) : I ≤ RingHom.ker f :=
  hI.trans ((span_singleton_le_iff_mem _).2 hx)

namespace AlgHom

/-- The kernel of the structure map of an `R`-algebra `A` is contained in that of every `R`-algebra
which receives a map of `R`-algebras from `A`. So an ideal of `R` that vanishes in `A` also vanishes
in `B`. -/
theorem ker_algebraMap_le_ker_algebraMap {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) :
    RingHom.ker (algebraMap R A) ≤ RingHom.ker (algebraMap R B) := fun x hx ↦ by
  rw [RingHom.mem_ker, ← g.commutes, RingHom.mem_ker.1 hx, map_zero]

/-- If the base ring surjects onto the target algebra, inclusion between the kernels of two
algebra homomorphisms is equivalent to equality of the homomorphisms. -/
theorem ker_le_ker_iff_of_surjective {R A B : Type*} [CommSemiring R] [Ring A] [Semiring B]
    [Algebra R A] [Algebra R B] (hB : Function.Surjective (algebraMap R B))
    {f g : A →ₐ[R] B} :
    RingHom.ker (f : A →+* B) ≤ RingHom.ker (g : A →+* B) ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  ext a
  obtain ⟨r, hr⟩ := hB (f a)
  have hf : f (a - algebraMap R A r) = 0 := by
    rw [sub_eq_add_neg, map_add, ← hr, ← f.commutes, map_add_eq_zero f (add_neg_cancel _)]
  have hg : g (a - algebraMap R A r) = 0 := RingHom.mem_ker.mp (h (RingHom.mem_ker.mpr hf))
  calc f a
    _ = g (a - algebraMap R A r) + g (algebraMap R A r) := by rw [hg, zero_add, g.commutes, hr]
    _ = g a := by rw [← map_add, sub_add_cancel]

/-- Algebra homomorphisms to an algebra onto which the base ring surjects are determined by their
kernels. -/
theorem ker_injective_of_surjective {R A B : Type*} [CommSemiring R] [Ring A] [Semiring B]
    [Algebra R A] [Algebra R B] (hB : Function.Surjective (algebraMap R B)) :
    Function.Injective fun f : A →ₐ[R] B ↦ RingHom.ker (f : A →+* B) :=
  fun _ _ h ↦ (ker_le_ker_iff_of_surjective hB).mp h.le

/-- Distinct algebra homomorphisms to the base field have coprime kernels. -/
theorem isCoprime_ker {k A : Type*} [Field k] [CommRing A] [Algebra k A] {f g : A →ₐ[k] k}
    (h : f ≠ g) : IsCoprime (RingHom.ker (f : A →+* k)) (RingHom.ker (g : A →+* k)) :=
  Ideal.isCoprime_of_isMaximal (ker_injective_of_surjective Function.surjective_id |>.ne h)

end AlgHom

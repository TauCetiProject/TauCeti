/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.CharP.Frobenius.Range
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# The Frobenius image of an affine group over a perfect base

Let `H` be a commutative Hopf algebra of exponential characteristic `p` over a perfect ring `k`.
The subalgebra `TauCeti.iterateFrobeniusRange k H p n` of `p ^ n`-th powers is a Hopf subalgebra:
comultiplication and the antipode are ring homomorphisms, so they commute with `p ^ n`-th powers.
It is the coordinate ring of the image of the `n`-fold Frobenius of the affine group `Spec H`.

The quotient map from `Spec H` onto this image has infinitesimal kernel. More generally, let `A`
be a Hopf subalgebra of a Noetherian commutative Hopf algebra `H` such that every element of `H`
has a positive power in `A`. Then the augmentation ideal of the coordinate ring `H ⧸ A⁺H` of the
kernel of `Spec H → Spec A` is nilpotent: an element `x` of the augmentation ideal of `H` has a
power `x ^ m` in the augmentation ideal `A⁺` of `A`, so its class in `H ⧸ A⁺H` is nilpotent.

Together with the reducedness of the subalgebra of `p ^ n`-th powers for large `n`
(`TauCeti.exists_isReduced_iterateFrobeniusRange`), this presents an affine group of finite type
over a perfect field of characteristic `p` as an extension of a reduced group by an infinitesimal
one.

## Main results

* `TauCeti.isHopfSubalgebra_iterateFrobeniusRange`: the subalgebra of `p ^ n`-th powers is a Hopf
  subalgebra.
* `TauCeti.CommHopfAlgCat.isNilpotent_augmentation_quotient_kernelHopfIdeal_hopfSubalgebraι`:
  the kernel of the quotient onto a Hopf subalgebra containing a positive power of every element
  has nilpotent augmentation ideal.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), §14.2 and Exercise 14.5.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, section on the Frobenius map.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace TauCeti

/-- The subalgebra of `p ^ n`-th powers of a commutative Hopf algebra of exponential
characteristic `p` over a perfect ring is a Hopf subalgebra: the coordinate ring of the image of
the `n`-fold Frobenius. -/
theorem isHopfSubalgebra_iterateFrobeniusRange (k : Type u) (H : Type v) [CommRing k] [CommRing H]
    [HopfAlgebra k H] (p n : ℕ) [ExpChar k p] [PerfectRing k p] [ExpChar H p] :
    (iterateFrobeniusRange k H p n).IsHopfSubalgebra where
  comul_mem x hx := by
    obtain ⟨y, rfl⟩ := mem_iterateFrobeniusRange.mp hx
    have : ExpChar (H ⊗[k] H) p :=
      expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := k) (H ⊗[k] H)) p
    rw [← Bialgebra.comulAlgHom_apply, map_pow]
    exact pow_mem_range_map_iterateFrobeniusRange _
  antipode_mem x hx := by
    obtain ⟨y, rfl⟩ := mem_iterateFrobeniusRange.mp hx
    exact mem_iterateFrobeniusRange.mpr
      ⟨HopfAlgebra.antipode k y, (map_pow (HopfAlgebra.antipodeAlgHom k H) y (p ^ n)).symm⟩

namespace CommHopfAlgCat

open _root_.CommHopfAlgCat

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {A : Subalgebra R H}
  [Module.Flat R H] [Module.Flat R A]

/-- Let `A` be a Hopf subalgebra of a Noetherian commutative Hopf algebra `H` such that every
element of `H` has a positive power in `A`. Then the kernel of `Spec H → Spec A` is infinitesimal:
the augmentation ideal of its coordinate ring `H ⧸ A⁺H` is nilpotent. -/
theorem isNilpotent_augmentation_quotient_kernelHopfIdeal_hopfSubalgebraι [IsNoetherianRing H]
    (hA : A.IsHopfSubalgebra) (h : ∀ x : H, ∃ m ≠ 0, x ^ m ∈ A) :
    IsNilpotent (HopfIdeal.augmentation R
      (quotient H (kernelHopfIdeal (hopfSubalgebraι hA)))).toIdeal := by
  rw [Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨m, hm, hym⟩ := h y
  have hmk : (mkQuotient H (kernelHopfIdeal (hopfSubalgebraι hA))).hom y =
      Ideal.Quotient.mk _ y := mkQuotient_apply H _ y
  have hy : Coalgebra.counit (R := R) y = 0 := by
    have hx' := (HopfIdeal.mem_augmentation R _).mp (HopfIdeal.mem_toIdeal.mp hx)
    rwa [← hmk, CoalgHomClass.counit_comp_apply] at hx'
  let : HopfAlgebra R A := hA.hopfAlgebra
  have hz : Coalgebra.counit (R := R) (⟨y ^ m, hym⟩ : A) = 0 := by
    rw [hA.counit_apply, ← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply,
      hy, zero_pow hm]
  refine mem_nilradical.mpr ⟨m, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr
    (mem_kernelHopfIdeal_of_mem_augmentation (hopfSubalgebraι hA) hz))

end CommHopfAlgCat

end TauCeti

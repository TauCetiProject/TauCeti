/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CyclicCover.CoordinateRing
public import TauCeti.RingTheory.ClassGroup.Extension
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Norm

/-!
# The relation `1 + ζ + ⋯ + ζ ^ (n - 1) = 0` on the class group of a cyclic cover

Let `K` be a field containing a primitive `n`-th root of unity `ζ`, let `f ∈ K[x]` be nonzero, and
suppose the affine ring `R = K[x][y] ⧸ (y ^ n - f(x))` of the cyclic cover `y ^ n = f(x)` is a
Dedekind domain. The automorphism `σ : y ↦ ζ y` of `R` over `K[x]` acts on the ideal class group
`Cl(R)`, and this action satisfies `1 + σ + ⋯ + σ ^ (n - 1) = 0`: the sum of the conjugates of an
ideal class is the class of an ideal extended from the principal ideal domain `K[x]`.

When `n = p` is an odd prime not dividing `deg f`, `f` is separable and `K` has characteristic
zero, `Cl(R)` is the group of rational points of the Jacobian of the smooth projective curve
`y ^ p = f(x)`, and `σ` corresponds to the automorphism `(x, y) ↦ (x, ζ⁻¹ y)` of the curve. The
relation says that `ζ` satisfies `1 + t + ⋯ + t ^ (p - 1)` on the Jacobian, which is what makes the
Jacobian a module over `ℤ[ζ]` and `1 - ζ` an endomorphism with `(1 - ζ) ^ (p - 1)` equal to `p`
times a unit (Schaefer).

The automorphism `σ` exists: it is `TauCeti.standardTameCoverAut f` applied to `ζ`, viewed as a
root of unity of `K[x]`.

## Main results

* `TauCeti.CyclicCover.sum_pow_classGroupMulEquiv_eq_zero`: in the endomorphisms of `Cl(R)`,
  written additively, `∑ i < n, σ ^ i = 0`.

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
-/

public section

open Polynomial

namespace TauCeti

namespace CyclicCover

variable {K : Type*} [Field K] {n : ℕ} {f : K[X]}

/-- The `i`-th power of the automorphism of `Cl(R)` induced by `σ` is induced by `σ ^ i`. -/
private theorem pow_apply_ofMul [IsDedekindDomain (CoordinateRing K n f)]
    (σ : CoordinateRing K n f ≃ₐ[K[X]] CoordinateRing K n f) (i : ℕ)
    (c : ClassGroup (CoordinateRing K n f)) :
    ((ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.toIntLinearEquiv.toLinearMap ^ i)
      (Additive.ofMul c) = Additive.ofMul (ClassGroup.mulEquiv (σ ^ i).toRingEquiv c) := by
  induction i with
  | zero =>
    have h1 : (1 : CoordinateRing K n f ≃ₐ[K[X]] _).toRingEquiv = RingEquiv.refl _ :=
      RingEquiv.ext fun x ↦ by simp
    rw [pow_zero, pow_zero, one_apply_eq_self, h1, ClassGroup.mulEquiv_refl,
      MulEquiv.refl_apply]
  | succ i ih =>
    have h1 : (σ ^ (i + 1)).toRingEquiv = (σ ^ i).toRingEquiv.trans σ.toRingEquiv :=
      RingEquiv.ext fun x ↦ by simp [pow_succ', AlgEquiv.mul_apply]
    rw [pow_succ', mul_apply_eq_comp, ih, h1, ClassGroup.mulEquiv_trans,
      MulEquiv.trans_apply]
    simp only [LinearEquiv.coe_toLinearMap, AddEquiv.coe_toIntLinearEquiv,
      MulEquiv.toAdditive_apply_apply, toMul_ofMul]

/-- **`1 + σ + ⋯ + σ ^ (n - 1) = 0` on the class group of the cyclic cover `y ^ n = f(x)`.** If `ζ`
is a primitive `n`-th root of unity in `K`, `f ≠ 0`, the affine ring `R` of `y ^ n = f(x)` is a
Dedekind domain and `σ` is the automorphism `y ↦ ζ y` of `R` over `K[x]`, then the endomorphism
`∑ i < n, σ ^ i` of the additively written class group of `R` vanishes. -/
theorem sum_pow_classGroupMulEquiv_eq_zero [NeZero n] [IsDedekindDomain (CoordinateRing K n f)]
    (hf : f ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (σ : CoordinateRing K n f ≃ₐ[K[X]] CoordinateRing K n f)
    (hσ : σ (AdjoinRoot.root _) = algebraMap K _ ζ * AdjoinRoot.root _) :
    ∑ i ∈ Finset.range n,
      (ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.toIntLinearEquiv.toLinearMap ^ i = 0 := by
  ext c
  obtain ⟨c, rfl⟩ := Additive.ofMul.surjective c
  have hσ' : σ (AdjoinRoot.root _) = algebraMap K[X] _ (C ζ) * AdjoinRoot.root _ := by
    rw [hσ, IsScalarTower.algebraMap_apply K K[X] (CoordinateRing K n f), algebraMap_eq]
  rw [LinearMap.sum_apply]
  simp only [pow_apply_ofMul]
  rw [← ofMul_prod, prod_classGroup_mulEquiv_standardTameCover_eq_one
    (hζ.map_of_injective C_injective) hf hσ']
  simp

end CyclicCover

end TauCeti

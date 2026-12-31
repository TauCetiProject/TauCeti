/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Torsion
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Homomorphisms from `GLₙ` to torsion-free monoids

Every transvection of `GLₙ(R)` is conjugate to its inverse by an element of order dividing two. So a
homomorphism from `GLₙ(R)` to a torsion-free monoid, such as `ℚ≥0`, is trivial on the elementary
subgroup. If `R` is commutative and the transvections generate the matrices of determinant one, such
a homomorphism is trivial as soon as it is trivial on the scalar matrices, because some power of
every matrix is the product of a scalar matrix and a matrix of determinant one.

## Main results

* `MonoidHom.elementarySubgroup_le_ker_of_isMulTorsionFree`: over every ring, a homomorphism from
  `GLₙ` to a torsion-free monoid is trivial on the elementary subgroup.
* `TauCeti.monoidHom_generalLinearGroup_eq_one_of_scalar`: over a commutative ring where the
  transvections generate the matrices of determinant one, such as a field, a homomorphism from
  `GLₙ` to a torsion-free monoid is trivial if it is trivial on the scalar matrices.
* `TauCeti.monoidHom_pi_generalLinearGroup_eq_one_of_mulSingle_scalar`: the same for a finite
  product of general linear groups, with the scalar matrices of each factor.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over every ring `R`, a homomorphism from `GLₙ(R)` to a torsion-free monoid, such as `ℚ≥0`, is
trivial on the elementary subgroup. -/
theorem _root_.MonoidHom.elementarySubgroup_le_ker_of_isMulTorsionFree {R : Type*} [Ring R]
    {N : Type*} [Monoid N] [IsMulTorsionFree N] (f : GL ι R →* N) :
    elementarySubgroup ι R ≤ f.ker := by
  refine elementarySubgroup_le_iff.2 fun i j hij c ↦ MonoidHom.mem_ker.2 ?_
  -- A transvection `x` is conjugate to `x⁻¹` by an element `d` with `d ^ 2 = 1`, so `f x ^ 2 = 1`.
  let t : ι → Rˣ := Function.update 1 i (-1)
  have ht : t * t = 1 := by
    ext k
    by_cases hk : k = i <;> simp [t, hk]
  have hd : f (GeneralLinearGroup.diagonal t) = 1 := (pow_eq_one_iff_left two_ne_zero).1 <| by
    rw [sq, ← map_mul, ← map_mul, ht, map_one, map_one]
  have hd' : f (GeneralLinearGroup.diagonal t)⁻¹ = 1 := by
    rwa [← map_inv, inv_eq_of_mul_eq_one_left ht]
  have ht' : (t i : R) * c * ((t j)⁻¹ : Rˣ) = -c := by simp [t, hij.symm]
  have hc := congrArg f (diagGL_mul_transvectionUnit_mul_inv hij t c)
  rw [map_mul, map_mul, hd, hd', one_mul, mul_one, ht'] at hc
  refine (pow_eq_one_iff_left two_ne_zero).1 ?_
  calc f (transvectionUnit hij c) ^ 2
    _ = f (transvectionUnit hij c) * f (transvectionUnit hij (-c)) := by rw [sq, ← hc]
    _ = 1 := by
      rw [← map_mul, ← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero, map_one]

/-- Let `R` be a commutative ring over which the transvections generate the matrices of determinant
one, such as a field or a semilocal ring
(`TauCeti.elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum`). A homomorphism from `GLₙ(R)` to
a torsion-free monoid, such as `ℚ≥0`, is trivial as soon as it is trivial on the scalar matrices. -/
theorem monoidHom_generalLinearGroup_eq_one_of_scalar {R : Type*} [CommRing R]
    (h : elementarySubgroup ι R = GeneralLinearGroup.det.ker) {N : Type*} [Monoid N]
    [IsMulTorsionFree N] {f : GL ι R →* N}
    (hf : ∀ c : Rˣ, f (GeneralLinearGroup.scalar ι c) = 1) : f = 1 := by
  have hdet {g : GL ι R} (hg : GeneralLinearGroup.det g = 1) : f g = 1 :=
    MonoidHom.mem_ker.1 <| f.elementarySubgroup_le_ker_of_isMulTorsionFree <| h.ge <|
      MonoidHom.mem_ker.2 hg
  ext g
  cases isEmpty_or_nonempty ι
  · rw [Subsingleton.elim g 1, map_one, map_one]
  -- `g ^ n` and the scalar matrix `det g` have the same determinant.
  let z := GeneralLinearGroup.scalar ι (GeneralLinearGroup.det g)
  have hg : f (g ^ Fintype.card ι * z⁻¹) = 1 := hdet <| by
    rw [map_mul, map_pow, map_inv, mul_inv_eq_one]
    ext
    simp [z]
  rw [map_mul, ← map_inv, hf, mul_one, map_pow] at hg
  exact (pow_eq_one_iff_left Fintype.card_ne_zero).1 hg

/-- Let `R` be a commutative ring over which, in each of the finitely many sizes `n k`, the
transvections generate the matrices of determinant one, such as a field or a semilocal ring. A
homomorphism from the product `∏ₖ GL (n k) R` to a torsion-free monoid is trivial as soon as it is
trivial on the scalar matrices of each factor. Such products are the Levi subgroups of the standard
parabolic subgroups of `GLₙ(R)`. -/
theorem monoidHom_pi_generalLinearGroup_eq_one_of_mulSingle_scalar {κ : Type*} [Finite κ]
    [DecidableEq κ] {n : κ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] {R : Type*}
    [CommRing R] (h : ∀ k, elementarySubgroup (n k) R = GeneralLinearGroup.det.ker) {N : Type*}
    [Monoid N] [IsMulTorsionFree N] {f : ((k : κ) → GL (n k) R) →* N}
    (hf : ∀ k (c : Rˣ), f (Pi.mulSingle k (GeneralLinearGroup.scalar (n k) c)) = 1) : f = 1 :=
  MonoidHom.pi_ext fun k x ↦
    DFunLike.congr_fun (monoidHom_generalLinearGroup_eq_one_of_scalar (h k)
      (f := f.comp (MonoidHom.mulSingle (fun k ↦ GL (n k) R) k)) (hf k)) x

end TauCeti

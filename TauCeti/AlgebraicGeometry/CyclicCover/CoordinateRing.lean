/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Basic
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import TauCeti.FieldTheory.RatFunc.Polynomial.Separated
import TauCeti.LinearAlgebra.LinearEquiv.SMul
import TauCeti.RingTheory.DedekindDomain.Basic
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-!
# The affine ring of the cyclic cover `y ^ n = f(x)` of the line

For a field `K`, a natural number `n` and `f ∈ K[x]`, the ring
`TauCeti.CyclicCover.CoordinateRing K n f = K[x][y] ⧸ (y ^ n - f(x))` is the coordinate ring of
the affine curve `y ^ n = f(x)`, a cyclic cover of the affine line. It is the affine root chart
`TauCeti.rootChart K[x] f n`, so its root `y` satisfies `y ^ n = f(x)`
(`AdjoinRoot.root_X_pow_sub_C_pow`). When `n = p` is an odd prime
not dividing `deg f`, `f` is separable and `K` has characteristic zero, it is the coordinate ring
of the complement of the unique point at infinity on the smooth projective curve
`y ^ p = f(x)`. The rational points of the Jacobian of that curve are then the ideal classes of
this ring, which is the setting of descent by `1 - ζ` for Jacobians of such curves (Schaefer).

The equation `y ^ n - f` is monic in `y`, so for `n ≠ 0` the ring is free of rank `n` over `K[x]`,
with basis `1, y, …, y ^ (n - 1)`. The ring is also the standard tame cover
`TauCeti.standardTameCover K[x] f n`, a reducible abbreviation of the same `AdjoinRoot`, so its
`Module.Finite` and `Module.Free` instances and its rank (`TauCeti.standardTameCover_free`) apply
here.

If `n ≠ 0` is coprime to `deg f`, then `y ^ n - f` is irreducible over `K[x]`
(`TauCeti.irreducible_X_pow_sub_C_of_coprime_natDegree`).

If `n` is invertible in `K` and `f` is separable, the curve `y ^ n = f(x)` is smooth: the equation
and its partial derivatives `-f'(x)` and `n y ^ (n - 1)` generate the unit ideal, because
`y ^ (n - 1)`, hence `y ^ n` and `f`, lie in the ideal they generate, and `f` and `f'` are
coprime. The Jacobian criterion for plane curves
(`MvPolynomial.isDedekindDomain_quotient_span_singleton`) then makes the ring a Dedekind domain
once the equation is irreducible.

For `n ≠ 0`, reduction modulo `y` (`TauCeti.CyclicCover.reduceModY`) is the `K`-algebra map from
the ring to `K[T]/(f(T))`, the algebra of functions on the points `(α, 0)` of the curve with
`f(α) = 0`, sending `x` to `T` and `y` to `0`; its kernel is the ideal `(y)`.

## Main definitions

* `TauCeti.CyclicCover.CoordinateRing K n f`: the ring `K[x][y] ⧸ (y ^ n - f(x))`.
* `TauCeti.CyclicCover.reduceModY`: the reduction `K[x][y] ⧸ (y ^ n - f(x)) → K[T]/(f(T))`
  modulo `y`.

## Main results

* `TauCeti.CyclicCover.finrank_coordinateRing`: for `n ≠ 0`, the ring is free of rank `n` over
  `K[x]`.
* `TauCeti.CyclicCover.isDedekindDomain_coordinateRing`: if `n` is invertible in `K`, `f` is
  separable and `y ^ n - f(x)` is irreducible, then the ring is a Dedekind domain.
* `TauCeti.CyclicCover.isDedekindDomain_coordinateRing_of_coprime`: in particular it is a Dedekind
  domain when `n` is invertible in `K`, `f` is separable and `n` is coprime to `deg f`.
* `TauCeti.CyclicCover.ker_reduceModY`: the kernel of reduction modulo `y` is `(y)`.

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.3.
-/

public section

open Polynomial

namespace TauCeti

namespace CyclicCover

variable (K : Type*) [Field K] (n : ℕ) (f : K[X])

/-- **The affine ring of the cyclic cover `y ^ n = f(x)`**: the ring `K[x][y] ⧸ (y ^ n - f(x))`,
with `x` the variable of `K[x]` and `y` the adjoined root. -/
abbrev CoordinateRing : Type _ :=
  rootChart K[X] f n

/-- **The affine ring of `y ^ n = f(x)` has rank `n` over `K[x]`**, with basis
`1, y, …, y ^ (n - 1)`. -/
theorem finrank_coordinateRing [NeZero n] :
    Module.finrank K[X] (CoordinateRing K n f) = n :=
  (standardTameCover_free K[X] f n NeZero.one_le).2

variable {K n f}

/-- If a ring automorphism scales the coordinate `y` by `ζ`, its inverse scales it by `ζ⁻¹`. -/
theorem symm_apply_root_of_apply_root_eq_mul {ζ : K}
    (σ : CoordinateRing K n f ≃ₐ[K[X]] CoordinateRing K n f)
    (hσ : σ (AdjoinRoot.root _) = algebraMap K _ ζ * AdjoinRoot.root _) :
    σ.symm (AdjoinRoot.root _) = algebraMap K _ ζ⁻¹ * AdjoinRoot.root _ := by
  rw [← Algebra.smul_def] at hσ ⊢
  exact (σ.restrictScalars K).toLinearEquiv.symm_apply_of_apply_eq_smul hσ

/-- **The cyclic cover `y ^ n = f(x)` is smooth** when `n` is invertible in `K` and `f` is
separable: the equation and its two partial derivatives generate the unit ideal of `K[x, y]`. -/
private theorem span_equivMvPolynomial_pderiv_eq_top (hn : (n : K) ≠ 0) (hf : f.Separable) :
    Ideal.span {Bivariate.equivMvPolynomial K (X ^ n - C f),
      MvPolynomial.pderiv 0 (Bivariate.equivMvPolynomial K (X ^ n - C f)),
      MvPolynomial.pderiv 1 (Bivariate.equivMvPolynomial K (X ^ n - C f))} = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)
  obtain ⟨a, b, hab⟩ := hf
  -- the partial derivatives are the images of `-f'(x)` and `(m + 1) y ^ m`
  have h0 : MvPolynomial.pderiv 0 (Bivariate.equivMvPolynomial K (X ^ (m + 1) - C f)) =
      Bivariate.equivMvPolynomial K (-C (derivative f)) := by
    rw [Bivariate.pderiv_zero_equivMvPolynomial]
    simp
  have h1 : derivative (X ^ (m + 1) - C f : K[X][X]) = C ((m + 1 : ℕ) : K[X]) * X ^ m := by
    simp
  -- `1 = -a (y ^ (m + 1) - f) - b (-f') + (m + 1)⁻¹ a y ((m + 1) y ^ m)`, as `a f + b f' = 1`
  have hJ : Ideal.span {X ^ (m + 1) - C f, -C (derivative f),
      derivative (X ^ (m + 1) - C f : K[X][X])} = ⊤ := by
    have hab' : C a * C f + C b * C (derivative f) = (1 : K[X][X]) := by
      rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
    have hu : C ((m + 1 : ℕ) : K[X]) * C (C ((m + 1 : ℕ) : K)⁻¹) = (1 : K[X][X]) := by
      rw [← map_natCast C, ← map_mul, ← map_mul, mul_inv_cancel₀ hn, map_one, map_one]
    rw [h1, Ideal.eq_top_iff_one]
    have key : (1 : K[X][X]) = -C a * (X ^ (m + 1) - C f) - C b * (-C (derivative f)) +
        C a * X * C (C ((m + 1 : ℕ) : K)⁻¹) * (C ((m + 1 : ℕ) : K[X]) * X ^ m) := by
      linear_combination (-1 : K[X][X]) * hab' - (C a * X ^ (m + 1)) * hu
    rw [key]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  rw [h0, Bivariate.pderiv_one_equivMvPolynomial, ← Ideal.map_top
    (Bivariate.equivMvPolynomial K : K[X][X] →+* MvPolynomial (Fin 2) K), ← hJ, Ideal.map_span]
  simp [Set.image_insert_eq]

/-- **The affine ring of a smooth cyclic cover is a Dedekind domain.** If `n` is invertible in
`K`, `f` is separable and `y ^ n - f(x)` is irreducible over `K[x]`, then
`K[x][y] ⧸ (y ^ n - f(x))` is a Dedekind domain. -/
theorem isDedekindDomain_coordinateRing (hn : (n : K) ≠ 0) (hf : f.Separable)
    (hirr : Irreducible (X ^ n - C f : K[X][X])) :
    IsDedekindDomain (CoordinateRing K n f) := by
  have := MvPolynomial.isDedekindDomain_quotient_span_singleton
    ((MulEquiv.irreducible_iff (Bivariate.equivMvPolynomial K)).mpr hirr)
    (span_equivMvPolynomial_pderiv_eq_top hn hf)
  -- `K[x][y] ⧸ (y ^ n - f(x))`, read as a quotient, is `K[x, y] ⧸ (y ^ n - f(x))`
  let e : CoordinateRing K n f ≃+*
      MvPolynomial (Fin 2) K ⧸ Ideal.span {Bivariate.equivMvPolynomial K (X ^ n - C f)} :=
    (quotientSpanAlgEquivAdjoinRoot (X ^ n - C f)).symm.toRingEquiv.trans <|
      Ideal.quotientEquiv _ _ (Bivariate.equivMvPolynomial K).toRingEquiv <| by
        simp [Ideal.map_span]
  exact .of_ringEquiv e.symm

/-- **The affine ring of `y ^ n = f(x)` is a Dedekind domain** when `n` is invertible in `K`, `f`
is separable and `n` is coprime to `deg f`. For a prime `n = p`, coprimality says `p ∤ deg f`. -/
theorem isDedekindDomain_coordinateRing_of_coprime (hn : (n : K) ≠ 0) (hf : f.Separable)
    (hcop : n.Coprime f.natDegree) :
    IsDedekindDomain (CoordinateRing K n f) :=
  isDedekindDomain_coordinateRing hn hf
    (irreducible_X_pow_sub_C_of_coprime_natDegree hcop)

section ReduceModY

variable (K n f) [NeZero n]

/-- **Reduction modulo `y`**: the `K`-algebra map from the affine ring `K[x][y]/(y ^ n - f(x))`
to `K[T]/(f(T))` sending `x` to `T` and `y` to `0`: the quotient by `(y)` followed by
`TauCeti.standardTameCoverQuotientSpanRootAlgEquiv` and
`Polynomial.quotientSpanAlgEquivAdjoinRoot`. Its kernel is the ideal `(y)`
(`TauCeti.CyclicCover.ker_reduceModY`). -/
noncomputable def reduceModY : CoordinateRing K n f →ₐ[K] AdjoinRoot f :=
  (quotientSpanAlgEquivAdjoinRoot f).toAlgHom.comp
    (((standardTameCoverQuotientSpanRootAlgEquiv f (NeZero.ne n)).toAlgHom.comp
      (Ideal.Quotient.mkₐ K[X] _)).restrictScalars K)

variable {K n f}

/-- Reduction modulo `y` is the quotient by `(y)` followed by
`TauCeti.standardTameCoverQuotientSpanRootAlgEquiv` and
`Polynomial.quotientSpanAlgEquivAdjoinRoot`. -/
theorem reduceModY_apply (r : CoordinateRing K n f) :
    reduceModY K n f r = quotientSpanAlgEquivAdjoinRoot f
      (standardTameCoverQuotientSpanRootAlgEquiv f (NeZero.ne n) (Ideal.Quotient.mk _ r)) := by
  -- unfold the composite and the scalar restriction that define `reduceModY`
  rfl

/-- Reduction modulo `y` sends a polynomial `a(x)` to its class `a(T)`. -/
@[simp]
theorem reduceModY_of (a : K[X]) :
    reduceModY K n f (AdjoinRoot.of _ a) = AdjoinRoot.mk f a := by
  rw [reduceModY_apply, standardTameCoverQuotientSpanRootAlgEquiv_mk_of,
    quotientSpanAlgEquivAdjoinRoot_mk]

/-- Reduction modulo `y` sends `y` to `0`. -/
@[simp]
theorem reduceModY_root : reduceModY K n f (AdjoinRoot.root _) = 0 := by
  rw [reduceModY_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
    map_zero, map_zero]

/-- Reduction modulo `y` sends the class of a polynomial in `y` to the class of its constant
term. -/
@[simp]
theorem reduceModY_mk (P : K[X][X]) :
    reduceModY K n f (AdjoinRoot.mk _ P) = AdjoinRoot.mk f (P.coeff 0) := by
  conv_lhs => rw [← X_mul_divX_add P]
  simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, reduceModY_root, reduceModY_of,
    zero_mul, zero_add]

/-- Reduction modulo `y` is the class of the coordinate of `r` at `1` in the basis
`1, y, …, y ^ (n - 1)`. -/
theorem reduceModY_eq_mk_repr_zero (r : CoordinateRing K n f) :
    reduceModY K n f r = AdjoinRoot.mk f ((AdjoinRoot.basisXPowSubC n f).repr r 0) := by
  rw [AdjoinRoot.apply_eq_apply_repr_zero_of_apply_root_eq_zero r (reduceModY K n f)
    reduceModY_root, reduceModY_of]

/-- Reduction modulo `y` is surjective: `a(T)` is the reduction of `a(x)`. -/
theorem reduceModY_surjective : Function.Surjective (reduceModY K n f) := fun a ↦ by
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective a
  exact ⟨AdjoinRoot.of _ a, reduceModY_of a⟩

/-- The kernel of reduction modulo `y` is the ideal `(y)`. -/
theorem ker_reduceModY :
    RingHom.ker (reduceModY K n f : CoordinateRing K n f →+* AdjoinRoot f) =
      Ideal.span {AdjoinRoot.root (X ^ n - C f)} := by
  ext r
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, reduceModY_apply,
    map_eq_zero_iff _ (AlgEquiv.injective _), map_eq_zero_iff _ (AlgEquiv.injective _),
    Ideal.Quotient.eq_zero_iff_mem]

end ReduceModY

end CyclicCover

end TauCeti

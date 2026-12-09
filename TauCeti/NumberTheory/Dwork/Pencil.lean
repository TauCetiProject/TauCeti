/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# The Dwork pencil

The Dwork equation in projective coordinates is
`∑ᵢ Xᵢ^N - N t ∏ᵢ Xᵢ = 0`. Its partial derivatives can vanish simultaneously at a
nonzero point only when `t^N = 1`, as long as the characteristic does not divide `N`.

The smooth parameter scheme is the spectrum of `ℤ[T, (N (1 - T^N))⁻¹]`. The pencil over it
is projective of relative dimension `N - 2`, and for `N ≥ 3` its geometric fibres are
integral. The scheme-theoretic fibre at any parameter is given by specializing the equation.
In particular the fibre at zero is the Fermat hypersurface. The construction and smoothness
argument also apply when `N` is even.

The chart proof uses the dehomogenization isomorphism
`HomogeneousIdeal.awayEquivDehomogenize` and the standard-smooth affine hypersurface criterion.
Base change uses `Proj.isPullback_map_of_isBaseChange` for the graded coordinate rings.

## References

* Lie Qian, *Potential Automorphy for GL_n*, arXiv:2104.09761v1, §3.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TauCeti.Dwork

section Polynomial

variable {R : Type*} [CommRing R]

/-- The homogeneous equation of the Dwork hypersurface in `N` coordinates at parameter `t`. -/
noncomputable def polynomial (N : ℕ) (t : R) : MvPolynomial (Fin N) R :=
  (∑ i, X i ^ N) - C ((N : R) * t) * ∏ i, X i

theorem polynomial_def (N : ℕ) (t : R) :
    polynomial N t = (∑ i, X i ^ N) - C ((N : R) * t) * ∏ i, X i := (rfl)

/-- The Dwork equation has homogeneous degree `N`. -/
theorem isHomogeneous_polynomial (N : ℕ) (t : R) : (polynomial N t).IsHomogeneous N := by
  have hprod := IsHomogeneous.prod Finset.univ (X (R := R) : Fin N → _) (fun _ ↦ 1)
    (fun i _ ↦ isHomogeneous_X R i)
  exact (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i N).sub
    ((by simpa using hprod : (∏ i : Fin N, X (R := R) i).IsHomogeneous N).C_mul _)

/-- The equation at parameter zero is the Fermat equation. -/
@[simp] theorem polynomial_zero (N : ℕ) :
    polynomial N (0 : R) = ∑ i, X i ^ N := by
  simp [polynomial_def]

/-- Specializing the coefficients specializes the parameter of the pencil. -/
@[simp] theorem map_polynomial {S : Type*} [CommRing S] (f : R →+* S) (N : ℕ) (t : R) :
    MvPolynomial.map f (polynomial N t) = polynomial N (f t) := by
  simp [polynomial_def, map_prod]

/-- Evaluating the equation in homogeneous coordinates. -/
@[simp] theorem eval_polynomial (N : ℕ) (t : R) (x : Fin N → R) :
    eval x (polynomial N t) = (∑ i, x i ^ N) - (N : R) * t * ∏ i, x i := by
  simp [polynomial_def, map_prod]

/-- The partial derivative in coordinate `i` of the Dwork equation. -/
theorem pderiv_polynomial {N : ℕ} (t : R) (i : Fin N) :
    pderiv i (polynomial N t) =
      C (N : R) * (X i ^ (N - 1) - C t * ∏ j ∈ Finset.univ.erase i, X j) := by
  have hsum : pderiv i (∑ j : Fin N, X (R := R) j ^ N) = C (N : R) * X i ^ (N - 1) := by
    rw [map_sum, Finset.sum_eq_single i]
    · simp [Derivation.leibniz_pow, pderiv_X, nsmul_eq_mul]
    · intro j _ hji
      simp [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne hji]
    · simp
  have hprod : pderiv i (∏ j : Fin N, X (R := R) j) =
      ∏ j ∈ Finset.univ.erase i, X j := by
    rw [Derivation.leibniz_prod, Finset.sum_eq_single i]
    · simp [pderiv_X, smul_eq_mul]
    · intro j _ hji
      simp [pderiv_X, Pi.single_eq_of_ne hji]
    · simp
  rw [polynomial_def, map_sub, hsum, Derivation.leibniz, pderiv_C, smul_zero, add_zero, hprod,
    smul_eq_mul, map_mul, mul_sub, mul_assoc]

/-- Multiplying the partial derivative by its own coordinate eliminates the erased product. -/
theorem X_mul_pderiv_polynomial {N : ℕ} (t : R) (i : Fin N) :
    X i * pderiv i (polynomial N t) =
      C (N : R) * (X i ^ N - C t * ∏ j, X j) := by
  rw [pderiv_polynomial, mul_left_comm, mul_sub, ← pow_succ',
    Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt), mul_left_comm (X i),
    Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

end Polynomial

section Field

variable {K : Type*} [Field K] {N : ℕ} {t : K} {x : Fin N → K}

/-- At a nonzero point, the gradient vanishes precisely when every coordinate is nonzero
and its `N`-th power is `t` times the product of all coordinates. -/
theorem forall_eval_pderiv_polynomial_eq_zero_iff (hN : (N : K) ≠ 0) (hx : x ≠ 0) :
    (∀ i, eval x (pderiv i (polynomial N t)) = 0) ↔
      (∀ i, x i ≠ 0) ∧ ∀ i, x i ^ N = t * ∏ j, x j := by
  have hmul (i : Fin N) : x i * eval x (pderiv i (polynomial N t)) =
      (N : K) * (x i ^ N - t * ∏ j, x j) := by
    simpa only [map_mul, eval_X, eval_C, map_sub, map_pow, map_prod] using
      congrArg (eval x) (X_mul_pderiv_polynomial t i)
  constructor
  · intro h
    have hpow (i : Fin N) : x i ^ N = t * ∏ j, x j := by
      simpa [h i, hN, sub_eq_zero, eq_comm] using hmul i
    refine ⟨fun i hi ↦ ?_, hpow⟩
    have hprod : ∏ j, x j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact (pow_ne_zero N hj) (by simpa [hprod] using hpow j)
  · rintro ⟨hnz, hpow⟩ i
    simpa [hpow i, hnz i] using hmul i

/-- A vanishing gradient at a nonzero vector forces the parameter to be an `N`-th root of unity. -/
theorem pow_eq_one_of_forall_eval_pderiv_polynomial_eq_zero (hN : (N : K) ≠ 0) (hx : x ≠ 0)
    (h : ∀ i, eval x (pderiv i (polynomial N t)) = 0) : t ^ N = 1 := by
  obtain ⟨hnz, hpow⟩ := (forall_eval_pderiv_polynomial_eq_zero_iff hN hx).mp h
  have hp : (∏ i, x i) ^ N ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hnz j)
  have heq := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hpow i)
  rw [Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at heq
  exact mul_right_cancel₀ hp (by simpa using heq.symm)

end Field

section Hypersurface

variable {R : Type u} [CommRing R]

/-- The homogeneous principal ideal of the Dwork equation in `N` coordinates. -/
noncomputable def homogeneousIdeal (N : ℕ) (t : R) :
    HomogeneousIdeal (homogeneousSubmodule (Fin N) R) :=
  ⟨Ideal.span {polynomial N t}, Ideal.homogeneous_span _ _ (by
    rintro _ rfl
    exact ⟨N, isHomogeneous_polynomial N t⟩)⟩

@[simp] theorem toIdeal_homogeneousIdeal (N : ℕ) (t : R) :
    (homogeneousIdeal N t).toIdeal = Ideal.span {polynomial N t} := (rfl)

/-- Extending coefficients in the homogeneous ideal specializes the Dwork parameter. -/
theorem map_toIdeal_homogeneousIdeal {S : Type*} [CommRing S] (f : R →+* S)
    (N : ℕ) (t : R) :
    (homogeneousIdeal N t).toIdeal.map (MvPolynomial.map f) =
      (homogeneousIdeal N (f t)).toIdeal := by
  rw [toIdeal_homogeneousIdeal, Ideal.map_span, Set.image_singleton, map_polynomial,
    toIdeal_homogeneousIdeal]

/-- The Dwork hypersurface in projective `n`-space over `R` at parameter `t`. -/
noncomputable abbrev hypersurface (n : ℕ) (t : R) : Scheme.{u} :=
  Proj (homogeneousIdeal (n + 1) t).quotientGrading

/-- Where `N` and `1 - t^N` are invertible, the Dwork equation and the affine partial
derivatives generate the unit ideal on each standard chart. -/
theorem span_insert_range_pderiv_dehomogenize_polynomial_eq_top {n : ℕ} {t : R}
    (hN : IsUnit ((n + 1 : ℕ) : R)) (ht : IsUnit (1 - t ^ (n + 1)))
    (i : Fin (n + 1)) :
    Ideal.span (insert (dehomogenize i (polynomial (n + 1) t))
      (Set.range fun j ↦ pderiv j (dehomogenize i (polynomial (n + 1) t)))) = ⊤ := by
  refine (isHomogeneous_polynomial _ _).span_insert_range_pderiv_dehomogenize_eq_top i
    fun K _ f a _ ↦ ?_
  have hN' : ((n + 1 : ℕ) : K) ≠ 0 := by simpa using (hN.map f).ne_zero
  have ht' : f t ^ (n + 1) ≠ 1 := by
    intro he
    exact (ht.map f).ne_zero (by simp [he])
  have ha : (i.insertNth (α := fun _ ↦ K) 1 a) ≠ 0 := fun he ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun he i)
  rw [map_polynomial]
  by_contra! h
  exact ht' (pow_eq_one_of_forall_eval_pderiv_polynomial_eq_zero hN' ha h)

/-- The Dwork hypersurface is smooth of relative dimension `n - 1` over the base where the
degree and the discriminant factor `1 - t ^ (n + 1)` are units. -/
theorem smoothOfRelativeDimension_hypersurface {n : ℕ} {t : R}
    (hN : IsUnit ((n + 1 : ℕ) : R)) (ht : IsUnit (1 - t ^ (n + 1))) :
    SmoothOfRelativeDimension (n - 1) (hypersurface n t ↘ Spec (.of R)) :=
  (homogeneousIdeal _ _).smoothOfRelativeDimension_proj_of_span_dehomogenize
    (toIdeal_homogeneousIdeal _ _) (span_insert_range_pderiv_dehomogenize_polynomial_eq_top hN ht)

end Hypersurface

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) (t : R)

/-- The map from the Dwork hypersurface at the specialized parameter to the original one. -/
noncomputable def hypersurfaceBaseChangeHom :
    hypersurface n (algebraMap R S t) ⟶ hypersurface n t :=
  (homogeneousIdeal (n + 1) t).projQuotientBaseChange _
    (map_toIdeal_homogeneousIdeal (algebraMap R S) (n + 1) t).symm

/-- The Dwork hypersurface commutes with arbitrary affine base change of the coefficient ring. -/
theorem isPullback_hypersurfaceBaseChangeHom :
    IsPullback (hypersurfaceBaseChangeHom (S := S) n t)
      (hypersurface n (algebraMap R S t) ↘ Spec (.of S))
      (hypersurface n t ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (homogeneousIdeal (n + 1) t).isPullback_projQuotientBaseChange _
    (map_toIdeal_homogeneousIdeal (algebraMap R S) (n + 1) t).symm

end BaseChange

section Integrality

variable {K : Type u} [Field K] {n : ℕ} {t : K}

/-- The Dwork equation over a field is irreducible for a good parameter in projective
dimension at least two. -/
theorem irreducible_polynomial (hn : 2 ≤ n) (hN : ((n + 1 : ℕ) : K) ≠ 0)
    (ht : t ^ (n + 1) ≠ 1) : Irreducible (polynomial (n + 1) t) := by
  refine irreducible_of_isHomogeneous (K := AlgebraicClosure K) hn (isHomogeneous_polynomial _ _)
    (Nat.succ_ne_zero n) fun x hx _ ↦ ?_
  have hN' : ((n + 1 : ℕ) : AlgebraicClosure K) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hN
  have ht' : algebraMap K (AlgebraicClosure K) t ^ (n + 1) ≠ 1 := by
    simpa only [map_pow, map_one] using
      (algebraMap K (AlgebraicClosure K)).injective.ne ht
  by_contra! h
  apply ht' (pow_eq_one_of_forall_eval_pderiv_polynomial_eq_zero hN' hx ?_)
  intro i
  rw [← map_polynomial, pderiv_map, ← aeval_eq_eval, aeval_map_algebraMap]
  exact h i

/-- A smooth Dwork hypersurface of positive dimension over a field is integral. -/
theorem isIntegral_hypersurface (hn : 2 ≤ n) (hN : ((n + 1 : ℕ) : K) ≠ 0)
    (ht : t ^ (n + 1) ≠ 1) : IsIntegral (hypersurface n t) := by
  let I := homogeneousIdeal (n + 1) t
  have hi := irreducible_polynomial hn hN ht
  have : IsDomain (MvPolynomial (Fin (n + 1)) K ⧸ I.toIdeal) := by
    rw [Ideal.Quotient.isDomain_iff_prime, toIdeal_homogeneousIdeal,
      Ideal.span_singleton_prime hi.ne_zero]
    exact hi.prime
  refine Proj.isIntegral_of_isDomain I.quotientGrading fun h ↦ ?_
  have hmem := HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (I.mk_X_mem_quotientGrading 0)
  rw [h, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot,
    Ideal.Quotient.eq_zero_iff_mem, toIdeal_homogeneousIdeal, Ideal.mem_span_singleton] at hmem
  exact (isHomogeneous_polynomial _ _).not_dvd_X (by omega) 0 hmem

end Integrality

section GeometricIntegrality

variable {R : Type u} [CommRing R] {n : ℕ} {t : R}

/-- The smooth Dwork hypersurfaces of positive dimension are geometrically integral. -/
theorem geometricallyIntegral_hypersurface (hn : 2 ≤ n)
    (hN : IsUnit ((n + 1 : ℕ) : R)) (ht : IsUnit (1 - t ^ (n + 1))) :
    GeometricallyIntegral (hypersurface n t ↘ Spec (.of R)) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro K _ _ Y fst snd hc
  have hN' : ((n + 1 : ℕ) : K) ≠ 0 := by simpa using (hN.map (algebraMap R K)).ne_zero
  have ht' : algebraMap R K t ^ (n + 1) ≠ 1 := by
    intro he
    exact (ht.map (algebraMap R K)).ne_zero (by simp [he])
  have := isIntegral_hypersurface hn hN' ht'
  exact IsIntegral.of_isIso
    ((isPullback_hypersurfaceBaseChangeHom (S := K) n t).isoIsPullback _ _ hc).hom

end GeometricIntegrality

section Pencil

/-- The coefficient ring of the smooth parameter locus of the degree-`N` Dwork pencil.
Inverting `N (1 - T^N)` in `ℤ[T]` inverts both factors. -/
abbrev ParameterRing (N : ℕ) :=
  Localization.Away ((N : Polynomial ℤ) * (1 - Polynomial.X ^ N))

/-- The parameter on the base of the Dwork pencil. -/
noncomputable def parameter (N : ℕ) : ParameterRing N :=
  algebraMap (Polynomial ℤ) (ParameterRing N) Polynomial.X

theorem parameter_def (N : ℕ) :
    parameter N = algebraMap (Polynomial ℤ) (ParameterRing N) Polynomial.X := (rfl)

/-- The degree of the pencil is invertible on the base. -/
theorem isUnit_natCast_parameterRing (N : ℕ) : IsUnit (N : ParameterRing N) := by
  simpa using IsLocalization.Away.isUnit_of_dvd (S := ParameterRing N)
    ((N : Polynomial ℤ) * (1 - Polynomial.X ^ N)) (dvd_mul_right _ _)

/-- The parameter avoids the `N`-th roots of unity on the base. -/
theorem isUnit_one_sub_parameter_pow (N : ℕ) :
    IsUnit (1 - parameter N ^ N) := by
  have h := IsLocalization.Away.isUnit_of_dvd (S := ParameterRing N)
    ((N : Polynomial ℤ) * (1 - Polynomial.X ^ N))
    (dvd_mul_left (1 - Polynomial.X ^ N) (N : Polynomial ℤ))
  rwa [(algebraMap (Polynomial ℤ) (ParameterRing N)).map_sub, map_one, map_pow,
    ← parameter_def] at h

/-- Evaluate the parameter at `t` in a ring where the degree and `1 - t^N` are units. -/
noncomputable def parameterRingHom {R : Type*} [CommRing R] {N : ℕ} (t : R)
    (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N)) : ParameterRing N →+* R :=
  IsLocalization.Away.lift ((N : Polynomial ℤ) * (1 - Polynomial.X ^ N))
    (g := Polynomial.eval₂RingHom (Int.castRingHom R) t)
    (by simpa using hN.mul ht)

@[simp]
theorem parameterRingHom_parameter {R : Type*} [CommRing R] {N : ℕ} (t : R)
    (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N)) :
    parameterRingHom t hN ht (parameter N) = t := by
  rw [parameterRingHom, parameter_def, IsLocalization.Away.lift_eq]
  simp

/-- A map from the parameter ring is determined by the image of the parameter. -/
@[ext] theorem parameterRingHom_ext {R : Type*} [CommRing R] {N : ℕ}
    {f g : ParameterRing N →+* R} (h : f (parameter N) = g (parameter N)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((N : Polynomial ℤ) * (1 - Polynomial.X ^ N)))
  apply Polynomial.ringHom_ext
  · intro a
    have ha : Polynomial.C a = (a : Polynomial ℤ) := Polynomial.C_eq_intCast a
    rw [ha, map_intCast, map_intCast]
  · exact h

/-- The degree-`n + 1` Dwork pencil in projective `n`-space over the smooth parameter locus. -/
noncomputable abbrev pencil (n : ℕ) : Scheme :=
  hypersurface n (parameter (n + 1))

/-- The Dwork pencil is smooth of relative dimension `n - 1` over its parameter scheme. -/
instance smoothOfRelativeDimension_pencil (n : ℕ) :
    SmoothOfRelativeDimension (n - 1) (pencil n ↘ Spec (.of (ParameterRing (n + 1)))) :=
  smoothOfRelativeDimension_hypersurface
    (isUnit_natCast_parameterRing (n + 1)) (isUnit_one_sub_parameter_pow (n + 1))

/-- The projection of the Dwork pencil to its parameter scheme is smooth. -/
instance smooth_pencil (n : ℕ) :
    Smooth (pencil n ↘ Spec (.of (ParameterRing (n + 1)))) :=
  SmoothOfRelativeDimension.smooth (n - 1) _

/-- The map from a specialized Dwork hypersurface to the universal pencil. -/
noncomputable def pencilBaseChangeHom {R : Type} [CommRing R] (n : ℕ)
    (f : ParameterRing (n + 1) →+* R) :
    hypersurface n (f (parameter (n + 1))) ⟶ pencil n :=
  letI := f.toAlgebra
  hypersurfaceBaseChangeHom n (parameter (n + 1))

/-- Pulling the pencil back along an affine base morphism gives the specialized hypersurface. -/
theorem isPullback_pencilBaseChangeHom {R : Type} [CommRing R] (n : ℕ)
    (f : ParameterRing (n + 1) →+* R) :
    IsPullback (pencilBaseChangeHom n f)
      (hypersurface n (f (parameter (n + 1))) ↘ Spec (.of R))
      (pencil n ↘ Spec (.of (ParameterRing (n + 1)))) (Spec.map (CommRingCat.ofHom f)) := by
  let := f.toAlgebra
  exact isPullback_hypersurfaceBaseChangeHom (S := R) n (parameter (n + 1))

/-- Every geometric fibre of the Dwork pencil of positive relative dimension is integral. -/
theorem geometricallyIntegral_pencil {n : ℕ} (hn : 2 ≤ n) :
    GeometricallyIntegral (pencil n ↘ Spec (.of (ParameterRing (n + 1)))) :=
  geometricallyIntegral_hypersurface hn
    (isUnit_natCast_parameterRing (n + 1)) (isUnit_one_sub_parameter_pow (n + 1))

end Pencil

end TauCeti.Dwork

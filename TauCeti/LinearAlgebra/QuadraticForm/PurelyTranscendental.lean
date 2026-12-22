/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.ExtendScalars
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.PurelyTranscendental
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Anisotropic quadratic forms over purely transcendental extensions

An anisotropic quadratic form stays anisotropic over a purely transcendental extension
(Elman--Karpenko--Merkurjev, Lemma 7.15). Scalar extension is the coordinate extension
`QuadraticForm.extendScalars`, which keeps the mixed terms of the form in characteristic two, so
this holds in every characteristic. It also holds for degenerate forms and over finite fields:
over `𝔽₂`, the norm form `x² + x y + y²` of `𝔽₄` stays anisotropic over `𝔽₂(t)`, although it
becomes isotropic over the algebraic extension `𝔽₄`.

These are the quadratic cases of the corresponding results for forms of any degree in
`TauCeti.RingTheory.MvPolynomial.Homogeneous.PurelyTranscendental`, through the coordinate
polynomial `QuadraticMap.toMvPolynomial`.

## Main results

* `QuadraticForm.anisotropic_extendScalars_mvPolynomial_iff`,
  `QuadraticForm.anisotropic_extendScalars_polynomial_iff`: `Q` is anisotropic over the
  polynomial rings `K[T]`, in any set of variables, and `K[t]` exactly when it is anisotropic.
* `QuadraticForm.coeff_extendScalars_polynomial_of_natDegree_le`: at a vector of polynomials of
  degree at most `d`, the coefficient of the value of `Q` at `2 d` is the value of `Q` at the
  vector of coefficients at `d`.
* `QuadraticForm.natDegree_extendScalars_polynomial`: the value of an anisotropic `Q` at a vector
  of polynomials has degree exactly twice the largest degree of a coordinate. In particular it
  has even degree.
* `QuadraticForm.anisotropic_extendScalars_isFractionRing_mvPolynomial_iff`,
  `QuadraticForm.anisotropic_extendScalars_isFractionRing_polynomial_iff`: the same over the total
  rings of fractions `K(T)` of `K[T]` and `K(t)` of `K[t]` (the rational function fields when `K`
  is a domain), in any model.
* `QuadraticForm.anisotropic_extendScalars_fractionRing_mvPolynomial_iff`,
  `QuadraticForm.anisotropic_extendScalars_ratFunc_iff`: the simp forms for the models
  `FractionRing (MvPolynomial σ K)` and, for a domain `K`, the field `RatFunc K`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Lemma 7.15.
-/

public section

open QuadraticMap Polynomial

namespace QuadraticForm

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Q : QuadraticForm K (ι → K)}

/-- **Anisotropy over polynomial rings**: a quadratic form `Q` over a commutative ring `K` is
anisotropic over the polynomial ring `K[T]`, in any set `σ` of variables, exactly when it is
anisotropic over `K` (Elman--Karpenko--Merkurjev, Lemma 7.15). -/
@[simp]
theorem anisotropic_extendScalars_mvPolynomial_iff {σ : Type*} :
    (extendScalars (MvPolynomial σ K) Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_mvPolynomial_iff,
    anisotropic_toMvPolynomial_iff]

/-- **Anisotropy over a polynomial ring in one variable**: a quadratic form `Q` is anisotropic over
`K[t]` exactly when it is anisotropic over `K`. -/
@[simp]
theorem anisotropic_extendScalars_polynomial_iff :
    (extendScalars K[X] Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_polynomial_iff,
    anisotropic_toMvPolynomial_iff]

/-- **The top coefficient of a quadratic form at a polynomial vector**: if every coordinate of
`f` has degree at most `d`, then the coefficient at `2 d` of the value of `Q` at `f` is the value
of `Q` at the vector of coefficients of `f` at `d`. -/
theorem coeff_extendScalars_polynomial_of_natDegree_le (Q : QuadraticForm K (ι → K))
    {f : ι → K[X]} {d : ℕ} (hf : ∀ i, (f i).natDegree ≤ d) :
    (extendScalars K[X] Q f).coeff (2 * d) = Q fun i ↦ (f i).coeff d := by
  obtain ⟨B, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  rw [extendScalars_toQuadraticMap, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply, two_mul, finsetSum_coeff]
  conv_rhs => rw [← Matrix.toBilin'_toMatrix' B, Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, algebraMap_eq,
    coeff_mul_add_eq_of_natDegree_le ((natDegree_mul_C_le _ _).trans (hf i)) (hf j), coeff_mul_C]

/-- **The degree of an anisotropic quadratic form at a polynomial vector**: the value of an
anisotropic quadratic form `Q` at a vector `f` of polynomials has degree exactly twice the largest
degree of a coordinate of `f`. In particular it has even degree. This is the degree count behind
Elman--Karpenko--Merkurjev, Lemma 7.15. -/
theorem natDegree_extendScalars_polynomial (hQ : Q.Anisotropic) (f : ι → K[X]) :
    (extendScalars K[X] Q f).natDegree = 2 * Finset.univ.sup fun i ↦ (f i).natDegree := by
  set d := Finset.univ.sup fun i ↦ (f i).natDegree with hd
  have hle (i : ι) : (f i).natDegree ≤ d :=
    Finset.le_sup (f := fun i ↦ (f i).natDegree) (Finset.mem_univ i)
  have hdeg : (extendScalars K[X] Q f).natDegree ≤ 2 * d := by
    rw [extendScalars_apply_eq_aeval]
    exact MvPolynomial.aeval_natDegree_le _ Q.totalDegree_toMvPolynomial_le _ hle
  by_cases hf0 : f = 0
  · simp [hd, hf0]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hf0
  -- the coefficient at `2 d` is the value of `Q` at the vector of coefficients at `d`
  refine natDegree_eq_of_le_of_coeff_ne_zero hdeg fun h ↦ hj ?_
  rw [coeff_extendScalars_polynomial_of_natDegree_le Q hle] at h
  have hc (i : ι) : (f i).coeff d = 0 := congr_fun (hQ _ h) i
  -- a coordinate of the largest degree `d` has leading coefficient zero, so `d = 0`
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i ↦ (f i).natDegree
  have hfi : f i = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← hi, ← hd, hc])
  have hd0 : d = 0 := by rw [hd, hi, hfi, natDegree_zero]
  rw [eq_C_of_natDegree_le_zero (p := f j) (hd0 ▸ hle j), ← hd0, hc, C_0, Pi.zero_apply]

/-- **Anisotropic forms stay anisotropic over purely transcendental extensions**
(Elman--Karpenko--Merkurjev, Lemma 7.15): a quadratic form `Q` over a commutative ring `K` is
anisotropic over the total ring of fractions `L = K(T)` of `K[T]` (the rational function field when
`K` is a domain), in any set `σ` of variables, exactly when it is anisotropic over `K`. -/
theorem anisotropic_extendScalars_isFractionRing_mvPolynomial_iff (σ L : Type*) [CommRing L]
    [Algebra K L] [Algebra (MvPolynomial σ K) L] [IsScalarTower K (MvPolynomial σ K) L]
    [IsFractionRing (MvPolynomial σ K) L] :
    (extendScalars L Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_isFractionRing_mvPolynomial_iff σ L,
    anisotropic_toMvPolynomial_iff]

/-- **Anisotropic forms stay anisotropic over a rational function field in one variable**
(Elman--Karpenko--Merkurjev, Lemma 7.15): a quadratic form `Q` is anisotropic over the total ring
of fractions `L = K(t)` of `K[t]` (the rational function field when `K` is a domain) exactly when
it is anisotropic over `K`. -/
theorem anisotropic_extendScalars_isFractionRing_polynomial_iff (L : Type*) [CommRing L]
    [Algebra K L] [Algebra K[X] L] [IsScalarTower K K[X] L] [IsFractionRing K[X] L] :
    (extendScalars L Q).Anisotropic ↔ Q.Anisotropic := by
  rw [anisotropic_extendScalars_iff_map_toMvPolynomial,
    Q.toMvPolynomial_isHomogeneous.anisotropic_map_algebraMap_isFractionRing_polynomial_iff L,
    anisotropic_toMvPolynomial_iff]

/-- The simp form of `anisotropic_extendScalars_isFractionRing_mvPolynomial_iff` for the model
`FractionRing (MvPolynomial σ K)` of `K(T)`. -/
@[simp]
theorem anisotropic_extendScalars_fractionRing_mvPolynomial_iff {σ : Type*} :
    (extendScalars (FractionRing (MvPolynomial σ K)) Q).Anisotropic ↔ Q.Anisotropic :=
  anisotropic_extendScalars_isFractionRing_mvPolynomial_iff σ _

/-- The simp form of `anisotropic_extendScalars_isFractionRing_polynomial_iff` for the field
`RatFunc K` of rational functions over a domain `K`. -/
@[simp]
theorem anisotropic_extendScalars_ratFunc_iff [IsDomain K] :
    (extendScalars (RatFunc K) Q).Anisotropic ↔ Q.Anisotropic :=
  anisotropic_extendScalars_isFractionRing_polynomial_iff _

end QuadraticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.UpdateCol
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Adjugate

/-!
# Polynomial representations of `GLₙ` and nonnegative torus weights

A rational representation of `GLₙ` over a field `k` is *polynomial* if its coaction takes values
in the polynomial matrix coordinates `k[xᵢⱼ] ⊆ k[xᵢⱼ][1 / det] = O(GLₙ)`. By
`TauCeti.GeneralLinear.existsUnique_matrixMonoidComodule_iff` this means that it extends,
necessarily uniquely, to a rational representation of the monoid of `n × n` matrices. This file
proves that polynomial representations are detected on the diagonal torus `T`: a rational
`GLₙ`-module is polynomial if and only if each of its `T`-weights, an element of the character
lattice `ℤⁿ`, lies in `ℕⁿ`.

One direction is a computation on the torus. Over the rational functions `k(t)`, the matrix
`diag(1, …, t, …, 1)` with `t` in position `i` acts on a vector of weight `χ` by `t ^ χᵢ`, while
a polynomial coefficient function takes a polynomial value at this matrix.

For the converse, let `a` be the coefficient matrix of a module with a finite basis and
nonnegative weights, and let `X` be the generic matrix, with determinant `d` and principal
cofactors `cᵢ = adj X i i`. By `Matrix.mul_updateCol_one_adjugate`,
`X = G * diag(1, …, d, …, 1) * W⁻¹` for polynomial matrices `G` and `W` of determinant `cᵢ`. The
matrix `a` is multiplicative, and `a(diag(1, …, d, …, 1))` is polynomial in `d` because the
weights are nonnegative in the `i`-th coordinate. So the entries of `a(X)`, which are the entries
of `a` regarded as fractions, lie in `k[xᵢⱼ][1 / cᵢ]`, and this holds for every `i`. The principal
cofactors have no common factor (`Matrix.dvd_of_forall_dvd_adjugate_mvPolynomialX_pow_mul`), so
the entries of `a` are polynomials. Geometrically, the coefficients are regular on `GLₙ` and on
each open set `cᵢ ≠ 0` of the space of matrices, hence away from a closed subset of codimension
two. This step needs only that the base ring is a unique factorization domain. Over a field, a
general module is the union of its finite-dimensional subcomodules, whose weights are weights of
the module.

The character lattice of the diagonal torus is written multiplicatively, as in
`TauCeti.GeneralLinear.diagonalTorusCoordinateMap`; `Multiplicative.toAdd χ` is the exponent
vector of the weight `χ`. All statements hold for every `n`, including `n = 0`, and for the zero
module.

## Main results

* `TauCeti.GeneralLinear.generalLinearToPoint_apply_mem`: a point of `GLₙ` whose matrix and
  inverse determinant lie in a subalgebra takes values in that subalgebra.
* `TauCeti.GeneralLinear.coefficientMatrix_mem_range_polynomialCoordinateBialgHom`: over a
  unique factorization domain, if the weights of a module with a finite basis are nonnegative, its
  coefficient matrix has polynomial entries.
* `TauCeti.GeneralLinear.zero_le_toAdd_of_weightSpace_ne_bot`: the weights of a polynomial
  representation are nonnegative.
* `TauCeti.GeneralLinear.existsUnique_matrixMonoidComodule_iff_forall_weight_nonneg`: **a
  rational `GLₙ`-module over a field is polynomial exactly when its torus weights are
  nonnegative.**

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§2--3.
* J. C. Jantzen, *Representations of Algebraic Groups* (2nd ed.), Part II, Chapter A.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

universe u

section Subalgebra

variable {R : Type u} [CommRing R] {n : ℕ} {B : Type*} [CommRing B] [Algebra R B]
  (S : Subalgebra R B)

/-- A polynomial expression in elements of a subalgebra lies in the subalgebra. -/
private theorem aeval_mem_of_forall_mem {σ : Type*} {x : σ → B} (hx : ∀ a, x a ∈ S)
    (p : MvPolynomial σ R) :
    MvPolynomial.aeval x p ∈ S := by
  have hle : (MvPolynomial.aeval x : MvPolynomial σ R →ₐ[R] B).range ≤ S := by
    rw [MvPolynomial.aeval_range]
    exact Algebra.adjoin_le (Set.range_subset_iff.mpr hx)
  exact hle ⟨p, rfl⟩

/-- **A point of `GLₙ` defined over a subalgebra takes its values there.** If the entries of an
invertible matrix `g` and the inverse of its determinant lie in a subalgebra `S`, then the point
of `GLₙ` attached to `g` sends every coordinate function into `S`. -/
theorem generalLinearToPoint_apply_mem {g : Matrix.GeneralLinearGroup (Fin n) B}
    (hg : ∀ i j, g.val i j ∈ S) (hdet : (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : B) ∈ S)
    (f : coordinateHopfAlgebra R n) : (generalLinearToPoint (R := R) n g).ofConv f ∈ S := by
  obtain ⟨m, p, hmp⟩ := exists_mul_det_genericMatrix_pow_eq R n f
  have hval := congrArg (generalLinearToPoint (R := R) n g).ofConv hmp
  rw [map_mul, map_pow, generalLinearToPoint_det, generalLinearToPoint_coordinateRingMap] at hval
  have hf : (generalLinearToPoint (R := R) n g).ofConv f =
      MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2) p *
        (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : B) ^ m := by
    rw [← hval, mul_assoc, ← mul_pow, ← Matrix.GeneralLinearGroup.val_det_apply, Units.mul_inv,
      one_pow, mul_one]
  rw [hf]
  exact S.mul_mem (aeval_mem_of_forall_mem S (x := fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2)
    (fun ij ↦ hg ij.1 ij.2) p) (S.pow_mem hdet m)

/-- The invertible matrices defined over a subalgebra are stable under inversion: the entries of
the inverse are the entries of the adjugate divided by the determinant. -/
private theorem inv_mem_of_forall_mem {g : Matrix.GeneralLinearGroup (Fin n) B}
    (hg : ∀ i j, g.val i j ∈ S)
    (hdet : (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : B) ∈ S) :
    (∀ i j, (g⁻¹).val i j ∈ S) ∧ (↑(Matrix.GeneralLinearGroup.det g⁻¹)⁻¹ : B) ∈ S := by
  have hx (ij : Fin n × Fin n) : g.val ij.1 ij.2 ∈ S := hg ij.1 ij.2
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hentry : (g⁻¹).val i j = (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : B) *
        MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2)
          ((Matrix.mvPolynomialX (Fin n) (Fin n) R).adjugate i j) := by
      rw [Matrix.aeval_adjugate_mvPolynomialX, Matrix.coe_units_inv, Matrix.inv_def,
        ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_unit, Matrix.smul_apply,
        smul_eq_mul]
    rw [hentry]
    exact S.mul_mem hdet (aeval_mem_of_forall_mem S hx _)
  · have hdet' : (↑(Matrix.GeneralLinearGroup.det g⁻¹)⁻¹ : B) =
        MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2)
          (Matrix.mvPolynomialX (Fin n) (Fin n) R).det := by
      rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval, map_inv, inv_inv,
        Matrix.GeneralLinearGroup.val_det_apply]
    rw [hdet']
    exact aeval_mem_of_forall_mem S hx _

/-- The character of the diagonal torus of `GLₙ` sending a weight to the power of the unit `s`
given by its `i`-th coordinate: the character through which the diagonal matrix with `s` in
position `i` and `1` elsewhere acts on a weight space. -/
private noncomputable def coordinateCharacter (i : Fin n) (s : Bˣ) :
    Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Bˣ :=
  (zpowersHom Bˣ s).comp (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (ULift.up i)))

private theorem coordinateCharacter_apply (i : Fin n) (s : Bˣ)
    (χ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
    coordinateCharacter i s χ = s ^ Multiplicative.toAdd χ (ULift.up i) :=
  rfl

/-- The point of `GLₙ` given by the diagonal matrix with `s` in position `i` and `1` elsewhere
factors through the diagonal torus, as the point of the torus attached to
`coordinateCharacter i s`. -/
private theorem diagonalPoint_update_one (i : Fin n) (s : Bˣ) :
    (diagonalPoint (R := R) (Function.update (1 : Fin n → Bˣ) i s)).ofConv =
      (DiagonalizableGroup.point (R := R) (coordinateCharacter i s)).comp
        (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toAlgHom := by
  apply coordinateHopfAlgebra_algHom_ext
  intro a b
  have hdiag := congrFun (congrFun (map_genericMatrix_diagonalPoint (R := R)
    (Function.update (1 : Fin n → Bˣ) i s)) a) b
  rw [Matrix.map_apply, genericMatrix_apply] at hdiag
  rw [hdiag, AlgHom.comp_apply, BialgHom.coe_toAlgHom, diagonalTorusCoordinateMap_X,
    Matrix.diagonal_apply]
  split_ifs with hab
  · rw [DiagonalizableGroup.point_single_one, coordinateCharacter_apply, toAdd_ofAdd,
      Finsupp.single_apply]
    rcases eq_or_ne a i with rfl | hai
    · simp
    · simp [hai]
  · rw [map_zero]

variable {M : Type*} [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  {ι : Type*}

/-- If the weights of a comodule are nonnegative in the `i`-th coordinate, the diagonal matrix
with `s` in position `i` and `1` elsewhere acts by a matrix with entries polynomial in `s`: the
entries of the coefficient matrix take values in every subalgebra containing `s`. -/
private theorem diagonalPoint_update_one_coefficientMatrix_mem (b : Module.Basis ι R M)
    (i : Fin n)
    (hM : ∀ χ, DiagonalizableGroup.weightSpace M
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom χ ≠ ⊥ →
        0 ≤ Multiplicative.toAdd χ (ULift.up i))
    {s : Bˣ} (hs : (s : B) ∈ S) (r c : ι) :
    (diagonalPoint (R := R) (Function.update (1 : Fin n → Bˣ) i s)).ofConv
      (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r c) ∈ S := by
  have hle : Submodule.span R ((fun χ ↦ MonoidAlgebra.single χ (1 : R)) ''
      {χ | DiagonalizableGroup.weightSpace M
        (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom χ ≠ ⊥}) ≤
      (Subalgebra.toSubmodule S).comap
        (DiagonalizableGroup.point (R := R) (coordinateCharacter i s)).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hM χ hχ)
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply,
      DiagonalizableGroup.point_single_one, coordinateCharacter_apply, hm, zpow_natCast,
      Units.val_pow_eq_pow_val]
    exact S.pow_mem hs m
  rw [diagonalPoint_update_one, AlgHom.comp_apply, Comodule.coefficientMatrix_apply]
  exact hle (DiagonalizableGroup.map_matrixCoefficient_mem_span_single
    (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom (b.coord r) (b c))

/-- On a weight vector, the diagonal matrix with `s` in position `i` and `1` elsewhere acts
through the `i`-th coordinate of the weight: its value on a matrix coefficient of a vector of
weight `χ` is the corresponding power of `s`. -/
private theorem diagonalPoint_update_one_matrixCoefficient (i : Fin n) (s : Bˣ)
    {χ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : M}
    (hv : v ∈ DiagonalizableGroup.weightSpace M
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom χ) (φ : Module.Dual R M) :
    (diagonalPoint (R := R) (Function.update (1 : Fin n → Bˣ) i s)).ofConv
        (Comodule.matrixCoefficient (R := R) (C := coordinateHopfAlgebra R n) φ v) =
      φ v • ((s ^ Multiplicative.toAdd χ (ULift.up i) : Bˣ) : B) := by
  rw [diagonalPoint_update_one, AlgHom.comp_apply]
  exact (congrArg (DiagonalizableGroup.point (R := R) (coordinateCharacter i s))
    (DiagonalizableGroup.map_matrixCoefficient_of_mem_weightSpace
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom hv φ)).trans (by
    rw [map_smul, DiagonalizableGroup.point_single_one, coordinateCharacter_apply])

/-- The diagonal matrix with `s` in position `i` and `1` elsewhere has entries in every subalgebra
containing `s`, so polynomial coordinate functions take values there. -/
private theorem diagonalPoint_update_one_coordinateRingMap_mem (i : Fin n) {s : Bˣ}
    (hs : (s : B) ∈ S) (p : MatrixMonoid.CoordinateRing R (Fin n)) :
    (diagonalPoint (R := R) (Function.update (1 : Fin n → Bˣ) i s)).ofConv
      (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p)) ∈ S := by
  rw [diagonalPoint_def, pointsMulEquiv_symm_apply, generalLinearToPoint_coordinateRingMap]
  refine aeval_mem_of_forall_mem S (fun ij ↦ ?_) p
  rw [diagGL_coe, Matrix.diagonal_apply]
  split_ifs
  · rcases eq_or_ne ij.1 i with h | h
    · rw [h, Function.update_self]
      exact hs
    · rw [Function.update_of_ne h, Pi.one_apply, Units.val_one]
      exact S.one_mem
  · exact S.zero_mem

/-- The value of a convolution product of points on a coefficient-matrix entry is the
corresponding entry of the product of the two matrices of values. -/
private theorem convMul_coefficientMatrix [Fintype ι] (b : Module.Basis ι R M)
    (f g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) (r c : ι) :
    (f * g).ofConv (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r c) =
      ∑ j, f.ofConv (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r j) *
        g.ofConv (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b j c) := by
  rw [AlgHom.convMul_apply, Comodule.comul_coefficientMatrix_eq_sum, map_sum]
  simp

/-- **Coefficients along a torus coordinate.** Let `M` be a rational `GLₙ`-module with a finite
basis whose torus weights are nonnegative in the `i`-th coordinate, and let `g₁` and `g₂` be
invertible matrices defined over a subalgebra `S`, in the sense that their entries and inverse
determinants lie in `S`. Then for every unit `s` lying in `S`, the matrix
`g₁ * diag(1, …, s, …, 1) * g₂` acts on `M` by a matrix with entries in `S`, even though the
inverse of `s` need not lie in `S`. -/
private theorem generalLinearToPoint_mul_diagGL_mul_coefficientMatrix_mem [Finite ι]
    (b : Module.Basis ι R M) (i : Fin n)
    (hM : ∀ χ, DiagonalizableGroup.weightSpace M
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom χ ≠ ⊥ →
        0 ≤ Multiplicative.toAdd χ (ULift.up i))
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) B} (hg₁ : ∀ a b, g₁.val a b ∈ S)
    (hdet₁ : (↑(Matrix.GeneralLinearGroup.det g₁)⁻¹ : B) ∈ S) (hg₂ : ∀ a b, g₂.val a b ∈ S)
    (hdet₂ : (↑(Matrix.GeneralLinearGroup.det g₂)⁻¹ : B) ∈ S) {s : Bˣ} (hs : (s : B) ∈ S)
    (r c : ι) :
    (generalLinearToPoint (R := R) n
        (g₁ * diagGL (Function.update (1 : Fin n → Bˣ) i s) * g₂)).ofConv
      (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r c) ∈ S := by
  cases nonempty_fintype ι
  have hpoint : generalLinearToPoint (R := R) n
      (g₁ * diagGL (Function.update (1 : Fin n → Bˣ) i s) * g₂) =
        generalLinearToPoint (R := R) n g₁ *
          diagonalPoint (R := R) (Function.update (1 : Fin n → Bˣ) i s) *
            generalLinearToPoint (R := R) n g₂ := by
    rw [diagonalPoint_def, ← pointsMulEquiv_symm_apply, ← pointsMulEquiv_symm_apply,
      ← pointsMulEquiv_symm_apply, map_mul, map_mul]
  rw [hpoint, convMul_coefficientMatrix]
  refine S.sum_mem fun j _ ↦ S.mul_mem ?_ (generalLinearToPoint_apply_mem S hg₂ hdet₂ _)
  rw [convMul_coefficientMatrix]
  exact S.sum_mem fun l _ ↦ S.mul_mem (generalLinearToPoint_apply_mem S hg₁ hdet₁ _)
    (diagonalPoint_update_one_coefficientMatrix_mem S b i hM hs l j)

end Subalgebra

section Domain

variable {R : Type u} [CommRing R] {n : ℕ}

section Away

variable {A K : Type*} [CommRing A] [Algebra R A] [Field K] [Algebra R K] (ev : A →ₐ[R] K)
  {c : A} (hc : ev c ≠ 0)

/-- The extension of a homomorphism into a field to the localization away from an element with
nonzero image. Its range consists of the fractions `ev q / ev c ^ N`. -/
private noncomputable def awayLift : Localization.Away c →ₐ[R] K :=
  IsLocalization.Away.liftAlgHom (S := Localization.Away c) c (f := ev) hc.isUnit

private theorem awayLift_algebraMap (a : A) :
    awayLift ev hc (algebraMap A (Localization.Away c) a) = ev a := by
  rw [awayLift, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private theorem apply_mem_range_awayLift (a : A) : ev a ∈ (awayLift ev hc).range :=
  (AlgHom.mem_range _).mpr ⟨_, awayLift_algebraMap ev hc a⟩

private theorem inv_mem_range_awayLift : (ev c)⁻¹ ∈ (awayLift ev hc).range :=
  (AlgHom.mem_range _).mpr ⟨IsLocalization.Away.invSelf c, eq_inv_of_mul_eq_one_right (by
    rw [← awayLift_algebraMap ev hc c, ← map_mul, IsLocalization.Away.mul_invSelf, map_one])⟩

private theorem exists_mul_pow_eq_of_mem_range_awayLift {x : K}
    (hx : x ∈ (awayLift ev hc).range) : ∃ (N : ℕ) (q : A), x * ev c ^ N = ev q := by
  obtain ⟨z, rfl⟩ := (AlgHom.mem_range _).mp hx
  obtain ⟨N, q, hq⟩ := IsLocalization.Away.surj c z
  exact ⟨N, q, by
    rw [← awayLift_algebraMap ev hc c, ← awayLift_algebraMap ev hc q, ← map_pow, ← map_mul, hq]⟩

end Away

variable {M : Type*} [AddCommGroup M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  {ι : Type*}

/-- Evaluated at a generic matrix with entries in a field `K`, the coefficients of a rational
`GLₙ`-module whose weights are nonnegative in the `i`-th coordinate have denominators that are
powers of the `i`-th principal cofactor. The generic matrix `X` satisfies
`X = G * diag(1, …, det X, …, 1) * W⁻¹` with `G` and `W` polynomial matrices whose determinant is
that cofactor, by `Matrix.mul_updateCol_one_adjugate`. -/
private theorem genericPoint_coefficientMatrix_mem [Finite ι] (b : Module.Basis ι R M) (i : Fin n)
    (hM : ∀ χ, DiagonalizableGroup.weightSpace M
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom χ ≠ ⊥ →
        0 ≤ Multiplicative.toAdd χ (ULift.up i))
    {K : Type*} [Field K] [Algebra R K] (ev : MvPolynomial (Fin n × Fin n) R →ₐ[R] K)
    (hd : ((Matrix.mvPolynomialX (Fin n) (Fin n) R).map ev).det ≠ 0)
    (hc : ev ((Matrix.mvPolynomialX (Fin n) (Fin n) R).adjugate i i) ≠ 0) (r c : ι) :
    (generalLinearToPoint (R := R) n (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd)).ofConv
      (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r c) ∈
        (awayLift ev hc).range := by
  set X := Matrix.mvPolynomialX (Fin n) (Fin n) R
  have hG : ((X.updateCol i (Pi.single i 1)).map ev).det ≠ 0 := by
    rwa [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, Matrix.det_updateCol_single_one]
  have hW : (((1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R)).updateCol i
      fun j ↦ X.adjugate j i).map ev).det ≠ 0 := by
    rwa [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, Matrix.det_one_updateCol]
  have hd' : ev X.det ≠ 0 := by rwa [AlgHom.map_det, AlgHom.mapMatrix_apply]
  have hval (Z : Matrix (Fin n) (Fin n) K) (hZ : Z.det ≠ 0) :
      (Matrix.GeneralLinearGroup.mkOfDetNeZero Z hZ).val = Z := rfl
  -- The factorisation of the generic matrix, read in the group of invertible matrices over `K`.
  have hdiag : (diagGL (Function.update (1 : Fin n → Kˣ) i (Units.mk0 _ hd'))).val =
      ev.mapMatrix (Matrix.diagonal (Function.update 1 i X.det)) := by
    rw [diagGL_coe, AlgHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ev)]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  have hfac : Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd =
      Matrix.GeneralLinearGroup.mkOfDetNeZero _ hG *
        diagGL (Function.update (1 : Fin n → Kˣ) i (Units.mk0 _ hd')) *
          (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hW)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hdiag]
    have hmul := congrArg ev.mapMatrix (Matrix.mul_updateCol_one_adjugate X i)
    rw [map_mul, map_mul] at hmul
    exact hmul
  -- Both polynomial factors are invertible over the fractions with cofactor denominators.
  obtain ⟨hWinv, hWdet⟩ := inv_mem_of_forall_mem (awayLift ev hc).range
    (g := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hW)
    (fun a b ↦ apply_mem_range_awayLift ev hc _) (by
      rw [Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply, hval,
        ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, Matrix.det_one_updateCol]
      exact inv_mem_range_awayLift ev hc)
  rw [hfac]
  exact generalLinearToPoint_mul_diagGL_mul_coefficientMatrix_mem _ b i hM
    (fun a b ↦ apply_mem_range_awayLift ev hc _) (by
      rw [Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply, hval,
        ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, Matrix.det_updateCol_single_one]
      exact inv_mem_range_awayLift ev hc)
    hWinv hWdet (apply_mem_range_awayLift ev hc _) r c

/-- For a rational `GLₙ`-module whose weights are nonnegative in the `i`-th coordinate, a power of
the `i`-th principal cofactor of the generic matrix clears the determinant denominator of every
coefficient. -/
private theorem exists_det_pow_dvd_adjugate_pow_mul [IsDomain R] [Finite ι]
    (b : Module.Basis ι R M)
    (i : Fin n)
    (hM : ∀ χ, DiagonalizableGroup.weightSpace M
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom χ ≠ ⊥ →
        0 ≤ Multiplicative.toAdd χ (ULift.up i))
    (r c : ι) {m : ℕ} {p : MvPolynomial (Fin n × Fin n) R}
    (hmp : Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r c *
        (genericMatrix R n).det ^ m =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p)) :
    ∃ N : ℕ, (Matrix.mvPolynomialX (Fin n) (Fin n) R).det ^ m ∣
      (Matrix.mvPolynomialX (Fin n) (Fin n) R).adjugate i i ^ N * p := by
  set X := Matrix.mvPolynomialX (Fin n) (Fin n) R
  let ev : MvPolynomial (Fin n × Fin n) R →ₐ[R] FractionRing (MvPolynomial (Fin n × Fin n) R) :=
    IsScalarTower.toAlgHom R _ _
  have hinj : Function.Injective ev := IsFractionRing.injective _ _
  have hd' : ev X.det ≠ 0 :=
    (map_ne_zero_iff ev hinj).mpr (Matrix.det_mvPolynomialX_ne_zero (Fin n) R)
  have hd : (X.map ev).det ≠ 0 := by rwa [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  have hc : ev (X.adjugate i i) ≠ 0 :=
    (map_ne_zero_iff ev hinj).mpr (Matrix.adjugate_mvPolynomialX_apply_self_ne_zero i)
  obtain ⟨N, q, hq⟩ := exists_mul_pow_eq_of_mem_range_awayLift ev hc
    (genericPoint_coefficientMatrix_mem b i hM ev hd hc r c)
  -- The generic point restricts to `ev` on polynomial coordinates.
  have hval := congrArg
    (generalLinearToPoint (R := R) n (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd)).ofConv hmp
  have hdet : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd).val.det = ev X.det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
    rfl
  have haeval : MvPolynomial.aeval (fun ij : Fin n × Fin n ↦
      (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd).val ij.1 ij.2) p = ev p :=
    (DFunLike.congr_fun (MvPolynomial.aeval_unique ev) p).symm
  rw [map_mul, map_pow, generalLinearToPoint_det, generalLinearToPoint_coordinateRingMap, hdet,
    haeval] at hval
  refine ⟨N, q, hinj ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, ← hval, ← hq]
  ring

/-- **Nonnegative weights give polynomial coefficients.** Over a unique factorization domain, if
every weight of a rational `GLₙ`-module with a finite basis, with respect to the diagonal torus,
has nonnegative coordinates, then every entry of its coefficient matrix is a polynomial in the
matrix entries. -/
theorem coefficientMatrix_mem_range_polynomialCoordinateBialgHom [IsDomain R]
    [UniqueFactorizationMonoid R] [Finite ι] (b : Module.Basis ι R M)
    (hM : ∀ χ, DiagonalizableGroup.weightSpace M
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom χ ≠ ⊥ →
        0 ≤ Multiplicative.toAdd χ)
    (r c : ι) :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r c ∈
      LinearMap.range (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap := by
  obtain ⟨m, p, hmp⟩ := exists_mul_det_genericMatrix_pow_eq R n
    (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b r c)
  -- The principal cofactors have no common factor, so the determinant power divides `p`.
  have hdvd : (Matrix.mvPolynomialX (Fin n) (Fin n) R).det ^ m ∣ p := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · rw [Matrix.det_isEmpty, one_pow]
      exact one_dvd p
    · exact Matrix.dvd_of_forall_dvd_adjugate_mvPolynomialX_pow_mul fun i ↦
        exists_det_pow_dvd_adjugate_pow_mul b i (fun χ hχ ↦ hM χ hχ (ULift.up i)) r c hmp
  obtain ⟨p', rfl⟩ := hdvd
  refine ⟨MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n) p', ?_⟩
  rw [← ((isUnit_det_genericMatrix R n).pow m).mul_left_inj, hmp, CoalgHom.coe_toLinearMap,
    BialgHom.toCoalgHom_apply, polynomialCoordinateBialgHom_apply, map_mul, map_mul, map_pow,
    map_pow, det_genericMatrix, determinantGroupLike_val, det_localizedGenericMatrix, mul_comm]

end Domain

section Field

variable {k : Type u} [Field k] {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
  [Comodule k (coordinateHopfAlgebra k n) M]

/-- **Polynomial representations have nonnegative weights.** If the coaction of a rational
`GLₙ`-module takes values in polynomial matrix coordinates, then every weight with respect to the
diagonal torus has nonnegative coordinates: the diagonal matrix `diag(1, …, T, …, 1)` over the
rational functions in `T` acts on a vector of weight `χ` by the power of `T` given by the `i`-th
coordinate of `χ`, which must be a polynomial in `T`. No finiteness is assumed. -/
theorem zero_le_toAdd_of_weightSpace_ne_bot
    (hM : ∀ m, Comodule.coact (R := k) (C := coordinateHopfAlgebra k n) m ∈
      LinearMap.range ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor M))
    {χ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (hχ : DiagonalizableGroup.weightSpace M
      (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom χ ≠ ⊥) :
    0 ≤ Multiplicative.toAdd χ := by
  rw [Finsupp.le_def]
  rintro ⟨i⟩
  by_contra hneg
  obtain ⟨m, hm⟩ := Int.eq_negSucc_of_lt_zero (not_le.mp hneg)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hχ
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k M, φ v ≠ 0 := by
    by_contra h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff k v).mp (by simpa using h))
  -- The matrix coefficient of the weight vector `v` against `φ` is a polynomial `p`.
  obtain ⟨y, hy⟩ := hM v
  obtain ⟨p, hp⟩ := (MatrixMonoid.coordinateBialgebraAlgEquiv k (Fin n)).surjective
    (TensorProduct.lid k _ (TensorProduct.map φ LinearMap.id y))
  have hnat := LinearMap.congr_fun (TensorProduct.ext' fun a c ↦ by simp :
    (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id ∘ₗ
        (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor M =
      (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap ∘ₗ
        (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id) y
  have hcoeff : coordinateHopfAlgebraAlgEquiv k n (coordinateRingMap k n p) =
      Comodule.matrixCoefficient (R := k) (C := coordinateHopfAlgebra k n) φ v := by
    rw [← polynomialCoordinateBialgHom_apply, hp, Comodule.matrixCoefficient_def, ← hy]
    exact hnat.symm
  -- Its value at `diag(1, …, T, …, 1)` is therefore a polynomial in `T`.
  have hmem := diagonalPoint_update_one_coordinateRingMap_mem
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).range i
    (s := Units.mk0 RatFunc.X RatFunc.X_ne_zero)
    ((AlgHom.mem_range _).mpr ⟨Polynomial.X, RatFunc.algebraMap_X⟩) p
  rw [hcoeff, diagonalPoint_update_one_matrixCoefficient i _ hv φ, hm, zpow_negSucc,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0] at hmem
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).mp hmem
  -- But that value is a nonzero multiple of a negative power of `T`.
  have hpoly : q * Polynomial.X ^ (m + 1) = Polynomial.C (φ v) := by
    apply RatFunc.algebraMap_injective k
    rw [map_mul, map_pow, RatFunc.algebraMap_X, ← IsScalarTower.toAlgHom_apply k, hq,
      smul_mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), Algebra.smul_def, mul_one,
      IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k), Polynomial.algebraMap_eq]
  exact hφ (by simpa using (congrArg (Polynomial.eval 0) hpoly).symm)

variable (k n M) in
/-- **A rational `GLₙ`-module is polynomial exactly when its torus weights are nonnegative.**
Over a field, a rational representation of `GLₙ` extends to a rational representation of the
monoid of `n × n` matrices, necessarily uniquely, if and only if every weight with respect to the
diagonal torus lies in `ℕⁿ ⊆ ℤⁿ`. The module need not be finite-dimensional: it is the union of
its finite-dimensional subcomodules, whose weights are weights of the whole module. -/
theorem existsUnique_matrixMonoidComodule_iff_forall_weight_nonneg :
    (∃! σ : Comodule k (MatrixMonoid.coordinateBialgebra k (Fin n)) M,
      (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor M ∘ₗ σ.coact =
        Comodule.coact (R := k) (C := coordinateHopfAlgebra k n)) ↔
      ∀ χ, DiagonalizableGroup.weightSpace M
        (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom χ ≠ ⊥ →
          0 ≤ Multiplicative.toAdd χ := by
  rw [existsUnique_matrixMonoidComodule_iff]
  refine ⟨fun h _ hχ ↦ zero_le_toAdd_of_weightSpace_ne_bot h hχ, fun h m ↦ ?_⟩
  -- Pass to a finite-dimensional subcomodule containing `m`; its weights are weights of `M`.
  obtain ⟨N, hfin, hm⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k)
    (C := coordinateHopfAlgebra k n) m
  have : Module.Finite k N := hfin
  have hN (χ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ))
      (hχ : DiagonalizableGroup.weightSpace N
        (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom χ ≠ ⊥) :
      0 ≤ Multiplicative.toAdd χ := h χ fun hbot ↦ hχ (by
    rw [DiagonalizableGroup.weightSpace_subcomodule, hbot, Submodule.comap_bot,
      LinearMap.ker_eq_bot]
    exact Subtype.val_injective)
  obtain ⟨y, hy⟩ := (existsUnique_matrixMonoidComodule_iff k n N).mp
    ((existsUnique_matrixMonoidComodule_iff_coefficientMatrix k n N (Module.finBasis k N)).mpr
      fun r c ↦ coefficientMatrix_mem_range_polynomialCoordinateBialgHom _ hN r c) ⟨m, hm⟩
  refine ⟨(SMulMemClass.subtype N).rTensor _ y, ?_⟩
  rw [← Subcomodule.subtype_rTensor_coact N ⟨m, hm⟩, ← hy]
  simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

end Field

end TauCeti.GeneralLinear

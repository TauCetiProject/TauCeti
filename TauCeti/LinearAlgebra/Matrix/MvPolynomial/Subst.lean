/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Substituting `A * X * B` for the generic matrix

Let `R` be a commutative semiring and `m`, `n` finite index types. For matrices `A : Matrix m m R`
and `B : Matrix n n R`, the substitution `f ↦ f (A * X * B)` is an algebra endomorphism of the
polynomial functions `MvPolynomial (m × n) R` in the entries of an `m × n` matrix. It preserves
homogeneous components, and composing two substitutions multiplies the outer factors. For a finite
index type `ι` (the case `m = n = ι`), `GL_ι(R) × GL_ι(R)` acts on `MvPolynomial (ι × ι) R` by

`((g₁, g₂) • f)(X) = f (g₁⁻¹ * X * g₂)`.

The diagonal case `(g, g)` is conjugation of the generic matrix, `f ↦ f (g⁻¹ * X * g)`. It is a left
action of `GL_ι(R)` by algebra endomorphisms.

## Main definitions

* `Matrix.mvPolynomialSubst A B`: the algebra endomorphism `f ↦ f (A * X * B)` of
  `MvPolynomial (m × n) R`.
* `TauCeti.mvPolynomialMatrixRep R ι`: the representation of `GL ι R × GL ι R` on
  `MvPolynomial (ι × ι) R` by `(g₁, g₂) • f = f (g₁⁻¹ * X * g₂)`.
* `Matrix.GeneralLinearGroup.conjSubst g`: the conjugation `f ↦ f (g⁻¹ * X * g)`.

## Main results

* `Matrix.aeval_mvPolynomialSubst`: evaluating `f (A * X * B)` at `Z` evaluates `f` at
  `A * Z * B`.
* `Matrix.mvPolynomialSubst_comp_mvPolynomialSubst`: composition of substitutions.
* `MvPolynomial.IsHomogeneous.mvPolynomialSubst`: substitution preserves homogeneous components.
* `Matrix.GeneralLinearGroup.aeval_conjSubst`: evaluating `f (g⁻¹ * X * g)` at `Z` evaluates `f` at
  `g⁻¹ * Z * g`.
* `Matrix.GeneralLinearGroup.conjSubst_one`, `Matrix.GeneralLinearGroup.conjSubst_mul`:
  conjugation is a left action.

The conjugation is `New.Average.conjSubst` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(Apache 2.0, Copyright 2026 Anthropic, PBC), with the inverse there taken through `ι`.
-/

public section

open MvPolynomial

namespace Matrix

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- The substitution of `A * X * B` for the generic matrix `X`: the algebra endomorphism of the
polynomial functions in the entries of an `m × n` matrix sending `f` to `X ↦ f (A * X * B)`. -/
noncomputable def mvPolynomialSubst (A : Matrix m m R) (B : Matrix n n R) :
    MvPolynomial (m × n) R →ₐ[R] MvPolynomial (m × n) R :=
  aeval fun p ↦ (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R))
    p.1 p.2

/-- The defining formula of `Matrix.mvPolynomialSubst`. -/
theorem mvPolynomialSubst_apply (A : Matrix m m R) (B : Matrix n n R) (f : MvPolynomial (m × n) R) :
    mvPolynomialSubst A B f = aeval (fun p ↦
      (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R)) p.1 p.2)
        f := (rfl)

/-- Substitution replaces the variable `X (i, j)` by the `(i, j)` entry of `A * X * B`. -/
@[simp]
theorem mvPolynomialSubst_X (A : Matrix m m R) (B : Matrix n n R) (p : m × n) :
    mvPolynomialSubst A B (X p) =
      (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R)) p.1 p.2 :=
  aeval_X _ _

/-- Evaluating `f (A * X * B)` at a matrix `Z` evaluates `f` at `A * Z * B`. -/
theorem aeval_mvPolynomialSubst {S : Type*} [CommSemiring S] [Algebra R S] (A : Matrix m m R)
    (B : Matrix n n R) (Z : Matrix m n S) (f : MvPolynomial (m × n) R) :
    aeval (fun p ↦ Z p.1 p.2) (mvPolynomialSubst A B f) =
      aeval (fun p ↦ (A.map (algebraMap R S) * Z * B.map (algebraMap R S)) p.1 p.2) f := by
  rw [mvPolynomialSubst_apply, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext p
  simp [Matrix.mul_apply, Finset.sum_mul]

/-- The entries of `A * X * B` are linear forms. -/
theorem isHomogeneous_map_mul_mvPolynomialX_mul_map_apply (A : Matrix m m R) (B : Matrix n n R)
    (i : m) (j : n) :
    (A.map C * mvPolynomialX m n R * B.map C : Matrix m n (MvPolynomial (m × n) R)) i j
      |>.IsHomogeneous 1 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, mvPolynomialX_apply]
  exact IsHomogeneous.sum _ _ _ fun k _ ↦ by
    simpa using (IsHomogeneous.sum _ _ _ fun l _ ↦
      (isHomogeneous_C_mul_X (A i l) (l, k))).mul (isHomogeneous_C _ (B k j))

/-- Substitution sends the generic matrix `X` to `A * X * B`. -/
@[simp]
theorem mvPolynomialX_map_mvPolynomialSubst (A : Matrix m m R) (B : Matrix n n R) :
    (mvPolynomialX m n R).map (mvPolynomialSubst A B) =
      A.map C * mvPolynomialX m n R * B.map C := by
  ext i j
  simp only [map_apply, mvPolynomialX_apply, mvPolynomialSubst_X]

/-- Substituting `1 * X * 1` is the identity. -/
@[simp]
theorem mvPolynomialSubst_one_one [DecidableEq m] [DecidableEq n] :
    mvPolynomialSubst (1 : Matrix m m R) (1 : Matrix n n R) =
      AlgHom.id R (MvPolynomial (m × n) R) := by
  refine algHom_ext fun p ↦ ?_
  rw [mvPolynomialSubst_X, ← RingHom.mapMatrix_apply, map_one, ← RingHom.mapMatrix_apply, map_one,
    Matrix.one_mul, Matrix.mul_one]
  simp

/-- Applying `mvPolynomialSubst A B` entrywise fixes any constant matrix `M.map C`. -/
theorem map_map_C_mvPolynomialSubst {k l : Type*} (A : Matrix m m R) (B : Matrix n n R)
    (M : Matrix k l R) :
    (M.map (C (σ := m × n))).map (mvPolynomialSubst A B) = M.map C :=
  Matrix.ext fun _ _ ↦ by simp

/-- Substituting `A' * X * B'` and then `A * X * B` substitutes `A' * A * X * B * B'`. -/
theorem mvPolynomialSubst_comp_mvPolynomialSubst (A : Matrix m m R) (B : Matrix n n R)
    (A' : Matrix m m R) (B' : Matrix n n R) :
    (mvPolynomialSubst A B).comp (mvPolynomialSubst A' B') =
      mvPolynomialSubst (A' * A) (B * B') := by
  refine algHom_ext fun p ↦ ?_
  have hmat :
      (A'.map (C (σ := m × n)) * mvPolynomialX m n R * B'.map (C (σ := m × n))).map
          (mvPolynomialSubst A B) =
        (A' * A).map C * mvPolynomialX m n R * (B * B').map C := by
    rw [← AlgHom.coe_toRingHom, Matrix.map_mul, Matrix.map_mul, AlgHom.coe_toRingHom,
      map_map_C_mvPolynomialSubst, map_map_C_mvPolynomialSubst,
      mvPolynomialX_map_mvPolynomialSubst, Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  rw [AlgHom.comp_apply, mvPolynomialSubst_X, mvPolynomialSubst_X,
    ← Matrix.map_apply (f := mvPolynomialSubst A B), hmat]

end Matrix

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- Conjugation of the generic square matrix: the algebra map sending a polynomial `ψ` in the
entries of `X` to the polynomial `X ↦ ψ (g⁻¹ * X * g)`, the substitution
`Matrix.mvPolynomialSubst` of `g⁻¹ * X * g`. -/
noncomputable def conjSubst (g : GL n R) : MvPolynomial (n × n) R →ₐ[R] MvPolynomial (n × n) R :=
  mvPolynomialSubst (↑g⁻¹ : Matrix n n R) (g : Matrix n n R)

/-- Conjugation by `g` is the substitution of `g⁻¹ * X * g`. -/
theorem conjSubst_def (g : GL n R) :
    conjSubst g = mvPolynomialSubst (↑g⁻¹ : Matrix n n R) (g : Matrix n n R) :=
  (rfl)

/-- Conjugation replaces the variable `X (i, j)` by the entry `(i, j)` of `g⁻¹ * X * g`. -/
@[simp]
theorem conjSubst_X (g : GL n R) (ij : n × n) :
    conjSubst g (X ij) =
      ∑ st : n × n, C ((↑g⁻¹ : Matrix n n R) ij.1 st.1 * (g : Matrix n n R) st.2 ij.2) * X st := by
  rw [conjSubst_def, mvPolynomialSubst_X, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, mvPolynomialX_apply, Finset.sum_mul, map_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Evaluating the conjugate of `ψ` at a matrix `Z` over an `R`-algebra `S` evaluates `ψ` at
`g⁻¹ * Z * g`, with `g` and `g⁻¹` mapped into `S`. -/
theorem aeval_conjSubst {S : Type*} [CommSemiring S] [Algebra R S] (g : GL n R)
    (Z : Matrix n n S) (ψ : MvPolynomial (n × n) R) :
    aeval (fun ij ↦ Z ij.1 ij.2) (conjSubst g ψ) =
      aeval (fun ij ↦ ((↑g⁻¹ : Matrix n n R).map (algebraMap R S) * Z *
        (g : Matrix n n R).map (algebraMap R S)) ij.1 ij.2) ψ :=
  aeval_mvPolynomialSubst _ _ Z ψ

/-- Conjugation by the identity matrix is the identity. -/
@[simp]
theorem conjSubst_one : conjSubst (1 : GL n R) = AlgHom.id R (MvPolynomial (n × n) R) := by
  rw [conjSubst_def, inv_one, Units.val_one, mvPolynomialSubst_one_one]

/-- Conjugation is a left action: conjugating by `g` and then by `h` is conjugating by `h * g`. -/
theorem conjSubst_mul (g h : GL n R) :
    conjSubst (h * g) = (conjSubst h).comp (conjSubst g) := by
  rw [conjSubst_def, conjSubst_def, conjSubst_def, mvPolynomialSubst_comp_mvPolynomialSubst,
    _root_.mul_inv_rev, Units.val_mul, Units.val_mul]

end Matrix.GeneralLinearGroup

namespace MvPolynomial.IsHomogeneous

open Matrix

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- Substitution of `A * X * B` for the generic matrix preserves homogeneous polynomials and
their degree. -/
theorem mvPolynomialSubst {f : MvPolynomial (m × n) R} {d : ℕ} (hf : f.IsHomogeneous d)
    (A : Matrix m m R) (B : Matrix n n R) : (mvPolynomialSubst A B f).IsHomogeneous d := by
  rw [mvPolynomialSubst_apply]
  simpa only [one_mul] using
    hf.aeval _ fun p ↦ isHomogeneous_map_mul_mvPolynomialX_mul_map_apply A B p.1 p.2

end MvPolynomial.IsHomogeneous

namespace TauCeti

open Matrix

variable (R ι : Type*) [CommSemiring R] [Fintype ι] [DecidableEq ι]

/-- The representation of `GL ι R × GL ι R` on the polynomial functions in the entries of an
`ι × ι` matrix by `((g₁, g₂) • f)(X) = f (g₁⁻¹ * X * g₂)`. -/
noncomputable def mvPolynomialMatrixRep :
    Representation R (GL ι R × GL ι R) (MvPolynomial (ι × ι) R) where
  toFun g := (mvPolynomialSubst (g.1⁻¹ : GL ι R) (g.2 : Matrix ι ι R)).toLinearMap
  map_one' := LinearMap.ext fun f ↦ by simp
  map_mul' g h := LinearMap.ext fun f ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ← AlgHom.comp_apply, mvPolynomialSubst_comp_mvPolynomialSubst]
    simp

variable {R ι}

/-- The defining formula of `TauCeti.mvPolynomialMatrixRep`. -/
theorem mvPolynomialMatrixRep_apply (g : GL ι R × GL ι R) (f : MvPolynomial (ι × ι) R) :
    mvPolynomialMatrixRep R ι g f =
      mvPolynomialSubst (g.1⁻¹ : GL ι R) (g.2 : Matrix ι ι R) f := (rfl)

/-- The representation acts by algebra automorphisms. -/
@[simp]
theorem mvPolynomialMatrixRep_apply_mul (g : GL ι R × GL ι R) (f f' : MvPolynomial (ι × ι) R) :
    mvPolynomialMatrixRep R ι g (f * f') =
      mvPolynomialMatrixRep R ι g f * mvPolynomialMatrixRep R ι g f' := by
  simp only [mvPolynomialMatrixRep_apply, map_mul]

/-- Evaluating `(g₁, g₂) • f` at a matrix `Z` evaluates `f` at `g₁⁻¹ * Z * g₂`. -/
theorem eval_mvPolynomialMatrixRep (g : GL ι R × GL ι R) (f : MvPolynomial (ι × ι) R)
    (Z : Matrix ι ι R) :
    eval (fun p ↦ Z p.1 p.2) (mvPolynomialMatrixRep R ι g f) =
      eval (fun p ↦ ((g.1⁻¹ : GL ι R) * Z * (g.2 : Matrix ι ι R) : Matrix ι ι R) p.1 p.2) f := by
  simpa [mvPolynomialMatrixRep_apply] using
    aeval_mvPolynomialSubst (S := R) (g.1⁻¹ : GL ι R) (g.2 : Matrix ι ι R) Z f

/-- The representation preserves homogeneous polynomials and their degree. -/
theorem isHomogeneous_mvPolynomialMatrixRep {f : MvPolynomial (ι × ι) R} {d : ℕ}
    (hf : f.IsHomogeneous d) (g : GL ι R × GL ι R) :
    (mvPolynomialMatrixRep R ι g f).IsHomogeneous d :=
  hf.mvPolynomialSubst _ _

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Map
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv

/-!
# The Weyl module as the linear dual of the polynomial model

Let `R` be a commutative ring, `x` the `N × n` matrix of variables and `∇ = dualWeylModule R N d`
the dual Weyl module of column degrees `d` (`TauCeti.dualWeylModule`). A square matrix `a` acts
on `∇` by `f ↦ f(aᵀ x)` (`TauCeti.dualWeylRep`). The **Weyl module** in the polynomial model is
the contravariant dual of `∇` for the anti-involution `g ↦ gᵀ`: the linear dual
`W = Module.Dual R ∇`, on which `g` acts by `(g · φ)(f) = φ(f(g x))`
(`TauCeti.polynomialWeylRep`); on `GL_N(R)` it is twisted by a power `e` of the determinant
(`TauCeti.polynomialWeylRepGL`). An `N × n` matrix `y` gives the evaluation form
`ev_y : f ↦ f(y)` in `W` (`TauCeti.DualWeylModule.evalForm`). Right multiplication of `y` by an
upper triangular matrix scales `ev_y` by the character of `d`
(`TauCeti.DualWeylModule.evalForm_mul_of_isUpperTriangular`), so for `n = N` the form `ev_1` is
the highest weight vector: the upper triangular matrices act on it by the character of the
weight `d` (`TauCeti.DualWeylModule.polynomialWeylRep_evalForm_one_of_isUpperTriangular`).

For a Young diagram `μ` with at most `n` rows and `d` its row lengths, the standard bideterminants
`b_T` form a basis of `∇` (`TauCeti.DualWeylModule.standardBasis`), and the coordinates
`φ ↦ (φ(b_T))_T` in the dual basis identify `W` with `BoundedSSYT N μ → R`
(`TauCeti.DualWeylModule.dualCoordEquiv`). In these coordinates:

* the transpose of the substitution `f ↦ f(z x)` by an `N' × N` matrix `z` acts by the Schur
  matrix of `z` (`TauCeti.DualWeylModule.dualCoordEquiv_dualMap_mulLeftMap`), and the
  substitution itself has the transposed Schur matrix as its matrix in the standard bases
  (`TauCeti.DualWeylModule.toMatrix_mulLeftMap`);
* the evaluation form `ev_y` is the evaluation vector of `y`
  (`TauCeti.DualWeylModule.dualCoordEquiv_evalForm`), and `ev_1` is the highest weight vector,
  the basis vector at the highest weight tableau
  (`TauCeti.DualWeylModule.dualCoordEquiv_evalForm_one`);
* the action of `GL_N(R)` on `W` twisted by `det ^ e` is the representation of weight `(μ, e)`
  in Schur matrices, `g ↦ det g ^ e • schurMatrix μ g`
  (`TauCeti.DualWeylModule.polynomialWeylRepGLEquiv`).

Over `ℂ` the Schur-matrix model is the irreducible rational representation of highest weight
`μ + e` (`TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep`), so the linear
dual of the polynomial model is that representation too
(`TauCeti.DualWeylModule.nonempty_equiv_polynomialWeylRepGL_rationalWeylRep`), and it is
irreducible (`TauCeti.DualWeylModule.isIrreducible_polynomialWeylRepGL`).

## Main definitions

* `TauCeti.DualWeylModule.mulLeftMap z`: the substitution `f ↦ f(z x)` from the dual Weyl module
  in `N'` rows to the one in `N` rows, for an `N' × N` matrix `z`.
* `TauCeti.dualWeylRep R N d`: the action `a ↦ (f ↦ f(aᵀ x))` of the square matrices on `∇`.
* `TauCeti.polynomialWeylRep R N d`: the action `g ↦ (φ ↦ φ(· (g x)))` of the square matrices on
  the Weyl module `Module.Dual R ∇`.
* `TauCeti.polynomialWeylRepGL R N d e`: its restriction to `GL_N(R)`, twisted by `det ^ e`.
* `TauCeti.DualWeylModule.evalForm y`: the evaluation form `f ↦ f(y)`.
* `TauCeti.DualWeylModule.dualCoordEquiv`: the coordinates of the Weyl module in the basis dual
  to the standard bideterminants.
* `TauCeti.DualWeylModule.polynomialWeylRepGLEquiv`: the equivalence of `polynomialWeylRepGL`
  with `Representation.ofGL (schurRep μ e)`.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.2 (Weyl modules as contravariant duals of induced modules).
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.

The Weyl module of the polynomial model as the module of coordinate vectors dual to a basis of
products of minors, with the action of matrices by Schur matrices, is set up in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/GLn/SchurModule/Basic.lean` (`New.weylEval`, `New.schur`).
-/

public section

open MvPolynomial Matrix

namespace TauCeti

namespace DualWeylModule

section Semiring

variable {R : Type*} [CommSemiring R] {N N' N'' n : ℕ} {d : Fin n → ℕ}

/-- The **substitution** `f ↦ f(z x)` by an `N' × N` matrix `z`, from the dual Weyl module of
column degrees `d` in `N'` rows to the one in `N` rows
(`TauCeti.DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule`). -/
noncomputable def mulLeftMap (z : Matrix (Fin N') (Fin N) R) :
    dualWeylModule R N' d →ₗ[R] dualWeylModule R N d :=
  (Matrix.mvPolynomialMulLeft z).toLinearMap.restrict fun _ hf =>
    mvPolynomialMulLeft_mem_dualWeylModule z hf

@[simp]
theorem coe_mulLeftMap_apply (z : Matrix (Fin N') (Fin N) R) (f : dualWeylModule R N' d) :
    (mulLeftMap z f : MvPolynomial (Fin N × Fin n) R) = Matrix.mvPolynomialMulLeft z f :=
  (rfl)

@[simp]
theorem mulLeftMap_one : mulLeftMap (d := d) (1 : Matrix (Fin N) (Fin N) R) = LinearMap.id := by
  ext f
  simp

/-- Substituting `g x` and then `z x` substitutes `(g * z) x`. -/
theorem mulLeftMap_mul (g : Matrix (Fin N'') (Fin N') R) (z : Matrix (Fin N') (Fin N) R) :
    mulLeftMap (d := d) (g * z) = mulLeftMap z ∘ₗ mulLeftMap g := by
  ext f
  simp [Matrix.mvPolynomialMulLeft_mul]

/-- The **evaluation form** `ev_y : f ↦ f(y)` of an `N × n` matrix `y` on the dual Weyl module of
the `N × n` matrix of variables: an element of the Weyl module `Module.Dual R ∇`. -/
noncomputable def evalForm (y : Matrix (Fin N) (Fin n) R) :
    Module.Dual R (dualWeylModule R N d) :=
  (MvPolynomial.aeval (R := R) fun p : Fin N × Fin n => y p.1 p.2).toLinearMap ∘ₗ
    (dualWeylModule R N d).subtype

@[simp]
theorem evalForm_apply (y : Matrix (Fin N) (Fin n) R) (f : dualWeylModule R N d) :
    evalForm y f = eval (fun p => y p.1 p.2) (f : MvPolynomial (Fin N × Fin n) R) :=
  (rfl)

/-- The transpose of the substitution by `z` sends the evaluation form at `y` to the evaluation
form at `z * y`. -/
@[simp]
theorem dualMap_mulLeftMap_evalForm (z : Matrix (Fin N') (Fin N) R)
    (y : Matrix (Fin N) (Fin n) R) :
    (mulLeftMap (d := d) z).dualMap (evalForm y) = evalForm (z * y) := by
  ext f
  simp [eval_mvPolynomialMulLeft]

variable {S : Type*} [CommSemiring S] [Algebra R S]

/-- The change of coefficients carries the substitution `f ↦ f(z x)` by an `N' × N` matrix `z`
over `R` to the substitution by its image over `S`. -/
theorem baseChangeMap_mulLeftMap {N' : ℕ} (z : Matrix (Fin N') (Fin N) R)
    (f : dualWeylModule R N' d) :
    baseChangeMap R S N d (mulLeftMap z f) =
      mulLeftMap (z.map (algebraMap R S)) (baseChangeMap R S N' d f) := by
  ext1
  simp [Matrix.map_mvPolynomialMulLeft]

/-- Evaluating the image of `f` at the image of a matrix `y` is the image of the value of `f` at
`y`. -/
theorem evalForm_map_baseChangeMap (y : Matrix (Fin N) (Fin n) R) (f : dualWeylModule R N d) :
    evalForm (y.map (algebraMap R S)) (baseChangeMap R S N d f) =
      algebraMap R S (evalForm y f) := by
  simp only [evalForm_apply, coe_baseChangeMap_apply, MvPolynomial.map_eval,
    Function.comp_def, Matrix.map_apply]

end Semiring

end DualWeylModule

open DualWeylModule

section Representation

variable (R : Type*) [CommSemiring R] (N : ℕ) {n : ℕ} (d : Fin n → ℕ)

/-- The **action of the square matrices on the dual Weyl module**: `a` acts by `f ↦ f(aᵀ x)`, `x`
the `N × n` matrix of variables. -/
noncomputable def dualWeylRep :
    Representation R (Matrix (Fin N) (Fin N) R) (dualWeylModule R N d) where
  toFun a := mulLeftMap aᵀ
  map_one' := by
    rw [Matrix.transpose_one, mulLeftMap_one, Module.End.one_eq_id]
  map_mul' a b := by
    rw [Matrix.transpose_mul, mulLeftMap_mul, Module.End.mul_eq_comp]

/-- The **Weyl module in the polynomial model**: the linear dual of the dual Weyl module, the
contravariant dual for the anti-involution `g ↦ gᵀ`. A square matrix `g` acts on a linear form
`φ` by `(g · φ)(f) = φ(f(g x))`, the transpose of the action of `gᵀ` on the dual Weyl module. -/
noncomputable def polynomialWeylRep :
    Representation R (Matrix (Fin N) (Fin N) R) (Module.Dual R (dualWeylModule R N d)) where
  toFun g := (mulLeftMap g).dualMap
  map_one' := by
    rw [mulLeftMap_one, LinearMap.dualMap_id, Module.End.one_eq_id]
  map_mul' g h := by
    rw [mulLeftMap_mul, ← LinearMap.dualMap_comp_dualMap, Module.End.mul_eq_comp]

variable {R N d}

@[simp]
theorem dualWeylRep_apply (a : Matrix (Fin N) (Fin N) R) :
    dualWeylRep R N d a = mulLeftMap aᵀ :=
  (rfl)

@[simp]
theorem polynomialWeylRep_apply (g : Matrix (Fin N) (Fin N) R) :
    polynomialWeylRep R N d g = (mulLeftMap g).dualMap :=
  (rfl)

/-- The action on the Weyl module is the transpose of the action on the dual Weyl module, for the
anti-involution `g ↦ gᵀ`: `(g · φ)(f) = φ(gᵀ · f)`. -/
theorem polynomialWeylRep_apply_apply (g : Matrix (Fin N) (Fin N) R)
    (φ : Module.Dual R (dualWeylModule R N d)) (f : dualWeylModule R N d) :
    polynomialWeylRep R N d g φ f = φ (dualWeylRep R N d gᵀ f) := by
  simp

/-- A square matrix moves the evaluation form at `y` to the evaluation form at `g * y`. -/
theorem polynomialWeylRep_evalForm (g : Matrix (Fin N) (Fin N) R) (y : Matrix (Fin N) (Fin n) R) :
    polynomialWeylRep R N d g (evalForm y) = evalForm (g * y) := by
  simp

end Representation

section GeneralLinear

variable (R : Type*) [CommRing R] (N : ℕ) {n : ℕ} (d : Fin n → ℕ)

/-- The **Weyl module of weight `(d, e)`**: the restriction of the action on the Weyl module
`Module.Dual R ∇` to `GL_N(R)`, twisted by the `e`-th power of the determinant. -/
noncomputable def polynomialWeylRepGL (e : ℤ) :
    Representation R (GL (Fin N) R) (Module.Dual R (dualWeylModule R N d)) :=
  Representation.charTwist ((GeneralLinearGroup.det : GL (Fin N) R →* Rˣ) ^ e)
    ((polynomialWeylRep R N d).comp (Units.coeHom _))

variable {R N d}

@[simp]
theorem polynomialWeylRepGL_apply (e : ℤ) (g : GL (Fin N) R) :
    polynomialWeylRepGL R N d e g =
      ((GeneralLinearGroup.det g ^ e : Rˣ) : R) •
        (mulLeftMap (g : Matrix (Fin N) (Fin N) R)).dualMap := by
  simp [polynomialWeylRepGL]

end GeneralLinear

namespace DualWeylModule

section HighestWeight

variable {R : Type*} [CommRing R] {N n : ℕ} {d : Fin n → ℕ}

/-- **Evaluation forms are semi-invariant on the right.** Right multiplication of `y` by an upper
triangular matrix `B` scales the evaluation form at `y` by the character `∏ i, B i i ^ d i` of
the column degrees. -/
theorem evalForm_mul_of_isUpperTriangular (y : Matrix (Fin N) (Fin n) R)
    {B : Matrix (Fin n) (Fin n) R} (hB : B.IsUpperTriangular) :
    evalForm (d := d) (y * B) = (∏ i, B i i ^ d i) • evalForm y := by
  ext f
  simpa using aeval_mul_of_isUpperTriangular f.property y hB

/-- **The highest weight vector of the Weyl module.** The evaluation form `ev_1` at the identity
matrix is an eigenvector of every upper triangular matrix `b`, with eigenvalue the character
`∏ i, b i i ^ d i` of the column degrees: it is fixed by the upper unitriangular matrices, and the
diagonal matrices act on it by the weight `d`. -/
theorem polynomialWeylRep_evalForm_one_of_isUpperTriangular {b : Matrix (Fin n) (Fin n) R}
    (hb : b.IsUpperTriangular) :
    polynomialWeylRep R n d b (evalForm 1) = (∏ i, b i i ^ d i) • evalForm 1 := by
  rw [polynomialWeylRep_evalForm, Matrix.mul_one]
  simpa using evalForm_mul_of_isUpperTriangular (d := d) (1 : Matrix (Fin n) (Fin n) R) hb

end HighestWeight

section BaseChangeAction

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {N n : ℕ}
  {d : Fin n → ℕ}

/-- The change of coefficients carries the action of a square matrix `a` over `R` to the action
of its image over `S`. -/
theorem baseChangeMap_dualWeylRep (a : Matrix (Fin N) (Fin N) R) (f : dualWeylModule R N d) :
    baseChangeMap R S N d (dualWeylRep R N d a f) =
      dualWeylRep S N d (a.map (algebraMap R S)) (baseChangeMap R S N d f) := by
  simpa only [dualWeylRep_apply, Matrix.transpose_map] using
    baseChangeMap_mulLeftMap (S := S) aᵀ f

end BaseChangeAction

end DualWeylModule

namespace DualWeylModule

section Coordinates

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)

/-- The **coordinates of the Weyl module** in the basis dual to the standard bideterminants: a
linear form `φ` on the dual Weyl module of the row lengths of `μ` has the coordinate `φ(b_T)` at
the semistandard tableau `T`. -/
noncomputable def dualCoordEquiv :
    Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s) ≃ₗ[R] (BoundedSSYT N μ → R) :=
  ((standardBasis R N hμ).constr R).symm

@[simp]
theorem dualCoordEquiv_apply (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s))
    (T : BoundedSSYT N μ) :
    dualCoordEquiv hμ φ T = φ (standardBasis R N hμ T) :=
  (rfl)

/-- The form with coordinates `c` takes the value `c T` on the standard bideterminant at `T`. -/
@[simp]
theorem dualCoordEquiv_symm_apply_standardBasis (c : BoundedSSYT N μ → R)
    (T : BoundedSSYT N μ) :
    (dualCoordEquiv hμ).symm c (standardBasis R N hμ T) = c T := by
  exact Module.Basis.constr_basis (standardBasis R N hμ) R c T

/-- The substitution `f ↦ f(z x)` sends the standard bideterminant `b_T` in `N'` rows to the
combination of the standard bideterminants in `N` rows with the row `T` of the Schur matrix of `z`
as coefficients. -/
theorem mulLeftMap_standardBasis (z : Matrix (Fin N') (Fin N) R) (T : BoundedSSYT N' μ) :
    mulLeftMap z (standardBasis R N' hμ T) = ∑ U, schurMatrix μ z T U • standardBasis R N hμ U := by
  ext1
  simp [mvPolynomialMulLeft_bideterminant μ hμ]

/-- **The matrix of the substitution in the standard bases** is the transposed Schur matrix: the
matrix of `f ↦ f(z x)`, from the dual Weyl module in `N'` rows to the one in `N` rows, is
`(schurMatrix μ z)ᵀ`. -/
theorem toMatrix_mulLeftMap [DecidableEq (BoundedSSYT N' μ)] (z : Matrix (Fin N') (Fin N) R) :
    LinearMap.toMatrix (standardBasis R N' hμ) (standardBasis R N hμ) (mulLeftMap z) =
      (schurMatrix μ z)ᵀ := by
  ext U T
  rw [LinearMap.toMatrix_apply, mulLeftMap_standardBasis, Module.Basis.repr_sum_self,
    transpose_apply]

/-- **The Schur matrix is the matrix of the action on the Weyl module.** In the coordinates dual
to the standard bideterminants, the transpose `φ ↦ φ(· (z x))` of the substitution by an
`N' × N` matrix `z` acts by the Schur matrix of `z`. -/
@[simp]
theorem dualCoordEquiv_dualMap_mulLeftMap (z : Matrix (Fin N') (Fin N) R)
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s)) :
    dualCoordEquiv hμ ((mulLeftMap z).dualMap φ) = schurMatrix μ z *ᵥ dualCoordEquiv hμ φ := by
  ext T
  simp [mulLeftMap_standardBasis, mulVec, dotProduct]

/-- In the coordinates dual to the standard bideterminants, a square matrix `g` acts on the Weyl
module by its Schur matrix. -/
theorem dualCoordEquiv_polynomialWeylRep (g : Matrix (Fin N) (Fin N) R)
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s)) :
    dualCoordEquiv hμ (polynomialWeylRep R N _ g φ) = schurMatrix μ g *ᵥ dualCoordEquiv hμ φ :=
  dualCoordEquiv_dualMap_mulLeftMap hμ g φ

/-- **Evaluation forms are evaluation vectors**: the coordinates of `ev_y` are the values at `y`
of the standard bideterminants. -/
@[simp]
theorem dualCoordEquiv_evalForm (y : Matrix (Fin N) (Fin n) R) :
    dualCoordEquiv hμ (evalForm y) = evalVector μ hμ y := by
  ext T
  simp

/-- **The highest weight vector.** The evaluation form at the identity matrix is the basis vector
dual to the standard bideterminant of the highest weight tableau. -/
theorem dualCoordEquiv_evalForm_one [DecidableEq (BoundedSSYT N μ)] (hμN : μ.colLen 0 ≤ N) :
    dualCoordEquiv hμN (evalForm (1 : Matrix (Fin N) (Fin N) R)) =
      Pi.single (BoundedSSYT.highestWeight μ hμN) 1 := by
  rw [dualCoordEquiv_evalForm, evalVector_one_eq_single_highestWeight]

variable (μ) in
/-- **The Weyl module of weight `(μ, e)` in Schur matrices.** The coordinates dual to the
standard bideterminants are an equivalence of representations of `GL_N(R)` from the linear dual of
the dual Weyl module of the row lengths of `μ`, twisted by `det ^ e`, to the representation
`g ↦ det g ^ e • schurMatrix μ g` on `BoundedSSYT N μ → R`. -/
noncomputable def polynomialWeylRepGLEquiv [DecidableEq (BoundedSSYT N μ)] (e : ℤ) :
    (polynomialWeylRepGL R N (fun s : Fin n => μ.rowLen s) e).Equiv
      (Representation.ofGL (schurRep μ e)) :=
  .mk (dualCoordEquiv hμ) fun g => by
    ext φ : 1
    simp [Representation.ofGL_apply, dualCoordEquiv_dualMap_mulLeftMap]

@[simp]
theorem polynomialWeylRepGLEquiv_apply [DecidableEq (BoundedSSYT N μ)] (e : ℤ)
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s)) :
    polynomialWeylRepGLEquiv μ hμ e φ = dualCoordEquiv hμ φ :=
  (rfl)

end Coordinates

section Complex

variable {N n : ℕ} {μ : YoungDiagram}

/-- **Over `ℂ` the Weyl module is the irreducible representation of highest weight `μ + e`.** For
a Young diagram `μ` with at most `N` rows, the linear dual of the polynomial model of the dual Weyl
module of the row lengths of `μ`, twisted by `det ^ e`, is equivalent to the rational Weyl module
of `GL_N(ℂ)` of highest weight `μ + e`. -/
theorem nonempty_equiv_polynomialWeylRepGL_rationalWeylRep (hμ : μ.colLen 0 ≤ n)
    (hμN : μ.colLen 0 ≤ N) (e : ℤ) :
    Nonempty ((polynomialWeylRepGL ℂ N (fun s : Fin n => μ.rowLen s) e).Equiv
      (rationalWeylRep ℂ N ((weightOfShape N μ).shift e))) := by
  classical
  obtain ⟨φ⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep N μ hμN e
  exact ⟨(polynomialWeylRepGLEquiv μ hμ e).trans φ⟩

/-- Over `ℂ`, the Weyl module of weight `(μ, e)` in the polynomial model is irreducible when `μ`
has at most `N` rows. -/
theorem isIrreducible_polynomialWeylRepGL (hμ : μ.colLen 0 ≤ n) (hμN : μ.colLen 0 ≤ N) (e : ℤ) :
    (polynomialWeylRepGL ℂ N (fun s : Fin n => μ.rowLen s) e).IsIrreducible := by
  classical
  exact (polynomialWeylRepGLEquiv μ hμ e).symm.isIrreducible
    (isIrreducible_ofGL_schurRep N μ hμN e)

end Complex

end DualWeylModule

end TauCeti

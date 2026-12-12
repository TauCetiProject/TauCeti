/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LinearDual
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.WeylEquiv
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Product

import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Product

/-!
# The several-place Weyl module as the linear dual of the polynomial model

Let `Φ` be a finite set of places, `R` a commutative ring, `x = (x_τ)` the family of
`N τ × n τ` matrices of variables and `∇ = multiDualWeylModule R N d` the multi-place dual Weyl
module of column degrees `d` (`TauCeti.multiDualWeylModule`). A family `a` of square matrices
acts on `∇` by `f ↦ f(aᵀ x)`, substituting `(a τ)ᵀ * x_τ` at every place
(`TauCeti.multiDualWeylRep`). The **Weyl module** of `∏_τ GL(N τ)` in the polynomial model is the
contravariant dual of `∇` for the anti-involution `g ↦ gᵀ`: the linear dual
`W = Module.Dual R ∇`, on which a family `g` acts by `(g · φ)(f) = φ(f(g x))`
(`TauCeti.multiPolynomialWeylRep`); on `∏_τ GL_{N τ}(R)` it is twisted by the character
`g ↦ ∏_τ det (g τ) ^ e τ` (`TauCeti.multiPolynomialWeylRepGL`). A family `y` of `N τ × n τ`
matrices gives the evaluation form `ev_y : f ↦ f(y)` in `W`
(`TauCeti.DualWeylModule.prodEvalForm`).

For a family of Young diagrams `μ` with `(μ τ).colLen 0 ≤ n τ` and `d τ` the row lengths of
`μ τ`, the products of standard bideterminants form a basis of `∇`
(`TauCeti.DualWeylModule.multiStandardBasis`), and the coordinates in the dual basis identify `W`
with `(∀ τ, BoundedSSYT (N τ) (μ τ)) → R` (`TauCeti.DualWeylModule.multiDualCoordEquiv`). In
these coordinates:

* the transpose of the substitution `f ↦ f(z x)` by a family of rectangular matrices acts by the
  multi-place Schur matrix of `z`
  (`TauCeti.DualWeylModule.multiDualCoordEquiv_dualMap_prodMulLeftMap`), and the substitution
  itself has the transposed multi-place Schur matrix as its matrix in the standard bases
  (`TauCeti.DualWeylModule.toMatrix_prodMulLeftMap`);
* the evaluation form `ev_y` is the product evaluation vector of `y`
  (`TauCeti.DualWeylModule.multiDualCoordEquiv_prodEvalForm`), and `ev_1` is the basis vector of
  the family of highest weight tableaux
  (`TauCeti.DualWeylModule.multiDualCoordEquiv_prodEvalForm_one`), a highest weight vector of
  weight `μ`
  (`TauCeti.DualWeylModule.multiPolynomialWeylRep_prodEvalForm_one_of_isUpperTriangular`);
* the action of `∏_τ GL_{N τ}(R)` on `W` twisted by `∏_τ det ^ e τ` is the representation of
  weight `(μ, e)` in multi-place Schur matrices, `prodSchurRep μ e`
  (`TauCeti.DualWeylModule.multiPolynomialWeylRepGLEquiv`).

Over `ℂ` the Schur-matrix model is the external tensor product of the irreducible rational
representations of highest weights `μ τ + e τ`, so the linear dual of the polynomial model is that
representation too
(`TauCeti.DualWeylModule.nonempty_equiv_multiPolynomialWeylRepGL_piExternalTensor_rationalWeylRep`),
and it is irreducible (`TauCeti.DualWeylModule.isIrreducible_multiPolynomialWeylRepGL`).

The one-place case is `TauCeti.polynomialWeylRep` in
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LinearDual`.

## Main definitions

* `TauCeti.DualWeylModule.prodMulLeftMap z`: the substitution `f ↦ f(z x)` from the multi-place
  dual Weyl module in the rows `N'` to the one in the rows `N`.
* `TauCeti.multiDualWeylRep R N d`: the action `a ↦ (f ↦ f(aᵀ x))` of families of square
  matrices on `∇`.
* `TauCeti.multiPolynomialWeylRep R N d`: the action `g ↦ (φ ↦ φ(· (g x)))` on the Weyl module
  `Module.Dual R ∇`.
* `TauCeti.multiPolynomialWeylRepGL R N d e`: its restriction to `∏_τ GL_{N τ}(R)`, twisted by
  `∏_τ det ^ e τ`.
* `TauCeti.DualWeylModule.prodEvalForm y`: the evaluation form `f ↦ f(y)`.
* `TauCeti.DualWeylModule.multiDualCoordEquiv`: the coordinates of the Weyl module in the basis
  dual to the products of standard bideterminants.
* `TauCeti.DualWeylModule.multiPolynomialWeylRepGLEquiv`: the equivalence of
  `multiPolynomialWeylRepGL` with `Representation.ofGL (prodSchurRep μ e)`.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.2 (Weyl modules as contravariant duals of induced modules).
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.

The Weyl module of the polynomial model for several places, as the module of coordinate vectors
dual to a basis of products of minors with the action of families of matrices by Schur matrices,
is set up in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/GLn/SchurModule/Basic.lean` (`New.WeylIndexFamily`, `New.weylEval`, `New.schur`).
-/

public section

open MvPolynomial Matrix

namespace TauCeti

namespace DualWeylModule

section Semiring

variable {R : Type*} [CommSemiring R] {Φ : Type*} [DecidableEq Φ] {N N' N'' n : Φ → ℕ}
  {d : ∀ τ, Fin (n τ) → ℕ}

/-- The **substitution** `f ↦ f(z x)` by a family `z` of `N' τ × N τ` matrices, from the
multi-place dual Weyl module of column degrees `d` in the rows `N'` to the one in the rows `N`
(`TauCeti.DualWeylModule.prodMvPolynomialMulLeft_mem_multiDualWeylModule`). -/
noncomputable def prodMulLeftMap (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    multiDualWeylModule R N' d →ₗ[R] multiDualWeylModule R N d :=
  (Matrix.prodMvPolynomialMulLeft z).toLinearMap.restrict fun _ hf ↦
    prodMvPolynomialMulLeft_mem_multiDualWeylModule z hf

/-- The substitution `prodMulLeftMap z` is `Matrix.prodMvPolynomialMulLeft z` on the underlying
polynomials. -/
@[simp]
theorem coe_prodMulLeftMap_apply (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (f : multiDualWeylModule R N' d) :
    (prodMulLeftMap z f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) =
      Matrix.prodMvPolynomialMulLeft z f :=
  (rfl)

/-- Substituting the family of identity matrices is the identity. -/
@[simp]
theorem prodMulLeftMap_one :
    prodMulLeftMap (d := d) (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) = LinearMap.id := by
  ext f
  simp

/-- Substituting `g x` and then `z x` substitutes `(g * z) x`, placewise. -/
theorem prodMulLeftMap_mul (g : ∀ τ, Matrix (Fin (N'' τ)) (Fin (N' τ)) R)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodMulLeftMap (d := d) (fun τ ↦ g τ * z τ) = prodMulLeftMap z ∘ₗ prodMulLeftMap g := by
  ext f
  simp [Matrix.prodMvPolynomialMulLeft_mul]

/-- The **evaluation form** `ev_y : f ↦ f(y)` of a family `y` of `N τ × n τ` matrices on the
multi-place dual Weyl module: an element of the Weyl module `Module.Dual R ∇`. -/
noncomputable def prodEvalForm (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    Module.Dual R (multiDualWeylModule R N d) :=
  (MvPolynomial.aeval (R := R) fun p : Σ τ : Φ, Fin (N τ) × Fin (n τ) ↦
    y p.1 p.2.1 p.2.2).toLinearMap ∘ₗ (multiDualWeylModule R N d).subtype

/-- The evaluation form at `y` evaluates a polynomial at the entries of the family `y`. -/
@[simp]
theorem prodEvalForm_apply (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R)
    (f : multiDualWeylModule R N d) :
    prodEvalForm y f =
      eval (fun p ↦ y p.1 p.2.1 p.2.2) (f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) :=
  (rfl)

/-- The transpose of the substitution by `z` sends the evaluation form at `y` to the evaluation
form at the family `z τ * y τ`. -/
@[simp]
theorem dualMap_prodMulLeftMap_prodEvalForm (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    (prodMulLeftMap (d := d) z).dualMap (prodEvalForm y) = prodEvalForm fun τ ↦ z τ * y τ := by
  ext f
  simp [eval_prodMvPolynomialMulLeft]

end Semiring

end DualWeylModule

open DualWeylModule

section Representation

variable (R : Type*) [CommSemiring R] {Φ : Type*} [DecidableEq Φ] (N : Φ → ℕ) {n : Φ → ℕ}
  (d : ∀ τ, Fin (n τ) → ℕ)

/-- The **action of families of square matrices on the multi-place dual Weyl module**: `a` acts by
`f ↦ f(aᵀ x)`, substituting `(a τ)ᵀ * x_τ` for the matrix of variables `x_τ` at every place. -/
noncomputable def multiDualWeylRep :
    Representation R (∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R) (multiDualWeylModule R N d) where
  toFun a := prodMulLeftMap fun τ ↦ (a τ)ᵀ
  map_one' := by
    simp only [Pi.one_apply, Matrix.transpose_one, prodMulLeftMap_one, Module.End.one_eq_id]
  map_mul' a b := by
    simp only [Pi.mul_apply, Matrix.transpose_mul]
    rw [prodMulLeftMap_mul, Module.End.mul_eq_comp]

/-- The **Weyl module of `∏_τ GL(N τ)` in the polynomial model**: the linear dual of the
multi-place dual Weyl module, the contravariant dual for the anti-involution `g ↦ gᵀ`. A family
`g` of square matrices acts on a linear form `φ` by `(g · φ)(f) = φ(f(g x))`, the transpose of the
action of `gᵀ` on the dual Weyl module. -/
noncomputable def multiPolynomialWeylRep :
    Representation R (∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
      (Module.Dual R (multiDualWeylModule R N d)) where
  toFun g := (prodMulLeftMap g).dualMap
  map_one' := by
    rw [Pi.one_def, prodMulLeftMap_one, LinearMap.dualMap_id, Module.End.one_eq_id]
  map_mul' g h := by
    rw [Pi.mul_def, prodMulLeftMap_mul, ← LinearMap.dualMap_comp_dualMap, Module.End.mul_eq_comp]

variable {R N d}

/-- A family `a` acts on the multi-place dual Weyl module by the substitution of `(a τ)ᵀ`. -/
@[simp]
theorem multiDualWeylRep_apply (a : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    multiDualWeylRep R N d a = prodMulLeftMap fun τ ↦ (a τ)ᵀ :=
  (rfl)

/-- A family `g` acts on the Weyl module by the transpose of the substitution of `g`. -/
@[simp]
theorem multiPolynomialWeylRep_apply (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    multiPolynomialWeylRep R N d g = (prodMulLeftMap g).dualMap :=
  (rfl)

/-- The action on the Weyl module is the transpose of the action on the dual Weyl module, for the
anti-involution `g ↦ gᵀ`: `(g · φ)(f) = φ(gᵀ · f)`. -/
theorem multiPolynomialWeylRep_apply_apply (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
    (φ : Module.Dual R (multiDualWeylModule R N d)) (f : multiDualWeylModule R N d) :
    multiPolynomialWeylRep R N d g φ f = φ (multiDualWeylRep R N d (fun τ ↦ (g τ)ᵀ) f) := by
  simp

/-- A family of square matrices moves the evaluation form at `y` to the evaluation form at the
family `g τ * y τ`. -/
theorem multiPolynomialWeylRep_prodEvalForm (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
    (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    multiPolynomialWeylRep R N d g (prodEvalForm y) = prodEvalForm fun τ ↦ g τ * y τ := by
  simp

end Representation

section GeneralLinear

variable (R : Type*) [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (N : Φ → ℕ)
  {n : Φ → ℕ} (d : ∀ τ, Fin (n τ) → ℕ)

/-- The **Weyl module of weight `(d, e)`** of `∏_τ GL(N τ)`: the restriction of the action on the
Weyl module `Module.Dual R ∇` to `∏_τ GL_{N τ}(R)`, twisted by the character
`g ↦ ∏_τ det (g τ) ^ e τ`. -/
noncomputable def multiPolynomialWeylRepGL (e : Φ → ℤ) :
    Representation R (∀ τ, GL (Fin (N τ)) R) (Module.Dual R (multiDualWeylModule R N d)) :=
  Representation.charTwist
    (∏ τ, (GeneralLinearGroup.det.comp (Pi.evalMonoidHom (fun τ ↦ GL (Fin (N τ)) R) τ)) ^ e τ)
    ((multiPolynomialWeylRep R N d).comp
      (MonoidHom.piMap fun τ ↦ Units.coeHom (Matrix (Fin (N τ)) (Fin (N τ)) R)))

variable {R N d}

/-- A family `g` of invertible matrices acts on the Weyl module of weight `(d, e)` by
`∏ τ, det (g τ) ^ e τ` times the transpose of the substitution of `g`. -/
@[simp]
theorem multiPolynomialWeylRepGL_apply (e : Φ → ℤ) (g : ∀ τ, GL (Fin (N τ)) R) :
    multiPolynomialWeylRepGL R N d e g =
      (∏ τ, ((GeneralLinearGroup.det (g τ) ^ e τ : Rˣ) : R)) •
        (prodMulLeftMap fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R)).dualMap := by
  have hg : (MonoidHom.piMap fun τ ↦ Units.coeHom (Matrix (Fin (N τ)) (Fin (N τ)) R)) g =
      fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R) :=
    funext fun τ ↦ by simp
  simp [multiPolynomialWeylRepGL, MonoidHom.finsetProd_apply, hg]

end GeneralLinear

namespace DualWeylModule

section HighestWeight

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ}
  {μ : Φ → YoungDiagram}

/-- **Evaluation forms are semi-invariant on the right.** Right multiplication of the family `y`
by a family `B` of upper triangular matrices scales the evaluation form at `y` by the character
`∏ τ, ∏ i, B τ i i ^ (μ τ).rowLen i` of the row lengths. -/
theorem prodEvalForm_mul_of_isUpperTriangular (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) {B : ∀ τ, Matrix (Fin (n τ)) (Fin (n τ)) R}
    (hB : ∀ τ, (B τ).IsUpperTriangular) :
    prodEvalForm (d := fun τ s ↦ (μ τ).rowLen s) (fun τ ↦ y τ * B τ) =
      (∏ τ, ∏ i, B τ i i ^ (μ τ).rowLen i) • prodEvalForm y := by
  ext f
  simpa using aeval_mul_of_mem_multiDualWeylModule hμ f.property y hB

/-- **The highest weight vector of the Weyl module.** The evaluation form `ev_1` at the family of
identity matrices is an eigenvector of every family `b` of upper triangular matrices, with
eigenvalue the character `∏ τ, ∏ i, b τ i i ^ (μ τ).rowLen i`: it is fixed by the families of
upper unitriangular matrices, and the diagonal families act on it by the weight `μ`. -/
theorem multiPolynomialWeylRep_prodEvalForm_one_of_isUpperTriangular
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) {b : ∀ τ, Matrix (Fin (n τ)) (Fin (n τ)) R}
    (hb : ∀ τ, (b τ).IsUpperTriangular) :
    multiPolynomialWeylRep R n (fun τ s ↦ (μ τ).rowLen s) b
        (prodEvalForm fun τ ↦ (1 : Matrix (Fin (n τ)) (Fin (n τ)) R)) =
      (∏ τ, ∏ i, b τ i i ^ (μ τ).rowLen i) •
        prodEvalForm fun τ ↦ (1 : Matrix (Fin (n τ)) (Fin (n τ)) R) := by
  rw [multiPolynomialWeylRep_prodEvalForm]
  simpa using prodEvalForm_mul_of_isUpperTriangular hμ
    (fun τ ↦ (1 : Matrix (Fin (n τ)) (Fin (n τ)) R)) hb

end HighestWeight

section Coordinates

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N N' n : Φ → ℕ}
  {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)

/-- The **coordinates of the Weyl module** in the basis dual to the products of standard
bideterminants: a linear form `φ` on the multi-place dual Weyl module of the row lengths of `μ`
has the coordinate `φ(b_T)` at the family of semistandard tableaux `T`. -/
noncomputable def multiDualCoordEquiv :
    Module.Dual R (multiDualWeylModule R N fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s) ≃ₗ[R]
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :=
  ((multiStandardBasis R N hμ).constr R).symm

/-- The coordinate of a form `φ` at the family of tableaux `T` is the value of `φ` at the product
of standard bideterminants indexed by `T`. -/
@[simp]
theorem multiDualCoordEquiv_apply
    (φ : Module.Dual R (multiDualWeylModule R N fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s))
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    multiDualCoordEquiv hμ φ T = φ (multiStandardBasis R N hμ T) :=
  (rfl)

/-- The form with coordinates `c` takes the value `c T` on the product of standard bideterminants
at `T`. -/
@[simp]
theorem multiDualCoordEquiv_symm_apply_multiStandardBasis
    (c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (multiDualCoordEquiv hμ).symm c (multiStandardBasis R N hμ T) = c T :=
  Module.Basis.constr_basis (multiStandardBasis R N hμ) R c T

/-- The substitution `f ↦ f(z x)` sends the product of standard bideterminants `b_T` in the rows
`N'` to the combination of the products of standard bideterminants in the rows `N` with the row `T`
of the multi-place Schur matrix of `z` as coefficients. -/
theorem prodMulLeftMap_multiStandardBasis (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (T : ∀ τ, BoundedSSYT (N' τ) (μ τ)) :
    prodMulLeftMap z (multiStandardBasis R N' hμ T) =
      ∑ U, prodSchurMatrix μ z T U • multiStandardBasis R N hμ U := by
  ext1
  simp [prodMvPolynomialMulLeft_prod_rename_bideterminant μ hμ]

/-- **The matrix of the substitution in the standard bases** is the transposed multi-place Schur
matrix: the matrix of `f ↦ f(z x)`, from the multi-place dual Weyl module in the rows `N'` to the
one in the rows `N`, is `(prodSchurMatrix μ z)ᵀ`. -/
theorem toMatrix_prodMulLeftMap [DecidableEq (∀ τ, BoundedSSYT (N' τ) (μ τ))]
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    LinearMap.toMatrix (multiStandardBasis R N' hμ) (multiStandardBasis R N hμ)
        (prodMulLeftMap z) = (prodSchurMatrix μ z)ᵀ := by
  ext U T
  rw [LinearMap.toMatrix_apply, prodMulLeftMap_multiStandardBasis, Module.Basis.repr_sum_self,
    transpose_apply]

/-- **The multi-place Schur matrix is the matrix of the action on the Weyl module.** In the
coordinates dual to the products of standard bideterminants, the transpose `φ ↦ φ(· (z x))` of the
substitution by a family `z` of `N' τ × N τ` matrices acts by the multi-place Schur matrix of `z`.
-/
@[simp]
theorem multiDualCoordEquiv_dualMap_prodMulLeftMap (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (φ : Module.Dual R (multiDualWeylModule R N fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s)) :
    multiDualCoordEquiv hμ ((prodMulLeftMap z).dualMap φ) =
      prodSchurMatrix μ z *ᵥ multiDualCoordEquiv hμ φ := by
  ext T
  simp [prodMulLeftMap_multiStandardBasis, mulVec, dotProduct]

/-- In the coordinates dual to the products of standard bideterminants, a family `g` of square
matrices acts on the Weyl module by its multi-place Schur matrix. -/
theorem multiDualCoordEquiv_multiPolynomialWeylRep (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
    (φ : Module.Dual R (multiDualWeylModule R N fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s)) :
    multiDualCoordEquiv hμ (multiPolynomialWeylRep R N _ g φ) =
      prodSchurMatrix μ g *ᵥ multiDualCoordEquiv hμ φ :=
  multiDualCoordEquiv_dualMap_prodMulLeftMap hμ g φ

/-- **Evaluation forms are product evaluation vectors**: the coordinates of `ev_y` are the values
at `y` of the products of standard bideterminants. -/
@[simp]
theorem multiDualCoordEquiv_prodEvalForm (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    multiDualCoordEquiv hμ (prodEvalForm y) = prodEvalVector μ hμ y := by
  ext T
  simp [eval_rename, Function.comp_def]

/-- **The highest weight vector.** The evaluation form at the family of identity matrices is the
basis vector dual to the product of the standard bideterminants of the highest weight tableaux. -/
theorem multiDualCoordEquiv_prodEvalForm_one [DecidableEq (∀ τ, BoundedSSYT (N τ) (μ τ))]
    (hμN : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    multiDualCoordEquiv hμN (prodEvalForm fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) =
      Pi.single (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμN τ)) 1 := by
  rw [multiDualCoordEquiv_prodEvalForm, prodEvalVector_one]

variable (μ) in
/-- **The Weyl module of weight `(μ, e)` in multi-place Schur matrices.** The coordinates dual to
the products of standard bideterminants are an equivalence of representations of
`∏_τ GL_{N τ}(R)` from the linear dual of the multi-place dual Weyl module of the row lengths of
`μ`, twisted by `∏_τ det ^ e τ`, to the representation `prodSchurRep μ e` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → R`. -/
noncomputable def multiPolynomialWeylRepGLEquiv [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) :
    (multiPolynomialWeylRepGL R N (fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s) e).Equiv
      (Representation.ofGL (prodSchurRep μ e)) :=
  .mk (multiDualCoordEquiv hμ) fun g ↦ by
    ext φ : 1
    simp [Representation.ofGL_apply, multiDualCoordEquiv_dualMap_prodMulLeftMap]

/-- The equivalence `multiPolynomialWeylRepGLEquiv` is given by the coordinates
`multiDualCoordEquiv`. -/
@[simp]
theorem multiPolynomialWeylRepGLEquiv_apply [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ)
    (φ : Module.Dual R (multiDualWeylModule R N fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s)) :
    multiPolynomialWeylRepGLEquiv μ hμ e φ = multiDualCoordEquiv hμ φ :=
  (rfl)

end Coordinates

section Complex

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- **Over `ℂ` the Weyl module is the external tensor product of the irreducible representations
of highest weights `μ τ + e τ`.** For a family of Young diagrams with `μ τ` having at most `N τ`
rows, the linear dual of the polynomial model of the multi-place dual Weyl module of the row
lengths of `μ`, twisted by `∏_τ det ^ e τ`, is equivalent to the external tensor product of the
rational Weyl modules of `GL_{N τ}(ℂ)` of highest weights `μ τ + e τ`. -/
theorem nonempty_equiv_multiPolynomialWeylRepGL_piExternalTensor_rationalWeylRep
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (hμN : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    Nonempty ((multiPolynomialWeylRepGL ℂ N (fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s) e).Equiv
      (Representation.piExternalTensor fun τ ↦
        rationalWeylRep ℂ (N τ) ((weightOfShape (N τ) (μ τ)).shift (e τ)))) := by
  classical
  obtain ⟨φ⟩ := nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep N μ e hμN
  exact ⟨(multiPolynomialWeylRepGLEquiv μ hμ e).trans φ⟩

/-- Over `ℂ`, the Weyl module of weight `(μ, e)` of `∏_τ GL(N τ)` in the polynomial model is
irreducible when each `μ τ` has at most `N τ` rows. -/
theorem isIrreducible_multiPolynomialWeylRepGL (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (hμN : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    (multiPolynomialWeylRepGL ℂ N (fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s) e).IsIrreducible := by
  classical
  exact (multiPolynomialWeylRepGLEquiv μ hμ e).symm.isIrreducible
    (isIrreducible_ofGL_prodSchurRep N μ e hμN)

end Complex

end DualWeylModule

end TauCeti

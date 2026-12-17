/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# Coleman coordinates and the logarithmic matrix

This file contains the linear algebra by which Lei, Loeffler and Zerbes split the Perrin-Riou
regulator of a crystalline representation into Coleman maps and a logarithmic matrix. All
coordinate vectors are rows, so a matrix acts on them from the right.

Let `f : H →ₗ[R] W` be `R`-linear and `e` an `R`-basis of `W`, indexed by a finite type `κ`. The
*Coleman coordinates* `TauCeti.colemanCoordinates e f` of `z : H` are the coordinates of `f z` in
the basis `e`. In the application `R` is the Iwasawa algebra, `H` is the module of `ψ`-invariants
of a Wach module, `f` is `1 - φ`, `W` is the `ψ = 0` part of the Frobenius pullback of the Wach
module and `e` is the basis `(1 + π) φ(nᵢ)` coming from a basis `nᵢ` of the Wach module.

Let `R → A` be an algebra, `b` an `A`-basis of an `A`-module `Y` and `j : W →ₗ[R] Y` an `R`-linear
map. The *logarithmic matrix* `TauCeti.logarithmicMatrix e b j` has as its `i`-th row the
`b`-coordinates of `j (e i)`. It encodes `j` after extending scalars to `A`: the `b`-coordinates of
`j w` are the `e`-coordinates of `w`, mapped to `A`, times the logarithmic matrix. In the
application `A` is the algebra of tempered distributions on `Γ`, `Y` is the corresponding module
built from the crystalline module with a basis `(1 + π) ⊗ νⱼ`, and `j` is the comparison
inclusion. The logarithmic matrix need not be invertible, and its entries need not lie in the image
of `R`.

## Main definitions

* `TauCeti.colemanCoordinates e f`: the `R`-linear map `z ↦ e.equivFun (f z)`.
* `TauCeti.logarithmicMatrix e b j`: the matrix with entries `b.repr (j (e i)) k`.

## Main results

* `TauCeti.repr_vecMul_logarithmicMatrix`: the expansion `b.repr (j w) = (e.repr w) M` of the image
  of `w` in the row coordinates, the coordinates of `w` being mapped to `A` first.
* `TauCeti.colemanCoordinates_vecMul_logarithmicMatrix`: the coordinate decomposition
  `b.repr (j (f z)) = Col(z) M`.
* `TauCeti.logarithmicMatrix_comp` and `TauCeti.logarithmicMatrix_restrictScalars_comp`: the
  logarithmic matrix of a composite.
* `TauCeti.basis_toMatrix_transpose_map_mul_logarithmicMatrix_mul_basis_toMatrix_transpose`:
  constant changes of the two bases. If the new bases are `e' = U e` and `b' = B b`, the new
  matrix is `U M B⁻¹`, with `U` mapped to `A`.
* `TauCeti.logarithmicMatrix_eq_transpose_linearMap_toMatrix_liftBaseChange`: for commutative
  `A`, the logarithmic matrix is the transpose of the matrix of the `A`-linear extension
  `A ⊗[R] W →ₗ[A] Y` of `j`.

## References

* A. Lei, D. Loeffler and S. L. Zerbes, *Coleman maps and the p-adic regulator*, Algebra & Number
  Theory 5 (2011), no. 8, 1095–1131, §3A, equation (1), Remark 3.1, Lemma 3.3 and Definition 3.4,
  and §5C, Remark 5.12.
-/

public section

open Matrix

namespace TauCeti

section ColemanCoordinates

variable {R H H' W κ : Type*} [Semiring R] [AddCommMonoid H] [Module R H]
  [AddCommMonoid H'] [Module R H'] [AddCommMonoid W] [Module R W] [Finite κ]

/-- The Coleman coordinates of an `R`-linear map `f : H →ₗ[R] W` in an `R`-basis `e` of `W`: the
`R`-linear map sending `z` to the row of coordinates of `f z` in `e`. -/
noncomputable def colemanCoordinates (e : Module.Basis κ R W) (f : H →ₗ[R] W) : H →ₗ[R] κ → R :=
  e.equivFun.toLinearMap ∘ₗ f

@[simp]
theorem colemanCoordinates_apply (e : Module.Basis κ R W) (f : H →ₗ[R] W) (z : H) :
    colemanCoordinates e f z = e.repr (f z) :=
  (rfl)

/-- The map `f` is recovered from its Coleman coordinates. -/
theorem equivFun_symm_colemanCoordinates (e : Module.Basis κ R W) (f : H →ₗ[R] W) (z : H) :
    e.equivFun.symm (colemanCoordinates e f z) = f z :=
  e.equivFun.symm_apply_apply (f z)

/-- Coleman coordinates are compatible with precomposition. -/
theorem colemanCoordinates_comp (e : Module.Basis κ R W) (f : H →ₗ[R] W) (g : H' →ₗ[R] H) :
    colemanCoordinates e (f ∘ₗ g) = colemanCoordinates e f ∘ₗ g :=
  (rfl)

@[simp]
theorem colemanCoordinates_zero (e : Module.Basis κ R W) :
    colemanCoordinates e (0 : H →ₗ[R] W) = 0 :=
  LinearMap.comp_zero _

@[simp]
theorem colemanCoordinates_add (e : Module.Basis κ R W) (f g : H →ₗ[R] W) :
    colemanCoordinates e (f + g) = colemanCoordinates e f + colemanCoordinates e g :=
  LinearMap.comp_add _ _ _

/-- The Coleman coordinates of the identity are the coordinate map of the basis. -/
@[simp]
theorem colemanCoordinates_id (e : Module.Basis κ R W) :
    colemanCoordinates e LinearMap.id = e.equivFun.toLinearMap :=
  LinearMap.comp_id _

/-- The Coleman coordinates of the identity of `κ → R` in its standard basis are the identity. -/
theorem colemanCoordinates_basisFun_id :
    colemanCoordinates (Pi.basisFun R κ) LinearMap.id = LinearMap.id := by
  simp

/-- The Coleman coordinates of `f` vanish exactly where `f` does. -/
@[simp]
theorem ker_colemanCoordinates (e : Module.Basis κ R W) (f : H →ₗ[R] W) :
    LinearMap.ker (colemanCoordinates e f) = LinearMap.ker f :=
  LinearMap.ker_comp_of_ker_eq_bot _ e.equivFun.ker

/-- A linear map is determined by its Coleman coordinates in a fixed basis. -/
theorem colemanCoordinates_injective (e : Module.Basis κ R W) :
    Function.Injective (colemanCoordinates e : (H →ₗ[R] W) → H →ₗ[R] κ → R) := fun f g h =>
  LinearMap.ext fun z => by
    rw [← equivFun_symm_colemanCoordinates e f, h, equivFun_symm_colemanCoordinates]

end ColemanCoordinates

section LogarithmicMatrix

variable {R A W Y κ κ' : Type*} [Semiring R] [Semiring A] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Y] [Module A Y] [Module R Y]

/-- The logarithmic matrix of an `R`-linear map `j : W →ₗ[R] Y` from an `R`-module to an `A`-module,
with respect to an `R`-basis `e` of `W` and an `A`-basis `b` of `Y`. Its `i`-th row is the row of
`b`-coordinates of `j (e i)`. When `A` is an `R`-algebra acting compatibly on `Y`, it acts on rows
of `e`-coordinates from the right (`TauCeti.repr_vecMul_logarithmicMatrix`). -/
noncomputable def logarithmicMatrix (e : Module.Basis κ R W) (b : Module.Basis κ' A Y)
    (j : W →ₗ[R] Y) : Matrix κ κ' A :=
  Matrix.of fun i k => b.repr (j (e i)) k

@[simp]
theorem logarithmicMatrix_apply (e : Module.Basis κ R W) (b : Module.Basis κ' A Y)
    (j : W →ₗ[R] Y) (i : κ) (k : κ') :
    logarithmicMatrix e b j i k = b.repr (j (e i)) k :=
  (rfl)

@[simp]
theorem logarithmicMatrix_zero (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) :
    logarithmicMatrix e b (0 : W →ₗ[R] Y) = 0 := by
  ext
  simp

@[simp]
theorem logarithmicMatrix_add (e : Module.Basis κ R W) (b : Module.Basis κ' A Y)
    (j j' : W →ₗ[R] Y) :
    logarithmicMatrix e b (j + j') = logarithmicMatrix e b j + logarithmicMatrix e b j' := by
  ext
  simp

/-- A linear map into `Y` is determined by its logarithmic matrix. -/
theorem logarithmicMatrix_injective (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) :
    Function.Injective (logarithmicMatrix e b) := fun _ _ h =>
  e.ext fun i => b.repr.injective <| Finsupp.ext fun k => by
    simpa only [logarithmicMatrix_apply] using congrFun (congrFun h i) k

/-- With respect to a basis of an `R`-module, the logarithmic matrix of the identity is the
identity matrix. -/
@[simp]
theorem logarithmicMatrix_id [DecidableEq κ] (e : Module.Basis κ R W) :
    logarithmicMatrix e e LinearMap.id = 1 := by
  ext i k
  simp [Finsupp.single_apply, Matrix.one_apply]

end LogarithmicMatrix

section Expansion

variable {R A V W Y ι κ κ' : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Y] [Module A Y] [Module R Y] [IsScalarTower R A Y]

/-- The expansion of `j` in its logarithmic matrix: the `b`-coordinates of `j w` are the row of
`e`-coordinates of `w`, mapped to `A`, times the logarithmic matrix. -/
@[simp]
theorem repr_vecMul_logarithmicMatrix [Fintype κ] (e : Module.Basis κ R W)
    (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) (w : W) :
    (algebraMap R A ∘ e.repr w) ᵥ* logarithmicMatrix e b j = b.repr (j w) := by
  ext k
  conv_rhs => rw [← e.sum_repr w]
  simp only [vecMul, dotProduct, Function.comp_apply, logarithmicMatrix_apply, map_sum,
    Finsupp.finsetSum_apply, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul A, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The coordinate decomposition of Lei, Loeffler and Zerbes: the `b`-coordinates of `j (f z)` are
the Coleman coordinates of `z`, mapped to `A`, times the logarithmic matrix of `j`. -/
theorem colemanCoordinates_vecMul_logarithmicMatrix {H : Type*} [AddCommMonoid H] [Module R H]
    [Fintype κ] (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (f : H →ₗ[R] W)
    (j : W →ₗ[R] Y) (z : H) :
    (algebraMap R A ∘ colemanCoordinates e f z) ᵥ* logarithmicMatrix e b j = b.repr (j (f z)) :=
  repr_vecMul_logarithmicMatrix e b j (f z)

/-- For a family `v : ι → W`, the transposed matrix of `v` in the basis `e`, mapped to `A`, times
the logarithmic matrix of `j` has as its `i`-th row the `b`-coordinates of `j (v i)`. -/
theorem basis_toMatrix_transpose_map_mul_logarithmicMatrix_apply [Fintype κ]
    (e : Module.Basis κ R W) (v : ι → W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) (i : ι)
    (k : κ') :
    ((e.toMatrix v)ᵀ.map (algebraMap R A) * logarithmicMatrix e b j) i k = b.repr (j (v i)) k := by
  have hrow : (e.toMatrix v)ᵀ.map (algebraMap R A) i = algebraMap R A ∘ e.repr (v i) := by
    ext
    simp [Module.Basis.toMatrix_apply]
  rw [mul_apply_eq_vecMul, hrow, repr_vecMul_logarithmicMatrix]

/-- The logarithmic matrix of `j ∘ g` is the transposed matrix of `g`, mapped to `A`, times the
logarithmic matrix of `j`. -/
theorem logarithmicMatrix_comp [Fintype ι] [Fintype κ] [DecidableEq ι] (d : Module.Basis ι R V)
    (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) (g : V →ₗ[R] W) :
    logarithmicMatrix d b (j ∘ₗ g) =
      (LinearMap.toMatrix d e g)ᵀ.map (algebraMap R A) * logarithmicMatrix e b j := by
  ext i k
  rw [LinearMap.toMatrix_eq_basisToMatrix, basis_toMatrix_transpose_map_mul_logarithmicMatrix_apply,
    logarithmicMatrix_apply, LinearMap.comp_apply, Function.comp_apply]

/-- Changing the basis of the source: if `e'` is another basis of `W` with `e' i = ∑ U i l • e l`,
then the logarithmic matrix in `e'` is `U`, mapped to `A`, times the logarithmic matrix in `e`. Here
`U` is the transpose of `e.toMatrix e'`. -/
theorem basis_toMatrix_transpose_map_mul_logarithmicMatrix [Fintype κ] (e : Module.Basis κ R W)
    (e' : Module.Basis ι R W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) :
    (e.toMatrix e')ᵀ.map (algebraMap R A) * logarithmicMatrix e b j = logarithmicMatrix e' b j := by
  ext i k
  rw [basis_toMatrix_transpose_map_mul_logarithmicMatrix_apply, logarithmicMatrix_apply]

end Expansion

section TargetBasisChange

variable {R A W Y κ κ' ι' : Type*} [Semiring R] [CommSemiring A] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Y] [Module A Y] [Module R Y]

/-- For commutative `A`, the logarithmic matrix is the transpose of the matrix expressing the family
`j ∘ e` in the basis `b`. -/
theorem logarithmicMatrix_eq_transpose_basis_toMatrix (e : Module.Basis κ R W)
    (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) :
    logarithmicMatrix e b j = (b.toMatrix (j ∘ e))ᵀ := by
  ext i k
  rw [logarithmicMatrix_apply, transpose_apply, Module.Basis.toMatrix_apply, Function.comp_apply]

/-- Changing the basis of the target: if `b'` is another basis of `Y`, the logarithmic matrix in
`b` is the logarithmic matrix in `b'` times the transpose of `b.toMatrix b'`, the matrix expressing
`b'` in `b`. -/
theorem logarithmicMatrix_mul_basis_toMatrix_transpose [Fintype ι'] (e : Module.Basis κ R W)
    (b : Module.Basis κ' A Y) (b' : Module.Basis ι' A Y) (j : W →ₗ[R] Y) :
    logarithmicMatrix e b' j * (b.toMatrix b')ᵀ = logarithmicMatrix e b j := by
  rw [logarithmicMatrix_eq_transpose_basis_toMatrix, logarithmicMatrix_eq_transpose_basis_toMatrix,
    ← transpose_mul, b.toMatrix_mul_toMatrix]

end TargetBasisChange

section Commutative

variable {R A W Y Z ι κ κ' ι' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid W] [Module R W] [AddCommMonoid Y] [Module A Y] [Module R Y]
  [IsScalarTower R A Y] [AddCommMonoid Z] [Module A Z] [Module R Z] [IsScalarTower R A Z]

/-- The logarithmic matrix of `h ∘ j`, for an `A`-linear map `h`, is the logarithmic matrix of `j`
times the transposed matrix of `h`. -/
theorem logarithmicMatrix_restrictScalars_comp [Fintype κ'] [DecidableEq κ'] [Finite ι']
    (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (c : Module.Basis ι' A Z) (j : W →ₗ[R] Y)
    (h : Y →ₗ[A] Z) :
    logarithmicMatrix e c (h.restrictScalars R ∘ₗ j) =
      logarithmicMatrix e b j * (LinearMap.toMatrix b c h)ᵀ := by
  ext i k
  have hrow : logarithmicMatrix e b j i = ⇑(b.repr (j (e i))) :=
    funext (logarithmicMatrix_apply e b j i)
  rw [mul_apply_eq_vecMul, vecMul_transpose, hrow, LinearMap.toMatrix_mulVec_repr,
    logarithmicMatrix_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]

/-- Constant change of both bases. Let `e'` and `b'` be new bases of `W` and `Y`, with
`e' = U e` and `b' = B b` for the transposes `U` of `e.toMatrix e'` and `B` of `b.toMatrix b'`. Then
the new logarithmic matrix is `U M B⁻¹`, with `U` mapped to `A`; here `B⁻¹` is the transpose of
`b'.toMatrix b`. -/
theorem basis_toMatrix_transpose_map_mul_logarithmicMatrix_mul_basis_toMatrix_transpose
    [Fintype κ] [Fintype κ'] (e : Module.Basis κ R W) (e' : Module.Basis ι R W)
    (b : Module.Basis κ' A Y) (b' : Module.Basis ι' A Y) (j : W →ₗ[R] Y) :
    (e.toMatrix e')ᵀ.map (algebraMap R A) * logarithmicMatrix e b j * (b'.toMatrix b)ᵀ =
      logarithmicMatrix e' b' j := by
  rw [basis_toMatrix_transpose_map_mul_logarithmicMatrix,
    logarithmicMatrix_mul_basis_toMatrix_transpose]

/-- For commutative `A`, the logarithmic matrix of `j` is the transpose of the matrix, in the
`A`-bases `1 ⊗ e` and `b`, of the `A`-linear extension `A ⊗[R] W →ₗ[A] Y` of `j`. -/
theorem logarithmicMatrix_eq_transpose_linearMap_toMatrix_liftBaseChange [Fintype κ]
    [DecidableEq κ] [Finite κ'] (e : Module.Basis κ R W) (b : Module.Basis κ' A Y) (j : W →ₗ[R] Y) :
    logarithmicMatrix e b j =
      (LinearMap.toMatrix (Algebra.TensorProduct.basis A e) b (j.liftBaseChange A))ᵀ := by
  ext i k
  simp [LinearMap.toMatrix_apply]

end Commutative

end TauCeti

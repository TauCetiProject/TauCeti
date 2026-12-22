/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.Algebra.CentralSimple.BaseChange
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.RingTheory.PolynomialLaw.ReducedNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
-- Used only by the worked examples: the real numbers and the centrality of the real quaternions.
import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Central.Quaternion

/-!
# The reduced norm of a central simple algebra

Let `A` be a finite-dimensional central simple algebra over a field `K`. A separable closure of `K`
splits `A`, so `A` has a unique reduced norm law of degree `deg K A`
(`TauCeti.Algebra.existsUnique_isReducedNormLaw_deg`). Its ground map is the **reduced norm**
`TauCeti.Algebra.reducedNorm K A : A →* K`: for every field `L` over which `A` splits,
`L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced norm of `a` is the determinant of the image of `1 ⊗ a`.
It is the multiplicative companion of the reduced trace `TauCeti.Algebra.reducedTrace`.

The determinant of left multiplication by `a` is `Nrd(a) ^ deg K A`
(`TauCeti.Algebra.norm_eq_reducedNorm_pow_deg`), which loses information: the matrix of a
transposition in `M₂(𝔽₃)` has reduced norm `-1`, and left multiplication by it has determinant `1`.

## Main declarations

* `TauCeti.Algebra.reducedNormLaw`: the reduced norm as a polynomial law `A →ₚₗ[K] K`.
* `TauCeti.Algebra.reducedNorm`: the reduced norm `A →* K`.
* `TauCeti.Algebra.algebraMap_reducedNorm`: the reduced norm is the determinant in every splitting.
* `TauCeti.Algebra.reducedNorm_matrix`, `TauCeti.Algebra.reducedNorm_quaternionAlgebra`: on a matrix
  algebra it is the determinant, and on a quaternion algebra it is the norm form `x * star x`.
* `TauCeti.Algebra.reducedNorm_algebraMap`: `Nrd(c) = c ^ deg K A` for a scalar `c`.
* `TauCeti.Algebra.reducedNorm_algEquiv`, `TauCeti.Algebra.reducedNorm_op`,
  `TauCeti.Algebra.reducedNorm_tmul`: invariance under isomorphisms and passage to the opposite
  algebra, and compatibility with extension of scalars.
* `TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero`: an element is a unit exactly when its reduced
  norm is nonzero.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Section 2.6 (reduced norms and traces).
* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs 5, Section 9 (reduced norms
  and traces).
-/

public section

universe u

namespace TauCeti

open scoped TensorProduct

namespace Algebra

section Def

variable (K : Type u) (A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

private theorem nonempty_sepClosureSplitting :
    Nonempty (SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K)) :=
  (isSplittingField_of_isSepClosed K A (SeparableClosure K)).nonempty_algEquiv_matrix_deg

/-- A finite-dimensional central simple algebra has exactly one reduced norm law of degree equal to
its degree. -/
theorem existsUnique_isReducedNormLaw_deg : ∃! N : A →ₚₗ[K] K, N.IsReducedNormLaw (deg K A) :=
  PolynomialLaw.existsUnique_isReducedNormLaw (nonempty_sepClosureSplitting K A)

/-- **The reduced norm law** of a finite-dimensional central simple algebra `A` over `K`: the
reduced norm of `A` together with its values on `S ⊗[K] A` for all commutative `K`-algebras `S`. -/
noncomputable def reducedNormLaw : A →ₚₗ[K] K :=
  (existsUnique_isReducedNormLaw_deg K A).choose

/-- The defining property of the reduced norm law: it is the determinant in every splitting. -/
theorem isReducedNormLaw_reducedNormLaw : (reducedNormLaw K A).IsReducedNormLaw (deg K A) :=
  (existsUnique_isReducedNormLaw_deg K A).choose_spec.1

variable {K A} in
/-- The reduced norm law is the only reduced norm law of degree `deg K A`. -/
theorem _root_.PolynomialLaw.IsReducedNormLaw.eq_reducedNormLaw {N : A →ₚₗ[K] K}
    (hN : N.IsReducedNormLaw (deg K A)) : N = reducedNormLaw K A :=
  (existsUnique_isReducedNormLaw_deg K A).unique hN (isReducedNormLaw_reducedNormLaw K A)

/-- The reduced norm law is multiplicative. -/
theorem isMultiplicative_reducedNormLaw : (reducedNormLaw K A).IsMultiplicative :=
  (isReducedNormLaw_reducedNormLaw K A).isMultiplicative (nonempty_sepClosureSplitting K A)

/-- The reduced norm law is homogeneous of degree `deg K A`. -/
theorem isHomogeneousOfDegree_reducedNormLaw :
    (reducedNormLaw K A).IsHomogeneousOfDegree (deg K A) :=
  (isReducedNormLaw_reducedNormLaw K A).isHomogeneousOfDegree (nonempty_sepClosureSplitting K A)

/-- **The reduced norm** `Nrd : A → K` of a finite-dimensional central simple algebra `A` over a
field `K`. -/
noncomputable def reducedNorm : A →* K where
  toFun := (reducedNormLaw K A).ground
  map_one' := (isMultiplicative_reducedNormLaw K A).ground_one
  map_mul' := (isMultiplicative_reducedNormLaw K A).ground_mul

variable {K A}

/-- The ground map of the reduced norm law is the reduced norm. -/
@[simp]
theorem ground_reducedNormLaw (a : A) : (reducedNormLaw K A).ground a = reducedNorm K A a :=
  (rfl)

/-- **The reduced norm is the determinant in any splitting.** For every field extension `L / K` and
every `L`-algebra isomorphism `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the determinant of `e (1 ⊗ a)` is
the reduced norm of `a`, viewed in `L`. -/
theorem algebraMap_reducedNorm {L : Type*} [Field L] [Algebra K L] {m : Type*} [Fintype m]
    [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    algebraMap K L (reducedNorm K A a) = (e (1 ⊗ₜ a)).det := by
  have hm := deg_eq_of_finrank_eq_sq (finrank_eq_sq_of_algEquiv_matrix K A L
    (e.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin m))))
  let r : m ≃ Fin (deg K A) := (Fintype.equivFin m).trans (finCongr hm.symm)
  rw [← ground_reducedNormLaw, (isReducedNormLaw_reducedNormLaw K A).algebraMap_ground
    (nonempty_sepClosureSplitting K A) (e.trans (Matrix.reindexAlgEquiv L L r)),
    AlgEquiv.trans_apply, Matrix.det_reindexAlgEquiv]

/-- Over the base field itself: if `f : A ≃ₐ[K] Matrix m m K` presents `A` as a matrix algebra, the
reduced norm is the determinant. -/
theorem reducedNorm_eq_det {m : Type*} [Fintype m] [DecidableEq m] (f : A ≃ₐ[K] Matrix m m K)
    (a : A) : reducedNorm K A a = (f a).det := by
  simpa using algebraMap_reducedNorm ((Algebra.TensorProduct.lid K A).trans f) a

/-- Scaling by `c` multiplies the reduced norm by `c ^ deg K A`. -/
@[simp]
theorem reducedNorm_smul (c : K) (a : A) :
    reducedNorm K A (c • a) = c ^ deg K A * reducedNorm K A a :=
  (isHomogeneousOfDegree_reducedNormLaw K A).ground_smul c a

/-- The reduced norm of a scalar `c` is `c ^ deg K A`. -/
@[simp]
theorem reducedNorm_algebraMap (c : K) : reducedNorm K A (algebraMap K A c) = c ^ deg K A :=
  (isReducedNormLaw_reducedNormLaw K A).ground_algebraMap (nonempty_sepClosureSplitting K A) c

/-- The reduced norm is invariant under `K`-algebra isomorphisms. -/
@[simp]
theorem reducedNorm_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedNorm K B (f a) = reducedNorm K A a := by
  have h := (isReducedNormLaw_reducedNormLaw K B).comp_algEquiv f
  rw [← deg_eq_of_algEquiv f] at h
  rw [← ground_reducedNormLaw a, ← h.eq_reducedNormLaw]
  simp

/-- The reduced norm of the opposite algebra is the reduced norm: `Nrd (op a) = Nrd a`. -/
@[simp]
theorem reducedNorm_op (a : A) : reducedNorm K Aᵐᵒᵖ (MulOpposite.op a) = reducedNorm K A a := by
  have h := (isReducedNormLaw_reducedNormLaw K A).comp_op
  have hdeg : deg K Aᵐᵒᵖ = deg K A :=
    deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K).finrank_eq.symm
  rw [← hdeg] at h
  rw [← ground_reducedNormLaw (MulOpposite.op a), ← h.eq_reducedNormLaw]
  simp

/-- **The reduced norm is compatible with base change**: on `L ⊗[K] A`, central simple over `L`, the
reduced norm of `l ⊗ a` is `l ^ deg K A` times the reduced norm of `a`. -/
@[simp]
theorem reducedNorm_tmul (L : Type*) [Field L] [Algebra K L] (l : L) (a : A) :
    reducedNorm L (L ⊗[K] A) (l ⊗ₜ a) = l ^ deg K A * algebraMap K L (reducedNorm K A a) := by
  rw [TensorProduct.tmul_eq_smul_one_tmul l a, reducedNorm_smul, deg_baseChange]
  congr 1
  let Ω := AlgebraicClosure L
  obtain ⟨e⟩ := (isSplittingField_of_isSepClosed L (L ⊗[K] A) Ω).nonempty_algEquiv_matrix_deg
  apply (algebraMap L Ω).injective
  rw [algebraMap_reducedNorm e, ← IsScalarTower.algebraMap_apply,
    algebraMap_reducedNorm ((TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans e)]
  simp

/-- **The regular norm is a power of the reduced norm**: the determinant of left multiplication by
`a` on `A` is `Nrd(a) ^ deg K A`. -/
theorem norm_eq_reducedNorm_pow_deg (a : A) :
    _root_.Algebra.norm K a = reducedNorm K A a ^ deg K A := by
  obtain ⟨e⟩ := nonempty_sepClosureSplitting K A
  apply (algebraMap K (SeparableClosure K)).injective
  -- Mathlib defines `Algebra.lmul R B b` as `LinearMap.mulLeft R b`, and states base change for the
  -- former and conjugation by an algebra equivalence for the latter.
  have hL : (LinearMap.mulLeft K a).baseChange (SeparableClosure K) =
      LinearMap.mulLeft (SeparableClosure K) (1 ⊗ₜ a) := Algebra.baseChange_lmul a
  have hdet (M : Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K)) :
      LinearMap.det (LinearMap.mulLeft (SeparableClosure K) M) = M.det ^ deg K A := by
    simpa using Matrix.det_mulLeft_comp_mulRight M 1
  have hnorm : _root_.Algebra.norm K a = LinearMap.det (LinearMap.mulLeft K a) :=
    _root_.Algebra.norm_apply K a
  rw [map_pow, algebraMap_reducedNorm e, hnorm, ← LinearMap.det_baseChange, hL,
    ← LinearMap.det_conj _ e.toLinearEquiv, ← hdet, ← AlgEquiv.linearEquivConj_mulLeft,
    LinearEquiv.conj_apply, LinearMap.comp_assoc]

/-- An element of a central simple algebra is a unit exactly when its reduced norm is nonzero. -/
theorem isUnit_iff_reducedNorm_ne_zero {a : A} : IsUnit a ↔ reducedNorm K A a ≠ 0 := by
  refine ⟨fun h ↦ (h.map (reducedNorm K A)).ne_zero, fun h ↦ ?_⟩
  -- left multiplication by `a` has nonzero determinant, so it is invertible
  have hdet : IsUnit (LinearMap.det (Algebra.lmul K A a)) := by
    rw [← _root_.Algebra.norm_apply, norm_eq_reducedNorm_pow_deg]
    exact (pow_ne_zero _ h).isUnit
  exact Algebra.lmul_isUnit_iff.mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hdet)

end Def

section Matrix

variable (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The reduced norm of a full matrix algebra is the determinant. -/
@[simp]
theorem reducedNorm_matrix [Nonempty n] (M : Matrix n n K) :
    reducedNorm K (Matrix n n K) M = M.det :=
  reducedNorm_eq_det AlgEquiv.refl M

end Matrix

section Quaternion

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}
  [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]] [IsSimpleRing ℍ[K,c₁,c₂,c₃]]

/-- On a central simple quaternion algebra the reduced norm is the norm form `x * star x`. -/
@[simp]
theorem reducedNorm_quaternionAlgebra (x : ℍ[K,c₁,c₂,c₃]) :
    reducedNorm K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.normForm c₁ c₂ c₃ x := by
  have hdeg : deg K ℍ[K,c₁,c₂,c₃] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [QuaternionAlgebra.finrank_eq_four]; norm_num)
  obtain ⟨e⟩ := nonempty_sepClosureSplitting K ℍ[K,c₁,c₂,c₃]
  let e₂ := (e.trans (Matrix.reindexAlgEquiv _ (SeparableClosure K) (finCongr hdeg)))
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedNorm e₂]
  have h := QuaternionAlgebra.det_apply_eq_normForm_of_algEquiv_matrix
    ((QuaternionAlgebra.baseChange K (SeparableClosure K) c₁ c₂ c₃).symm.trans e₂)
    (QuaternionAlgebra.baseChange K (SeparableClosure K) c₁ c₂ c₃ (1 ⊗ₜ x))
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [h, QuaternionAlgebra.baseChange_tmul, one_smul]
  simp [QuaternionAlgebra.normForm_apply_coordinates]

end Quaternion

/-! ### Worked examples -/

section Examples

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

/-- On `M₂(ℚ)` the reduced norm is the determinant: `Nrd(diag(2, 3)) = 6`. -/
example : reducedNorm ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![2, 0; 0, 3] = 6 := by
  rw [reducedNorm_matrix, Matrix.det_fin_two_of]
  norm_num

/-- Over `𝔽₃` the reduced norm of a transposition matrix is `-1`, but left multiplication by it has
determinant `1`. The regular norm is not the reduced norm. -/
example : reducedNorm (ZMod 3) (Matrix (Fin 2) (Fin 2) (ZMod 3)) !![0, 1; 1, 0] = -1 ∧
    _root_.Algebra.norm (ZMod 3) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 := by
  have h : reducedNorm (ZMod 3) (Matrix (Fin 2) (Fin 2) (ZMod 3)) !![0, 1; 1, 0] = -1 := by
    rw [reducedNorm_matrix, Matrix.det_fin_two_of]
    norm_num
  refine ⟨h, ?_⟩
  rw [norm_eq_reducedNorm_pow_deg, h, deg_matrix, deg_self]
  norm_num

/-- The Hamilton quaternion `1 + i` has reduced norm `2`. -/
example : reducedNorm ℝ ℍ[ℝ] ⟨1, 1, 0, 0⟩ = 2 := by
  rw [reducedNorm_quaternionAlgebra, QuaternionAlgebra.normForm_apply_coordinates]
  norm_num

end Examples

end Algebra

end TauCeti

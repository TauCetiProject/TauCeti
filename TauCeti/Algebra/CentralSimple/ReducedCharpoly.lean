/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Imported publicly: `Matrix.charpoly` occurs in exported statements, the matrix simplicity
-- instance is needed to state `TauCeti.Algebra.reducedCharpoly_matrix`, the base-change module
-- supplies the instances making `L ⊗[K] A` central simple over `L`, the splitting module supplies
-- `TauCeti.Algebra.deg`, and `SeparableClosure K` occurs in the type of
-- `TauCeti.Algebra.sepClosureSplitting`.
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.Algebra.CentralSimple.BaseChange
public import TauCeti.Algebra.CentralSimple.Splitting
-- The quaternion reduced characteristic polynomial occurs in the statement of
-- `TauCeti.Algebra.reducedCharpoly_quaternionAlgebra`.
public import TauCeti.Algebra.Quaternion.ReducedCharpoly
-- Used only in proofs: the algebraic closure and infinite Galois descent, minimal polynomials over
-- a field, the coefficients of the characteristic polynomial, the Skolem-Noether theorem, the
-- Galois twist of a splitting, tower base change, and the algebra isomorphism onto the opposite
-- algebra given by an involution.
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CrossedProduct.Splitting.Basic
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.Algebra.Star.Opposite

/-!
# The reduced characteristic polynomial of a central simple algebra

Let `A` be a finite-dimensional central simple algebra over a field `K`. This file defines the
**reduced characteristic polynomial** `TauCeti.Algebra.reducedCharpoly K A a : K[X]` of `a : A`:
after extending scalars to any field `L` over which `A` splits, `L ⊗[K] A ≃ₐ[L] Matrix m m L`, it
is the characteristic polynomial of the image of `1 ⊗ a`. It is monic of degree `deg K A`, and `a`
is a root of it. Its coefficients include the reduced trace (`TauCeti.Algebra.reducedTrace`) and
the reduced norm (`TauCeti.Algebra.reducedNorm`), up to sign.

## The construction

The definition uses the separable closure `SeparableClosure K`, which splits `A`
(`TauCeti.Algebra.isSplittingField_of_isSepClosed`), and a chosen splitting over it. The choice
does not matter: two splittings over the same field differ by an automorphism of a matrix
algebra, which is inner by Skolem-Noether, and the characteristic polynomial is invariant under
conjugation. Twisting a splitting by a Galois automorphism `σ` gives another splitting, so the
coefficients are `σ`-invariant, and infinite Galois theory
(`InfiniteGalois.mem_range_algebraMap_iff_fixed`) puts them in `K`. An arbitrary splitting field
`L` is compared with the separable closure inside an algebraic closure of `L`, which receives a
copy of the separable closure of `K`; this gives the characterization
`TauCeti.Algebra.map_reducedCharpoly`, from which every other property is derived without
unfolding the definition.

## Main results

* `TauCeti.Algebra.sepClosureSplitting`: a chosen splitting of `A` over the separable closure.
* `TauCeti.Algebra.splitting_one_tmul_algebraMap`: an isomorphism `L ⊗[K] A ≃ₐ[L] B`, such as a
  splitting, sends `1 ⊗ c`, for a scalar `c`, to the scalar `c`.
* `TauCeti.Algebra.splitting_conj_baseChange_mulLeft`: such an isomorphism turns the base change of
  left multiplication by `a` into left multiplication by the image of `1 ⊗ a`.
* `TauCeti.Algebra.reducedCharpoly`: the reduced characteristic polynomial.
* `TauCeti.Algebra.map_reducedCharpoly`: for every field extension `L / K` and every splitting
  `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced characteristic polynomial of `a` maps to the
  characteristic polynomial of `e (1 ⊗ a)`.
* `TauCeti.Algebra.monic_reducedCharpoly`, `TauCeti.Algebra.natDegree_reducedCharpoly`: it is
  monic of degree `deg K A`.
* `TauCeti.Algebra.aeval_self_reducedCharpoly`: the reduced Cayley–Hamilton theorem.
* `TauCeti.Algebra.reducedCharpoly_algebraMap`: on a scalar `c` it is `(X - c) ^ deg K A`.
* `TauCeti.Algebra.reducedCharpoly_eq_charpoly`, `TauCeti.Algebra.reducedCharpoly_matrix`: on a
  matrix algebra over `K` it is the characteristic polynomial.
* `TauCeti.Algebra.reducedCharpoly_algEquiv`, `TauCeti.Algebra.reducedCharpoly_op`,
  `TauCeti.Algebra.reducedCharpoly_star`: invariance under algebra isomorphisms, passage to the
  opposite algebra, and invariance under a `K`-linear involution.
* `TauCeti.Algebra.reducedCharpoly_one_tmul`: compatibility with base change to a field extension.
* `TauCeti.Algebra.deg_quaternionAlgebra`, `TauCeti.Algebra.reducedCharpoly_quaternionAlgebra`: a
  quaternion algebra has degree `2`, and on a central simple quaternion algebra the reduced
  characteristic polynomial is the quaternion one, `QuaternionAlgebra.reducedCharpoly`.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Section 2.6 (reduced norms and traces).
* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs 5, Section 9 (reduced
  characteristic polynomials, norms and traces).
-/

public section

namespace TauCeti

open Polynomial
open scoped TensorProduct

namespace Algebra

section AlgEquiv

variable {K A L B : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [CommSemiring L]
  [Algebra K L] [Semiring B] [Algebra L B]

/-- An `L`-algebra isomorphism `e : L ⊗[K] A ≃ₐ[L] B`, such as a splitting of `A` over `L`, sends
`1 ⊗ c`, for a scalar `c : K`, to the scalar `c` of `B`. -/
theorem splitting_one_tmul_algebraMap (e : L ⊗[K] A ≃ₐ[L] B) (c : K) :
    e (1 ⊗ₜ algebraMap K A c) = algebraMap L B (algebraMap K L c) := by
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact e.commutes _

/-- An `L`-algebra isomorphism `e : L ⊗[K] A ≃ₐ[L] B`, such as a splitting of `A` over `L`,
conjugates the base change of left multiplication by `a : A` to left multiplication by
`e (1 ⊗ a)`. -/
theorem splitting_conj_baseChange_mulLeft (e : L ⊗[K] A ≃ₐ[L] B) (a : A) :
    e.toLinearEquiv.conj ((LinearMap.mulLeft K a).baseChange L) =
      LinearMap.mulLeft L (e (1 ⊗ₜ a)) := by
  -- `Algebra.baseChange_lmul` is stated with `Algebra.lmul R B f`, whose underlying map is
  -- `LinearMap.mulLeft R f` by definition.
  rw [show (LinearMap.mulLeft K a).baseChange L = LinearMap.mulLeft L (1 ⊗ₜ a) from
    Algebra.baseChange_lmul a]
  exact AlgEquiv.linearEquivConj_mulLeft e _

end AlgEquiv

section Splitting

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Two splittings of `A` over the same field have the same characteristic polynomial: they differ
by an automorphism of a matrix algebra, which is inner by Skolem-Noether. -/
private theorem charpoly_splitting_eq {L : Type*} [Field L] [Algebra K L]
    {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (e' : L ⊗[K] A ≃ₐ[L] Matrix m' m' L) (x : L ⊗[K] A) :
    (e x).charpoly = (e' x).charpoly := by
  -- Both matrix sizes square to `finrank K A`.
  have hm := finrank_eq_sq_of_algEquiv_matrix K A L
    (e.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin m)))
  have hm' := finrank_eq_sq_of_algEquiv_matrix K A L
    (e'.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin m')))
  have hcard : Fintype.card m' = Fintype.card m :=
    Nat.pow_left_injective two_ne_zero (hm'.symm.trans hm)
  let r : m' ≃ m := Fintype.equivOfCardEq hcard
  -- Empty matrices have characteristic polynomial `1`.
  rcases isEmpty_or_nonempty m with _ | _
  · have : IsEmpty m' := r.isEmpty
    rw [Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
  obtain ⟨u, hu⟩ := exists_unit_conj_of_algEquiv L
    (e.symm.trans (e'.trans (Matrix.reindexAlgEquiv L L r)))
  have h := hu (e x)
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Matrix.coe_reindexAlgEquiv, Matrix.coe_units_inv] at h
  rw [← Matrix.charpoly_units_conj u (e x), ← h]
  exact Matrix.charpoly_reindex r (e' x)

/-- A splitting over `L` extends to a splitting over any field `Ω` above `L`, and the
characteristic polynomial moves along `L → Ω`. -/
private theorem exists_splitting_charpoly_eq_map {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    ∃ e' : Ω ⊗[K] A ≃ₐ[Ω] Matrix m m Ω, ∀ a : A,
      (e' (1 ⊗ₜ a)).charpoly = (e (1 ⊗ₜ a)).charpoly.map (algebraMap L Ω) := by
  refine ⟨(TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans (matrixBaseChangeAlgEquiv L Ω m)),
    fun a ↦ ?_⟩
  simp [← Matrix.charpoly_map]

/-- The characteristic polynomial of a splitting over a Galois extension, evaluated on `1 ⊗ a`, is
fixed by the Galois group: twisting the splitting by `σ` is another splitting, whose
characteristic polynomial is the `σ`-image. -/
private theorem galois_charpoly_splitting {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L)
    (σ : L ≃ₐ[K] L) (a : A) :
    (e (1 ⊗ₜ a)).charpoly.map (σ : L →+* L) = (e (1 ⊗ₜ a)).charpoly := by
  -- The `σ`-twist of `e` by the `L`-algebra automorphism `splittingAut e σ` is again a splitting.
  have h : (e.trans (splittingAut e σ).symm) (1 ⊗ₜ a) = (e (1 ⊗ₜ a)).map (σ : L →+* L) := by
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq]
    refine .trans ?_ (splittingAut_map e σ _).symm
    simp
  rw [← Matrix.charpoly_map, ← h]
  exact charpoly_splitting_eq _ e _

end Splitting

section Def

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- A chosen splitting of `A` over the separable closure of `K`. -/
noncomputable def sepClosureSplitting :
    SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
  (isSplittingField_of_isSepClosed K A (SeparableClosure K)).nonempty_algEquiv_matrix_deg.some

private theorem exists_map_eq_charpoly_sepClosureSplitting (a : A) :
    ∃ p : K[X], p.map (algebraMap K (SeparableClosure K)) =
      (sepClosureSplitting K A (1 ⊗ₜ a)).charpoly := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n ↦ ?_)
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_
  simpa using congrArg (fun p : (SeparableClosure K)[X] ↦ p.coeff n)
    (galois_charpoly_splitting (sepClosureSplitting K A) σ a)

/-- **The reduced characteristic polynomial** of an element `a` of a finite-dimensional central
simple algebra `A` over a field `K`: the characteristic polynomial of the image of `1 ⊗ a` under
any splitting of `A` over a field extension of `K` (`TauCeti.Algebra.map_reducedCharpoly`). -/
noncomputable def reducedCharpoly (a : A) : K[X] :=
  (exists_map_eq_charpoly_sepClosureSplitting K A a).choose

private theorem map_reducedCharpoly_sepClosure (a : A) :
    (reducedCharpoly K A a).map (algebraMap K (SeparableClosure K)) =
      (sepClosureSplitting K A (1 ⊗ₜ a)).charpoly :=
  (exists_map_eq_charpoly_sepClosureSplitting K A a).choose_spec

variable {K A}

/-- **The reduced characteristic polynomial is the characteristic polynomial of any splitting.**
For every field extension `L / K` and every `L`-algebra isomorphism
`e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the characteristic polynomial of `e (1 ⊗ a)` is the reduced
characteristic polynomial of `a`, viewed over `L`. -/
theorem map_reducedCharpoly {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    (reducedCharpoly K A a).map (algebraMap K L) = (e (1 ⊗ₜ a)).charpoly := by
  -- Compare `e` with the separable-closure splitting in an algebraically closed field `Ω`
  -- containing both `L` and a copy of the separable closure of `K`.
  let Ω := AlgebraicClosure L
  let φ : SeparableClosure K →ₐ[K] Ω := IsAlgClosed.lift
  let : Algebra (SeparableClosure K) Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) Ω :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  obtain ⟨e₁, he₁⟩ := exists_splitting_charpoly_eq_map e Ω
  obtain ⟨e₂, he₂⟩ := exists_splitting_charpoly_eq_map (sepClosureSplitting K A) Ω
  apply map_injective _ (algebraMap L Ω).injective
  rw [← he₁, charpoly_splitting_eq e₁ e₂, he₂, ← map_reducedCharpoly_sepClosure, map_map, map_map,
    ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

/-- The reduced characteristic polynomial is monic. -/
theorem monic_reducedCharpoly (a : A) : (reducedCharpoly K A a).Monic := by
  apply monic_of_injective (algebraMap K (SeparableClosure K)).injective
  rw [map_reducedCharpoly (sepClosureSplitting K A)]
  exact Matrix.charpoly_monic _

/-- The reduced characteristic polynomial has degree `deg K A`. -/
@[simp]
theorem natDegree_reducedCharpoly (a : A) : (reducedCharpoly K A a).natDegree = deg K A := by
  rw [← natDegree_map (algebraMap K (SeparableClosure K)),
    map_reducedCharpoly (sepClosureSplitting K A), Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

/-- **The reduced Cayley–Hamilton theorem**: every element of a central simple algebra is a root of
its reduced characteristic polynomial. -/
@[simp]
theorem aeval_self_reducedCharpoly (a : A) : aeval a (reducedCharpoly K A a) = 0 := by
  let e := sepClosureSplitting K A
  -- `x ↦ e (1 ⊗ x)` is an injective `K`-algebra map into matrices over the separable closure.
  let f : A →ₐ[K] Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
    (e.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight
  have hf : Function.Injective f := e.injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap K (SeparableClosure K)).injective)
  apply hf
  rw [map_zero, ← aeval_algHom_apply, ← aeval_map_algebraMap (SeparableClosure K),
    map_reducedCharpoly e]
  exact Matrix.aeval_self_charpoly _

/-- The reduced characteristic polynomial of a scalar `c` is `(X - c) ^ deg K A`. -/
@[simp]
theorem reducedCharpoly_algebraMap (c : K) :
    reducedCharpoly K A (algebraMap K A c) = (X - C c) ^ deg K A := by
  apply map_injective _ (algebraMap K (SeparableClosure K)).injective
  rw [map_reducedCharpoly (sepClosureSplitting K A), splitting_one_tmul_algebraMap,
    Matrix.algebraMap_eq_diagonal, Matrix.charpoly_diagonal]
  simp

/-- Over the base field itself: if `f : A ≃ₐ[K] Matrix m m K` presents `A` as a matrix algebra, the
reduced characteristic polynomial is the characteristic polynomial. -/
theorem reducedCharpoly_eq_charpoly {m : Type*} [Fintype m] [DecidableEq m]
    (f : A ≃ₐ[K] Matrix m m K) (a : A) : reducedCharpoly K A a = (f a).charpoly := by
  simpa using map_reducedCharpoly ((Algebra.TensorProduct.lid K A).trans f) a

/-- The reduced characteristic polynomial is invariant under `K`-algebra isomorphisms. -/
@[simp]
theorem reducedCharpoly_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedCharpoly K B (f a) = reducedCharpoly K A a := by
  apply map_injective _ (algebraMap K (SeparableClosure K)).injective
  rw [map_reducedCharpoly (sepClosureSplitting K B),
    map_reducedCharpoly
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := SeparableClosure K)
        (A₁ := SeparableClosure K)) f).trans (sepClosureSplitting K B))]
  simp

/-- The reduced characteristic polynomial of `op a` in the opposite algebra is that of `a`. -/
@[simp]
theorem reducedCharpoly_op (a : A) :
    reducedCharpoly K Aᵐᵒᵖ (MulOpposite.op a) = reducedCharpoly K A a := by
  let e := sepClosureSplitting K A
  -- Transposition turns the opposite of the matrix algebra back into the matrix algebra.
  let eop : SeparableClosure K ⊗[K] Aᵐᵒᵖ ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
    (TensorProduct.baseChangeOpAlgEquiv K (SeparableClosure K) A).trans
      ((AlgEquiv.op e).trans (Matrix.transposeAlgEquiv _ _ _).symm)
  apply map_injective _ (algebraMap K (SeparableClosure K)).injective
  rw [map_reducedCharpoly eop, map_reducedCharpoly e]
  simp [eop, Matrix.charpoly_transpose]

/-- A `K`-linear involution preserves the reduced characteristic polynomial. -/
@[simp]
theorem reducedCharpoly_star [StarRing K] [TrivialStar K] [StarRing A] [StarModule K A] (a : A) :
    reducedCharpoly K A (star a) = reducedCharpoly K A a := by
  rw [← reducedCharpoly_op, ← starOpAlgEquiv_apply K, reducedCharpoly_algEquiv]

/-- **The reduced characteristic polynomial is compatible with base change**: on `L ⊗[K] A`, central
simple over `L`, that of `1 ⊗ a` is the image of that of `a`. -/
@[simp]
theorem reducedCharpoly_one_tmul (L : Type*) [Field L] [Algebra K L] (a : A) :
    reducedCharpoly L (L ⊗[K] A) (1 ⊗ₜ a) = (reducedCharpoly K A a).map (algebraMap K L) := by
  let Ω := AlgebraicClosure L
  obtain ⟨e⟩ := (isSplittingField_of_isSepClosed L (L ⊗[K] A) Ω).nonempty_algEquiv_matrix_deg
  apply map_injective _ (algebraMap L Ω).injective
  rw [map_reducedCharpoly e, map_map, ← IsScalarTower.algebraMap_eq,
    map_reducedCharpoly ((TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans e)]
  simp

end Def

/-- The reduced characteristic polynomial on a full matrix algebra is the characteristic
polynomial. -/
@[simp]
theorem reducedCharpoly_matrix (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n K) : reducedCharpoly K (Matrix n n K) M = M.charpoly :=
  reducedCharpoly_eq_charpoly AlgEquiv.refl M

section Quaternion

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}

/-- A quaternion algebra has degree `2`. -/
@[simp]
theorem deg_quaternionAlgebra : deg K ℍ[K,c₁,c₂,c₃] = 2 :=
  deg_eq_of_finrank_eq_sq (by rw [QuaternionAlgebra.finrank_eq_four]; norm_num)

/-- On a central simple quaternion algebra the reduced characteristic polynomial is the quaternion
one, `X² - (x + star x) X + x * star x`. -/
theorem reducedCharpoly_quaternionAlgebra [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]]
    [IsSimpleRing ℍ[K,c₁,c₂,c₃]] (x : ℍ[K,c₁,c₂,c₃]) :
    reducedCharpoly K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.reducedCharpoly c₁ c₂ c₃ x := by
  by_cases hx : x ∈ (algebraMap K ℍ[K,c₁,c₂,c₃]).range
  · obtain ⟨r, rfl⟩ := hx
    rw [reducedCharpoly_algebraMap, deg_quaternionAlgebra, QuaternionAlgebra.coe_algebraMap,
      QuaternionAlgebra.reducedCharpoly_coe]
  · -- Off the scalars both are monic of degree two and divisible by the minimal polynomial.
    rw [← QuaternionAlgebra.minpoly_eq_reducedCharpoly hx]
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (.of_finite K x))
      (monic_reducedCharpoly x) (minpoly.dvd K x (aeval_self_reducedCharpoly x)) ?_
    rw [natDegree_reducedCharpoly, deg_quaternionAlgebra,
      QuaternionAlgebra.minpoly_eq_reducedCharpoly hx, QuaternionAlgebra.natDegree_reducedCharpoly]

end Quaternion

/-- On `M₂(K)` the reduced characteristic polynomial of `diag (a, b)` is `(X - a) (X - b)`. -/
example {K : Type*} [Field K] (a b : K) :
    reducedCharpoly K (Matrix (Fin 2) (Fin 2) K) (Matrix.diagonal ![a, b]) =
      (X - C a) * (X - C b) := by
  simp [Matrix.charpoly_diagonal]

end Algebra

end TauCeti

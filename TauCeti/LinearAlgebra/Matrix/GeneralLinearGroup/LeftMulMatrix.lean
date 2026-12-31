/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL`, `Matrix.GeneralLinearGroup.det` and `Matrix.GeneralLinearGroup.scalar` occur in the
-- statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Basis` occurs in the statements below.
public import Mathlib.LinearAlgebra.Basis.Defs
-- `Algebra.leftMulMatrix` is the body of `TauCeti.unitsLeftMulMatrix`, so it must be imported
-- publicly.
public import Mathlib.LinearAlgebra.Matrix.ToLin
-- `Basis.baseChange` and `Algebra.TensorProduct` occur in the base-change statements below.
public import Mathlib.LinearAlgebra.TensorProduct.Basis
-- `Algebra.norm` and `Algebra.trace` occur in the statements below.
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
-- `Algebra.TensorProduct.basis` occurs in the statement of `TauCeti.unitsLeftMulMatrix_map`.
public import Mathlib.RingTheory.TensorProduct.Free
-- `glMapMulAut` and `GeneralLinearGroup.map` occur in the base-change statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- `Algebra.normUnits` occurs in the statement of `TauCeti.det_unitsLeftMulMatrix`.
public import TauCeti.RingTheory.Norm.Units
-- `Algebra.leftMulMatrix_algebraMap` and `Algebra.leftMulMatrix_map` are used in proofs below.
import TauCeti.LinearAlgebra.Matrix.ToLin
-- `Algebra.leftMulMatrix_rTensor` is used in the proof of `TauCeti.unitsLeftMulMatrix_map`.
import TauCeti.RingTheory.TensorProduct.Free

/-!
# The unit group of an algebra inside a general linear group

Let `S` be an algebra over a commutative semiring `R`, free with basis `b : Module.Basis ι R S`.
Multiplication by `x : S` is an `R`-linear endomorphism of `S`, and its matrix in the basis `b` is
Mathlib's `Algebra.leftMulMatrix b x`. When `x` is a **unit** that matrix is invertible, so the
regular representation restricts to a group homomorphism

`TauCeti.unitsLeftMulMatrix b : Sˣ →* GL ι R`.

It is injective, it sends a unit of the base ring to the corresponding scalar matrix, and it
converts the two standard invariants of an element of `S` into the two standard invariants of a
matrix: its determinant is the algebra norm and its trace is the algebra trace. Only these last
two ask for a ring, the level `Algebra.norm` and `Algebra.trace` are stated at; the embedding
itself lives over a semiring.

The motivating instance is a degree-`2` field extension `E/F`, where this embeds `Eˣ` in
`GL (Fin 2) F` as the **non-split torus**; see
`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/NonSplitTorus/Basic.lean`. Compare
`Matrix.GeneralLinearGroup.diagonal`, which embeds the *split* torus.

We also characterize the range of `TauCeti.unitsLeftMulMatrix b` as the invertible matrices in the
range of `Algebra.leftMulMatrix b`, and record the equivariance and descent of
`TauCeti.unitsLeftMulMatrix (b.baseChange R')` under scalar extension `R → R'` and `R`-algebra
automorphisms of `R'`.

## Main definitions

* `TauCeti.unitsLeftMulMatrix`: the units of `S` acting on `S` by left multiplication, read in a
  basis as elements of `GL ι R`.

## Main results

* `TauCeti.toLin_unitsLeftMulMatrix_one`: a unit is the value at `1` of the endomorphism with its
  matrix.
* `TauCeti.unitsLeftMulMatrix_injective`: the embedding is injective.
* `TauCeti.toMatrix_algHom_mul_leftMulMatrix`: the matrix of an algebra homomorphism
  `S →ₐ[R] T` intertwines left multiplication on `S` and on `T`.
* `TauCeti.unitsLeftMulMatrix_algEquiv`: an algebra isomorphism `S ≃ₐ[R] T` conjugates the
  embedding of `Sˣ` into that of `Tˣ`, by its matrix.
* `TauCeti.det_unitsLeftMulMatrix`: its determinant is `TauCeti.Algebra.normUnits R`, with
  underlying value `Algebra.norm R` (`TauCeti.val_det_unitsLeftMulMatrix`).
* `TauCeti.trace_unitsLeftMulMatrix`: its trace is `Algebra.trace R S`.
* `TauCeti.mem_range_unitsLeftMulMatrix_iff`: an invertible matrix lies in
  `(unitsLeftMulMatrix b).range` iff its underlying matrix lies in
  `(Algebra.leftMulMatrix b).range`.
* `TauCeti.mem_range_unitsLeftMulMatrix_iff_forall_toLin`: this holds iff the endomorphism `f` of
  `S` with matrix `g` satisfies `f (b j) = f 1 * b j` for every `j`.
* `TauCeti.unitsLeftMulMatrix_map`: for `φ : A →ₐ[R] B`, the embedding of `(A ⊗[R] S)ˣ` in
  `GL ι A` is carried by `φ` to the embedding of `(B ⊗[R] S)ˣ` in `GL ι B`.
* `TauCeti.unitsLeftMulMatrix_baseChange_glMapMulAut`: entrywise action of `τ : R' ≃ₐ[R] R'`
  on `unitsLeftMulMatrix (b.baseChange R')` agrees with `τ ⊗ 1` on `(R' ⊗[R] S)ˣ`.
* `TauCeti.leftMulMatrix_baseChange_one_tmul` and
  `TauCeti.unitsLeftMulMatrix_baseChange_includeRight`: `leftMulMatrix (b.baseChange R')` and
  `unitsLeftMulMatrix (b.baseChange R')` on `1 ⊗ₜ y` agree with entrywise scalar extension.
* `TauCeti.exists_one_tmul_eq_of_unitsLeftMulMatrix_baseChange_eq_map` and
  `TauCeti.mem_range_unitsLeftMulMatrix_baseChange_map_iff`: for injective `algebraMap R R'`,
  `g.map (algebraMap R R') ∈ (unitsLeftMulMatrix (b.baseChange R')).range` iff
  `g ∈ (unitsLeftMulMatrix b).range`.

## References

* C. Bonnafé, *Representations of `SL₂(𝔽_q)`* (2011), Chapter 1.
-/

public section

open Matrix

namespace TauCeti

variable {R S ι : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [CommSemiring R] [Semiring S] [Algebra R S] (b : Module.Basis ι R S)

/-- The units of `S`, embedded in `GL ι R` by left multiplication read in the basis `b`. -/
noncomputable def unitsLeftMulMatrix : Sˣ →* GL ι R :=
  Units.map (Algebra.leftMulMatrix b).toRingHom.toMonoidHom

/-- The matrix underlying `unitsLeftMulMatrix b x` is `Algebra.leftMulMatrix b x`. -/
@[simp, grind =]
theorem coe_unitsLeftMulMatrix (x : Sˣ) :
    (unitsLeftMulMatrix b x : Matrix ι ι R) = Algebra.leftMulMatrix b (x : S) := by
  rfl

-- Not a `simp` lemma: `simp` rewrites the matrix on the left by `coe_unitsLeftMulMatrix`.
/-- A unit is recovered from its matrix: the endomorphism of `S` with matrix
`unitsLeftMulMatrix b x` takes the value `x` at `1`. -/
theorem toLin_unitsLeftMulMatrix_one (x : Sˣ) :
    Matrix.toLin b b (unitsLeftMulMatrix b x : Matrix ι ι R) 1 = x := by
  rw [coe_unitsLeftMulMatrix, Algebra.toLin_leftMulMatrix, LinearMap.mulLeft_apply, mul_one]

-- Not a `simp` lemma: `simp` rewrites the coercion on the left-hand side through
-- `coe_unitsLeftMulMatrix` first, so this lemma would never fire.
/-- The entries of `unitsLeftMulMatrix b x` are the coordinates of `x * b j` in the basis `b`. -/
theorem unitsLeftMulMatrix_apply (x : Sˣ) (i j : ι) :
    (unitsLeftMulMatrix b x : Matrix ι ι R) i j = b.repr ((x : S) * b j) i :=
  Algebra.leftMulMatrix_eq_repr_mul b (x : S) i j

/-- Left multiplication by a unit determines the unit. -/
theorem unitsLeftMulMatrix_injective : Function.Injective (unitsLeftMulMatrix b) := fun _ _ h =>
  Units.ext (Algebra.leftMulMatrix_injective b (congrArg Units.val h))

/-- A unit of the base ring is sent to the corresponding scalar matrix. -/
@[simp, grind =]
theorem unitsLeftMulMatrix_map_algebraMap (r : Rˣ) :
    unitsLeftMulMatrix b (Units.map (algebraMap R S : R →* S) r) =
      Matrix.GeneralLinearGroup.scalar ι r := by
  ext : 1
  rw [coe_unitsLeftMulMatrix, Units.coe_map, MonoidHom.coe_ofClass,
    Algebra.leftMulMatrix_algebraMap, Matrix.GeneralLinearGroup.coe_scalar]

variable {T : Type*} [Semiring T] [Algebra R T]

/-- The matrix of an algebra homomorphism `f : S →ₐ[R] T`, in bases `b` and `bT`, intertwines left
multiplication by `x` and by `f x`. -/
theorem toMatrix_algHom_mul_leftMulMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (bT : Module.Basis κ R T) (f : S →ₐ[R] T) (x : S) :
    LinearMap.toMatrix b bT f.toLinearMap * Algebra.leftMulMatrix b x =
      Algebra.leftMulMatrix bT (f x) * LinearMap.toMatrix b bT f.toLinearMap := by
  rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp]
  congr 1
  exact LinearMap.ext fun y ↦ by simp

/-- Conjugating by the matrix `g` of an algebra isomorphism `e : S ≃ₐ[R] T`, in bases `b` and
`bT`, carries left multiplication by a unit `u` to left multiplication by its image under `e`. -/
theorem unitsLeftMulMatrix_algEquiv (bT : Module.Basis ι R T) (e : S ≃ₐ[R] T) {g : GL ι R}
    (hg : (g : Matrix ι ι R) = LinearMap.toMatrix b bT e.toLinearMap) (u : Sˣ) :
    unitsLeftMulMatrix bT (Units.map (e : S →* T) u) = g * unitsLeftMulMatrix b u * g⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext : 1
  rw [Units.val_mul, Units.val_mul, coe_unitsLeftMulMatrix, coe_unitsLeftMulMatrix, Units.coe_map,
    MonoidHom.coe_ofClass, hg]
  exact (toMatrix_algHom_mul_leftMulMatrix b bT e.toAlgHom u).symm

end Semiring

section CommRing

open scoped TensorProduct

variable [CommRing R]

-- Not a `simp` lemma, for the same reason `Algebra.norm_eq_matrix_det` is not: the left-hand side
-- mentions a choice of basis, which `simp` normalizes away through `coe_unitsLeftMulMatrix`.
/-- The determinant of the matrix of left multiplication by `x` is the algebra norm of `x`. -/
theorem val_det_unitsLeftMulMatrix [Ring S] [Algebra R S] (b : Module.Basis ι R S) (x : Sˣ) :
    (Matrix.GeneralLinearGroup.det (unitsLeftMulMatrix b x) : R) = Algebra.norm R (x : S) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_unitsLeftMulMatrix, Algebra.norm_eq_matrix_det b]

/-- The determinant of the matrix of left multiplication by `x` is the algebra norm of `x`, as an
identity of units. -/
@[simp]
theorem det_unitsLeftMulMatrix [Ring S] [Algebra R S] (b : Module.Basis ι R S) (x : Sˣ) :
    Matrix.GeneralLinearGroup.det (unitsLeftMulMatrix b x) = Algebra.normUnits R x :=
  Units.ext ((val_det_unitsLeftMulMatrix b x).trans (Algebra.coe_normUnits R x).symm)

-- Not a `simp` lemma, for the same reason `Algebra.trace_eq_matrix_trace` is not.
/-- The trace of the matrix of left multiplication by `x` is the algebra trace of `x`. -/
theorem trace_unitsLeftMulMatrix [CommRing S] [Algebra R S] (b : Module.Basis ι R S) (x : Sˣ) :
    Matrix.trace (unitsLeftMulMatrix b x : Matrix ι ι R) = Algebra.trace R S (x : S) := by
  rw [coe_unitsLeftMulMatrix, Algebra.trace_eq_matrix_trace b]

/-- A matrix `g : GL ι R` lies in `(unitsLeftMulMatrix b).range` if and only if its underlying
matrix lies in `(Algebra.leftMulMatrix b).range`. -/
theorem mem_range_unitsLeftMulMatrix_iff [Ring S] [Algebra R S] (b : Module.Basis ι R S)
    (g : GL ι R) :
    g ∈ (unitsLeftMulMatrix b).range ↔ (g : Matrix ι ι R) ∈ (Algebra.leftMulMatrix b).range := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, coe_unitsLeftMulMatrix b u⟩
  · rintro ⟨a, ha⟩
    have ha_unit : IsUnit a := by
      have hg : IsUnit (Algebra.leftMulMatrix b a) := ha.symm ▸ g.isUnit
      rw [Algebra.leftMulMatrix_apply, LinearMap.isUnit_toMatrix_iff] at hg
      exact (Algebra.lmul_isUnit_iff (R := R)).mp hg
    obtain ⟨u, rfl⟩ := ha_unit
    exact ⟨u, Units.ext (by simpa [coe_unitsLeftMulMatrix] using ha)⟩

/-- An invertible matrix is left multiplication by a unit if and only if it is left multiplication
by its value at `1`: writing `f` for the endomorphism of `S` with matrix `g`, the condition is
`f (b j) = f 1 * b j` for every `j`. -/
theorem mem_range_unitsLeftMulMatrix_iff_forall_toLin [Ring S] [Algebra R S]
    (b : Module.Basis ι R S) (g : GL ι R) :
    g ∈ (unitsLeftMulMatrix b).range ↔
      ∀ j, Matrix.toLin b b (g : Matrix ι ι R) (b j) =
        Matrix.toLin b b (g : Matrix ι ι R) 1 * b j := by
  constructor
  · rintro ⟨x, rfl⟩ j
    rw [toLin_unitsLeftMulMatrix_one, coe_unitsLeftMulMatrix, Algebra.toLin_leftMulMatrix,
      LinearMap.mulLeft_apply]
  · intro h
    -- the endomorphism with matrix `g` is left multiplication by its value at `1`
    have hg : Matrix.toLin b b (g : Matrix ι ι R) =
        LinearMap.mulLeft R (Matrix.toLin b b (g : Matrix ι ι R) 1) := b.ext h
    refine (mem_range_unitsLeftMulMatrix_iff b g).mpr
      ⟨Matrix.toLin b b (g : Matrix ι ι R) 1, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← Algebra.toMatrix_lmul_eq, ← hg,
      LinearMap.toMatrix_toLin]

/-- **The regular representation is natural in the scalars.** For `φ : A →ₐ[R] B`, applying
`φ ⊗ S` to a unit of `A ⊗[R] S` applies `φ` to the entries of its matrix in the basis `1 ⊗ bᵢ`. -/
@[simp, grind =]
theorem unitsLeftMulMatrix_map {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Ring S] [Algebra R S] (b : Module.Basis ι R S) (φ : A →ₐ[R] B) (x : (A ⊗[R] S)ˣ) :
    unitsLeftMulMatrix (Algebra.TensorProduct.basis B b) (Units.map
        (Algebra.TensorProduct.map φ (AlgHom.id R S) : A ⊗[R] S →* B ⊗[R] S) x) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B)
        (unitsLeftMulMatrix (Algebra.TensorProduct.basis A b) x) := by
  ext i j
  simpa using congr($(Algebra.leftMulMatrix_rTensor b φ (x : A ⊗[R] S)) i j)

/-- Applying `τ : R' ≃ₐ[R] R'` to the first tensor factor of `R' ⊗[R] S` corresponds under
`unitsLeftMulMatrix (b.baseChange R')` to applying `τ` entrywise to the matrix. -/
theorem unitsLeftMulMatrix_baseChange_glMapMulAut {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (b : Module.Basis ι R S) (τ : R' ≃ₐ[R] R') (u : (R' ⊗[R] S)ˣ) :
    unitsLeftMulMatrix (b.baseChange R')
        (Units.mapEquiv (Algebra.TensorProduct.congr τ (AlgEquiv.refl : S ≃ₐ[R] S)).toMulEquiv u) =
      glMapMulAut ι R' (R' ≃ₐ[R] R') τ (unitsLeftMulMatrix (b.baseChange R') u) := by
  ext i j
  have h := Algebra.leftMulMatrix_map (b.baseChange R') (b.baseChange R') τ.toRingHom
    (Algebra.TensorProduct.congr τ (AlgEquiv.refl : S ≃ₐ[R] S)).toRingHom
    (fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (fun a ↦ by simp [Module.Basis.baseChange_apply]) u.val
  simpa [coe_unitsLeftMulMatrix, coe_glMapMulAut_apply] using congrFun (congrFun h i) j

/-- `Algebra.leftMulMatrix (b.baseChange R')` on `1 ⊗ₜ y` equals
`(Algebra.leftMulMatrix b y).map (algebraMap R R')`. -/
theorem leftMulMatrix_baseChange_one_tmul {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (b : Module.Basis ι R S) (y : S) :
    Algebra.leftMulMatrix (b.baseChange R') ((1 : R') ⊗ₜ[R] y) =
      (Algebra.leftMulMatrix b y).map (algebraMap R R') :=
  Algebra.leftMulMatrix_map b (b.baseChange R') (algebraMap R R')
    (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom
    (fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (fun a ↦ by simp [Module.Basis.baseChange_apply]) y

/-- `unitsLeftMulMatrix` intertwines `includeRight : S →ₐ[R] R' ⊗[R] S` with entrywise scalar
extension `GL ι R → GL ι R'`. -/
theorem unitsLeftMulMatrix_baseChange_includeRight {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (b : Module.Basis ι R S) (y : Sˣ) :
    unitsLeftMulMatrix (b.baseChange R')
        (Units.map (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toMonoidHom y) =
      Matrix.GeneralLinearGroup.map (algebraMap R R') (unitsLeftMulMatrix b y) := by
  ext i j
  simpa [coe_unitsLeftMulMatrix] using
    congrFun (congrFun (leftMulMatrix_baseChange_one_tmul (R' := R') b y.val) i) j

/-- If `v : (R' ⊗[R] S)ˣ` has left-multiplication matrix in `b.baseChange R'` equal to
`M.map (algebraMap R R')` (for injective `algebraMap R R'`), then `v = 1 ⊗ₜ y` for some `y : S`
with `Algebra.leftMulMatrix b y = M`. -/
theorem exists_one_tmul_eq_of_unitsLeftMulMatrix_baseChange_eq_map {R' : Type*} [CommRing R']
    [Algebra R R'] [Ring S] [Algebra R S] (hinj : Function.Injective (algebraMap R R'))
    (b : Module.Basis ι R S) (v : (R' ⊗[R] S)ˣ) (M : Matrix ι ι R)
    (hM : (unitsLeftMulMatrix (b.baseChange R') v : Matrix ι ι R') = M.map (algebraMap R R')) :
    ∃ y : S, (1 : R') ⊗ₜ[R] y = v.val ∧ Algebra.leftMulMatrix b y = M := by
  let B := b.baseChange R'
  let y : S := b.equivFun.symm (M *ᵥ b.repr 1)
  have hy_tmul : (1 : R') ⊗ₜ[R] y = v.val := by
    apply B.ext_elem; intro i
    have h1 : B.repr (1 : R' ⊗[R] S) =
        Finsupp.mapRange (algebraMap R R') (map_zero _) (b.repr 1) := by
      ext j; simp [B, Algebra.TensorProduct.one_def, Algebra.smul_def]
    have hmul_repr : B.repr v.val i = (Algebra.leftMulMatrix B v.val *ᵥ B.repr 1) i := by
      rw [Algebra.leftMulMatrix_mulVec_repr, mul_one]
    have hy_repr : B.repr ((1 : R') ⊗ₜ[R] y) i = algebraMap R R' (b.repr y i) := by
      simp [B, Algebra.smul_def]
    have hby : b.repr y i = (M *ᵥ b.repr 1) i := by
      rw [← b.equivFun_apply]
      exact congrFun (b.equivFun.apply_symm_apply (M *ᵥ b.repr 1)) i
    rw [hy_repr, hby, hmul_repr, ← coe_unitsLeftMulMatrix, hM, h1]
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine ⟨y, hy_tmul, ?_⟩
  have hmap : (Algebra.leftMulMatrix b y).map (algebraMap R R') = M.map (algebraMap R R') := by
    rw [← leftMulMatrix_baseChange_one_tmul b y, hy_tmul, ← coe_unitsLeftMulMatrix, hM]
  exact Matrix.ext fun i j ↦ hinj (by simpa using congrFun (congrFun hmap i) j)

/-- For a faithful extension of commutative rings `R → R'` and an `R`-basis `b` of an `R`-algebra
`S`, a matrix `g : GL ι R` maps into `(unitsLeftMulMatrix (b.baseChange R')).range` if and only if
`g ∈ (unitsLeftMulMatrix b).range`. -/
theorem mem_range_unitsLeftMulMatrix_baseChange_map_iff {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (hinj : Function.Injective (algebraMap R R')) (b : Module.Basis ι R S)
    (g : GL ι R) :
    Matrix.GeneralLinearGroup.map (algebraMap R R') g ∈
        (unitsLeftMulMatrix (b.baseChange R')).range ↔
      g ∈ (unitsLeftMulMatrix b).range := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, _, hyM⟩ := exists_one_tmul_eq_of_unitsLeftMulMatrix_baseChange_eq_map hinj b u g.val
      (by simpa using congrArg Units.val hu)
    exact (mem_range_unitsLeftMulMatrix_iff b g).mpr ⟨y, hyM⟩
  · rintro ⟨y, rfl⟩
    exact ⟨Units.map (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toMonoidHom y,
      unitsLeftMulMatrix_baseChange_includeRight b y⟩

end CommRing

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.LinearAlgebra.Matrix.Choi
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite Kraus families

Rectangular complex matrices `V k : Matrix n m ℂ` define the completely positive map
`a ↦ ∑ k, (V k)ᴴ * a * V k`. Its value at one is the Kraus normalization sum.
The trace dual is `ρ ↦ ∑ k, V k * ρ * (V k)ᴴ`; it preserves trace exactly when
that normalization sum is one. Isometric changes of Kraus family preserve the map.
The single Kraus operator `1` gives the identity (`Matrix.krausMap_const_one`), and the matrix
units `single i j c`, over all `i, j`, give `a ↦ (star c * c * trace a) • 1`
(`Matrix.krausMap_single_apply`).

`krausMapLinearMap` is `Matrix.krausMap` on ordinary matrices, and its Choi matrix is
`∑ i, Matrix.vecMulVec (V i)ᴴ.vec (star (V i)ᴴ.vec)` by `choiMatrix_krausMapLinearMap`.
Equivalently it is the Gram matrix `Aᴴ * A` of the matrix `A` with rows `(V i)ᵀ.vec`
(`choiMatrix_krausMapLinearMap_eq_conjTranspose_mul_self`); `choiMatrix_krausMap` reads the same
Choi matrix off `Matrix.krausMap V` on `CStarMatrix`.

The normalization criterion connects the Heisenberg and Schrödinger pictures of
a finite-dimensional quantum channel.

The construction uses Mathlib's `CompletelyPositiveMap` and derives complete positivity of
matrix conjugation from `CompletelyPositiveMap.conj` via `CStarMatrix.map_fromBlocks_inl_nonneg`
and `CStarMatrix.map_toBlocks₂₂_nonneg`.

## References

* M.-D. Choi, *Completely positive linear maps on complex matrices*,
  Linear Algebra and its Applications 10 (1975), 285–290.
-/

public section

open scoped CStarAlgebra ComplexOrder Matrix
open CStarMatrix

variable {n m ι κ : Type*} [Fintype n] [Fintype m] [Fintype ι] [Fintype κ]

namespace Matrix

/-- Conjugation by a rectangular matrix is completely positive. -/
noncomputable def conjugateCP (V : Matrix n m ℂ) :
    CStarMatrix n n ℂ →CP CStarMatrix m m ℂ where
  toFun a := ofMatrix (Vᴴ * ofMatrix.symm a * V)
  map_add' a b := by
    -- Use the linear equivalence to transport addition across the matrix wrapper.
    change ofMatrix (Vᴴ * (ofMatrixₗ (R := ℂ)).symm (a + b) * V) = _
    simp only [map_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c a := by
    -- Use the linear equivalence to transport scalar multiplication across the wrapper.
    change ofMatrix (Vᴴ * (ofMatrixₗ (R := ℂ)).symm (c • a) * V) = _
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    rfl
  map_cstarMatrix_nonneg' k M hM := by
    let M' : CStarMatrix (Fin k) (Fin k) (CStarMatrix (n ⊕ m) (n ⊕ m) ℂ) :=
      M.map fun A => ofMatrix (Matrix.fromBlocks (ofMatrix.symm A) 0 0 0)
    have hM' : 0 ≤ M' := CStarMatrix.map_fromBlocks_inl_nonneg hM
    let B : CStarMatrix (n ⊕ m) (n ⊕ m) ℂ := ofMatrix (Matrix.fromBlocks 0 V 0 0)
    have hconj : 0 ≤ M.map fun A =>
        ofMatrix (Matrix.fromBlocks 0 0 0 (Vᴴ * ofMatrix.symm A * V) :
          Matrix (n ⊕ m) (n ⊕ m) ℂ) := by
      convert (CompletelyPositiveMap.conj B).map_cstarMatrix_nonneg M' hM' using 1
      refine CStarMatrix.ext fun i j => ofMatrix.symm.injective ?_
      simp [B, M', Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    convert CStarMatrix.map_toBlocks₂₂_nonneg hconj using 1
    ext i j p q
    simp [Matrix.toBlocks₂₂]

/-- The conjugation map evaluates to the usual matrix formula. -/
@[simp] theorem conjugateCP_apply (V : Matrix n m ℂ) (a : CStarMatrix n n ℂ) :
    conjugateCP V a = ofMatrix (Vᴴ * ofMatrix.symm a * V) := (rfl)

/-- The completely positive map associated to a finite Kraus family. -/
noncomputable def krausMap (V : ι → Matrix n m ℂ) :
    CStarMatrix n n ℂ →CP CStarMatrix m m ℂ where
  toLinearMap := ∑ i, (conjugateCP (V i)).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h (i : ι) := (conjugateCP (V i)).map_cstarMatrix_nonneg M hM
    convert Finset.sum_nonneg (s := Finset.univ) (fun i _ => h i) using 1
    ext i j p q
    -- Unfold the Kraus map's linear-map coercion and read the block sum in `Matrix`.
    change M.map (⇑(∑ d, (conjugateCP (V d)).toLinearMap)) i j p q =
      (∑ d, ofMatrix.symm (M.map (conjugateCP (V d)))) i j p q
    simp only [CStarMatrix.map_apply, LinearMap.sum_apply, Matrix.sum_apply, ofMatrix_symm_apply]
    -- Read both sums of blocks in `Matrix` to evaluate their scalar entries.
    change (∑ d, ofMatrix.symm ((conjugateCP (V d)).toLinearMap (M i j))) p q =
      (∑ d, ofMatrix.symm (conjugateCP (V d) (M i j))) p q
    simp only [Matrix.sum_apply, ofMatrix_symm_apply]
    -- A completely positive map and its underlying linear map have the same `toFun`.
    rfl


/-- Evaluation of a Kraus map. It is not `@[simp]`, so that unitality `krausMap V 1 = 1` stays the
simp normal form recorded by `krausMap_unital_iff`; evaluate with `simp [krausMap_apply]`. -/
theorem krausMap_apply (V : ι → Matrix n m ℂ) (a : CStarMatrix n n ℂ) :
    krausMap V a = ofMatrix (∑ i, (V i)ᴴ * ofMatrix.symm a * V i) := by
  -- Representation equality: `krausMap V` is built from
  -- `toLinearMap := ∑ i, (conjugateCP (V i)).toLinearMap`, and a `CompletelyPositiveMap`
  -- coerces to a function through its `toLinearMap`, so this application is definitionally
  -- that of the sum of linear maps. `change` states it; `LinearMap.sum_apply` and
  -- `conjugateCP_apply` evaluate it.
  change (∑ i, (conjugateCP (V i)).toLinearMap) a = _
  simp only [LinearMap.sum_apply]
  rfl

/-- The Kraus map of the single Kraus operator `1` is the identity. -/
@[simp]
theorem krausMap_const_one [Unique ι] [DecidableEq n] :
    krausMap (fun _ : ι => (1 : Matrix n n ℂ)) = CompletelyPositiveMap.id _ :=
  DFunLike.ext _ _ fun a => by simp [krausMap_apply]

/-- The Kraus map of the matrix units `single i j c`, over all `i, j`, is
`a ↦ (star c * c * trace a) • 1`. -/
theorem krausMap_single_apply [DecidableEq n] [DecidableEq m] (c : ℂ) (a : CStarMatrix n n ℂ) :
    krausMap (fun p : n × m => single p.1 p.2 c) a =
      (star c * c * (ofMatrix.symm a).trace) • 1 := by
  ext x y
  simp only [krausMap_apply, conjTranspose_single, RCLike.star_def, single_mul_mul_single,
    ofMatrix_symm_apply, Fintype.sum_prod_type, ofMatrix_apply, Matrix.sum_apply, single_apply,
    trace, diag_apply, Finset.mul_sum, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rcases eq_or_ne x y with rfl | h
  · simp [mul_right_comm]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun hj => h (hj.1.symm.trans hj.2)

end Matrix

namespace TauCeti

/-- The underlying linear map of `Matrix.krausMap V`, transported to ordinary matrices. -/
noncomputable def krausMapLinearMap (V : ι → Matrix n m ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
  ((ofMatrixₗ (R := ℂ)).arrowCongr (ofMatrixₗ (R := ℂ))).symm
    (Matrix.krausMap V : _ →ₗ[ℂ] _)

/-- On ordinary matrices, the Kraus map evaluates to the sum of conjugations. -/
@[simp]
theorem krausMapLinearMap_apply (V : ι → Matrix n m ℂ) (X : Matrix n n ℂ) :
    krausMapLinearMap V X = ∑ i, (V i)ᴴ * X * V i := by
  simp only [krausMapLinearMap, LinearEquiv.arrowCongr_symm_apply, LinearMap.coe_ofClass,
    ofMatrixₗ_apply, ofMatrixₗ_symm_apply, Matrix.krausMap_apply, Equiv.symm_apply_apply]

/-- The Choi matrix of a Kraus map is the sum of outer products of its vectorized adjoints
with their entrywise conjugates. -/
theorem choiMatrix_krausMapLinearMap [DecidableEq n] (V : ι → Matrix n m ℂ) :
    choiMatrix (krausMapLinearMap V) =
      ∑ i, Matrix.vecMulVec (V i)ᴴ.vec (star (V i)ᴴ.vec) := by
  have h : (⇑(krausMapLinearMap V)) = ∑ i, fun X : Matrix n n ℂ => (V i)ᴴ * X * V i := by
    funext X
    simp only [krausMapLinearMap_apply, Finset.sum_apply]
  rw [h, choiMatrix_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Matrix.conjTranspose_conjTranspose] using
    ((V i)ᴴ).choiMatrix_mul_mul_conjTranspose

/-- The Choi matrix of a Kraus map is the Gram matrix `Aᴴ * A` of the matrix `A` whose `k`-th row
is the column-stacked transpose of the `k`-th Kraus operator. -/
theorem choiMatrix_krausMapLinearMap_eq_conjTranspose_mul_self [DecidableEq n]
    (V : ι → Matrix n m ℂ) :
    choiMatrix (krausMapLinearMap V) =
      (Matrix.of fun k => (V k)ᵀ.vec)ᴴ * Matrix.of fun k => (V k)ᵀ.vec := by
  rw [choiMatrix_krausMapLinearMap]
  ext p q
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.vec]

/-- The Choi matrix of the Kraus map of `V`, read on `M_n(ℂ)`, is that of `krausMapLinearMap V`. -/
theorem choiMatrix_krausMap [DecidableEq n] (V : ι → Matrix n m ℂ) :
    choiMatrix (ofMatrix.symm ∘ Matrix.krausMap V ∘ ofMatrix) =
      choiMatrix (krausMapLinearMap V) :=
  congrArg choiMatrix (funext fun X => by simp [Matrix.krausMap_apply])

end TauCeti

namespace Matrix

/-- A Kraus map is unital precisely when its normalization sum is one. -/
@[simp] theorem krausMap_unital_iff [DecidableEq n] [DecidableEq m]
    (V : ι → Matrix n m ℂ) :
    krausMap V 1 = 1 ↔ ∑ i, (V i)ᴴ * V i = 1 := by
  rw [krausMap_apply]
  -- `ofMatrix` is `Equiv.refl _`, so `ofMatrix.symm 1` is the identity matrix and the unit of
  -- `CStarMatrix m m ℂ` is `ofMatrix 1`. `change` records both; `ofMatrix.injective` then compares
  -- the underlying matrices.
  change ofMatrix (∑ i, (V i)ᴴ * (1 : Matrix n n ℂ) * V i) = ofMatrix 1 ↔ _
  simp only [Matrix.mul_one, ofMatrix.injective.eq_iff]

/-- The trace dual of a finite Kraus family. -/
noncomputable def krausTraceDual (V : ι → Matrix n m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := ∑ i, V i * ρ * (V i)ᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype n] in
/-- Evaluation of the trace dual. -/
@[simp] theorem krausTraceDual_apply (V : ι → Matrix n m ℂ) (ρ : Matrix m m ℂ) :
    krausTraceDual V ρ = ∑ i, V i * ρ * (V i)ᴴ := (rfl)

/-- The two Kraus formulas are dual for the bilinear trace pairing. -/
theorem trace_krausTraceDual_mul (V : ι → Matrix n m ℂ)
    (ρ : Matrix m m ℂ) (a : CStarMatrix n n ℂ) :
    trace (krausTraceDual V ρ * ofMatrix.symm a) =
      trace (ρ * ofMatrix.symm (krausMap V a)) := by
  simp only [krausTraceDual_apply, krausMap_apply, Equiv.symm_apply_apply,
    Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Trace preservation is equivalent to Kraus normalization. It is not `@[simp]`: the simp
lemma `krausTraceDual_apply` already rewrites its left-hand side, so that side is not a simp
normal form. -/
theorem krausTraceDual_trace_preserving_iff [DecidableEq m]
    (V : ι → Matrix n m ℂ) :
    (∀ ρ, trace (krausTraceDual V ρ) = trace ρ) ↔ ∑ i, (V i)ᴴ * V i = 1 := by
  have htrace (ρ : Matrix m m ℂ) :
      trace (krausTraceDual V ρ) = trace (ρ * ∑ i, (V i)ᴴ * V i) := by
    simp only [krausTraceDual_apply, trace_sum, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (trace_mul_cycle _ _ _).trans (trace_mul_comm _ _)
  simp_rw [htrace]
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro ρ
    simpa using h ρ
  · intro h ρ
    simp [h]

/-- The trace dual preserves trace exactly when the Kraus map is unital. Like
`krausTraceDual_trace_preserving_iff`, whose left-hand side it shares, it is not `@[simp]`. -/
theorem krausTraceDual_trace_preserving_iff_unital [DecidableEq n] [DecidableEq m]
    (V : ι → Matrix n m ℂ) :
    (∀ ρ, trace (krausTraceDual V ρ) = trace ρ) ↔ krausMap V 1 = 1 := by
  rw [krausTraceDual_trace_preserving_iff, krausMap_unital_iff]

/-- An isometric change of the indexing family preserves its Kraus map. -/
theorem krausMap_apply_eq_of_isometry [DecidableEq ι] (V : ι → Matrix n m ℂ)
    (u : Matrix κ ι ℂ) (hu : uᴴ * u = 1) (a : CStarMatrix n n ℂ) :
    krausMap (fun j => ∑ i, u j i • V i) a = krausMap V a := by
  have hu' (i l : ι) : ∑ j, star (u j i) * u j l = if i = l then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M => M i l) hu
  simp only [krausMap_apply]
  congr 1
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [mul_comm (u _ _), ← Finset.sum_smul, hu']
  simp

/-- A unitary change of Kraus family preserves the associated map. -/
theorem krausMap_apply_eq_of_unitary [DecidableEq ι] (V : ι → Matrix n m ℂ)
    (u : unitary (Matrix ι ι ℂ)) (a : CStarMatrix n n ℂ) :
    krausMap (fun j => ∑ i, (u : Matrix ι ι ℂ) j i • V i) a = krausMap V a :=
  krausMap_apply_eq_of_isometry V (u : Matrix ι ι ℂ) (Unitary.coe_star_mul_self u) a

end Matrix

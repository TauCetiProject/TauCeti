/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Adelic matrices as adelic vectors

An adelic `m × q` matrix `X = (X_∞, X_f)` over a number field `E` is read as the adelic vector
`(i, j) ↦ X i j` indexed by `m × q`, componentwise Mathlib's `Matrix.vec` of the transpose
(`TauCeti.adelicUncurry`). On these vectors the Kronecker product `M ⊗ N` acts as `X ↦ M X Nᵀ`.

## Main definitions

* `TauCeti.adelicUncurry`: adelic matrices read as adelic vectors.

## Main results

* `TauCeti.adelicMulVec_kronecker_adelicUncurry`: `(M ⊗ N) X = M X Nᵀ` on adelic matrices.
* `TauCeti.continuous_adelicUncurry`: reading adelic matrices as adelic vectors is continuous.
* `TauCeti.adelicUncurry_mul`: the left multiplication `X ↦ M X` is `M ⊗ 1` on the vectors.
* `TauCeti.projectPlaces_adelicUncurry_mul_snd`: projecting the finite part of the vector of `X N`
  to a set of places is applying `1 ⊗ Nᵀ` to the projected vector of `X`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] (m q : Type*)

/-- An adelic `m × q` matrix, by its archimedean and finite components, read as the adelic vector
`(i, j) ↦ X i j` indexed by `m × q`: componentwise `Matrix.vec` of the transpose. -/
def adelicUncurry :
    (Matrix m q (InfiniteAdeleRing E) × Matrix m q 𝔸ᶠ[E]) ≃+
      ((m × q → InfiniteAdeleRing E) × (m × q → 𝔸ᶠ[E])) where
  toFun X := (vec X.1ᵀ, vec X.2ᵀ)
  invFun u := (Function.curry u.1, Function.curry u.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {E m q}

/-- The adelic vector of an adelic matrix `X` is `Matrix.vec` of the transpose in each component. -/
@[simp]
theorem adelicUncurry_apply (X : Matrix m q (InfiniteAdeleRing E) × Matrix m q 𝔸ᶠ[E]) :
    adelicUncurry E m q X = (vec X.1ᵀ, vec X.2ᵀ) :=
  (rfl)

/-- The adelic matrix of an adelic vector `u` indexed by `m × q` is `i j ↦ u (i, j)` in each
component. -/
@[simp]
theorem adelicUncurry_symm_apply (u : (m × q → InfiniteAdeleRing E) × (m × q → 𝔸ᶠ[E])) :
    (adelicUncurry E m q).symm u = (Function.curry u.1, Function.curry u.2) :=
  (rfl)

/-- Reading adelic matrices as adelic vectors is continuous. -/
theorem continuous_adelicUncurry : Continuous (adelicUncurry E m q) := by
  simp only [funext (adelicUncurry_apply (E := E) (m := m) (q := q))]
  exact (continuous_pi fun k : m × q ↦ continuous_fst.matrix_elem k.1 k.2).prodMk
    (continuous_pi fun k : m × q ↦ continuous_snd.matrix_elem k.1 k.2)

/-- The adelic vector of the diagonal image of a rational matrix `ξ` is the diagonal image of the
vector `vec ξᵀ`, that is `(i, j) ↦ ξ i j`. -/
theorem adelicUncurry_map (ξ : Matrix m q E) :
    adelicUncurry E m q (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) =
      (algebraMap E (InfiniteAdeleRing E) ∘ vec ξᵀ, algebraMap E 𝔸ᶠ[E] ∘ vec ξᵀ) := by
  rw [adelicUncurry_apply, ← transpose_map, ← transpose_map, vec_map, vec_map]

/-- **The Kronecker product on adelic matrices**: on the adelic vectors of adelic `m × q` matrices,
the Kronecker product `M ⊗ N` acts as `X ↦ M X Nᵀ`. -/
theorem adelicMulVec_kronecker_adelicUncurry [Fintype m] [Fintype q] {m' q' : Type*}
    (M₁ : Matrix m' m (InfiniteAdeleRing E)) (N₁ : Matrix q' q (InfiniteAdeleRing E))
    (M₂ : Matrix m' m 𝔸ᶠ[E]) (N₂ : Matrix q' q 𝔸ᶠ[E])
    (X : Matrix m q (InfiniteAdeleRing E) × Matrix m q 𝔸ᶠ[E]) :
    Prod.adelicMulVec (M₁ ⊗ₖ N₁, M₂ ⊗ₖ N₂) (adelicUncurry E m q X) =
      adelicUncurry E m' q' (M₁ * X.1 * N₁ᵀ, M₂ * X.2 * N₂ᵀ) := by
  -- Mathlib's `kronecker_mulVec_vec` gives `vec (N Xᵀ Mᵀ) = vec (M X Nᵀ)ᵀ`.
  simp only [Prod.adelicMulVec_apply, adelicUncurry_apply, kronecker_mulVec_vec, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

/-- On the adelic `m × q` matrices, the left multiplication `X ↦ M X` is the Kronecker product
`M ⊗ 1` acting on their vectors. -/
theorem adelicUncurry_mul [Fintype m] [Fintype q] [DecidableEq q] {m' : Type*}
    (M₁ : Matrix m' m (InfiniteAdeleRing E)) (M₂ : Matrix m' m 𝔸ᶠ[E])
    (X : Matrix m q (InfiniteAdeleRing E) × Matrix m q 𝔸ᶠ[E]) :
    adelicUncurry E m' q (M₁ * X.1, M₂ * X.2) =
      Prod.adelicMulVec (M₁ ⊗ₖ (1 : Matrix q q _), M₂ ⊗ₖ (1 : Matrix q q _))
        (adelicUncurry E m q X) := by
  rw [adelicMulVec_kronecker_adelicUncurry, transpose_one, transpose_one, Matrix.mul_one,
    Matrix.mul_one]

/-- Projecting the finite part of the vector of `X N` to a set of places is multiplying the
projected vector of `X` by `1 ⊗ Nᵀ`. In particular, if the finite part of `X` vanishes at these
places, so does that of `X N`. -/
theorem projectPlaces_adelicUncurry_mul_snd [Fintype m] [DecidableEq m] [Fintype q] {q' : Type*}
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (X : Matrix m q (InfiniteAdeleRing E) × Matrix m q 𝔸ᶠ[E])
    (N₁ : Matrix q q' (InfiniteAdeleRing E)) (N₂ : Matrix q q' 𝔸ᶠ[E]) :
    projectPlaces S (adelicUncurry E m q' (X.1 * N₁, X.2 * N₂)).2 =
      ((1 : Matrix m m 𝔸ᶠ[E]) ⊗ₖ N₂ᵀ) *ᵥ projectPlaces S (adelicUncurry E m q X).2 := by
  have h := congrArg Prod.snd (adelicMulVec_kronecker_adelicUncurry (1 : Matrix m m _) N₁ᵀ
    (1 : Matrix m m _) N₂ᵀ X)
  simp only [Prod.adelicMulVec_apply, transpose_transpose, Matrix.one_mul] at h
  rw [← h, projectPlaces_eq_smul, projectPlaces_eq_smul, mulVec_smul]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.Topology.Algebra.Matrix.ConjTranspose.Action
public import TauCeti.Topology.Algebra.Star.SelfAdjoint.ConjAction
public import TauCeti.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct
import TauCeti.Topology.Algebra.Star.SelfAdjoint
import TauCeti.Topology.Algebra.Star.SelfAdjoint.SkewUnit

/-!
# Haar measure under `X ↦ g X aᴴ`

Let `R` be a locally compact second countable topological ring with a continuous involution, and
write `|a|_p` for the factor by which `a ∈ GL_p(R)` scales the additive Haar measure of the column
vectors `R^p` (`MeasureTheory.distribHaarChar`). For `g ∈ GL_m(R)` and `a ∈ GL_p(R)`,

* the map `X ↦ g X aᴴ` scales the additive Haar measure of the `m × p` matrices over `R` by
  `|g|_m ^ |p| |a|_p ^ |m|`;
* if `R` is commutative, `2` is invertible in `R` and `R` has a unit `j` with `star j = -j`, the map
  `h ↦ a h aᴴ` scales the additive Haar measure of the hermitian `p × p` matrices over `R` by
  `|a|_p ^ |p|`.

These are the two factors of the module of a Levi element acting by conjugation on the unipotent
radical of a parabolic subgroup of a unitary group.

## Main results

* `MeasureTheory.distribHaarChar_mulConjTranspose`: the factor of `(g, a)` acting on rectangular
  matrices.
* `MeasureTheory.distribHaarChar_selfAdjointConj`: the factor of `a` acting on hermitian matrices.
* `MeasureTheory.Measure.map_mul_mul_conjTranspose_addHaar_eq_smul`: the scaling of Haar measure on
  rectangular matrices.
* `MeasureTheory.Measure.map_conj_selfAdjoint_addHaar_eq_smul`: the scaling of Haar measure on
  hermitian matrices.

## Attribution

Adapted from `New.volume_map_mul_mul_adele` in `src/Lib/Adelic/Adeles/IdeleModulus.lean` and
`New.Exchange.map_conjugate_selfAdjoint` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There `R` is the adele ring of a CM field and `p` is a point;
here `R` is any ring as above, `p` is any finite type, and the rectangular case is read off the
columns of `X` and of `Xᴴ` instead of a Kronecker product.
-/

public section

open Matrix MeasureTheory Measure
open scoped NNReal

namespace MeasureTheory

variable {R m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- The unit of `M × N` with components `u` and `v` has underlying element `(u, v)`. -/
private theorem coe_prodUnits_symm {M N : Type*} [Monoid M] [Monoid N] (u : Mˣ) (v : Nˣ) :
    ((MulEquiv.prodUnits.symm (u, v) : (M × N)ˣ) : M × N) = (↑u, ↑v) :=
  rfl -- By the definition of `MulEquiv.prodUnits`, which has no evaluation lemma in Mathlib.

section Columns

variable (m p R : Type*) [TopologicalSpace R]

/-- A matrix is the family of its columns, as an additive homeomorphism. -/
private def colContinuousAddEquiv [Add R] : Matrix m p R ≃ₜ+ (p → m → R) where
  __ := colAddEquiv m p R
  continuous_toFun := continuous_pi fun j ↦ continuous_pi fun i ↦ by
    simpa using continuous_id.matrix_elem i j
  continuous_invFun := continuous_matrix fun i j ↦ by
    have h_symm (f : p → m → R) : (colEquiv m p R).symm f = (of f)ᵀ :=
      (Equiv.symm_apply_eq _).2 (by simp)
    simpa [h_symm] using continuous_apply_apply j i

private theorem colContinuousAddEquiv_apply [Add R] (X : Matrix m p R) (j : p) :
    colContinuousAddEquiv m p R X j = X.col j := by
  simp [colContinuousAddEquiv]

/-- Conjugate transposition as an additive homeomorphism. -/
private def conjTransposeContinuousAddEquiv [AddMonoid R] [StarAddMonoid R] [ContinuousStar R] :
    Matrix m p R ≃ₜ+ Matrix p m R where
  __ := conjTransposeAddEquiv m p R
  continuous_toFun := continuous_id.matrix_conjTranspose.congr fun X ↦ by simp
  continuous_invFun := continuous_id.matrix_conjTranspose.congr fun X ↦ by simp

private theorem conjTransposeContinuousAddEquiv_apply [AddMonoid R] [StarAddMonoid R]
    [ContinuousStar R] (X : Matrix m p R) : conjTransposeContinuousAddEquiv m p R X = Xᴴ := by
  simp [conjTransposeContinuousAddEquiv]

end Columns

section Rectangular

variable [Ring R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]
  [LocallyCompactSpace R] [SecondCountableTopology R]

attribute [local instance] Matrix.mulConjTransposeAction
  Matrix.continuousConstSMul_mulConjTransposeAction

/-- For `g ∈ GL_m(R)` and `a ∈ GL_p(R)`, the action `X ↦ g X aᴴ` of the unit `(g, a)` on the `m × p`
matrices scales Haar measure by `|g| ^ |p| |a| ^ |m|`. -/
theorem distribHaarChar_mulConjTranspose (g : GL m R) (a : GL p R) :
    distribHaarChar (Matrix m p R) (MulEquiv.prodUnits.symm (g, a)) =
      distribHaarChar (m → R) g ^ Fintype.card p * distribHaarChar (p → R) a ^ Fintype.card m := by
  -- `g` acts on the columns of `X`, and `a` on the columns of `Xᴴ`.
  have h_mul : MulEquiv.prodUnits.symm (g, a) =
      MulEquiv.prodUnits.symm (g, 1) * MulEquiv.prodUnits.symm (1, a) := by simp [← map_mul]
  let e : Matrix m p R ≃ₜ+ (p → m → R) := colContinuousAddEquiv m p R
  let e' : Matrix m p R ≃ₜ+ (m → p → R) :=
    (conjTransposeContinuousAddEquiv m p R).trans (colContinuousAddEquiv p m R)
  have he (X : Matrix m p R) (i : p) : e X i = X.col i := colContinuousAddEquiv_apply m p R X i
  have he' (X : Matrix m p R) (i : m) : e' X i = Xᴴ.col i := by
    simp [e', colContinuousAddEquiv_apply, conjTransposeContinuousAddEquiv_apply]
  have h₁ : distribHaarChar (Matrix m p R) (MulEquiv.prodUnits.symm (g, (1 : GL p R))) =
      distribHaarChar (p → m → R) g :=
    e.distribHaarChar_eq _ _ fun X ↦ funext fun i ↦ by
      simp [he, Units.smul_def, coe_prodUnits_symm, col_mul_eq_mulVec_col]
  have h₂ : distribHaarChar (Matrix m p R) (MulEquiv.prodUnits.symm ((1 : GL m R), a)) =
      distribHaarChar (m → p → R) a :=
    e'.distribHaarChar_eq _ _ fun X ↦ funext fun i ↦ by
      simp [he', Units.smul_def, coe_prodUnits_symm, conjTranspose_mul, col_mul_eq_mulVec_col]
  rw [h_mul, map_mul, h₁, h₂, distribHaarChar_pi, distribHaarChar_pi]
  simp

variable [MeasurableSpace R] [BorelSpace R]

/-- **The Haar measure of rectangular matrices under `X ↦ g X aᴴ`.** Pushing an additive Haar
measure on the `m × p` matrices over `R` forward along `X ↦ g X aᴴ`, for `g ∈ GL_m(R)` and
`a ∈ GL_p(R)`, divides it by `|g| ^ |p| |a| ^ |m|`, where `|g|` and `|a|` are the factors by which
`g` and `a` scale Haar measure on column vectors. -/
theorem Measure.map_mul_mul_conjTranspose_addHaar_eq_smul (μ : Measure (Matrix m p R))
    [μ.IsAddHaarMeasure] (g : GL m R) (a : GL p R) :
    μ.map (fun X ↦ (g : Matrix m m R) * X * (a : Matrix p p R)ᴴ) =
      (distribHaarChar (m → R) g ^ Fintype.card p *
        distribHaarChar (p → R) a ^ Fintype.card m)⁻¹ • μ := by
  have h_map : (fun X : Matrix m p R ↦ (g : Matrix m m R) * X * (a : Matrix p p R)ᴴ) =
      (MulEquiv.prodUnits.symm (g, a) • ·) :=
    funext fun X ↦ by simp [Units.smul_def, coe_prodUnits_symm]
  rw [h_map, ← distribHaarChar_mulConjTranspose]
  exact map_smul_eq_inv_distribHaarChar_smul μ (MulEquiv.prodUnits.symm (g, a))

end Rectangular

section Hermitian

variable [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]
  [LocallyCompactSpace R] [SecondCountableTopology R]

attribute [local instance] Matrix.mulConjTransposeAction
  Matrix.continuousConstSMul_mulConjTransposeAction
  selfAdjoint.conjAction selfAdjoint.continuousConstSMul_conjAction

/-- Let `R` be commutative, let `2` be invertible in `R` and let `j` be a unit of `R` with
`star j = -j`. The action `h ↦ a h aᴴ` on the hermitian `p × p` matrices scales Haar measure by
`|a| ^ |p|`. -/
theorem distribHaarChar_selfAdjointConj [LocallyCompactSpace (selfAdjoint (Matrix p p R))]
    [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j) (a : GL p R) :
    distribHaarChar (selfAdjoint (Matrix p p R)) a =
      distribHaarChar (p → R) a ^ Fintype.card p := by
  -- A matrix is `h + j k` for unique hermitian `h`, `k`, and `X ↦ a X aᴴ` acts on both.
  have h := (TauCeti.selfAdjointProdContinuousAddEquiv (A := Matrix p p R) R
    (skewAdjoint.mem_iff.2 hj)).distribHaarChar_eq a (MulEquiv.prodUnits.symm (a, a)) fun x ↦ by
      simp [Units.smul_def, coe_prodUnits_symm, star_eq_conjTranspose]
  rw [distribHaarChar_prod, distribHaarChar_mulConjTranspose, ← sq, ← sq] at h
  exact (pow_left_inj₀ zero_le zero_le two_ne_zero).1 h

variable [MeasurableSpace R] [BorelSpace R]

/-- **The Haar measure of hermitian matrices under `h ↦ a h aᴴ`.** Let `R` be commutative,
let `2` be invertible in `R` and let `j` be a unit of `R` with `star j = -j`. Pushing an additive
Haar measure on the hermitian `p × p` matrices over `R` forward along `h ↦ a h aᴴ`, for
`a ∈ GL_p(R)`, divides it by `|a| ^ |p|`, where `|a|` is the factor by which `a` scales Haar measure
on column vectors. -/
theorem Measure.map_conj_selfAdjoint_addHaar_eq_smul [Invertible (2 : R)] {j : Rˣ}
    (hj : star (j : R) = -j) (μ : Measure (selfAdjoint (Matrix p p R))) [μ.IsAddHaarMeasure]
    (a : GL p R) :
    μ.map (fun h : selfAdjoint (Matrix p p R) ↦ (⟨(a : Matrix p p R) * h * (a : Matrix p p R)ᴴ,
        h.property.conjugate (a : Matrix p p R)⟩ : selfAdjoint (Matrix p p R))) =
      (distribHaarChar (p → R) a ^ Fintype.card p)⁻¹ • μ := by
  have : LocallyCompactSpace (selfAdjoint (Matrix p p R)) :=
    TauCeti.locallyCompactSpace_selfAdjoint R
  have h_map : (fun h : selfAdjoint (Matrix p p R) ↦ (⟨(a : Matrix p p R) * h *
      (a : Matrix p p R)ᴴ, h.property.conjugate (a : Matrix p p R)⟩ :
        selfAdjoint (Matrix p p R))) = (a • ·) :=
    funext fun h ↦ Subtype.ext (by simp [Units.smul_def, star_eq_conjTranspose])
  rw [h_map, ← distribHaarChar_selfAdjointConj hj]
  exact map_smul_eq_inv_distribHaarChar_smul μ a

end Hermitian

end MeasureTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.SimpleExtension

/-!
# Eigenvalues of unitary matrices over a CM field

Let `E` be a CM field and `γ` a square matrix over `E` with `γᴴ * γ = 1`. Under every complex
embedding `γ` becomes a unitary complex matrix, so the complex roots of its characteristic
polynomial lie on the unit circle. For an irreducible factor `q` of the characteristic polynomial,
the field `E[X]/(q)` is then again CM, and its root `r` satisfies `star r * r = 1`. These fields
carry the Hasse principle for self-adjoint ideles used to make norm roots of characteristic
polynomials of unitary matrices rational.

The conjugate transpose on square matrices over a CM field is proper: `star M * M = 0` forces
`M = 0`, since this holds under a complex embedding. So `Matrix.aeval_self_radical_charpoly`
applies: a normal matrix over a CM field is killed by the radical of its characteristic polynomial.

## Main results

* `TauCeti.NumberField.IsCMField.norm_eq_one_of_isRoot_charpoly_map`: the complex roots of the
  characteristic polynomial of `γ` have absolute value `1`.
* `TauCeti.NumberField.IsCMField.star_mul_self_eq_one_of_mem_roots_of_dvd_charpoly`: the complex
  roots `r` of a factor of the characteristic polynomial have `star r * r = 1`.
* `TauCeti.NumberField.IsCMField.isCMField_adjoinRoot_of_dvd_charpoly`: for an irreducible factor
  `q` of the characteristic polynomial, `E[X]/(q)` is a CM field.
* `TauCeti.NumberField.IsCMField.adjoinRoot_star_root_mul_root_eq_one_of_dvd_charpoly`: its root
  `r` has `star r * r = 1`.
* `TauCeti.NumberField.IsCMField.adjoinRoot_mk_eq_star_root_of_dvd_charpoly`: a polynomial `v`
  with `v * X ≡ 1` modulo `q` represents `star r`.
* `TauCeti.NumberField.IsCMField.instIsProperStarMatrix`: the conjugate transpose on square
  matrices over a CM field is proper.

## Provenance

Adapted from `New.U.mul_star_eq_one_of_isRoot_charpoly` and
`New.U.mul_star_eq_one_of_mem_roots_of_dvd` in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean`, and
from the use of `New.adjoinRoot_cm_presentation` in `New.exists_global_root` there, in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
open Polynomial Matrix NumberField NumberField.IsCMField

namespace TauCeti.NumberField.IsCMField

variable {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
  {n : Type*} [Fintype n] [DecidableEq n] {γ : Matrix n n E}

open scoped Matrix.Norms.L2Operator in
/-- Over a CM field `E`, the complex roots of the characteristic polynomial of a matrix `γ` with
`γᴴ * γ = 1`, under every complex embedding, have absolute value `1`. -/
theorem norm_eq_one_of_isRoot_charpoly_map (hγ : γᴴ * γ = 1) (φ : E →+* ℂ) {x : ℂ}
    (hx : (γ.charpoly.map φ).IsRoot x) : ‖x‖ = 1 := by
  rw [← charpoly_map] at hx
  exact spectrum.norm_eq_one_of_unitary (map_mem_unitaryGroup hγ φ)
    (mem_spectrum_of_isRoot_charpoly hx)

/-- Over a CM field `E`, let `q` divide the characteristic polynomial of a matrix `γ` with
`γᴴ * γ = 1`. Then every complex root `r` of `q`, under every complex embedding, has
`star r * r = 1`. -/
theorem star_mul_self_eq_one_of_mem_roots_of_dvd_charpoly (hγ : γᴴ * γ = 1) {q : E[X]}
    (hq : q ∣ γ.charpoly) (φ : E →+* ℂ) {r : ℂ} (hr : r ∈ (q.map φ).roots) : star r * r = 1 := by
  have hnorm := norm_eq_one_of_isRoot_charpoly_map hγ φ
    ((isRoot_of_mem_roots hr).dvd (Polynomial.map_dvd φ hq))
  rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]

/-- Over a CM field `E`, let `q` be an irreducible factor of the characteristic polynomial
of a matrix `γ` with `γᴴ * γ = 1`. Then `E[X]/(q)` is a CM field. -/
theorem isCMField_adjoinRoot_of_dvd_charpoly (hγ : γᴴ * γ = 1) {q : E[X]} [Fact (Irreducible q)]
    (hq : q ∣ γ.charpoly) : IsCMField (AdjoinRoot q) :=
  of_aeval_eq_zero_of_forall_star_mul_self_eq (Fact.out : Irreducible q).ne_zero
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) AdjoinRoot.adjoinRoot_eq_top (a := 1)
    fun φ _ hr ↦ by rw [map_one]; exact star_mul_self_eq_one_of_mem_roots_of_dvd_charpoly hγ hq φ hr

/-- Over a CM field `E`, let `q` be an irreducible factor of the characteristic polynomial
of a matrix `γ` with `γᴴ * γ = 1`. Then the root `r` of `q` in the CM field `E[X]/(q)` has
`star r * r = 1`. -/
theorem adjoinRoot_star_root_mul_root_eq_one_of_dvd_charpoly (hγ : γᴴ * γ = 1) {q : E[X]}
    [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)] (hq : q ∣ γ.charpoly) :
    star (AdjoinRoot.root q) * AdjoinRoot.root q = 1 :=
  (star_mul_self_eq_of_aeval_eq_zero (Fact.out : Irreducible q).ne_zero
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (a := 1) fun φ _ hr ↦ by
      rw [map_one]; exact star_mul_self_eq_one_of_mem_roots_of_dvd_charpoly hγ hq φ hr).trans
    (map_one _)

/-- Over a CM field `E`, let `q` be an irreducible factor of the characteristic polynomial
of a matrix `γ` with `γᴴ * γ = 1`, and let `v * X ≡ 1` modulo `q`. Then `v` represents the
conjugate of the root of `q` in the CM field `E[X]/(q)`. -/
theorem adjoinRoot_mk_eq_star_root_of_dvd_charpoly (hγ : γᴴ * γ = 1) {q : E[X]}
    [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)] (hq : q ∣ γ.charpoly) {v : E[X]}
    (hv : q ∣ v * X - 1) :
    AdjoinRoot.mk q v = star (AdjoinRoot.root q) := by
  have h1 : AdjoinRoot.mk q v * AdjoinRoot.root q = 1 := by
    rw [← AdjoinRoot.mk_X, ← map_mul, ← map_one (AdjoinRoot.mk q), AdjoinRoot.mk_eq_mk]
    exact hv
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1)
    (h1.trans (adjoinRoot_star_root_mul_root_eq_one_of_dvd_charpoly hγ hq).symm)

open scoped ComplexOrder in
/-- Over a CM field `E`, the conjugate transpose on square matrices is proper: `star M * M = 0`
forces `M = 0`. -/
instance instIsProperStarMatrix : IsProperStar (Matrix n n E) where
  eq_zero_of_star_mul_self_eq_zero {M} hM := by
    -- Under a complex embedding `φ`, `star M * M` becomes `(M.map φ)ᴴ * M.map φ`.
    let φ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
    have hφ : Function.Semiconj φ star star := fun x ↦ by
      rw [_root_.NumberField.IsCMField.star_eq_complexConj, complexEmbedding_complexConj,
        Complex.star_def]
    have h0 : (M.map φ)ᴴ * M.map φ = 0 := by
      rw [← conjTranspose_map _ hφ, ← Matrix.map_mul, ← star_eq_conjTranspose, hM,
        Matrix.map_zero _ (map_zero φ)]
    exact map_injective φ.injective <| (conjTranspose_mul_self_eq_zero.mp h0).trans
      (Matrix.map_zero _ (map_zero φ)).symm

end TauCeti.NumberField.IsCMField

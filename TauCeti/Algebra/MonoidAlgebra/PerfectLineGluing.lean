/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

import Mathlib.Data.NNRat.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Prod

/-!
# Algebraic gluing of the perfect projective line from two rational discs

Over any commutative semiring `R` (and any commutative ring `R` for the Laurent splitting), the
perfect projective line is covered by two rational discs `R[ℚ≥0]` glued along the rational torus
`R[ℚ]`, where the first factor `y₀` is glued via `T ↦ T⁻¹` with base point `T = 0` and the second
factor `y₁` is glued via `T ↦ T`. This file constructs the algebraic data of this cover and proves
its two foundational properties:

* `TauCeti.PerfectLine.discToTorus`, `TauCeti.PerfectLine.evalZero`: disc-to-torus maps
  `R[ℚ≥0] →ₐ[R] R[ℚ]` and evaluation at `T = 0`, together with their compatibility lemmas
  (`evalZero_single`, `comp_evalZero`, and `evalZero_comp_charTwist` for
  `AddMonoidAlgebra.charTwist`).
* `TauCeti.PerfectLine.comp_discToTorus_coeHom_injective`: precomposition with the inclusion
  `discToTorus R NNRat.coeHom` is injective on `R`-algebra homomorphisms (epimorphism property of
  the disc-to-torus inclusion).
* `TauCeti.PerfectLine.laurentGlueEquiv`: over a commutative ring `R`, the `R`-linear isomorphism
  `(R[ℚ≥0] × R[ℚ≥0]) ≃ₗ[R] R × R[ℚ]` sending `(y₀, y₁)` to `(y₀(0), y₀(T⁻¹) - y₁(T))`, with
  `laurentGlueEquiv_apply`, `laurentGlueEquiv_symm_apply_inl`, and `laurentGlueEquiv_symm_single`
  characterizing the forward map and its inverse splitting a rational Laurent polynomial into its
  `< 0` and `≥ 0` parts.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean`
(`New.Variety.PerfectLine.discToTorus`, `New.Variety.PerfectLine.evalZero`,
`New.Variety.PerfectLine.evalZero_comp`, `New.Variety.PerfectLine.charTwist_comp_evalZero`, and
`New.Variety.PerfectLine.bijective_glueLinear`), generalized from `O^♭` to an arbitrary commutative
semiring/ring `R`.
-/

public section

noncomputable section

open AddMonoidAlgebra Function NNRat

namespace TauCeti.PerfectLine

universe u v w

section CommSemiring

variable {R : Type u} [CommSemiring R]

/-! ### Disc-to-torus maps and evaluation at zero -/

variable (R) in
/-- For `g : ℚ≥0 →+ ℚ`, the `R`-algebra homomorphism `R[ℚ≥0] →ₐ[R] R[ℚ]` sending `T^a` to
`T^{g a}`. -/
abbrev discToTorus (g : ℚ≥0 →+ ℚ) : R[ℚ≥0] →ₐ[R] R[ℚ] :=
  AddMonoidAlgebra.mapDomainAlgHom R R g

section AlgebraTarget

variable {B : Type v} [Semiring B] [Algebra R B]

variable (R B) in
/-- Evaluation at `T = 0`: the `R`-algebra homomorphism `R[ℚ≥0] →ₐ[R] B` sending `T^0` to `1` and
`T^a` to `0` for `a > 0`. -/
def evalZero : R[ℚ≥0] →ₐ[R] B :=
  AddMonoidAlgebra.lift R B ℚ≥0
    { toFun := fun s ↦ if s = 1 then 1 else 0
      map_one' := ite_eq_left rfl
      map_mul' := fun x y ↦ by
        have hmul : x * y = 1 ↔ x = 1 ∧ y = 1 := by
          refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, mul_one]⟩
          have hadd : x.toAdd + y.toAdd = 0 := by
            simpa [toAdd_mul] using congrArg Multiplicative.toAdd h
          exact ⟨Multiplicative.toAdd.injective (add_eq_zero.mp hadd).left,
            Multiplicative.toAdd.injective (add_eq_zero.mp hadd).right⟩
        by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hmul, hx, hy] }

@[simp]
lemma evalZero_single (a : ℚ≥0) (r : R) :
    evalZero R B (single a r) = if a = 0 then algebraMap R B r else 0 := by
  have h : (Multiplicative.ofAdd a = 1) ↔ a = 0 := Multiplicative.ofAdd.injective.eq_iff
  simp [evalZero, h, Algebra.smul_def]

@[simp]
lemma comp_evalZero {B' : Type w} [Semiring B'] [Algebra R B'] (φ : B →ₐ[R] B') :
    φ.comp (evalZero R B) = evalZero R B' := by
  ext a
  simp

@[simp]
lemma evalZero_comp_charTwist (χ : AddChar ℚ≥0 R) :
    (evalZero R B).comp (AddMonoidAlgebra.charTwist χ) = evalZero R B := by
  ext a
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha]

variable (B) in
/-- Precomposition with the inclusion `discToTorus R NNRat.coeHom : R[ℚ≥0] →ₐ[R] R[ℚ]`, induced
by `ℚ≥0 ↪ ℚ`, is injective on `R`-algebra homomorphisms: two maps out of `R[ℚ]` that agree on
nonnegative exponents agree everywhere. -/
lemma comp_discToTorus_coeHom_injective :
    Injective fun φ : R[ℚ] →ₐ[R] B ↦ φ.comp (discToTorus R NNRat.coeHom) := by
  intro φ₁ φ₂ h
  refine AddMonoidAlgebra.algHom_ext' (MonoidHom.ext fun s ↦ ?_) (by ext)
  have h_nn : ∀ q : ℚ≥0, φ₁ (AddMonoidAlgebra.of R ℚ (Multiplicative.ofAdd (q : ℚ))) =
      φ₂ (AddMonoidAlgebra.of R ℚ (Multiplicative.ofAdd (q : ℚ))) := fun q ↦ by
    simpa [AddMonoidAlgebra.of_apply] using
      congrArg (fun ψ : R[ℚ≥0] →ₐ[R] B ↦ ψ (single q (1 : R))) h
  rcases le_total 0 s.toAdd with hs | hs
  · simpa [Rat.coe_nnabs, abs_of_nonneg hs] using h_nn s.toAdd.nnabs
  · have h_inv : Multiplicative.ofAdd (s.toAdd.nnabs : ℚ) = s⁻¹ := by
      rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd, toAdd_inv, Rat.coe_nnabs,
        abs_of_nonpos hs]
    have h_eq : φ₁ (AddMonoidAlgebra.of R ℚ s⁻¹) = φ₂ (AddMonoidAlgebra.of R ℚ s⁻¹) :=
      h_inv ▸ h_nn s.toAdd.nnabs
    exact left_inv_eq_right_inv
      (a := φ₁ (AddMonoidAlgebra.of R ℚ s⁻¹))
      (b := φ₁ (AddMonoidAlgebra.of R ℚ s))
      (c := φ₂ (AddMonoidAlgebra.of R ℚ s))
      (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])
      (by rw [h_eq, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one])

end AlgebraTarget

end CommSemiring

/-! ### Laurent splitting of `R[ℚ]` into two copies of `R[ℚ≥0]` -/

section LaurentSplitting

variable {R : Type u} [CommRing R]

variable (R) in
/-- The `R`-linear isomorphism `(R[ℚ≥0] × R[ℚ≥0]) ≃ₗ[R] R × R[ℚ]` sending `(y₀, y₁)` to
`(y₀(0), y₀(T⁻¹) - y₁(T))`, whose inverse splits a Laurent polynomial into its `< 0` and `≥ 0`
parts. -/
def laurentGlueEquiv : (R[ℚ≥0] × R[ℚ≥0]) ≃ₗ[R] R × R[ℚ] :=
  let fwd : R[ℚ≥0] × R[ℚ≥0] →ₗ[R] R × R[ℚ] :=
    LinearMap.prod
      ((evalZero R R).toLinearMap.comp (LinearMap.fst R R[ℚ≥0] R[ℚ≥0]))
      ((discToTorus R (-NNRat.coeHom)).toLinearMap.comp (LinearMap.fst R R[ℚ≥0] R[ℚ≥0]) -
        (discToTorus R NNRat.coeHom).toLinearMap.comp (LinearMap.snd R R[ℚ≥0] R[ℚ≥0]))
  let split : (ℚ →₀ R) →ₗ[R] R[ℚ≥0] × R[ℚ≥0] :=
    Finsupp.linearCombination R fun t : ℚ ↦
      if 0 ≤ t then (0, -single t.toNNRat (1 : R)) else (single (-t).toNNRat (1 : R), 0)
  let inv : R × R[ℚ] →ₗ[R] R[ℚ≥0] × R[ℚ≥0] :=
    LinearMap.coprod (Algebra.linearMap R (R[ℚ≥0] × R[ℚ≥0]))
      (split.comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap)
  LinearEquiv.ofLinearMap fwd inv
    (by
      ext t : 3
      · simp [fwd, inv]
      · simp [fwd, inv]
      · by_cases h_nonneg : 0 ≤ t
        · simp [fwd, inv, split, h_nonneg, ← single_neg, Rat.coe_toNNRat _ h_nonneg]
        · have h_pos : 0 < -t := neg_pos.mpr (lt_of_not_ge h_nonneg)
          simp [fwd, inv, split, h_nonneg, Rat.coe_toNNRat _ h_pos.le,
            (Rat.toNNRat_pos.mpr h_pos).ne'])
    (by
      ext a : 3
      · by_cases h₀ : a = 0
        · simp [fwd, inv, split, h₀]
        · have h_neg : ¬ (0 : ℚ) ≤ -(a : ℚ) :=
            not_le.mpr (neg_lt_zero.mpr (NNRat.coe_pos.mpr (pos_iff_ne_zero.mpr h₀)))
          simp [fwd, inv, split, h₀, h_neg]
      · simp [fwd, inv, split, NNRat.toNNRat_coe])

@[simp]
lemma laurentGlueEquiv_apply (y : R[ℚ≥0] × R[ℚ≥0]) :
    laurentGlueEquiv R y =
      (evalZero R R y.fst,
        discToTorus R (-NNRat.coeHom) y.fst - discToTorus R NNRat.coeHom y.snd) := by
  rfl

@[simp]
lemma laurentGlueEquiv_symm_apply_inl (r : R) :
    (laurentGlueEquiv R).symm (r, 0) = (algebraMap R R[ℚ≥0] r, algebraMap R R[ℚ≥0] r) := by
  simp [laurentGlueEquiv]

@[simp]
lemma laurentGlueEquiv_symm_single (t : ℚ) (r : R) :
    (laurentGlueEquiv R).symm (0, single t r) =
      if 0 ≤ t then (0, -single t.toNNRat r) else (single (-t).toNNRat r, 0) := by
  by_cases h_nonneg : 0 ≤ t <;>
    simp [laurentGlueEquiv, h_nonneg, smul_single, smul_eq_mul, mul_one]

end LaurentSplitting

end TauCeti.PerfectLine

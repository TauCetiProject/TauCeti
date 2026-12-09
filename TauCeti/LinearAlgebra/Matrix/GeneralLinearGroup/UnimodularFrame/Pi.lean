/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal

/-!
# Unimodular frames over a product of semilocal rings

Over a commutative semilocal ring `R`, the general linear group `GL n R` acts transitively on the
unimodular `k`-frames of `Rⁿ`, the `n × k` matrices with a left inverse
(`TauCeti.exists_smul_eq_of_mul_eq_one`). The same holds over an arbitrary product `∏ i, R i` of
commutative semilocal rings, which need not be semilocal: a frame over the product is a family of
frames over the factors, and the invertible matrices moving them into each other factor by factor
assemble into one invertible matrix over the product. An example is the ring of integral finite
adeles of a number field, the product of the rings of integers of its completions at the finite
places, each of them a local ring.

## Main results

* `TauCeti.map_evalRingHom_piEquiv_symm`: the image in a factor of the matrix assembled by
  `Matrix.piEquiv` is the member of the family.
* `TauCeti.piEquiv_symm_mem_unimodularFrames`: a family of unimodular frames over the factors
  assembles into a unimodular frame over the product.
* `TauCeti.mem_unimodularFrames_pi_iff`: a matrix over the product is a unimodular frame exactly
  when its image in every factor is.
* `TauCeti.exists_smul_eq_of_mul_eq_one_pi`: over a product of commutative semilocal rings, any
  two `k`-frames of `Rⁿ` lie in the same orbit of `GL n R`.
-/

public section

open Matrix

namespace TauCeti

section Ring

variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {n : Type*} [Fintype n] {k : Type*}
  [DecidableEq k]

omit [Fintype n] [DecidableEq k] in
/-- The image in the factor `R i` of the matrix over `∏ i, R i` assembled by `Matrix.piEquiv` from
a family of matrices is the member of the family at `i`. -/
theorem map_evalRingHom_piEquiv_symm (A : ∀ i, Matrix n k (R i)) (i : ι) :
    (Matrix.piEquiv.symm A).map (Pi.evalRingHom R i) = A i := by
  rw [← congrFun (Matrix.piEquiv.apply_symm_apply A) i, Matrix.piEquiv_apply]
  -- `Pi.evalRingHom R i` is the evaluation `fun x ↦ x i`
  rfl

/-- A family of unimodular `k`-frames over the factors `R i` assembles into a unimodular
`k`-frame over the product `∏ i, R i`. -/
theorem piEquiv_symm_mem_unimodularFrames {A : ∀ i, Matrix n k (R i)}
    (hA : ∀ i, A i ∈ unimodularFrames (R i) n k) :
    Matrix.piEquiv.symm A ∈ unimodularFrames (∀ i, R i) n k := by
  choose B hB using hA
  refine ⟨Matrix.piEquiv.symm B, Matrix.ext fun c c' ↦ funext fun i ↦ ?_⟩
  have h : ((Matrix.piEquiv.symm B : Matrix k n (∀ i, R i)) * Matrix.piEquiv.symm A).map
      (Pi.evalRingHom R i) =
      (1 : Matrix k k (∀ i, R i)).map (Pi.evalRingHom R i) := by
    rw [Matrix.map_mul, map_evalRingHom_piEquiv_symm, map_evalRingHom_piEquiv_symm, hB i,
      Matrix.map_one _ (map_zero _) (map_one _)]
  simpa only [Matrix.map_apply, Pi.evalRingHom_apply] using congrFun₂ h c c'

/-- A matrix over the product `∏ i, R i` is a unimodular `k`-frame exactly when its image in
every factor is. -/
theorem mem_unimodularFrames_pi_iff {A : Matrix n k (∀ i, R i)} :
    A ∈ unimodularFrames (∀ i, R i) n k ↔
      ∀ i, A.map (Pi.evalRingHom R i) ∈ unimodularFrames (R i) n k := by
  refine ⟨fun ⟨B, hB⟩ i ↦ ⟨B.map (Pi.evalRingHom R i), ?_⟩, fun h ↦ ?_⟩
  · rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
  · -- `A` is the assembly of its images in the factors
    rw [← Matrix.piEquiv.symm_apply_apply A]
    refine piEquiv_symm_mem_unimodularFrames fun i ↦ ?_
    rw [← map_evalRingHom_piEquiv_symm (Matrix.piEquiv A) i, Matrix.piEquiv.symm_apply_apply]
    exact h i

end Ring

variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] {n : Type*} [Fintype n]
  [DecidableEq n] {k : Type*} [DecidableEq k] [Finite k]

/-- Over a product `∏ i, R i` of commutative semilocal rings, `GL n (∏ i, R i)` acts transitively
on the unimodular `k`-frames: if the `n × k` matrices `A` and `A'` have left inverses, then
`g • A = A'` for some invertible `g`. -/
theorem exists_smul_eq_of_mul_eq_one_pi [∀ i, Finite (MaximalSpectrum (R i))]
    {A A' : Matrix n k (∀ i, R i)} {B B' : Matrix k n (∀ i, R i)} (h : B * A = 1)
    (h' : B' * A' = 1) : ∃ g : GL n (∀ i, R i), g • A = A' := by
  -- reduce to each factor
  choose C hC using mem_unimodularFrames_pi_iff.mp ⟨B, h⟩
  choose C' hC' using mem_unimodularFrames_pi_iff.mp ⟨B', h'⟩
  choose g hg using fun i ↦ exists_smul_eq_of_mul_eq_one (hC i) (hC' i)
  -- and assemble the matrices of the factors
  set g' := (GeneralLinearGroup.piEquiv R).symm g
  have h_coe (i : ι) : (g' : Matrix n n (∀ i, R i)).map (Pi.evalRingHom R i) = g i := by
    ext r c
    simp [g']
  have h_map (i : ι) : (g' • A).map (Pi.evalRingHom R i) = A'.map (Pi.evalRingHom R i) := by
    rw [GeneralLinearGroup.smul_def, Matrix.map_mul, h_coe, ← GeneralLinearGroup.smul_def, hg i]
  refine ⟨g', Matrix.ext fun r c ↦ funext fun i ↦ ?_⟩
  simpa only [Matrix.map_apply, Pi.evalRingHom_apply] using congrFun₂ (h_map i) r c

end TauCeti

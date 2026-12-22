/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.QuantumGroups.HalfAlgebra.DegreeTwo
public import TauCeti.QuantumGroups.HalfAlgebra.RankOne
public import TauCeti.QuantumGroups.HalfAlgebra.Serre

import Mathlib.Tactic

/-!
# The half quantum algebra: checks

These examples illustrate the radical of Lusztig's form on the free algebra, its values on products
of two generators, and the lengths of the quantum Serre relations. Write `J` for the radical, and
`f` for the quotient by `J`.

* For empty `I`, over a domain, `J = 0` and `f` is the coefficient ring.
* For the Cartan matrix of type `B₂` with `d = (1, 2)` and `q = 2`, the Gram matrix of Lusztig's
  form on `θ₁θ₂, θ₂θ₁` has determinant `15/16`. The Gram matrix in general is
  `TauCeti.freePairing_gram_ι_mul_ι`.
* If `aᵢⱼ = 0`, then a combination of `θᵢθⱼ` and `θⱼθᵢ` lies in `J` if and only if it is
  a multiple of the commutator.
* The Serre lengths `1 - aᵢⱼ`: in `B₂` they are `3` and `2`, for the parameters `q` and `q²`; in
  `A₁^(1)` both are `3`; for `aᵢⱼ = -4` the length is `5`. For `q` nonzero and not a root of unity,
  the Serre elements of these lengths lie in `J` without a finite-type assumption.
-/

public section

open FreeAlgebra Module Finset
open TauCeti.CartanDatum (typeAffineA₁ typeB₂)

namespace TauCeti.HalfAlgebraChecks

/-! ### The empty index set -/

/-- For empty `I`, the radical of Lusztig's form is zero and the half algebra is the coefficient
ring. -/
example {R I : Type*} [CommRing R] [IsDomain R] [DecidableEq I] [IsEmpty I]
    (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i) :
    halfIdeal χ hχ = ⊥ ∧ Function.Bijective (algebraMap R (Half χ hχ)) :=
  ⟨halfIdeal_eq_bot_of_subsingleton χ hχ isEmptyElim, (bijective_algebraMap_half_iff χ hχ).2 ‹_›⟩

/-! ### Products of two generators -/

/-- In type `B₂` at `q = 2`, the Gram matrix of Lusztig's form on `θ₁θ₂, θ₂θ₁` has determinant
`15/16`. -/
theorem det_gram_typeB₂ :
    (Matrix.of fun a b : Fin 2 ↦ freePairing (cartanBraiding typeB₂ (2 : ℚ))
      (![ι ℚ 0 * ι ℚ 1, ι ℚ 1 * ι ℚ 0] a) (![ι ℚ 0 * ι ℚ 1, ι ℚ 1 * ι ℚ 0] b)).det = 15 / 16 := by
  rw [freePairing_gram_ι_mul_ι _ (by decide : (0 : Fin 2) ≠ 1), Matrix.det_fin_two_of]
  norm_num [cartanBraiding_apply]

/-- If `aᵢⱼ = 0`, then `a θᵢθⱼ + b θⱼθᵢ` lies in the radical of Lusztig's form if and
only if `a + b = 0`, that is, if it is a multiple of the commutator. This holds for every `q`. -/
example {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
    (D : CartanDatum I X Y) (q : K) {i j : I} (h : D.cartan i j = 0) (a b : K) :
    a • (ι K i * ι K j) + b • (ι K j * ι K i) ∈ halfRadical (cartanBraiding D q) ↔ a + b = 0 := by
  have hij : i ≠ j := D.ne_of_cartan_ne_two (by omega)
  rw [smul_ι_mul_ι_add_smul_mem_halfRadical_iff hij, cartanBraiding_symm D q j i]
  simp [cartanBraiding_apply, h]

/-! ### Serre lengths -/

section Serre

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]

/-- In type `B₂` the Serre lengths are `3` and `2`, and the parameters `qᵢ` are `q` and `q²`. -/
example (q : K) : typeB₂.serreLength 0 1 = 3 ∧ q ^ typeB₂.symmetrizer 0 = q ∧
    typeB₂.serreLength 1 0 = 2 ∧ q ^ typeB₂.symmetrizer 1 = q ^ 2 :=
  ⟨by simp [CartanDatum.serreLength_def], by simp, by simp [CartanDatum.serreLength_def], by simp⟩

/-- For `aᵢⱼ = -4` the Serre element of length `5` lies in the radical of Lusztig's form. -/
example [DecidableEq I] (D : CartanDatum I X Y) {q : K} (hq : IsGenericQuantumParameter q)
    {i j : I} (h : D.cartan i j = -4) :
    ∑ r ∈ range 6, (-1 : K) ^ r •
        (quantumDividedPower (q ^ D.symmetrizer i) (ι K i) r * ι K j *
          quantumDividedPower (q ^ D.symmetrizer i) (ι K i) (5 - r)) ∈
      halfRadical (cartanBraiding D q) := by
  have hmem := serreSum_mem_halfRadical D q (D.ne_of_cartan_ne_two (by omega))
    (quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i)) _) (j := j)
  simpa [QuantizedEnvelopingAlgebra.serreSum_def, D.serreLength_def, h] using hmem

end Serre

/-- In type `A₁^(1)` both Serre lengths are `3`. -/
example : typeAffineA₁.serreLength 0 1 = 3 ∧ typeAffineA₁.serreLength 1 0 = 3 :=
  ⟨by simp [CartanDatum.serreLength_def], by simp [CartanDatum.serreLength_def]⟩

end TauCeti.HalfAlgebraChecks

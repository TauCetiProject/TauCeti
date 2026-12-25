/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.RankOne.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.RankOne.RootAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Hom

/-!
# The opposite root group of the rank-one unitary group

Let `σ` be an involution of a commutative ring `R` and let `G` be the group of determinant-one
isometries of the signed reversal form `Q = !![0, 0, 1; 0, -1, 0; 1, 0, 0]` relative to `σ`
(`TauCeti.UnitaryRankOne.Group`). The Weyl representative conjugates the upper root group into the
lower unitriangular isometries: the element with parameters `(x, z)`, where `z + σ(z) = x σ(x)`,
goes to

`!![1, 0, 0; -σ(x), 1, 0; z, -x, 1]`.

If `z` is a unit this element lies in the big cell `U T w U`, with explicit factors. The
factorization holds over every commutative ring with an involution, so it can be applied to rings
of Laurent series with arbitrary coefficients.

## Main definitions

* `TauCeti.UnitaryRankOne.lowerRootHom`: the embedding of the unitary root group as the lower
  unitriangular isometries.

## Main results

* `TauCeti.UnitaryRankOne.weyl_mul_torusHom_eq`: the product `w * torusHom(z)` as a lower root
  element times upper root elements on both sides, whenever `z + σ(z) = x σ(x)`.
* `TauCeti.UnitaryRankOne.lowerRootHom_eq_mul`: the factorization of a lower root element with
  unit parameter `z` in `U T w U`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
-/

public section

open Matrix

namespace TauCeti.UnitaryRankOne

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-! ### The lower root group -/

variable (R σ) in
/-- The embedding of the unitary root group as the lower unitriangular isometries of the signed
reversal form: the conjugate of the upper root embedding by the Weyl representative. -/
def lowerRootHom : HeisenbergGroup.unitarySubgroup σ →* UnitaryRankOne.Group R σ :=
  (MulAut.conj (weyl R σ)).toMonoidHom.comp (upperRootHom R σ)

/-- The lower root element is the conjugate of the upper one by the Weyl representative. -/
theorem lowerRootHom_apply (a : HeisenbergGroup.unitarySubgroup σ) :
    lowerRootHom R σ a = weyl R σ * upperRootHom R σ a * weyl R σ := by
  simp [lowerRootHom]

/-- The matrix of a lower root element. -/
@[simp]
theorem coe_lowerRootHom (a : HeisenbergGroup.unitarySubgroup σ) :
    ((lowerRootHom R σ a : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      !![1, 0, 0; -σ (a : HeisenbergGroup R).x, 1, 0;
        (a : HeisenbergGroup R).z, -(a : HeisenbergGroup R).x, 1] := by
  rw [lowerRootHom_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_typeAGraphConjugator_two, HeisenbergGroup.toMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three]

variable (R σ) in
/-- The lower root embedding is faithful. -/
theorem lowerRootHom_injective : Function.Injective (lowerRootHom R σ) :=
  (MulAut.conj (weyl R σ)).injective.comp (upperRootHom_injective R σ)

/-! ### The big cell -/

private theorem map_val_inv_add_map_map_val_inv (hσ : Function.Involutive σ) {x : R} {z : Rˣ}
    (hz : (z : R) + σ (z : R) = x * σ x) :
    σ ((z⁻¹ : Rˣ) : R) + σ (σ ((z⁻¹ : Rˣ) : R)) =
      (x * σ x) * (((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R)) := by
  rw [hσ ((z⁻¹ : Rˣ) : R), add_comm, val_inv_add_map_val_inv σ z, hz]

/-- Admissibility identity for the left unipotent factor `(x * σ z⁻¹, σ z⁻¹)` of
`weyl * torusHom z`. -/
theorem map_val_inv_add_map_eq_mul_map_val_inv (hσ : Function.Involutive σ) {x : R}
    {z : Rˣ} (hz : (z : R) + σ (z : R) = x * σ x) :
    σ ((z⁻¹ : Rˣ) : R) + σ (σ ((z⁻¹ : Rˣ) : R)) =
      (x * σ ((z⁻¹ : Rˣ) : R)) * σ (x * σ ((z⁻¹ : Rˣ) : R)) := by
  rw [map_val_inv_add_map_map_val_inv hσ hz, map_mul, hσ ((z⁻¹ : Rˣ) : R)]
  ring

/-- Admissibility identity for the right unipotent factor `(x * z⁻¹, σ z⁻¹)` of
`weyl * torusHom z`. -/
theorem map_val_inv_add_map_eq_mul_val_inv (hσ : Function.Involutive σ) {x : R}
    {z : Rˣ} (hz : (z : R) + σ (z : R) = x * σ x) :
    σ ((z⁻¹ : Rˣ) : R) + σ (σ ((z⁻¹ : Rˣ) : R)) =
      (x * ((z⁻¹ : Rˣ) : R)) * σ (x * ((z⁻¹ : Rˣ) : R)) := by
  rw [map_val_inv_add_map_map_val_inv hσ hz, map_mul]
  ring

/-- Every product `weyl * torusHom z` for root parameters `(x, z)` with `z : Rˣ` and
`z + σ z = x * σ x` is a lower root element times upper root elements on both sides. -/
theorem weyl_mul_torusHom_eq (hσ : Function.Involutive σ) {x : R} {z : Rˣ}
    (hz : (z : R) + σ (z : R) = x * σ x) :
    weyl R σ * torusHom R σ hσ z =
      upperRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (x * σ ((z⁻¹ : Rˣ) : R))
          (σ ((z⁻¹ : Rˣ) : R)) (map_val_inv_add_map_eq_mul_map_val_inv hσ hz)) *
        lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ x (z : R) hz) *
        upperRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (x * ((z⁻¹ : Rˣ) : R))
          (σ ((z⁻¹ : Rˣ) : R)) (map_val_inv_add_map_eq_mul_val_inv hσ hz)) := by
  symm
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_lowerRootHom,
    coe_upperRootHom, HeisenbergGroup.coe_toSpecialLinear, coe_weyl, coe_typeAGraphConjugator_two,
    coe_torusHom,
    HeisenbergGroup.coe_unitaryMk, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [HeisenbergGroup.toMatrix_apply, hσ ((z⁻¹ : Rˣ) : R)]
  · linear_combination σ ((z⁻¹ : Rˣ) : R) * hz - map_mul_eq_one σ z.mul_inv
  · linear_combination x * ((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R) * hz -
      x * ((z⁻¹ : Rˣ) : R) * map_mul_eq_one σ z.mul_inv
  · linear_combination σ ((z⁻¹ : Rˣ) : R) ^ 2 * hz -
      σ ((z⁻¹ : Rˣ) : R) * map_mul_eq_one σ z.mul_inv
  · linear_combination ((z⁻¹ : Rˣ) : R) * hz - z.mul_inv
  · linear_combination σ x * ((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R) * hz -
      σ x * ((z⁻¹ : Rˣ) : R) * map_mul_eq_one σ z.mul_inv -
      σ x * σ ((z⁻¹ : Rˣ) : R) * z.mul_inv
  · linear_combination x * z.mul_inv
  · linear_combination σ ((z⁻¹ : Rˣ) : R) * hz - map_mul_eq_one σ z.mul_inv

/-- **A lower root element with unit parameter `z` lies in the big cell.** It is the product of an
upper root element, the torus element with parameter `σ(z)⁻¹`, the Weyl representative and an
upper root element. -/
theorem lowerRootHom_eq_mul (hσ : Function.Involutive σ) (x : R) (z : Rˣ)
    (hz : (z : R) + σ z = x * σ x) :
    lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ x z hz) =
      upperRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (-(x * σ ↑z⁻¹)) ↑z⁻¹ (by
          rw [map_neg, neg_mul_neg, ← map_val_inv_add_map_eq_mul_map_val_inv hσ hz, hσ,
            add_comm])) *
        torusHom R σ hσ (Units.map (σ : R →* R) z)⁻¹ * weyl R σ *
        upperRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (-(x * ↑z⁻¹)) ↑z⁻¹ (by
          rw [map_neg, neg_mul_neg, ← map_val_inv_add_map_eq_mul_val_inv hσ hz, hσ,
            add_comm])) := by
  have hw : torusHom R σ hσ (Units.map (σ : R →* R) z)⁻¹ * weyl R σ =
      weyl R σ * torusHom R σ hσ z := by
    rw [← weyl_mul_torusHom_mul_weyl, mul_assoc, weyl_mul_self, mul_one]
  -- The two upper root elements are the inverses of those in `weyl_mul_torusHom_eq`.
  have h₁ := HeisenbergGroup.unitaryMk_inv hσ _ _ (map_val_inv_add_map_eq_mul_map_val_inv hσ hz)
  have h₂ := HeisenbergGroup.unitaryMk_inv hσ _ _ (map_val_inv_add_map_eq_mul_val_inv hσ hz)
  simp only [hσ _] at h₁ h₂
  rw [← h₁, ← h₂, map_inv (upperRootHom R σ), map_inv (upperRootHom R σ),
    mul_assoc _ _ (weyl R σ), hw, weyl_mul_torusHom_eq hσ hz]
  group

/-! ### Change of rings -/

/-- Change of rings applies the ring homomorphism to the parameters of a lower root element. -/
@[simp]
theorem mapHom_lowerRootHom (f : R →+* S) (hf : ∀ x, f (σ x) = τ (f x))
    (a : HeisenbergGroup.unitarySubgroup σ) :
    mapHom f hf (lowerRootHom R σ a) = lowerRootHom S τ
      ⟨HeisenbergGroup.map f a, HeisenbergGroup.map_mem_unitarySubgroup hf a.property⟩ := by
  simp only [lowerRootHom_apply, map_mul, mapHom_weyl, mapHom_upperRootHom]

end TauCeti.UnitaryRankOne

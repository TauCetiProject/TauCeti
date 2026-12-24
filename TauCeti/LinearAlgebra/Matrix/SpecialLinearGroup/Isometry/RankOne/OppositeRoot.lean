/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Map
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.RankOne.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.RankOne.RootAction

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
* `TauCeti.UnitaryRankOne.mapHom`: change of rings for the rank-one unitary group.

## Main results

* `TauCeti.UnitaryRankOne.lowerRootHom_eq_mul`: the factorization of a lower root element with
  unit parameter `z` in `U T w U`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
-/

public section

open Matrix

namespace TauCeti.UnitaryRankOne

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* R} {τ : S →+* S}
  {υ : T →+* T}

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
theorem coe_lowerRootHom (a : HeisenbergGroup.unitarySubgroup σ) :
    ((lowerRootHom R σ a : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      !![1, 0, 0; -σ (a : HeisenbergGroup R).x, 1, 0;
        (a : HeisenbergGroup R).z, -(a : HeisenbergGroup R).x, 1] := by
  rw [lowerRootHom_apply, coe_mul, coe_mul, coe_weyl, coe_upperRootHom,
    coe_typeAGraphConjugator_two, HeisenbergGroup.coe_toSpecialLinear]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HeisenbergGroup.toMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]

variable (R σ) in
/-- The lower root embedding is faithful. -/
theorem lowerRootHom_injective : Function.Injective (lowerRootHom R σ) :=
  (MulAut.conj (weyl R σ)).injective.comp (upperRootHom_injective R σ)

/-! ### The big cell -/

/-- Dividing the equation `z + σ(z) = x σ(x)` by `z σ(z)`. -/
private theorem inv_add_map_inv {x : R} {z : Rˣ} (hz : (z : R) + σ z = x * σ x) :
    (↑z⁻¹ : R) + σ ↑z⁻¹ = x * σ x * (↑z⁻¹ * σ ↑z⁻¹) := by
  have h₁ : (z : R) * ↑z⁻¹ = 1 := z.mul_inv
  have h₂ : σ z * σ ↑z⁻¹ = 1 := by rw [← map_mul, h₁, map_one]
  linear_combination (↑z⁻¹ * σ ↑z⁻¹) * hz - σ ↑z⁻¹ * h₁ - ↑z⁻¹ * h₂

/-- **A lower root element with unit parameter `z` lies in the big cell.** It is the product of an
upper root element, the torus element with parameter `σ(z)⁻¹`, the Weyl representative and an
upper root element. -/
theorem lowerRootHom_eq_mul (hσ : Function.Involutive σ) (x : R) (z : Rˣ)
    (hz : (z : R) + σ z = x * σ x) :
    lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ x z hz) =
      upperRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (-(x * σ ↑z⁻¹)) ↑z⁻¹ (by
          simp only [map_neg, map_mul, hσ _]; linear_combination inv_add_map_inv hz)) *
        torusHom R σ hσ (Units.map (σ : R →* R) z)⁻¹ * weyl R σ *
        upperRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (-(x * ↑z⁻¹)) ↑z⁻¹ (by
          simp only [map_neg, map_mul]; linear_combination inv_add_map_inv hz)) := by
  have h₁ : (z : R) * ↑z⁻¹ = 1 := z.mul_inv
  have h₂ : σ z * σ ↑z⁻¹ = 1 := by rw [← map_mul, h₁, map_one]
  refine specialIsometryGroup_ext ?_
  simp only [coe_mul, coe_lowerRootHom, coe_upperRootHom, coe_torusHom, coe_weyl,
    coe_typeAGraphConjugator_two, HeisenbergGroup.coe_toSpecialLinear,
    HeisenbergGroup.toMatrix_apply, HeisenbergGroup.coe_unitaryMk, ← map_inv, Units.coe_map,
    MonoidHom.coe_ofClass, inv_inv, map_neg, map_mul, hσ _]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, diagonal_apply] <;>
    grind

/-! ### Change of rings -/

/-- A ring homomorphism that intertwines `σ` and `τ` induces a homomorphism of rank-one unitary
groups. -/
def mapHom (f : R →+* S) (hf : ∀ x, f (σ x) = τ (f x)) :
    UnitaryRankOne.Group R σ →* UnitaryRankOne.Group S τ :=
  specialIsometryGroupMap f hf (map_coe_typeAGraphConjugator f 2)

/-- The induced homomorphism applies the ring homomorphism to the entries of a matrix. -/
@[simp]
theorem coe_mapHom (f : R →+* S) (hf : ∀ x, f (σ x) = τ (f x)) (g : UnitaryRankOne.Group R σ) :
    ((mapHom f hf g : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) =
      ((g : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R).map f := by
  rw [mapHom, coe_specialIsometryGroupMap, SpecialLinearGroup.map_apply_coe]

/-- The identity of the ring induces the identity of the rank-one unitary group. -/
@[simp]
theorem mapHom_id (hf : ∀ x, RingHom.id R (σ x) = σ (RingHom.id R x)) :
    mapHom (RingHom.id R) hf = MonoidHom.id (UnitaryRankOne.Group R σ) :=
  specialIsometryGroupMap_id hf _

/-- The homomorphisms induced by ring homomorphisms compose. -/
theorem mapHom_comp (f : R →+* S) (g : S →+* T) (hf : ∀ x, f (σ x) = τ (f x))
    (hg : ∀ x, g (τ x) = υ (g x)) :
    (mapHom g hg).comp (mapHom f hf) = mapHom (g.comp f) fun x ↦ by simp [hf, hg] :=
  specialIsometryGroupMap_comp f g hf hg _ _

/-- Change of rings preserves the Weyl representative. -/
@[simp]
theorem mapHom_weyl (f : R →+* S) (hf : ∀ x, f (σ x) = τ (f x)) :
    mapHom f hf (weyl R σ) = weyl S τ :=
  specialIsometryGroup_ext <| by
    rw [coe_mapHom, coe_weyl, coe_weyl, map_coe_typeAGraphConjugator]

/-- Change of rings applies the ring homomorphism to the parameter of a torus element. -/
@[simp]
theorem mapHom_torusHom (f : R →+* S) (hf : ∀ x, f (σ x) = τ (f x)) (hσ : Function.Involutive σ)
    (hτ : Function.Involutive τ) (t : Rˣ) :
    mapHom f hf (torusHom R σ hσ t) = torusHom S τ hτ (Units.map (f : R →* S) t) := by
  refine specialIsometryGroup_ext ?_
  rw [coe_mapHom, coe_torusHom, coe_torusHom, diagonal_map (map_zero f)]
  congr 1
  ext i
  fin_cases i <;> simp [hf, ← map_inv]

/-- Change of rings applies the ring homomorphism to the parameters of an upper root element. -/
@[simp]
theorem mapHom_upperRootHom (f : R →+* S) (hf : ∀ x, f (σ x) = τ (f x))
    (a : HeisenbergGroup.unitarySubgroup σ) :
    mapHom f hf (upperRootHom R σ a) = upperRootHom S τ
      ⟨HeisenbergGroup.map f a, HeisenbergGroup.map_mem_unitarySubgroup hf a.property⟩ := by
  refine specialIsometryGroup_ext ?_
  rw [coe_mapHom, coe_upperRootHom, coe_upperRootHom, HeisenbergGroup.coe_toSpecialLinear,
    HeisenbergGroup.coe_toSpecialLinear, HeisenbergGroup.map_toMatrix]

/-- Change of rings applies the ring homomorphism to the parameters of a lower root element. -/
@[simp]
theorem mapHom_lowerRootHom (f : R →+* S) (hf : ∀ x, f (σ x) = τ (f x))
    (a : HeisenbergGroup.unitarySubgroup σ) :
    mapHom f hf (lowerRootHom R σ a) = lowerRootHom S τ
      ⟨HeisenbergGroup.map f a, HeisenbergGroup.map_mem_unitarySubgroup hf a.property⟩ := by
  simp only [lowerRootHom_apply, map_mul, mapHom_weyl, mapHom_upperRootHom]

end TauCeti.UnitaryRankOne

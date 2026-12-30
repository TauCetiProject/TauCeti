/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Elementary homeomorphisms of lens spaces

Coordinate conjugation negates one weight, permutations reorder the weights, and multiplication
of all weights by a unit preserves the acting subgroup.

## References

Hatcher, *Notes on Basic 3-Manifold Topology*, Section 2.1, printed pages 31–32.
-/

public section

open Metric Complex

namespace TauCeti.LensSpace

variable (m : ℕ) [NeZero m] {k : ℕ} (ℓ ℓ' : Fin (k + 1) → (ZMod m)ˣ)

private theorem orbitRel_intertwining
    (e : EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)))
    (he : ∀ a x, e (lensRotation m ℓ a x) = lensRotation m ℓ' a (e x))
    (x y : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    MulAction.orbitRel (lensGroup m ℓ) _ x y ↔
      MulAction.orbitRel (lensGroup m ℓ') _ (e • x) (e • y) := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := (mem_lensGroup_iff m ℓ).mp g.property
    have h := congrArg Subtype.val hg
    simp only [Subgroup.smul_def, LinearIsometryEquiv.coe_smul_unitSphere] at h
    rw [← ha] at h
    refine ⟨⟨lensRotation m ℓ' a, (mem_lensGroup_iff m ℓ').mpr ⟨a, rfl⟩⟩, Subtype.ext ?_⟩
    simpa only [Subgroup.smul_def, LinearIsometryEquiv.coe_smul_unitSphere] using
      (he a y).symm.trans (congrArg e h)
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := (mem_lensGroup_iff m ℓ').mp g.property
    have h := congrArg Subtype.val hg
    simp only [Subgroup.smul_def, LinearIsometryEquiv.coe_smul_unitSphere] at h
    rw [← ha] at h
    refine ⟨⟨lensRotation m ℓ a, (mem_lensGroup_iff m ℓ).mpr ⟨a, rfl⟩⟩, Subtype.ext ?_⟩
    apply e.injective
    simpa only [Subgroup.smul_def, LinearIsometryEquiv.coe_smul_unitSphere] using
      (he a y).trans h

private noncomputable def homeomorphOfIntertwining
    (e : EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)))
    (he : ∀ a x, e (lensRotation m ℓ a x) = lensRotation m ℓ' a (e x)) :
    LensSpace m ℓ ≃ₜ LensSpace m ℓ' :=
  Homeomorph.Quotient.congr e.unitSphereIsometryEquiv.toHomeomorph fun x y => by
    change MulAction.orbitRel (lensGroup m ℓ) _ x y ↔
      MulAction.orbitRel (lensGroup m ℓ') _ (e.unitSphereIsometryEquiv x)
        (e.unitSphereIsometryEquiv y)
    rw [LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul,
      LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul]
    exact orbitRel_intertwining m ℓ ℓ' e he x y

private theorem homeomorphOfIntertwining_mk
    (e : EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)))
    (he : ∀ a x, e (lensRotation m ℓ a x) = lensRotation m ℓ' a (e x))
    (x : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    homeomorphOfIntertwining m ℓ ℓ' e he (mk m ℓ x) = mk m ℓ' (e • x) := by
  rw [← LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul, mk_def, mk_def]
  rfl

/-- Conjugate one coordinate of the ambient complex Euclidean space. -/
noncomputable def coordinateConj (i : Fin (k + 1)) :
    EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then conjLIE else LinearIsometryEquiv.refl ℝ ℂ

/-- Conjugation intertwines rotation with the rotation having one negated weight. -/
theorem coordinateConj_lensRotation (i : Fin (k + 1)) (a : Multiplicative (ZMod m))
    (x : EuclideanSpace ℂ (Fin (k + 1))) :
    coordinateConj i (lensRotation m ℓ a x) =
      lensRotation m (Function.update ℓ i (-ℓ i)) a (coordinateConj i x) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [coordinateConj, lensRotation_apply, map_mul, AddChar.map_neg_eq_inv,
      neg_mul, ← Circle.coe_inv_eq_conj]
  · simp [coordinateConj, lensRotation_apply, h]

/-- Conjugating coordinate i descends to a homeomorphism negating its weight. -/
noncomputable def homeomorphConj (i : Fin (k + 1)) :
    LensSpace m ℓ ≃ₜ LensSpace m (Function.update ℓ i (-ℓ i)) :=
  homeomorphOfIntertwining m ℓ _ (coordinateConj i) (coordinateConj_lensRotation m ℓ i)

/-- On representatives, the descended map is coordinate conjugation. -/
@[simp] theorem homeomorphConj_mk (i : Fin (k + 1))
    (x : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    homeomorphConj m ℓ i (mk m ℓ x) =
      mk m (Function.update ℓ i (-ℓ i)) (coordinateConj i • x) := by
  exact homeomorphOfIntertwining_mk m ℓ _ _ _ x

/-- Permute coordinates so the new coordinate j is the old coordinate σ j. -/
noncomputable def coordinatePerm (σ : Equiv.Perm (Fin (k + 1))) :
    EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ σ.symm

/-- Permuting coordinates intertwines rotations with the permuted weights. -/
theorem coordinatePerm_lensRotation (σ : Equiv.Perm (Fin (k + 1)))
    (a : Multiplicative (ZMod m)) (x : EuclideanSpace ℂ (Fin (k + 1))) :
    coordinatePerm σ (lensRotation m ℓ a x) =
      lensRotation m (ℓ ∘ σ) a (coordinatePerm σ x) := by
  ext j
  simp [coordinatePerm, lensRotation_apply, Equiv.piCongrLeft', Function.comp_def]

/-- Permuting coordinates descends to a homeomorphism with the permuted weights. -/
noncomputable def homeomorphPerm (σ : Equiv.Perm (Fin (k + 1))) :
    LensSpace m ℓ ≃ₜ LensSpace m (ℓ ∘ σ) :=
  homeomorphOfIntertwining m ℓ _ (coordinatePerm σ) (coordinatePerm_lensRotation m ℓ σ)

/-- On representatives, the descended permutation is the ambient permutation. -/
@[simp] theorem homeomorphPerm_mk (σ : Equiv.Perm (Fin (k + 1)))
    (x : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    homeomorphPerm m ℓ σ (mk m ℓ x) = mk m (ℓ ∘ σ) (coordinatePerm σ • x) := by
  exact homeomorphOfIntertwining_mk m ℓ _ _ _ x

/-- Multiplying all weights by a unit reparametrizes the rotations. -/
theorem lensRotation_units_smul (u : (ZMod m)ˣ) (a : Multiplicative (ZMod m)) :
    lensRotation m (u • ℓ) a =
      lensRotation m ℓ (Multiplicative.ofAdd ((u : ZMod m) * a.toAdd)) := by
  ext x i
  simp [lensRotation_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc]

/-- Multiplying all weights by a unit leaves the acting subgroup unchanged. -/
theorem lensGroup_units_smul (u : (ZMod m)ˣ) : lensGroup m (u • ℓ) = lensGroup m ℓ := by
  ext g
  simp only [mem_lensGroup_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Multiplicative.ofAdd ((u : ZMod m) * a.toAdd),
      (lensRotation_units_smul m ℓ u a).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨Multiplicative.ofAdd ((↑u⁻¹ : ZMod m) * a.toAdd), ?_⟩
    rw [lensRotation_units_smul]
    congr 1
    simp [← mul_assoc]

/-- The identity on the sphere descends when all weights are multiplied by a unit. -/
noncomputable def homeomorphUnitsSMul (u : (ZMod m)ˣ) :
    LensSpace m (u • ℓ) ≃ₜ LensSpace m ℓ :=
  Homeomorph.Quotient.congrRight fun _ _ => by rw [lensGroup_units_smul]

/-- Rescaling the weights induces the identity on sphere representatives. -/
@[simp] theorem homeomorphUnitsSMul_mk (u : (ZMod m)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    homeomorphUnitsSMul m ℓ u (mk m (u • ℓ) x) = mk m ℓ x := by
  rw [mk_def, mk_def]
  rfl

/-- Conjugating the second coordinate changes q to -q in dimension three. -/
noncomputable def homeomorphNeg (q : (ZMod m)ˣ) :
    LensSpace m ![1, q] ≃ₜ LensSpace m ![1, -q] := by
  have h : Function.update ![1, q] (1 : Fin 2) (-q) = ![1, -q] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ homeomorphConj m ![1, q] 1

/-- Exchanging the two coordinates gives the weights q, 1. -/
noncomputable def homeomorphSwap (q : (ZMod m)ˣ) :
    LensSpace m ![1, q] ≃ₜ LensSpace m ![q, 1] := by
  have h : ![1, q] ∘ Equiv.swap (0 : Fin 2) 1 = ![q, 1] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ homeomorphPerm m ![1, q] (Equiv.swap 0 1)

/-- Swapping coordinates and rescaling by q inverse inverts the second weight. -/
noncomputable def homeomorphInv (q : (ZMod m)ˣ) :
    LensSpace m ![1, q] ≃ₜ LensSpace m ![1, q⁻¹] := by
  have h : q⁻¹ • ![q, 1] = ![1, q⁻¹] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  exact (homeomorphSwap m q).trans (h ▸ (homeomorphUnitsSMul m ![q, 1] q⁻¹).symm)

/-- The sign of the inverse weight may also be reversed. -/
noncomputable def homeomorphNegInv (q : (ZMod m)ˣ) :
    LensSpace m ![1, q] ≃ₜ LensSpace m ![1, -(q⁻¹)] :=
  (homeomorphInv m q).trans (homeomorphNeg m q⁻¹)

/-- Normalize the first weight of a three-dimensional lens space to one. -/
noncomputable def homeomorphNormalize (weights : Fin 2 → (ZMod m)ˣ) :
    LensSpace m weights ≃ₜ LensSpace m ![1, weights 1 * (weights 0)⁻¹] := by
  have h : (weights 0)⁻¹ • weights = ![1, weights 1 * (weights 0)⁻¹] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact h ▸ (homeomorphUnitsSMul m weights (weights 0)⁻¹).symm

end TauCeti.LensSpace

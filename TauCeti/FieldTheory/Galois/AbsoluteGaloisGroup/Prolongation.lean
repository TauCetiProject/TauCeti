/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map

/-!
# Restriction along a specified prolongation

For a place of K with completion L, a label can determine the embedding
e of algebraic closures. The decomposition map must use that same e.
Here K → L is any field extension, including a completion at an infinite
place. The groups are Mathlib's absolute Galois groups on algebraic
closures. Restricting to separable closures recovers the corresponding
map of Tau Ceti's absolute Galois groups.

Precomposing e with γ conjugates the decomposition map by γ⁻¹.
See GaloisParametersForLAlgebraicRepresentations §§1.2, 1.3.
-/

public section

noncomputable section

open TauCeti

namespace Field.absoluteGaloisGroup

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Contravariant restriction for the specified embedding of algebraic closures. -/
def mapOfProlongation : absoluteGaloisGroup L →ₜ* absoluteGaloisGroup K :=
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := e.toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  mapOfAlgebra K L

/-- The chosen prolongation intertwines the Galois actions. -/
theorem mapOfProlongation_commutes (g : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    e (toAlgEquiv (mapOfProlongation e g) x) = toAlgEquiv g (e x) := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := e.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  exact absoluteGaloisGroup_mapOfAlgebra_commutes K L g x

theorem mapOfProlongation_eq_iff {g : absoluteGaloisGroup L} {h : absoluteGaloisGroup K} :
    mapOfProlongation e g = h ↔ ∀ x, e (toAlgEquiv h x) = toAlgEquiv g (e x) := by
  refine ⟨fun he ↦ he ▸ mapOfProlongation_commutes e g, fun he ↦ ?_⟩
  exact toAlgEquiv.injective (AlgEquiv.ext fun x ↦
    e.injective ((mapOfProlongation_commutes e g x).trans (he x).symm))

/-- Compatibility with the restriction on separable closures, without a
perfectness hypothesis. -/
theorem restrictEquiv_mapOfProlongation (g : absoluteGaloisGroup L) :
    absoluteGaloisGroupRestrictEquiv K (mapOfProlongation e g) =
      absoluteGaloisGroupMap e.restrictSeparableClosure (absoluteGaloisGroupRestrictEquiv L g) :=
  ((absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff e).mpr fun x ↦
    (mapOfProlongation_commutes e g x).symm).symm

/-- The change of prolongation e ↦ e ∘ γ replaces d by γ⁻¹ d γ. -/
theorem mapOfProlongation_comp_toAlgEquiv (γ : absoluteGaloisGroup K)
    (g : absoluteGaloisGroup L) :
    mapOfProlongation (e.comp (toAlgEquiv γ).toAlgHom) g =
      γ⁻¹ * mapOfProlongation e g * γ := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  apply toAlgEquiv.injective
  apply AlgEquiv.ext
  intro x
  rw [map_mul, map_mul]
  apply e.injective
  exact (mapOfProlongation_commutes (e.comp (toAlgEquiv γ).toAlgHom) g x).trans
    (mapOfProlongation_commutes e g (toAlgEquiv γ x)).symm

/-- Any other prolongation arises from a unique change of label. -/
theorem existsUnique_comp_toAlgEquiv (e' : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    ∃! γ : absoluteGaloisGroup K, e.comp (toAlgEquiv γ).toAlgHom = e' := by
  obtain ⟨h, rfl⟩ := e.exists_comp_eq_of_normal e'
  refine ⟨h, rfl, fun γ hγ ↦ toAlgEquiv.injective ?_⟩
  exact AlgEquiv.ext fun x ↦ e.injective (DFunLike.congr_fun hγ x)

/-- Composable prolongations give exactly composable restriction maps. -/
theorem mapOfProlongation_comp {M : Type*} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (f : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)
    (g : absoluteGaloisGroup M) :
    mapOfProlongation ((f.restrictScalars K).comp e) g =
      mapOfProlongation e (mapOfProlongation f g) := by
  rw [mapOfProlongation_eq_iff]
  intro x
  change f (e _) = toAlgEquiv g (f (e x))
  rw [mapOfProlongation_commutes, mapOfProlongation_commutes]

end Field.absoluteGaloisGroup

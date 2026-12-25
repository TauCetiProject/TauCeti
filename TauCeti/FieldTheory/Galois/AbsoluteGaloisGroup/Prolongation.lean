/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.Galois.Restriction

/-!
# Restriction along a specified prolongation

For a place of K with completion L, a label can determine the embedding
e of algebraic closures. The decomposition map must use that same e.
Here K → L is any field extension, including a completion at an infinite
place. The groups are Mathlib's absolute Galois groups on algebraic
closures. Restricting to separable closures recovers the corresponding
map of Tau Ceti's absolute Galois groups.

Precomposing e with γ conjugates the decomposition map by γ⁻¹.
Two embeddings of algebraic closures over K differ by a unique such γ.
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
@[simp]
theorem mapOfProlongation_commutes (g : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    e (toAlgEquiv (mapOfProlongation e g) x) = toAlgEquiv g (e x) := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := e.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  exact absoluteGaloisGroup_mapOfAlgebra_commutes K L g x

/-- On automorphisms of the algebraic closures, restriction along the chosen prolongation
is restriction to a normal extension. -/
theorem toAlgEquiv_mapOfProlongation (g : absoluteGaloisGroup L) :
    toAlgEquiv (mapOfProlongation e g) =
      e.restrictNormalHom (AlgEquiv.restrictScalarsHom K (toAlgEquiv g)) :=
  (e.restrictNormalHom_eq_iff.mpr fun x ↦ (mapOfProlongation_commutes e g x).symm).symm

/-- The restriction of `g` is the unique element of the absolute Galois group of `K`
whose action is intertwined with that of `g` by `e`. -/
theorem mapOfProlongation_eq_iff {g : absoluteGaloisGroup L} {h : absoluteGaloisGroup K} :
    mapOfProlongation e g = h ↔ ∀ x, e (toAlgEquiv h x) = toAlgEquiv g (e x) := by
  rw [← toAlgEquiv.injective.eq_iff, toAlgEquiv_mapOfProlongation, e.restrictNormalHom_eq_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- For the prolongation specified by a scalar tower, restriction is Mathlib's
`mapOfAlgebra` for that tower. -/
@[simp]
theorem mapOfProlongation_toAlgHom [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] :
    mapOfProlongation (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L)) =
      mapOfAlgebra K L := by
  ext g
  exact (mapOfProlongation_eq_iff _).mpr (absoluteGaloisGroup_mapOfAlgebra_commutes K L g)

/-- Compatibility with the restriction on separable closures, without a
perfectness hypothesis. -/
theorem absoluteGaloisGroupRestrictEquiv_mapOfProlongation (g : absoluteGaloisGroup L) :
    absoluteGaloisGroupRestrictEquiv K (mapOfProlongation e g) =
      absoluteGaloisGroupMap e.restrictSeparableClosure (absoluteGaloisGroupRestrictEquiv L g) :=
  ((absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff e).mpr fun x ↦
    (mapOfProlongation_commutes e g x).symm).symm

/-- The change of prolongation e ↦ e ∘ γ replaces d by γ⁻¹ d γ. -/
theorem mapOfProlongation_comp_toAlgEquiv (γ : absoluteGaloisGroup K)
    (g : absoluteGaloisGroup L) :
    mapOfProlongation (e.comp (toAlgEquiv γ).toAlgHom) g =
      γ⁻¹ * mapOfProlongation e g * γ := by
  apply toAlgEquiv.injective
  rw [toAlgEquiv_mapOfProlongation, map_mul, map_mul, map_inv, toAlgEquiv_mapOfProlongation]
  exact e.restrictNormalHom_comp (toAlgEquiv γ) _

/-- Any other prolongation `e'` equals `e ∘ γ` for a unique `γ` in the absolute Galois
group of `K`. -/
theorem existsUnique_comp_toAlgEquiv (e' : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    ∃! γ : absoluteGaloisGroup K, e.comp (toAlgEquiv γ).toAlgHom = e' := by
  obtain ⟨τ, hτ, hu⟩ := e.existsUnique_comp_eq_of_normal e'
  refine ⟨toAlgEquiv.symm τ, ?_, fun γ hγ ↦ toAlgEquiv.injective ?_⟩
  · simpa only [MulEquiv.apply_symm_apply] using hτ
  · rw [MulEquiv.apply_symm_apply]
    exact hu _ hγ

/-- Composable prolongations give exactly composable restriction maps. -/
theorem mapOfProlongation_comp {M : Type*} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (f : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)
    (g : absoluteGaloisGroup M) :
    mapOfProlongation ((f.restrictScalars K).comp e) g =
      mapOfProlongation e (mapOfProlongation f g) := by
  rw [mapOfProlongation_eq_iff]
  intro x
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, mapOfProlongation_commutes]

end Field.absoluteGaloisGroup

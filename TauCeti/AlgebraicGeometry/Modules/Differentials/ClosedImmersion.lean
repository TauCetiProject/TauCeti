/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# The cotangent map of an immersion is surjective

For a closed immersion `i : Z ⟶ X` over `Spec R`, the cotangent map
`cotangentMap R i : i^* Ω_{X/R} ⟶ Ω_{Z/R}` is an epimorphism of `𝒪_Z`-modules (Stacks, Lemma
29.33.15 (01UZ)). Over an affine open `V` of `X`, `Γ(X, V) → Γ(Z, i⁻¹ V)` is surjective and the
map on sections over `i⁻¹ V` is `KaehlerDifferential.mapBaseChange`, which is surjective by
`KaehlerDifferential.mapBaseChange_surjective`; the opens `i⁻¹ V` form a basis of `Z`. The same
holds for an immersion, which is a closed immersion into an open subscheme.

## Main results

* `TauCeti.AlgebraicGeometry.surjective_cotangentMap_app_preimage`: for a closed immersion `i` and
  an affine open `V` of `X`, `cotangentMap R i` is surjective on the sections over `i⁻¹ V`.
* `TauCeti.AlgebraicGeometry.epi_cotangentMap_of_isClosedImmersion`: for a closed immersion `i`,
  `cotangentMap R i` is an epimorphism.
* `TauCeti.AlgebraicGeometry.epi_cotangentMap_of_isImmersion`: the same for an immersion `i`.

## References

* [Stacks Project, Lemma 29.33.15](https://stacks.math.columbia.edu/tag/01UZ)
-/

public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R] {X Z : Scheme.{u}} [X.Over (Spec (.of R))]
  [Z.Over (Spec (.of R))] (i : Z ⟶ X) [i.IsOver (Spec (.of R))] [IsClosedImmersion i]

/-- For a closed immersion `i : Z ⟶ X` over `Spec R` and an affine open `V` of `X`, the cotangent
map `cotangentMap R i` is surjective on the sections over `i⁻¹ V`: there it is
`KaehlerDifferential.mapBaseChange` for the surjection `Γ(X, V) → Γ(Z, i⁻¹ V)`. -/
theorem surjective_cotangentMap_app_preimage (V : X.affineOpens) :
    Function.Surjective ((cotangentMap R i).app (i ⁻¹ᵁ V.val)) := by
  let U : Z.affineOpens := ⟨i ⁻¹ᵁ V.val, V.property.preimage i⟩
  let : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  let : Algebra R Γ(Z, U) := ((Z.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let : Algebra Γ(X, V) Γ(Z, U) := (i.appLE V.val U.val le_rfl).hom.toAlgebra
  have : IsScalarTower R Γ(X, V) Γ(Z, U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R i V.val U.val le_rfl
  have hs : Function.Surjective (algebraMap Γ(X, V) Γ(Z, U)) := by
    rw [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE]
    exact i.app_surjective V.val V.property
  intro y
  obtain ⟨ω, hω⟩ := (KaehlerDifferential.mapBaseChange_surjective R Γ(X, V) Γ(Z, U) hs)
    ((relativeDifferentialsSectionsEquiv R Z U).symm y)
  refine ⟨pullbackRelativeDifferentialsSectionsEquiv R i V U le_rfl ω, ?_⟩
  rw [cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R i V U le_rfl ω, hω,
    LinearEquiv.apply_symm_apply]

/-- **The cotangent map of a closed immersion is surjective** (Stacks, Lemma 29.33.15 (01UZ)): for
a closed immersion `i : Z ⟶ X` over `Spec R`, `cotangentMap R i : i^* Ω_{X/R} ⟶ Ω_{Z/R}` is an
epimorphism of `𝒪_Z`-modules. -/
theorem epi_cotangentMap_of_isClosedImmersion : Epi (cotangentMap R i) := by
  exact Scheme.Modules.Hom.epi_of_surjective_app_of_isBasis _
    (i.isBasis_range_preimage_affineOpens_of_isInducing i.isEmbedding.isInducing)
    (surjective_cotangentMap_app_preimage R i)

omit [IsClosedImmersion i] in
/-- **The cotangent map of an immersion is surjective**: for an immersion `i : Z ⟶ X` over `Spec R`,
`cotangentMap R i : i^* Ω_{X/R} ⟶ Ω_{Z/R}` is an epimorphism of `𝒪_Z`-modules. -/
theorem epi_cotangentMap_of_isImmersion [IsImmersion i] : Epi (cotangentMap R i) := by
  have : i.liftCoborder.IsOver (Spec (.of R)) :=
    ⟨by rw [← Scheme.Opens.ι_comp_over, i.liftCoborder_ι_assoc, comp_over]⟩
  have : (i.liftCoborder ≫ i.coborderRange.ι).IsOver (Spec (.of R)) := by
    rw [i.liftCoborder_ι]
    infer_instance
  have := epi_cotangentMap_of_isClosedImmersion R i.liftCoborder
  have : (Scheme.Modules.pullback i.liftCoborder).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction _).isLeftAdjoint
  rw [← cotangentMap_congr R i.liftCoborder_ι.symm, cotangentMap_comp]
  infer_instance

end AlgebraicGeometry

end TauCeti

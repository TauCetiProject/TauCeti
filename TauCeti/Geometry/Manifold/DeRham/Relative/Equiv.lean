/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Relative.SingularCohomology
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
import TauCeti.Geometry.Manifold.Metrizable

/-!
# The relative de Rham theorem

Let `W` be an open subset of a Hausdorff `σ`-compact smooth manifold `M` modelled on a
finite-dimensional real model with corners. **The relative de Rham theorem** says that the relative
de Rham homomorphism `TauCeti.relativeDeRhamHom I W n : H^n(M, W) → Hⁿ(M, W; ℝ)`, relative
integration of relative de Rham classes over smooth singular simplices, is bijective in every
degree (`TauCeti.bijective_relativeDeRhamHom`). This gives the **relative de Rham isomorphism**
`TauCeti.relativeDeRhamEquiv I W n : H^n(M, W) ≃ₗ[ℝ] Hⁿ(M, W; ℝ)`. It is compatible with the maps
to absolute cohomology and with the connecting maps of the two long exact sequences of the pair,
sign included (`TauCeti.singularCohomologyπ_relativeDeRhamHom`, `TauCeti.relativeDeRhamHom_δ`).

The relative de Rham complex of `(M, W)` is the mapping cocone of the restriction of forms from `M`
to `W`, and the relative integral lands in the mapping cocone of the restriction of real smooth
singular cochains. Relative integration is the map of mapping cocones induced by integration on `M`
and on `W`, which are quasi-isomorphisms by the absolute de Rham theorem on `M` and on the manifold
`W` (`TauCeti.quasiIso_deRhamIntegration`); an open subset of `M` is again Hausdorff and
`σ`-compact. A map of mapping cones induced by a commutative square of quasi-isomorphisms is a
quasi-isomorphism (`CochainComplex.mappingCone.quasiIso_map`), the five lemma for the two long
exact sequences. Hence relative integration is a quasi-isomorphism
(`TauCeti.quasiIso_relativeDeRhamIntegration`), and the relative smoothing theorem identifies the
cohomology of its target with relative singular cohomology.

## Main results

* `TauCeti.quasiIso_relativeDeRhamIntegration`: relative integration is a quasi-isomorphism.
* `TauCeti.relativeDeRhamCohomology.bijective_integration`: relative integration is a bijection
  from relative de Rham cohomology onto smooth relative singular cohomology.
* `TauCeti.bijective_relativeDeRhamHom`: the relative de Rham theorem.
* `TauCeti.relativeDeRhamEquiv`: the relative de Rham isomorphism `H^n(M, W) ≃ₗ[ℝ] Hⁿ(M, W; ℝ)`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Chapter I, §6 (the relative de Rham complex of a map and its long exact
  sequence).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 18.14 (the de Rham theorem).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex TopologicalSpace
open scoped ContDiff

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] (W : Opens M)

/-- **Relative integration is a quasi-isomorphism** from the relative de Rham complex of `(M, W)`
to the mapping cocone of the restriction of real smooth singular cochains from `M` to `W`. -/
instance quasiIso_relativeDeRhamIntegration : QuasiIso (relativeDeRhamIntegration I W) := by
  have := Manifold.sigmaCompactSpace_opens I W
  rw [relativeDeRhamIntegration_def, CochainComplex.mappingCocone.map_def]
  -- Both mapping cocones are, by Mathlib's definition of `CochainComplex.mappingCocone`, the
  -- mapping cones shifted by `-1`; the map of cones is a quasi-isomorphism by the five lemma.
  exact (CochainComplex.quasiIso_shift_iff _ _).2 inferInstance

namespace relativeDeRhamCohomology

/-- **The relative de Rham theorem for smooth singular cochains**: relative integration is a
bijection from the relative de Rham cohomology `H^n(M, W)` onto the smooth relative singular
cohomology of `(M, W)`. -/
theorem bijective_integration (n : ℕ) : Function.Bijective (integration I W n) := by
  have : IsIso (ModuleCat.ofHom (integration I W n)) := by
    rw [ofHom_integration]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end relativeDeRhamCohomology

/-- **The relative de Rham theorem**: for an open subset `W` of a Hausdorff `σ`-compact smooth
manifold `M` modelled on a finite-dimensional real model with corners, the relative de Rham
homomorphism `H^n(M, W) → Hⁿ(M, W; ℝ)` is bijective in every degree. Boundary and corners are
allowed. -/
theorem bijective_relativeDeRhamHom (n : ℕ) : Function.Bijective (relativeDeRhamHom I W n) := by
  have h : ⇑(relativeDeRhamHom I W n) =
      (smoothSingularRelativeCohomologyIso I (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) W n).inv ∘
        relativeDeRhamCohomology.integration I W n :=
    funext (relativeDeRhamHom_apply I W n)
  rw [h]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    (relativeDeRhamCohomology.bijective_integration I W n)

/-- **The relative de Rham isomorphism** `H^n(M, W) ≃ₗ[ℝ] Hⁿ(M, W; ℝ)` of an open subset `W` of a
Hausdorff `σ`-compact smooth manifold `M` modelled on a finite-dimensional real model with corners:
the relative de Rham homomorphism `TauCeti.relativeDeRhamHom`, which is bijective by the relative
de Rham theorem `TauCeti.bijective_relativeDeRhamHom`. -/
def relativeDeRhamEquiv (n : ℕ) :
    relativeDeRhamCohomology I W n ≃ₗ[ℝ]
      (TopPair.ofSubset (W : Set (TopCat.of M))).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) n :=
  LinearEquiv.ofBijective (relativeDeRhamHom I W n) (bijective_relativeDeRhamHom I W n)

/-- The relative de Rham isomorphism is the relative de Rham homomorphism. -/
@[simp]
theorem relativeDeRhamEquiv_apply (n : ℕ) (x : relativeDeRhamCohomology I W n) :
    relativeDeRhamEquiv I W n x = relativeDeRhamHom I W n x :=
  (rfl)

/-- The relative de Rham isomorphism, as a linear map, is the relative de Rham homomorphism. -/
@[simp]
theorem coe_relativeDeRhamEquiv (n : ℕ) :
    (relativeDeRhamEquiv I W n : relativeDeRhamCohomology I W n →ₗ[ℝ] _) =
      relativeDeRhamHom I W n :=
  (rfl)

/-- The relative de Rham homomorphism inverts the inverse of the relative de Rham isomorphism. -/
@[simp]
theorem relativeDeRhamHom_relativeDeRhamEquiv_symm_apply (n : ℕ)
    (c : (TopPair.ofSubset (W : Set (TopCat.of M))).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
      (ModuleCat.of ℝ ℝ) n) :
    relativeDeRhamHom I W n ((relativeDeRhamEquiv I W n).symm c) = c :=
  (relativeDeRhamEquiv I W n).apply_symm_apply c

/-- The inverse of the relative de Rham isomorphism inverts the relative de Rham homomorphism. -/
@[simp]
theorem relativeDeRhamEquiv_symm_relativeDeRhamHom_apply (n : ℕ)
    (x : relativeDeRhamCohomology I W n) :
    (relativeDeRhamEquiv I W n).symm (relativeDeRhamHom I W n x) = x :=
  (relativeDeRhamEquiv I W n).symm_apply_apply x

end TauCeti

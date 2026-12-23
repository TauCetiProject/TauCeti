/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Naturality

/-!
# Cellular cochains with values in a local system are functorial in the local system

Let `C` be a relative CW complex with skeleta `Xⁿ`, and let `η : L ⟶ K` be a morphism of local
coefficient systems on `C`. The restrictions of `η` to the skeleta (`TauCeti.skeletonSystemMap`)
induce maps

`Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, Xⁿ⁻¹; K)`

of cellular cochain groups, which commute with the cellular coboundaries and so form a cochain map
`TauCeti.directCellularCochainComplexCoefficientMap` between the cellular cochain complexes with
values in `L` and in `K`, functorially in `η`. It is the cohomological counterpart of
`TauCeti.twistedCellularChainComplexCoefficientMap`.

For the local system `H⁰(F; M)` of a Serre fibration over a CW complex, these maps are the action of
the maps of fibres, and of the changes of coefficients, on the row `E₂^{s,0} ≅ H^s(B; H⁰(F; M))` of
the second page of its cohomological Serre spectral sequence.

## Main definitions

* `TauCeti.directCellularCochainGroupCoefficientMap`: the map of cellular cochain groups induced by
  a morphism of local coefficient systems.
* `TauCeti.directCellularCochainComplexCoefficientMap`: the cochain map they form.

## Main results

* `TauCeti.directCellularCoboundary_naturality_coefficient`: the cellular coboundaries commute with
  the maps induced by `η`.
* `TauCeti.directCellularCochainComplexCoefficientMap_id`,
  `TauCeti.directCellularCochainComplexCoefficientMap_comp`: functoriality in `η`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1 (cellular cohomology, Theorem 3.5) and
  Section 3.H.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {R : Type u} [Ring R] {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] {L K J : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C)}

/-- The map of cellular cochain groups `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, Xⁿ⁻¹; K)` induced by a morphism
`η : L ⟶ K` of local coefficient systems on `C`. -/
def directCellularCochainGroupCoefficientMap (η : L ⟶ K) (n : ℕ) :
    directCellularCochainGroup C L n ⟶ directCellularCochainGroup C K n :=
  (skeletonPair C n).directCohomologyCoefficientMap (skeletonSystemMap C η (n + 1)) n

/-- The map of cellular cochain groups induced by `η` is the change of coefficients along the
restriction of `η` to the `n`-skeleton. -/
lemma directCellularCochainGroupCoefficientMap_def (η : L ⟶ K) (n : ℕ) :
    directCellularCochainGroupCoefficientMap C η n =
      (skeletonPair C n).directCohomologyCoefficientMap (skeletonSystemMap C η (n + 1)) n :=
  (rfl)

/-- The cellular coboundary with values in a local system commutes with the maps induced by a
morphism of local coefficient systems. -/
@[reassoc]
lemma directCellularCoboundary_naturality_coefficient (η : L ⟶ K) (n : ℕ) :
    directCellularCoboundary C L n ≫ directCellularCochainGroupCoefficientMap C η (n + 1) =
      directCellularCochainGroupCoefficientMap C η n ≫ directCellularCoboundary C K n := by
  have hδ := (skeletonTriple C n).directCohomologyδ_naturality_coefficient
    (skeletonSystem C L (n + 1 + 1)) (skeletonSystemMap C η (n + 1 + 1)) n (n + 1) rfl
  have hiso : (skeletonPairSubspaceSystemIso C L (n + 1)).inv ≫
      (LocalCoefficientSystem.pullback (skeletonPair C (n + 1)).map.hom).map
        (skeletonSystemMap C η (n + 1 + 1)) =
      skeletonSystemMap C η (n + 1) ≫ (skeletonPairSubspaceSystemIso C K (n + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      skeletonPairSubspaceSystemIso_hom_naturality]
  have hcoeff := congrArg (fun φ ↦ (skeletonPair C n).directCohomologyCoefficientMap φ n) hiso
  rw [directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ,
    directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ,
    directCellularCochainGroupCoefficientMap_def, directCellularCochainGroupCoefficientMap_def]
  -- The pairs of the triple `skeletonTriple C n` are the skeletal pairs only up to unfolding the
  -- pair constructors, so the composites are matched by terms rather than by rewriting.
  calc _ = _ := Category.assoc _ _ _
    _ = _ := congrArg (_ ≫ ·) hδ
    _ = _ := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ _)
      ((((skeletonPair C n).directCohomologyCoefficientMap_comp _ _ n).symm.trans hcoeff).trans
        ((skeletonPair C n).directCohomologyCoefficientMap_comp _ _ n))
    _ = _ := Category.assoc _ _ _

/-- The map of cellular cochain complexes with values in local systems induced by a morphism
`η : L ⟶ K` of local coefficient systems on `C`: in degree `n` it is the map
`Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, Xⁿ⁻¹; K)` induced by `η`
(`TauCeti.directCellularCochainGroupCoefficientMap`). -/
def directCellularCochainComplexCoefficientMap (η : L ⟶ K) :
    directCellularCochainComplex C L ⟶ directCellularCochainComplex C K where
  f n := eqToHom (directCellularCochainComplex_X C L n) ≫
    directCellularCochainGroupCoefficientMap C η n ≫
      eqToHom (directCellularCochainComplex_X C K n).symm
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [directCellularCochainComplex_d, directCellularCochainComplex_d]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [directCellularCoboundary_naturality_coefficient_assoc]

/-- In degree `n`, the map of cellular cochain complexes induced by `η` is the map of cellular
cochain groups `TauCeti.directCellularCochainGroupCoefficientMap`, transported across
`TauCeti.directCellularCochainComplex_X`. -/
@[simp]
lemma directCellularCochainComplexCoefficientMap_f (η : L ⟶ K) (n : ℕ) :
    (directCellularCochainComplexCoefficientMap C η).f n =
      eqToHom (directCellularCochainComplex_X C L n) ≫
        directCellularCochainGroupCoefficientMap C η n ≫
          eqToHom (directCellularCochainComplex_X C K n).symm :=
  (rfl)

variable (L) in
/-- The identity of a local coefficient system induces the identity of the cellular cochain
groups. -/
@[simp]
lemma directCellularCochainGroupCoefficientMap_id (n : ℕ) :
    directCellularCochainGroupCoefficientMap C (𝟙 L) n = 𝟙 _ :=
  (congrArg (fun φ ↦ (skeletonPair C n).directCohomologyCoefficientMap φ n)
    (CategoryTheory.Functor.map_id _ _)).trans
      ((skeletonPair C n).directCohomologyCoefficientMap_id _ n)

/-- The maps of cellular cochain groups respect composition of morphisms of local coefficient
systems. -/
@[simp, reassoc]
lemma directCellularCochainGroupCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) (n : ℕ) :
    directCellularCochainGroupCoefficientMap C (η ≫ θ) n =
      directCellularCochainGroupCoefficientMap C η n ≫
        directCellularCochainGroupCoefficientMap C θ n :=
  (congrArg (fun φ ↦ (skeletonPair C n).directCohomologyCoefficientMap φ n)
    (CategoryTheory.Functor.map_comp _ _ _)).trans
      ((skeletonPair C n).directCohomologyCoefficientMap_comp _ _ n)

variable (L) in
/-- The identity of a local coefficient system induces the identity of the cellular cochain
complex. -/
@[simp]
lemma directCellularCochainComplexCoefficientMap_id :
    directCellularCochainComplexCoefficientMap C (𝟙 L) = 𝟙 _ := by
  ext n : 1
  simp

/-- The maps of cellular cochain complexes respect composition of morphisms of local coefficient
systems. -/
@[simp, reassoc]
lemma directCellularCochainComplexCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) :
    directCellularCochainComplexCoefficientMap C (η ≫ θ) =
      directCellularCochainComplexCoefficientMap C η ≫
        directCellularCochainComplexCoefficientMap C θ := by
  ext n : 1
  simp

end TauCeti

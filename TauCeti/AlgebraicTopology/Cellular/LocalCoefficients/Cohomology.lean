/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains

/-!
# Cellular cochains with values in a local system and the skeleta relative to the base

Let `C ⊆ X` be a relative CW complex with skeleta `Xⁿ` and base `X⁻¹`, and let `L` be a local
coefficient system on `C`. The cellular cochain complex `TauCeti.directCellularCochainComplex C L`
has the groups `Hⁿ(Xⁿ, Xⁿ⁻¹; L)`, and its coboundary is the connecting morphism of the triple
`(Xⁿ⁺¹, Xⁿ, Xⁿ⁻¹)`. This file rewrites the coboundary through the triples `(Xⁿ⁺¹, Xⁿ, X⁻¹)`,
whose middle pairs `(Xⁿ, X⁻¹)` are the skeleta relative to the base, dually to the first part of
`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology` for the cellular chains.

* The cellular coboundary factors as the map `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`
  (`TauCeti.directCellularOpcyclesπ`) followed by the connecting morphism
  `Hⁿ(Xⁿ, X⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`
  (`TauCeti.directSkeletonBaseTripleδ`):
  `TauCeti.directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ`.
* The sequence of that triple is exact at `Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)`, through the connecting morphism and
  `TauCeti.directCellularOpcyclesπ` (`TauCeti.skeletonBaseTriple_directCohomology_exact_outer`), and
  at `Hⁿ(Xⁿ, X⁻¹; L)`, through the restriction `Hⁿ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`
  (`TauCeti.directCohomologySkeletonBasePairRestrict`) and the connecting morphism
  (`TauCeti.skeletonBaseTriple_directCohomology_exact_inner`).

These are the two exactness statements from which the cellular cohomology is computed once the
relative cohomology of consecutive skeleta is known to vanish outside the degree of their cells,
`Hᵏ(Xⁿ, Xⁿ⁻¹; K) = 0` for `k ≠ n`, the cohomological counterpart of
`TauCeti.isZero_twistedHomology_skeletonPair_of_ne`. Granting that vanishing,
`TauCeti.directCellularOpcyclesπ` is an epimorphism and the restriction is a monomorphism, so the
cokernel of the coboundary into degree `n` is `Hⁿ(Xⁿ, X⁻¹; L)` and the cellular cohomology in
degree `n` is `Hⁿ(Xⁿ⁺¹, X⁻¹; L)`, as for cellular homology
(`TauCeti.twistedCellularHomologyIso`). Neither the vanishing nor that computation is made here.
Everything in this file holds for every relative CW complex and every local system.

The base `X⁻¹` is `skeletonLT C 0`, as in `TauCeti.skeletonBasePair`. In degree `0` the pairs
`(X⁰, X⁻¹)` of `TauCeti.skeletonBasePair` and `TauCeti.skeletonPair` coincide, and
`TauCeti.directCellularOpcyclesπ` is the identity there.

## Main definitions

* `TauCeti.directCellularOpcyclesπ`: `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`.
* `TauCeti.directSkeletonBaseTripleδ`: the connecting morphism
  `Hⁿ(Xⁿ, X⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)`.
* `TauCeti.directCohomologySkeletonBasePairRestrict`: `Hᵏ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)`.

## Main results

* `TauCeti.directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ`:
  the cellular coboundary factors through `Hⁿ(Xⁿ, X⁻¹; L)`.
* `TauCeti.skeletonBaseTriple_directCohomology_exact_outer`,
  `TauCeti.skeletonBaseTriple_directCohomology_exact_inner`: the two exactness statements.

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
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-! ### The maps of the triples `(Xⁿ⁺¹, Xⁿ, X⁻¹)` -/

/-- The map `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)` induced by the identity of `Xⁿ`, the cohomological
counterpart of `TauCeti.twistedCellularCyclesι`. For `n = 0` the two pairs are `(X⁰, X⁻¹)` and the
map is the identity. -/
def directCellularOpcyclesπ : (n : ℕ) →
    (directCellularCochainGroup C L n ⟶
      (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) n)
  | 0 => 𝟙 _
  | n + 1 => (skeletonBaseTriple C n).directCohomologyTotalToOuter
      (skeletonSystem C L (n + 1 + 1)) (n + 1)

/-- In degree `0`, `TauCeti.directCellularOpcyclesπ` is the identity. -/
@[simp]
lemma directCellularOpcyclesπ_zero : directCellularOpcyclesπ C L 0 = 𝟙 _ := (rfl)

/-- In degree `n + 1`, `TauCeti.directCellularOpcyclesπ` is the map from the outer pair to the total
pair of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`. -/
lemma directCellularOpcyclesπ_succ (n : ℕ) :
    directCellularOpcyclesπ C L (n + 1) = (skeletonBaseTriple C n).directCohomologyTotalToOuter
      (skeletonSystem C L (n + 1 + 1)) (n + 1) :=
  (rfl)

/-- The connecting morphism `Hⁿ(Xⁿ, X⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`,
after the coefficient identification `TauCeti.skeletonPairSubspaceSystemIso`. -/
def directSkeletonBaseTripleδ (n : ℕ) :
    (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) n ⟶
      directCellularCochainGroup C L (n + 1) :=
  (skeletonBasePair C n).directCohomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C L (n + 1)).inv n ≫
    (skeletonBaseTriple C n).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1)

/-- `TauCeti.directSkeletonBaseTripleδ` is the coefficient identification followed by the
connecting morphism of the triple. -/
lemma directSkeletonBaseTripleδ_def (n : ℕ) :
    directSkeletonBaseTripleδ C L n =
      (skeletonBasePair C n).directCohomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).inv n ≫
        (skeletonBaseTriple C n).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1) :=
  (rfl)

/-- The restriction `Hᵏ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` along the inclusion of pairs, followed by
the coefficient identification `TauCeti.skeletonPairSubspaceSystemIso`. -/
def directCohomologySkeletonBasePairRestrict (n k : ℕ) :
    (skeletonBasePair C (n + 1)).directCohomology (skeletonSystem C L (n + 1 + 1)) k ⟶
      (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) k :=
  TopPair.directCohomologyMap (TopTriple.innerToTotal.app (skeletonBaseTriple C n))
      (skeletonSystem C L (n + 1 + 1)) k ≫
    (skeletonBasePair C n).directCohomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C L (n + 1)).hom k

/-- `TauCeti.directCohomologySkeletonBasePairRestrict` is the restriction along the inclusion of
pairs followed by the coefficient identification. -/
lemma directCohomologySkeletonBasePairRestrict_def (n k : ℕ) :
    directCohomologySkeletonBasePairRestrict C L n k =
      TopPair.directCohomologyMap (TopTriple.innerToTotal.app (skeletonBaseTriple C n))
          (skeletonSystem C L (n + 1 + 1)) k ≫
        (skeletonBasePair C n).directCohomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).hom k :=
  (rfl)

/-- The restriction `Hⁿ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)` followed by the connecting morphism of the
triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)` is zero. -/
@[reassoc (attr := simp)]
lemma directCohomologySkeletonBasePairRestrict_comp_directSkeletonBaseTripleδ (n : ℕ) :
    directCohomologySkeletonBasePairRestrict C L n n ≫ directSkeletonBaseTripleδ C L n = 0 := by
  rw [directCohomologySkeletonBasePairRestrict, directSkeletonBaseTripleδ]
  refine (Category.assoc _ _ _).trans ?_
  -- The coefficient maps live on `skeletonBasePair C n`, which is the inner pair of the triple
  -- only up to unfolding the pair constructors; `erw` cancels them.
  erw [TopPair.directCohomologyCoefficientMap_hom_inv_id_assoc (skeletonBasePair C n)
    (skeletonPairSubspaceSystemIso C L (n + 1)) n]
  exact (skeletonBaseTriple C n).directCohomologyMap_innerToTotal_comp_directCohomologyδ _ n (n + 1)

/-- The connecting morphism of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)` followed by the map
`Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, X⁻¹; L)` is zero. -/
@[reassoc (attr := simp)]
lemma directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ (n : ℕ) :
    directSkeletonBaseTripleδ C L n ≫ directCellularOpcyclesπ C L (n + 1) = 0 := by
  rw [directSkeletonBaseTripleδ, directCellularOpcyclesπ_succ]
  refine (Category.assoc _ _ _).trans ?_
  -- `directCohomologyδ_comp_directCohomologyTotalToOuter` is stated for the triple's own pairs;
  -- `erw` matches them.
  erw [(skeletonBaseTriple C n).directCohomologyδ_comp_directCohomologyTotalToOuter _ n (n + 1),
    comp_zero]

/-- `TauCeti.directCellularOpcyclesπ` followed by the map `Hⁿ(Xⁿ, X⁻¹; L) ⟶ Hⁿ(Xⁿ; L)` is the map
`Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ; L)`. -/
@[reassoc (attr := simp)]
lemma directCellularOpcyclesπ_comp_directCohomologyπ (n : ℕ) :
    directCellularOpcyclesπ C L n ≫
        (skeletonBasePair C n).directCohomologyπ (skeletonSystem C L (n + 1)) n =
      (skeletonPair C n).directCohomologyπ (skeletonSystem C L (n + 1)) n := by
  cases n with
  | zero => exact Category.id_comp _
  | succ n =>
    exact (skeletonBaseTriple C n).directCohomologyTotalToOuter_comp_directCohomologyπ _ (n + 1)

/-- **The cellular coboundary factors through the base pair**: it is the map
`Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)` followed by the connecting morphism
`Hⁿ(Xⁿ, X⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`. -/
lemma directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ
    (n : ℕ) :
    directCellularCoboundary C L n =
      directCellularOpcyclesπ C L n ≫ directSkeletonBaseTripleδ C L n := by
  rw [directCellularCoboundary_def, directSkeletonBaseTripleδ,
    (skeletonBaseTriple C n).directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ _ n
      (n + 1) rfl]
  -- Both sides end with the connecting morphism of the pair `(Xⁿ⁺¹, Xⁿ)`. The inner pair of the
  -- triple is `skeletonBasePair C n` only after unfolding the pair constructors, so the naturality
  -- square is applied with `erw`.
  rw [← directCellularOpcyclesπ_comp_directCohomologyπ]
  simp only [Category.assoc]
  erw [TopPair.directCohomologyπ_naturality_coefficient_assoc]

/-- Exactness at `Hⁿ(Xⁿ, X⁻¹; L)` in the sequence of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`: the classes of
`Hⁿ(Xⁿ, X⁻¹; L)` killed by the connecting morphism are the restrictions from `Hⁿ(Xⁿ⁺¹, X⁻¹; L)`. -/
lemma skeletonBaseTriple_directCohomology_exact_inner (n : ℕ) :
    (ShortComplex.mk _ _
      (directCohomologySkeletonBasePairRestrict_comp_directSkeletonBaseTripleδ C L n)).Exact := by
  let φ : ShortComplex.mk _ _
      ((skeletonBaseTriple C n).directCohomologyMap_innerToTotal_comp_directCohomologyδ
        (skeletonSystem C L (n + 1 + 1)) n (n + 1) rfl) ⟶
      ShortComplex.mk _ _
        (directCohomologySkeletonBasePairRestrict_comp_directSkeletonBaseTripleδ C L n) :=
    { τ₁ := 𝟙 _
      τ₂ := (skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n
      τ₃ := 𝟙 _
      comm₁₂ := (Category.id_comp _).trans (directCohomologySkeletonBasePairRestrict_def C L n n)
      comm₂₃ := by
        dsimp only
        unfold directSkeletonBaseTripleδ
        exact (TopPair.directCohomologyCoefficientMap_hom_inv_id_assoc
          (skeletonBasePair C n) (skeletonPairSubspaceSystemIso C L (n + 1)) n _).trans
            (Category.comp_id _).symm }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ.τ₂ := @TopPair.isIso_directCohomologyCoefficientMap _ _
    (skeletonBasePair C n) _ _ (skeletonPairSubspaceSystemIso C L (n + 1)).hom (Iso.isIso_hom _) n
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    ((skeletonBaseTriple C n).directCohomology_exact_inner _ n (n + 1) rfl)

/-- The cellular coboundary out of degree `n` followed by the map
`Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, X⁻¹; L)` is zero. -/
@[reassoc (attr := simp)]
lemma directCellularCoboundary_comp_directCellularOpcyclesπ (n : ℕ) :
    directCellularCoboundary C L n ≫ directCellularOpcyclesπ C L (n + 1) = 0 := by
  rw [directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ,
    Category.assoc, directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ, comp_zero]

/-- Exactness at `Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` in the sequence of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`: the cellular
cochains of degree `n + 1` vanishing in `Hⁿ⁺¹(Xⁿ⁺¹, X⁻¹; L)` are the images of the connecting
morphism. -/
lemma skeletonBaseTriple_directCohomology_exact_outer (n : ℕ) :
    (ShortComplex.mk _ _ (directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ C L n)).Exact := by
  let φ : ShortComplex.mk _ _
      ((skeletonBaseTriple C n).directCohomologyδ_comp_directCohomologyTotalToOuter
        (skeletonSystem C L (n + 1 + 1)) n (n + 1) rfl) ⟶
      ShortComplex.mk _ _ (directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ C L n) :=
    { τ₁ := (skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        dsimp only
        unfold directSkeletonBaseTripleδ
        exact (TopPair.directCohomologyCoefficientMap_hom_inv_id_assoc
          (skeletonBasePair C n) (skeletonPairSubspaceSystemIso C L (n + 1)) n _).trans
            (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  have : Epi φ.τ₁ := @IsIso.epi_of_iso _ _ _ _ _
    (@TopPair.isIso_directCohomologyCoefficientMap _ _ (skeletonBasePair C n) _ _
      (skeletonPairSubspaceSystemIso C L (n + 1)).hom (Iso.isIso_hom _) n)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    ((skeletonBaseTriple C n).directCohomology_exact_outer _ n (n + 1) rfl)

end TauCeti

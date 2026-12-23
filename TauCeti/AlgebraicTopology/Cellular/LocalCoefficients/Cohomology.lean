/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Basic
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains

/-!
# The cohomology of the cellular cochain complex with values in a local system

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

Everything up to here holds for every relative CW complex and every local system. The cellular
cohomology is then computed from these two exactness statements and the vanishing of the relative
cohomology of consecutive skeleta outside the degree of their cells, `Hᵏ(Xⁿ, Xⁿ⁻¹; K) = 0` for
`k ≠ n` (`TauCeti.isZero_directCohomology_skeletonPair_of_ne`), the cohomological counterpart of
`TauCeti.isZero_twistedHomology_skeletonPair_of_ne`. That vanishing is proved over a commutative
ring, with the space, the ring and the fibres of the local system in one universe, and so is the
computation, as for cellular homology in
`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology`.

* `Hᵏ(Xⁿ, X⁻¹; K) = 0` for `n < k`
  (`TauCeti.isZero_directCohomology_skeletonBasePair_of_lt`).
* Hence `TauCeti.directCellularOpcyclesπ` is an epimorphism, and so a cokernel of the coboundary
  into degree `n`: the cellular opcycles are `Hⁿ(Xⁿ, X⁻¹; L)`
  (`TauCeti.directCellularOpcyclesIso`).
* The restriction `Hᵏ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` is a monomorphism for `k ≠ n + 1`
  (`TauCeti.mono_directCohomologySkeletonBasePairRestrict`), and so a kernel of the connecting
  morphism for `k = n`: the cellular cohomology in degree `n` is `Hⁿ(Xⁿ⁺¹, X⁻¹; L)`
  (`TauCeti.directCellularCohomologyIso`).
* The restriction is an isomorphism for `k < n`
  (`TauCeti.isIso_directCohomologySkeletonBasePairRestrict`), the stable range in which the
  cohomology of the skeleta relative to the base no longer changes.

With values in the local system of fibre cohomology of a fibration over a CW complex, this is the
cellular side of the identification of the second page `E₂^{p,q} = H^p(B; H^q(F; M))` of the
cohomological Serre spectral sequence. The comparison of `Hⁿ(Xⁿ⁺¹, X⁻¹; L)` with the cohomology
of the whole complex relative to its base, through the Milnor sequence of the skeleta, is
`TauCeti.directCellularSingularCohomologyIso` in
`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.SingularCohomology`.

The base `X⁻¹` is `skeletonLT C 0`, as in `TauCeti.skeletonBasePair`. In degree `0` the pairs
`(X⁰, X⁻¹)` of `TauCeti.skeletonBasePair` and `TauCeti.skeletonPair` coincide, and
`TauCeti.directCellularOpcyclesπ` is the identity there.

## Main definitions

* `TauCeti.directCellularOpcyclesπ`: `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`.
* `TauCeti.directSkeletonBaseTripleδ`: the connecting morphism
  `Hⁿ(Xⁿ, X⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)`.
* `TauCeti.directCohomologySkeletonBasePairRestrict`: `Hᵏ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)`.
* `TauCeti.directCellularOpcyclesIso`: the cellular opcycles in degree `n` are `Hⁿ(Xⁿ, X⁻¹; L)`.
* `TauCeti.directCellularCohomologyIso`: the cellular cohomology in degree `n` is
  `Hⁿ(Xⁿ⁺¹, X⁻¹; L)`.

## Main results

* `TauCeti.directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ`:
  the cellular coboundary factors through `Hⁿ(Xⁿ, X⁻¹; L)`.
* `TauCeti.skeletonBaseTriple_directCohomology_exact_outer`,
  `TauCeti.skeletonBaseTriple_directCohomology_exact_inner`: the two exactness statements.
* `TauCeti.isZero_directCohomology_skeletonBasePair_of_lt`: `Hᵏ(Xⁿ, X⁻¹; K) = 0` for `n < k`.
* `TauCeti.isIso_directCohomologySkeletonBasePairRestrict`: the restriction
  `Hᵏ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` is an isomorphism for `k < n`.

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

/-- The coefficient identification `TauCeti.skeletonPairSubspaceSystemIso` followed by
`TauCeti.directSkeletonBaseTripleδ` is the connecting morphism of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`. -/
@[reassoc (attr := simp)]
lemma directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ (n : ℕ) :
    (skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n ≫ directSkeletonBaseTripleδ C L n =
      (skeletonBaseTriple C n).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1) :=
  TopPair.directCohomologyCoefficientMap_hom_inv_id_assoc (skeletonBasePair C n)
    (skeletonPairSubspaceSystemIso C L (n + 1)) n _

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
  rw [directCohomologySkeletonBasePairRestrict]
  -- The restriction ends in the triple's inner pair, which is `skeletonBasePair C n` only up to
  -- unfolding the pair constructors, so the cancellation is applied as a term rather than by `rw`.
  refine (Category.assoc _ _ _).trans ((_ ≫=
    directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ C L n).trans ?_)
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
      (directCohomologySkeletonBasePairRestrict_comp_directSkeletonBaseTripleδ C L n)).Exact :=
  ShortComplex.exact_of_iso
    (S₁ := ShortComplex.mk _ _
      ((skeletonBaseTriple C n).directCohomologyMap_innerToTotal_comp_directCohomologyδ
        (skeletonSystem C L (n + 1 + 1)) n (n + 1) rfl))
    -- `(· :)` elaborates the coefficient isomorphism on its own: against the expected type, the
    -- cohomology of the triple's inner pair, instance search does not find its `IsIso` instance.
    (ShortComplex.isoMk (Iso.refl _) (asIso ((skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n) :) (Iso.refl _)
      ((Category.id_comp _).trans (directCohomologySkeletonBasePairRestrict_def C L n n))
      ((directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ C L n).trans
        (Category.comp_id _).symm))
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
    (ShortComplex.mk _ _ (directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ C L n)).Exact :=
  ShortComplex.exact_of_iso
    (S₁ := ShortComplex.mk _ _
      ((skeletonBaseTriple C n).directCohomologyδ_comp_directCohomologyTotalToOuter
        (skeletonSystem C L (n + 1 + 1)) n (n + 1) rfl))
    (ShortComplex.isoMk (asIso ((skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n)) (Iso.refl _) (Iso.refl _)
      ((directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ C L n).trans
        (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    ((skeletonBaseTriple C n).directCohomology_exact_outer _ n (n + 1) rfl)

end TauCeti

/-! ### The cohomology of the cellular cochain complex

The relative cohomology of consecutive skeleta with values in a local system vanishes outside the
degree of their cells (`TauCeti.isZero_directCohomology_skeletonPair_of_ne`), over a commutative
ring with the space, the ring and the fibres in one universe. In that generality the sequences of
the triples `(Xⁿ⁺¹, Xⁿ, X⁻¹)` compute the cohomology of the cellular cochain complex. -/

namespace TauCeti

variable {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of C))

/-! #### Vanishing and the stable range -/

/-- **The cohomology of a skeleton relative to the base vanishes above its dimension**:
`Hᵏ(Xⁿ, X⁻¹; K) = 0` for `n < k` and every local coefficient system `K` on `Xⁿ`. -/
theorem isZero_directCohomology_skeletonBasePair_of_lt {n k : ℕ} (hk : n < k)
    (K : LocalCoefficientSystem.{u, u, u} R (skeletonBasePair C n).fst) :
    IsZero ((skeletonBasePair C n).directCohomology K k) := by
  induction n with
  | zero => exact isZero_directCohomology_skeletonPair_of_ne C hk.ne' K
  | succ n ih =>
    exact ((skeletonBaseTriple C n).directCohomology_exact_total K k).isZero_X₂
      ((isZero_directCohomology_skeletonPair_of_ne C (by lia) K).eq_of_src _ _)
      ((ih (by lia) _).eq_of_tgt _ _)

/-- The map `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)` is an epimorphism: its cokernel embeds in
`Hⁿ(Xⁿ⁻¹, X⁻¹; L) = 0`. -/
instance epi_directCellularOpcyclesπ (n : ℕ) : Epi (directCellularOpcyclesπ C L n) := by
  cases n with
  | zero => exact inferInstanceAs (Epi (𝟙 _))
  | succ n =>
    exact ((skeletonBaseTriple C n).directCohomology_exact_total _ (n + 1)).epi_f
      ((isZero_directCohomology_skeletonBasePair_of_lt C (by lia) _).eq_of_tgt _ _)

/-- The restriction `Hᵏ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` is injective for `k ≠ n + 1`: its kernel
is a quotient of `Hᵏ(Xⁿ⁺¹, Xⁿ; L) = 0`. -/
theorem mono_directCohomologySkeletonBasePairRestrict {n k : ℕ} (hk : k ≠ n + 1) :
    Mono (directCohomologySkeletonBasePairRestrict C L n k) := by
  have h : Mono (TopPair.directCohomologyMap (TopTriple.innerToTotal.app (skeletonBaseTriple C n))
      (skeletonSystem C L (n + 1 + 1)) k) :=
    ((skeletonBaseTriple C n).directCohomology_exact_total _ k).mono_g
      ((isZero_directCohomology_skeletonPair_of_ne C hk _).eq_of_src _ _)
  -- Inside the composite, instance search does not find the `IsIso` instance of the coefficient
  -- isomorphism, so it is supplied explicitly.
  exact mono_comp' h (IsIso.mono_of_iso ((skeletonBasePair C n).directCohomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C L (n + 1)).hom k))

/-- The restriction `Hⁿ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)` is injective. -/
instance mono_directCohomologySkeletonBasePairRestrict_self (n : ℕ) :
    Mono (directCohomologySkeletonBasePairRestrict C L n n) :=
  mono_directCohomologySkeletonBasePairRestrict C L (by lia)

/-- The restriction `Hᵏ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hᵏ(Xⁿ, X⁻¹; L)` is an isomorphism for `k < n`: the
adjacent groups `Hᵏ(Xⁿ⁺¹, Xⁿ; L)` and `Hᵏ⁺¹(Xⁿ⁺¹, Xⁿ; L)` vanish. -/
theorem isIso_directCohomologySkeletonBasePairRestrict {n k : ℕ} (hk : k < n) :
    IsIso (directCohomologySkeletonBasePairRestrict C L n k) := by
  have := mono_directCohomologySkeletonBasePairRestrict C L (n := n) (k := k) (by lia)
  have h : Epi (TopPair.directCohomologyMap (TopTriple.innerToTotal.app (skeletonBaseTriple C n))
      (skeletonSystem C L (n + 1 + 1)) k) :=
    ((skeletonBaseTriple C n).directCohomology_exact_inner _ k (k + 1) rfl).epi_f
      ((isZero_directCohomology_skeletonPair_of_ne C (by lia) _).eq_of_tgt _ _)
  have : Epi (directCohomologySkeletonBasePairRestrict C L n k) :=
    epi_comp' h (IsIso.epi_of_iso ((skeletonBasePair C n).directCohomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C L (n + 1)).hom k))
  exact isIso_of_mono_of_epi _

/-! #### The right homology datum -/

/-- The map `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`, read in the cellular cochain complex. -/
private def directCellularOpcyclesπX (n : ℕ) :
    (directCellularCochainComplex C L).X n ⟶
      (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) n :=
  eqToHom (directCellularCochainComplex_X C L n) ≫ directCellularOpcyclesπ C L n

private instance (n : ℕ) : Epi (directCellularOpcyclesπX C L n) := by
  unfold directCellularOpcyclesπX
  infer_instance

/-- The coboundary of the cellular cochain complex with values in a local system out of degree
`n` factors through the connecting morphism of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`. -/
private lemma directCellularCochainComplex_d_eq (n : ℕ) :
    (directCellularCochainComplex C L).d n (n + 1) =
      directCellularOpcyclesπX C L n ≫ directSkeletonBaseTripleδ C L n ≫
        eqToHom (directCellularCochainComplex_X C L (n + 1)).symm := by
  rw [directCellularCochainComplex_d,
    directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ]
  simp only [directCellularOpcyclesπX, Category.assoc]

/-- The cellular coboundary into degree `n` followed by the map `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`
is zero. -/
private lemma d_comp_directCellularOpcyclesπX (n : ℕ) :
    (directCellularCochainComplex C L).d (n - 1) n ≫ directCellularOpcyclesπX C L n = 0 := by
  cases n with
  | zero =>
    rw [(directCellularCochainComplex C L).shape (0 - 1) 0 (by simp)]
    exact zero_comp
  | succ n =>
    rw [Nat.add_sub_cancel, directCellularCochainComplex_d_eq]
    simp [directCellularOpcyclesπX]

/-- The map `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)` is a cokernel of the cellular coboundary into
degree `n`. -/
private lemma directCellularOpcycles_exact (n : ℕ) :
    (ShortComplex.mk _ _ (d_comp_directCellularOpcyclesπX C L n)).Exact := by
  cases n with
  | zero =>
    rw [ShortComplex.exact_iff_mono _ ((directCellularCochainComplex C L).shape (0 - 1) 0
      (by simp))]
    -- `change` projects the second map of `ShortComplex.mk` and unfolds
    -- `directCellularOpcyclesπX`, so that `directCellularOpcyclesπ_zero` applies.
    change Mono (eqToHom _ ≫ directCellularOpcyclesπ C L 0)
    rw [directCellularOpcyclesπ_zero, Category.comp_id]
    infer_instance
  | succ n =>
    let φ : ShortComplex.mk _ _ (d_comp_directCellularOpcyclesπX C L (n + 1)) ⟶
        ShortComplex.mk _ _ (directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ C L n) :=
      { τ₁ := directCellularOpcyclesπX C L n
        τ₂ := eqToHom (directCellularCochainComplex_X C L (n + 1))
        τ₃ := 𝟙 _
        comm₁₂ := by
          -- `change` reduces the index `n + 1 - 1` to `n`.
          change _ = (directCellularCochainComplex C L).d n (n + 1) ≫ _
          rw [directCellularCochainComplex_d_eq]
          simp
        -- `directCellularOpcyclesπX` is `eqToHom` followed by `directCellularOpcyclesπ`.
        comm₂₃ := (Category.comp_id _).symm }
    have : IsIso φ.τ₂ :=
      inferInstanceAs (IsIso (eqToHom (directCellularCochainComplex_X C L (n + 1))))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
      (skeletonBaseTriple_directCohomology_exact_outer C L n)

/-- The map out of the cokernel of the incoming cellular coboundary induced by the outgoing one is
the connecting morphism of the triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)`. -/
private lemma directCellularOpcycles_desc_eq (n : ℕ) :
    (directCellularOpcycles_exact C L n).gIsCokernel.desc
        (CokernelCofork.ofπ ((directCellularCochainComplex C L).d n (n + 1))
          ((directCellularCochainComplex C L).d_comp_d (n - 1) n (n + 1))) =
      directSkeletonBaseTripleδ C L n ≫
        eqToHom (directCellularCochainComplex_X C L (n + 1)).symm := by
  rw [← cancel_epi (directCellularOpcyclesπX C L n), ← directCellularCochainComplex_d_eq]
  exact (directCellularOpcycles_exact C L n).gIsCokernel.fac _ WalkingParallelPair.one

/-- The cellular cohomology with values in a local system as a right homology datum. -/
private def directCellularRightHomologyData (n : ℕ) :
    ((directCellularCochainComplex C L).sc' (n - 1) n (n + 1)).RightHomologyData where
  Q := (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) n
  H := (skeletonBasePair C (n + 1)).directCohomology (skeletonSystem C L (n + 1 + 1)) n
  p := directCellularOpcyclesπX C L n
  ι := directCohomologySkeletonBasePairRestrict C L n n
  wp := d_comp_directCellularOpcyclesπX C L n
  hp := (directCellularOpcycles_exact C L n).gIsCokernel
  wι := by
    refine (congrArg (_ ≫ ·) (directCellularOpcycles_desc_eq C L n)).trans ?_
    rw [directCohomologySkeletonBasePairRestrict_comp_directSkeletonBaseTripleδ_assoc, zero_comp]
  hι := isKernelCompMono (skeletonBaseTriple_directCohomology_exact_inner C L n).fIsKernel
    (eqToHom (directCellularCochainComplex_X C L (n + 1)).symm)
    (directCellularOpcycles_desc_eq C L n)

/-- The opcycles of the cellular cochain complex with values in a local system in degree `n` are
`Hⁿ(Xⁿ, X⁻¹; L)`. -/
def directCellularOpcyclesIso (n : ℕ) :
    (directCellularCochainComplex C L).opcycles n ≅
      (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) n :=
  (directCellularCochainComplex C L).opcyclesIsoSc' (n - 1) n (n + 1) (by cases n <;> simp)
    (by simp) ≪≫ (directCellularRightHomologyData C L n).opcyclesIso

/-- The projection to the opcycles, read through `TauCeti.directCellularOpcyclesIso`, is the map
`Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`. -/
@[reassoc (attr := simp)]
lemma pOpcycles_comp_directCellularOpcyclesIso_hom (n : ℕ) :
    (directCellularCochainComplex C L).pOpcycles n ≫ (directCellularOpcyclesIso C L n).hom =
      eqToHom (directCellularCochainComplex_X C L n) ≫ directCellularOpcyclesπ C L n :=
  ((directCellularCochainComplex C L).pOpcycles_opcyclesIsoSc'_hom_assoc _ _ _ _ _ _).trans
    (directCellularRightHomologyData C L n).pOpcycles_comp_opcyclesIso_hom

/-- **The cohomology of the cellular cochain complex with values in a local system** in degree `n`
is `Hⁿ(Xⁿ⁺¹, X⁻¹; L)`. -/
def directCellularCohomologyIso (n : ℕ) :
    (directCellularCochainComplex C L).homology n ≅
      (skeletonBasePair C (n + 1)).directCohomology (skeletonSystem C L (n + 1 + 1)) n :=
  (directCellularCochainComplex C L).homologyIsoSc' (n - 1) n (n + 1) (by cases n <;> simp)
    (by simp) ≪≫ (directCellularRightHomologyData C L n).homologyIso

/-- Through `TauCeti.directCellularCohomologyIso` and `TauCeti.directCellularOpcyclesIso`, the
inclusion of the cellular cohomology into the opcycles is the restriction
`Hⁿ(Xⁿ⁺¹, X⁻¹; L) ⟶ Hⁿ(Xⁿ, X⁻¹; L)`. -/
@[reassoc (attr := simp)]
lemma directCellularCohomologyIso_hom_comp_directCohomologySkeletonBasePairRestrict (n : ℕ) :
    (directCellularCohomologyIso C L n).hom ≫ directCohomologySkeletonBasePairRestrict C L n n =
      (directCellularCochainComplex C L).homologyι n ≫ (directCellularOpcyclesIso C L n).hom := by
  have h := (directCellularCochainComplex C L).homologyIsoSc'_hom_ι_assoc (n - 1) n (n + 1)
    (by cases n <;> simp) (by simp) (directCellularRightHomologyData C L n).opcyclesIso.hom
  rw [← ShortComplex.RightHomologyData.homologyIso_hom_comp_ι] at h
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

end TauCeti

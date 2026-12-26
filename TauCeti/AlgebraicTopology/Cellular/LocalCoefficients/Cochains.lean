/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Chains
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Triple

/-!
# The cellular cochain complex with values in a local system

Let `C ⊆ X` be a relative CW complex with skeleta `Xⁿ = skeletonLT C (n + 1)` and base
`X⁻¹ = skeletonLT C 0`, and let `L` be a local coefficient system on `C`. Restricting `L` to the
skeleta (`TauCeti.skeletonSystem`), the relative cohomology groups `Hⁿ(Xⁿ, Xⁿ⁻¹; L)` with values
in `L` (`TopPair.directCohomology`) form a cochain complex (`TauCeti.directCellularCochainComplex`),
the cellular cochain complex of `C` with values in `L`. It is the cohomological counterpart of
`TauCeti.twistedCellularChainComplex`.

The coboundary `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` is the map to `Hⁿ(Xⁿ; L)` followed by the
connecting morphism of the pair `(Xⁿ⁺¹, Xⁿ)`, after the canonical identification of the
restriction of `L` to `Xⁿ⁺¹` and then to `Xⁿ` with its restriction to `Xⁿ` directly
(`TauCeti.skeletonPairSubspaceSystemIso`). Two consecutive coboundaries compose to zero because
`Hⁿ(Xⁿ; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹; L)` are consecutive maps in the long exact sequence
of that pair (`TopPair.directCohomologyδ_comp_directCohomologyπ`). After identifying the
coefficients, the coboundary is the connecting morphism of the triple `(Xⁿ⁺¹, Xⁿ, Xⁿ⁻¹)` of
consecutive skeleta
(`TauCeti.directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ`), as
the cellular differential with local coefficients is for twisted homology.

With values in the local system of fibre cohomology of a fibration over a CW complex
(`TauCeti.TopCat.serreFiberCohomologyLocalSystem`), this is the complex through which the second
page `E₂^{p,q} = H^p(B; H^q(F; M))` of the cohomological Serre spectral sequence is to be read,
the first page being the product of the fibre cohomology groups over the cells
(`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi`). That identification is not
made here. The coboundary is read through the skeleta relative to the base in
`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cohomology`, and the cohomology of this
complex is identified with the singular cohomology `Hⁿ(C, X⁻¹; L)` of the complex relative to its
base by `TauCeti.directCellularSingularCohomologyIso` in
`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.SingularCohomology`.

## Main definitions

* `TauCeti.directCellularCochainGroup C L n`: the group `Hⁿ(Xⁿ, Xⁿ⁻¹; L)`.
* `TauCeti.directCellularCoboundary C L n`: the cellular coboundary.
* `TauCeti.directCellularCochainComplex C L`: the cellular cochain complex with values in `L`.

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

/-- The cellular cochain group of a relative CW complex in degree `n` with values in a local
system `L`: the relative cohomology `Hⁿ(Xⁿ, Xⁿ⁻¹; L)` of the pair of consecutive skeleta. -/
abbrev directCellularCochainGroup (n : ℕ) : ModuleCat.{max w v} R :=
  (skeletonPair C n).directCohomology (skeletonSystem C L (n + 1)) n

/-- The cellular coboundary `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` with values in a local system:
the map to `Hⁿ(Xⁿ; L)`, followed by the identification of the coefficients and the connecting
morphism of the pair `(Xⁿ⁺¹, Xⁿ)`. -/
def directCellularCoboundary (n : ℕ) :
    directCellularCochainGroup C L n ⟶ directCellularCochainGroup C L (n + 1) :=
  ((skeletonPair C n).directCohomologyπ (skeletonSystem C L (n + 1)) n ≫
    LocalCoefficientSystem.cohomologyCoefficientMap (skeletonPairSubspaceSystemIso C L (n + 1)).inv
      n) ≫
    (skeletonPair C (n + 1)).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1)

/-- The cellular coboundary is the map to absolute cohomology, followed by the coefficient
identification and the connecting morphism of the next skeletal pair. -/
lemma directCellularCoboundary_def (n : ℕ) :
    directCellularCoboundary C L n =
      ((skeletonPair C n).directCohomologyπ (skeletonSystem C L (n + 1)) n ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).inv n) ≫
        (skeletonPair C (n + 1)).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1) :=
  (rfl)

/-- The cellular coboundary `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` with values in a local system is
the identification of the coefficients followed by the connecting morphism of the triple
`(Xⁿ⁺¹, Xⁿ, Xⁿ⁻¹)` of consecutive skeleta. -/
lemma directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ (n : ℕ) :
    directCellularCoboundary C L n =
      (skeletonPair C n).directCohomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).inv n ≫
        (skeletonTriple C n).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1) := by
  rw [directCellularCoboundary_def,
    (skeletonTriple C n).directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ _ n (n + 1)
      rfl,
    ← Category.assoc]
  -- The pairs of the skeletal triple are the skeletal pairs only up to unfolding
  -- `MorphismProperty.Arrow.mk`, so the naturality square is applied by unification rather than
  -- by rewriting.
  exact congrArg (· ≫ _)
    ((skeletonPair C n).directCohomologyπ_naturality_coefficient _ n).symm

/-- The cellular coboundary lands in the kernel of the map from `Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` to
`Hⁿ⁺¹(Xⁿ⁺¹; L)`. -/
private lemma directCellularCoboundary_comp_directCohomologyπ (n : ℕ) :
    directCellularCoboundary C L n ≫
      (skeletonPair C (n + 1)).directCohomologyπ (skeletonSystem C L (n + 1 + 1)) (n + 1) = 0 := by
  -- The ambient space of the pair `(Xⁿ⁺¹, Xⁿ)` is the stage `Xⁿ⁺¹` only up to unfolding
  -- `MorphismProperty.Arrow.mk`, so the composites are reassociated by unification rather than
  -- by rewriting.
  rw [directCellularCoboundary_def]
  exact (Category.assoc _ _ _).trans
    ((whisker_eq _
      ((skeletonPair C (n + 1)).directCohomologyδ_comp_directCohomologyπ _ n (n + 1))).trans
        comp_zero)

/-- Two consecutive cellular coboundaries with values in a local system compose to zero. -/
@[reassoc (attr := simp)]
lemma directCellularCoboundary_comp_directCellularCoboundary (n : ℕ) :
    directCellularCoboundary C L n ≫ directCellularCoboundary C L (n + 1) = 0 := by
  -- As in `directCellularCoboundary_comp_directCohomologyπ`, the composites are reassociated by
  -- unification rather than by rewriting.
  rw [directCellularCoboundary_def C L (n + 1)]
  exact (Category.assoc _ _ _).symm.trans
    ((eq_whisker ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (directCellularCoboundary_comp_directCohomologyπ C L n) _).trans zero_comp))
        _).trans zero_comp)

/-- The cellular cochain complex of a relative CW complex `C` with values in a local system `L` on
`C`. -/
def directCellularCochainComplex : CochainComplex (ModuleCat.{max w v} R) ℕ :=
  CochainComplex.of (directCellularCochainGroup C L) (directCellularCoboundary C L)
    (directCellularCoboundary_comp_directCellularCoboundary C L)

/-- The objects of the cellular cochain complex with values in a local system are the cellular
cochain groups. -/
@[simp]
lemma directCellularCochainComplex_X (n : ℕ) :
    (directCellularCochainComplex C L).X n = directCellularCochainGroup C L n := (rfl)

/-- The differentials of the cellular cochain complex with values in a local system are the
cellular coboundaries, transported across `TauCeti.directCellularCochainComplex_X`. -/
@[simp]
lemma directCellularCochainComplex_d (n : ℕ) :
    (directCellularCochainComplex C L).d n (n + 1) =
      eqToHom (directCellularCochainComplex_X C L n) ≫ directCellularCoboundary C L n ≫
        eqToHom (directCellularCochainComplex_X C L (n + 1)).symm := by
  -- The object equations hold by definition, so both transports are identities; the body of
  -- `directCellularCochainComplex` is not exposed, so reducing its differential needs an
  -- `unfold`.
  have h : ∀ m : ℕ, directCellularCochainComplex_X C L m = rfl := fun _ ↦ Subsingleton.elim _ _
  rw [h n, h (n + 1)]
  unfold directCellularCochainComplex
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact CochainComplex.of_d _ _ n

end TauCeti

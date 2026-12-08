/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Chains
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Relative

/-!
# The cellular cochain complex with values in a local system

Let `C ⊆ X` be a relative CW complex with skeleta `Xⁿ = skeletonLT C (n + 1)` and base
`X⁻¹ = skeletonLT C 0`, and let `L` be a local coefficient system on `C`. Restricting `L` to the
skeleta (`TauCeti.skeletonSystem`), the relative cohomology groups `Hⁿ(Xⁿ, Xⁿ⁻¹; L)` with values
in `L` (`TopPair.cohomology`) form a cochain complex (`TauCeti.twistedCellularCochainComplex`),
the cellular cochain complex of `C` with values in `L`. It is the cohomological counterpart of
`TauCeti.twistedCellularChainComplex`.

The coboundary `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` is the map to `Hⁿ(Xⁿ; L)` followed by the
connecting morphism of the pair `(Xⁿ⁺¹, Xⁿ)`, after the canonical identification of the
restriction of `L` to `Xⁿ⁺¹` and then to `Xⁿ` with its restriction to `Xⁿ` directly
(`TauCeti.skeletonPairSubspaceSystemIso`). Two consecutive coboundaries compose to zero because
`Hⁿ(Xⁿ; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹; L)` are consecutive maps in the long exact sequence
of that pair (`TopPair.cohomologyδ_comp_cohomologyπ`).

With values in the local system of fibre cohomology of a fibration over a CW complex
(`TauCeti.TopCat.serreFiberCohomologyLocalSystem`), this is the complex through which the second
page `E₂^{p,q} = H^p(B; H^q(F; M))` of the cohomological Serre spectral sequence is to be read,
the first page being the product of the fibre cohomology groups over the cells
(`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi`). Neither that identification nor
the comparison of the cohomology of this complex with singular cohomology with values in `L` is
made here.

## Main definitions

* `TauCeti.twistedCellularCochainGroup C L n`: the group `Hⁿ(Xⁿ, Xⁿ⁻¹; L)`.
* `TauCeti.twistedCellularCodifferential C L n`: the cellular coboundary.
* `TauCeti.twistedCellularCochainComplex C L`: the cellular cochain complex with values in `L`.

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
abbrev twistedCellularCochainGroup (n : ℕ) : ModuleCat.{max w v} R :=
  (skeletonPair C n).cohomology (skeletonSystem C L (n + 1)) n

/-- The cellular coboundary `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` with values in a local system:
the map to `Hⁿ(Xⁿ; L)`, followed by the identification of the coefficients and the connecting
morphism of the pair `(Xⁿ⁺¹, Xⁿ)`. -/
def twistedCellularCodifferential (n : ℕ) :
    twistedCellularCochainGroup C L n ⟶ twistedCellularCochainGroup C L (n + 1) :=
  ((skeletonPair C n).cohomologyπ (skeletonSystem C L (n + 1)) n ≫
    LocalCoefficientSystem.cohomologyCoefficientMap (skeletonPairSubspaceSystemIso C L (n + 1)).inv
      n) ≫
    (skeletonPair C (n + 1)).cohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1)

/-- The cellular coboundary is the map to absolute cohomology, followed by the coefficient
identification and the connecting morphism of the next skeletal pair. -/
lemma twistedCellularCodifferential_def (n : ℕ) :
    twistedCellularCodifferential C L n =
      ((skeletonPair C n).cohomologyπ (skeletonSystem C L (n + 1)) n ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).inv n) ≫
        (skeletonPair C (n + 1)).cohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1) :=
  (rfl)

/-- The cellular coboundary lands in the kernel of the map from `Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; L)` to
`Hⁿ⁺¹(Xⁿ⁺¹; L)`. -/
private lemma twistedCellularCodifferential_comp_cohomologyπ (n : ℕ) :
    twistedCellularCodifferential C L n ≫
      (skeletonPair C (n + 1)).cohomologyπ (skeletonSystem C L (n + 1 + 1)) (n + 1) = 0 := by
  -- The ambient space of the pair `(Xⁿ⁺¹, Xⁿ)` is the stage `Xⁿ⁺¹` only up to unfolding
  -- `MorphismProperty.Arrow.mk`, so the composites are reassociated by unification rather than
  -- by rewriting.
  rw [twistedCellularCodifferential_def]
  exact (Category.assoc _ _ _).trans
    ((whisker_eq _ ((skeletonPair C (n + 1)).cohomologyδ_comp_cohomologyπ _ n (n + 1))).trans
      comp_zero)

/-- Two consecutive cellular coboundaries with values in a local system compose to zero. -/
@[reassoc (attr := simp)]
lemma twistedCellularCodifferential_comp_twistedCellularCodifferential (n : ℕ) :
    twistedCellularCodifferential C L n ≫ twistedCellularCodifferential C L (n + 1) = 0 := by
  -- As in `twistedCellularCodifferential_comp_cohomologyπ`, the composites are reassociated by
  -- unification rather than by rewriting.
  rw [twistedCellularCodifferential_def C L (n + 1)]
  exact (Category.assoc _ _ _).symm.trans
    ((eq_whisker ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (twistedCellularCodifferential_comp_cohomologyπ C L n) _).trans zero_comp))
        _).trans zero_comp)

/-- The cellular cochain complex of a relative CW complex `C` with values in a local system `L` on
`C`. -/
def twistedCellularCochainComplex : CochainComplex (ModuleCat.{max w v} R) ℕ :=
  CochainComplex.of (twistedCellularCochainGroup C L) (twistedCellularCodifferential C L)
    (twistedCellularCodifferential_comp_twistedCellularCodifferential C L)

/-- The objects of the cellular cochain complex with values in a local system are the cellular
cochain groups. -/
@[simp]
lemma twistedCellularCochainComplex_X (n : ℕ) :
    (twistedCellularCochainComplex C L).X n = twistedCellularCochainGroup C L n := (rfl)

/-- The differentials of the cellular cochain complex with values in a local system are the
cellular coboundaries, transported across `TauCeti.twistedCellularCochainComplex_X`. -/
@[simp]
lemma twistedCellularCochainComplex_d (n : ℕ) :
    (twistedCellularCochainComplex C L).d n (n + 1) =
      eqToHom (twistedCellularCochainComplex_X C L n) ≫ twistedCellularCodifferential C L n ≫
        eqToHom (twistedCellularCochainComplex_X C L (n + 1)).symm := by
  -- The object equations hold by definition, so both transports are identities; the body of
  -- `twistedCellularCochainComplex` is not exposed, so reducing its differential needs an
  -- `unfold`.
  have h : ∀ m : ℕ, twistedCellularCochainComplex_X C L m = rfl := fun _ ↦ Subsingleton.elim _ _
  rw [h n, h (n + 1)]
  unfold twistedCellularCochainComplex
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact CochainComplex.of_d _ _ n

end TauCeti

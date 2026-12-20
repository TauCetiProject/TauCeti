/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.Homology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.TwistedGroupHomology

/-!
# Local coefficients in a trivial representation

Let `X` be a path-connected space, aspherical at `x`, with fundamental group identified with `G`
by `Ψ : π₁(X, x) ≃* G`. For a `k`-module `V` with the trivial action of `G`, the local system
`L_V` of the representation `Rep.trivial k G V ∘ Ψ` of `π₁(X, x)` is the constant system with
fibre `V` (`TauCeti.LocalCoefficientSystem.ofRepresentationIsoConstantOfIsTrivial`), so its homology
is the singular homology `Hₙ(X; V)` (`TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso`).
This file shows that, under this identification, the comparison
`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology` of the homology of `X` with local
coefficients with group homology is the comparison with trivial coefficients: the map induced on
singular homology by a pointed map `c : X → BG` inducing `Ψ`, followed by the identification
`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial` of `Hₙ(BG; V)` with `Hₙ(G, V)`
(`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_trivial_hom_eq`). For a Hausdorff CW
complex and `V = k` this is `TauCeti.IsAspherical.singularHomologyIsoGroupHomology`
(`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_trivial_hom`). So the comparison with local
coefficients specialises to the comparison with trivial coefficients, as in Hatcher's Example 3H.1:
homology with coefficients in a trivial module is ordinary homology.

The key step is an identity of local systems on `X`: the identification of `L_V` with the pullback
along `c` of the local system of `V` on Milnor's classifying space
(`TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`) is the pullback of the
identification of that system with the constant system
(`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`)
(`TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_trivial`). At the base point
both send `v ∈ V` to the class of `v ⊗ [e₀]` in the fibre of `BG`, for the base vertex `e₀` of the
countable join.

## Main results

* `TauCeti.classifyingSpaceLocalSystemIsoOfRepresentation_inv_trivial`: on Milnor's classifying
  space, the local system of the trivial representation on `V` is the constant system compatibly
  with its description as the local system of a representation of `π₁(BG)`.
* `TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_trivial`: the same after
  pulling back along `c`.
* `TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_trivial_hom_eq`: the comparison for the
  trivial representation on `V` is the comparison of singular homology with coefficients in `V`.
* `TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_trivial_hom`: for a Hausdorff CW complex
  and `V = k`, it is `TauCeti.IsAspherical.singularHomologyIsoGroupHomology`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H, Example 3H.1.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Section 1.
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti

variable {k : Type u} [CommRing k] {G : Type u} [Group G] (V : Type u) [AddCommGroup V]
  [Module k V]

/-- **On Milnor's classifying space, the local system of a trivial representation is constant,
compatibly with its monodromy description**: the inverse of the identification
`classifyingSpaceLocalSystemIsoOfRepresentation` for the trivial representation on `V` is the
identification of the local system of the trivial representation of `π₁(BG)` with the constant
system, followed by the inverse of `IsQuotientCoveringMap.associatedLocalSystemTrivialIso`. -/
theorem classifyingSpaceLocalSystemIsoOfRepresentation_inv_trivial :
    (classifyingSpaceLocalSystemIsoOfRepresentation k (Rep.trivial k G V)).inv =
      (ofRepresentationIsoConstantOfIsTrivial (X := TopCat.of (classifyingSpace G))
          (classifyingSpaceBasepoint G) ((Rep.trivial k G V).ρ.comp
            (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom)).hom ≫
        ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemTrivialIso k
          V).inv := by
  refine Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom
    (FundamentalGroupoid.mk (classifyingSpaceBasepoint G))) ?_
  rw [NatTrans.comp_app, ← Iso.app_inv,
    classifyingSpaceLocalSystemIsoOfRepresentation_app_basepoint,
    ofRepresentationIsoConstantOfIsTrivial_hom_app]
  -- The fibre of the local system of a representation is its module only by unfolding
  -- `ofRepresentation_obj`, so `Category.id_comp` is applied by unification.
  refine Eq.trans ?_ (Category.id_comp _).symm
  -- At the base point both sides send `v` to the class of `v ⊗ [e₀]`, for the base vertex `e₀`
  -- of `universalGSpace G`.
  rw [classifyingSpaceLocalSystemBasepointIso_def]
  refine ModuleCat.hom_ext (LinearMap.ext fun (v : V) ↦ ?_)
  exact ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemFiberIso_inv_apply k
      (Rep.trivial k G V) _ v).trans
    ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemTrivialIso_inv_app_apply k
      V _ _).symm

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
  (Ψ : FundamentalGroup X x ≃* G) {c : C(X, classifyingSpace G)}
  (hc : c x = classifyingSpaceBasepoint G)
  (hcΨ : ∀ γ, classifyingSpaceFundamentalGroupMulEquiv G (FundamentalGroup.mapOfEq c hc γ) = Ψ γ)

/-- **The pullback description of `L_V` is the pullback of the constant system**: for the trivial
representation on `V`, the identification `ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`
of `L_V` with the pullback along `c` of the local system of `V` on Milnor's classifying space is
the identification of `L_V` with the constant system, followed by the pullback along `c` of the
inverse of `IsQuotientCoveringMap.associatedLocalSystemTrivialIso`. -/
theorem ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_trivial :
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ (Rep.trivial k G V)).hom =
      (ofRepresentationIsoConstantOfIsTrivial (X := TopCat.of X) x
          ((Rep.trivial k G V).ρ.comp Ψ.toMonoidHom)).hom ≫
        (pullbackConstantIso (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G)) c
          (ModuleCat.of k V)).inv ≫
        (pullback (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G)) c).map
          ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemTrivialIso k
            V).inv := by
  refine Groupoid.natTrans_ext (C := FundamentalGroupoid (TopCat.of X))
    (FundamentalGroupoid.nonempty_hom (X := TopCat.of X) (FundamentalGroupoid.mk x)) ?_
  -- At `x` the left side is the inverse of `classifyingSpaceLocalSystemIsoOfRepresentation` at
  -- `c x`, which is computed on Milnor's model.
  rw [ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk,
    classifyingSpaceLocalSystemIsoOfRepresentation_inv_trivial, NatTrans.comp_app,
    NatTrans.comp_app, NatTrans.comp_app, pullback_map_app,
    ofRepresentationIsoConstantOfIsTrivial_hom_app, ofRepresentationIsoConstantOfIsTrivial_hom_app,
    pullbackConstantIso_inv_app]
  -- Up to identities, both sides are the inverse of `associatedLocalSystemTrivialIso` at `c x`,
  -- which is the image of `x` under `FundamentalGroupoid.map c` by definition.
  rfl

namespace IsAspherical

variable (hX : IsAspherical X x)

/-- **With a trivial representation, the comparison with local coefficients is the comparison with
trivial coefficients**: for the trivial representation on `V`, the identification
`twistedHomologyIsoGroupHomology` of the homology of `X` with coefficients in `L_V` with
`Hₙ(G, V)` is the identification of `L_V` with the constant system, followed by the identification
`twistedHomologyConstantIso` of its homology with the singular homology `Hₙ(X; V)`, the map
induced on singular homology by `c`, and the identification
`classifyingSpaceSingularHomologyIsoGroupHomologyTrivial` of `Hₙ(BG; V)` with `Hₙ(G, V)`. -/
theorem twistedHomologyIsoGroupHomology_trivial_hom_eq (n : ℕ) :
    (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ (Rep.trivial k G V) n).hom =
      twistedHomologyCoefficientMap (ofRepresentationIsoConstantOfIsTrivial (X := TopCat.of X) x
          ((Rep.trivial k G V).ρ.comp Ψ.toMonoidHom)).hom n ≫
        (twistedHomologyConstantIso.{u, u, u} (TopCat.of X) (ModuleCat.of k V) n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
            (ModuleCat.of k V)).map (TopCat.ofHom c) ≫
        (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).hom := by
  -- Read the map induced by `c` on singular homology in twisted homology with constant
  -- coefficients, and move the identification of the constant system on `BG` with the local
  -- system of `V` across the map induced by `c`.
  rw [twistedHomologyIsoGroupHomology_hom,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_trivial,
    twistedHomologyCoefficientMap_comp, twistedHomologyCoefficientMap_comp,
    classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_def, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, twistedHomologyCoefficientIso_hom, Iso.symm_hom,
    twistedHomologyConstantIso_inv_space_naturality_assoc, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  exact congrArg (twistedHomologyCoefficientMap _ n ≫ twistedHomologyCoefficientMap _ n ≫ ·)
    ((reassoc_of% (twistedHomologyMap_naturality (TopCat.ofHom c)
      ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemTrivialIso k V).inv n))
        _).symm

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]

/-- **The comparison with local coefficients recovers the comparison with trivial coefficients.**
For an aspherical Hausdorff CW complex `X` with `π₁(X, x)` identified with `G` by `Ψ`, the
identification `twistedHomologyIsoGroupHomology` of the homology of `X` with coefficients in the
local system of the trivial representation `k` with `Hₙ(G, k)` is the identification of that local
system with the constant system `k`, followed by the identification `twistedHomologyConstantIso`
of its homology with the singular homology `Hₙ(X; k)` and by the comparison
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology`. -/
theorem twistedHomologyIsoGroupHomology_trivial_hom (n : ℕ) :
    (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ (Rep.trivial k G k) n).hom =
      twistedHomologyCoefficientMap (ofRepresentationIsoConstantOfIsTrivial (X := TopCat.of X) x
          ((Rep.trivial k G k).ρ.comp Ψ.toMonoidHom)).hom n ≫
        (twistedHomologyConstantIso.{u, u, u} (TopCat.of X) (ModuleCat.of k k) n).hom ≫
        (hX.singularHomologyIsoGroupHomology Ψ k n).hom := by
  rw [twistedHomologyIsoGroupHomology_trivial_hom_eq,
    hX.singularHomologyIsoGroupHomology_hom_eq Ψ k n hc hcΨ,
    singularHomologyFunctor_obj_map_eq_homologyMap,
    classifyingSpaceSingularHomologyIsoGroupHomology_def]
  -- `singularChains k` is the abbreviation for the singular chain complex functor evaluated at
  -- `ModuleCat.of k k`, so the two maps induced by `c` agree.
  rfl

end IsAspherical

end TauCeti

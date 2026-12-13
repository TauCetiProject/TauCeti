/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Monodromy
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Homology and cohomology of an aspherical space with local coefficients

Let `X` be a path-connected space, aspherical at a point `x`, whose fundamental group is
identified with a group `G` by `Ψ : π₁(X, x) ≃* G`, and let `A` be a representation of `G` over a
commutative ring `k`. The local system `L_A` on `X` of the representation `A ∘ Ψ` of `π₁(X, x)`
(`TauCeti.LocalCoefficientSystem.ofRepresentation`) has every fibre equal to `A`, and a loop `γ` at
`x` acts on it by `A (Ψ γ)`. This file identifies its homology and cohomology with the group
homology and cohomology of `G`:

* `Hₙ(X; L_A) ≅ Hₙ(G, A)` (`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology`);
* `Hⁿ(X; L_A, N) ≅ Hⁿ(G, Homₖ(A, N))` for a `k`-module `N` with the trivial action
  (`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology`).

Both are computed through a pointed map `c : X → BG` to Milnor's classifying space which induces
`Ψ` under the identification `π₁(BG) ≃* G` of `TauCeti.classifyingSpaceFundamentalGroupMulEquiv`.
The pullback along `c` of the local system `TauCeti.classifyingSpaceLocalSystem k A` of `BG` is
`L_A` (`TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`): on `BG` that system is
the local system of `A` viewed as a representation of `π₁(BG)`
(`TauCeti.classifyingSpaceLocalSystemIsoOfRepresentation`), and pulling back the local system of a
representation along a pointed map restricts the representation along the induced homomorphism
of fundamental groups (`TauCeti.LocalCoefficientSystem.ofRepresentationPullbackIso`). Since `X` and
`BG` are aspherical and `c` is bijective on fundamental groups, `c` is a weak homotopy
equivalence, so it induces isomorphisms on homology and cohomology with local coefficients, and
the identifications of the (co)homology of `BG` with group (co)homology
(`TauCeti.classifyingSpaceTwistedHomologyIsoGroupHomology`,
`TauCeti.classifyingSpaceTwistedCohomologyIsoGroupCohomology`) finish.

No CW structure on `X` is needed once `c` is given. A Hausdorff CW complex aspherical at `x` has
such a map for every `Ψ` (`TauCeti.IsAspherical.exists_basedHomotopyEquiv_classifyingSpace`),
which gives `TauCeti.nonempty_twistedHomology_iso_groupHomology` and
`TauCeti.nonempty_twistedCohomology_iso_groupCohomology`.

Asphericity cannot be dropped: `S² ∨ S¹` has fundamental group `ℤ`, and with constant integral
coefficients its second homology is `ℤ`, while `H₂(ℤ, ℤ) = 0`.

## Main definitions

* `TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`: `L_A` is the pullback along `c`
  of the local system of `A` on `BG`.
* `TauCeti.IsAspherical.twistedHomologyIsoGroupHomology`: `Hₙ(X; L_A) ≅ Hₙ(G, A)`.
* `TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology`:
  `Hⁿ(X; L_A, N) ≅ Hⁿ(G, Homₖ(A, N))`.

## Main results

* `TauCeti.nonempty_twistedHomology_iso_groupHomology`,
  `TauCeti.nonempty_twistedCohomology_iso_groupCohomology`: the same for every Hausdorff CW complex
  aspherical at `x`, without a chosen map to `BG`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (homology and
  cohomology with local coefficients through the universal cover).
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Section 1 (the (co)homology of a `K(G, 1)` with coefficients in a `G`-module).
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {X : Type u} [TopologicalSpace X]
  [PathConnectedSpace X] {x : X} (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G)
  {c : C(X, classifyingSpace G)}
  (hc : c x = classifyingSpaceBasepoint G)
  (hcΨ : ∀ γ, classifyingSpaceFundamentalGroupMulEquiv G (FundamentalGroup.mapOfEq c hc γ) = Ψ γ)
  (A : Rep.{u} k G)

include hcΨ in
/-- **The local system of `A ∘ Ψ` is pulled back from the classifying space**: for a pointed map
`c : X → BG` inducing `Ψ : π₁(X, x) ≃* G` under `classifyingSpaceFundamentalGroupMulEquiv`, the
local system on `X` of the representation `A ∘ Ψ` is the pullback along `c` of the local system
`classifyingSpaceLocalSystem k A` of `A` on Milnor's classifying space. -/
def ofRepresentationIsoPullbackClassifyingSpaceLocalSystem :
    ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom) ≅
      (pullback c).obj (classifyingSpaceLocalSystem k A) :=
  ofRepresentationIso (X := TopCat.of X) x (Representation.Equiv.mk (ρ := A.ρ.comp Ψ.toMonoidHom)
      (σ := (A.ρ.comp (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom).comp
        (FundamentalGroup.mapOfEq (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G)) c hc))
      (LinearEquiv.refl k A) fun γ ↦ by simp [← hcΨ γ]) ≪≫
    ofRepresentationPullbackIso (X := TopCat.of (classifyingSpace G)) (Z := TopCat.of X) _ c hc
      (A.ρ.comp (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom) ≪≫
    (pullback (X := TopCat.of X) c).mapIso (classifyingSpaceLocalSystemIsoOfRepresentation k A).symm

/-- At the point `x`, `ofRepresentationIsoPullbackClassifyingSpaceLocalSystem` is the inverse of
`classifyingSpaceLocalSystemIsoOfRepresentation` at `c x`: an element `a` of `A` goes to the element
of the fibre over `c x` corresponding to `a`. -/
theorem ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk :
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom.app
        (FundamentalGroupoid.mk x) =
      (classifyingSpaceLocalSystemIsoOfRepresentation k A).inv.app
        (FundamentalGroupoid.mk (c x)) := by
  ext a
  simp only [ofRepresentationIsoPullbackClassifyingSpaceLocalSystem, Iso.trans_hom,
    NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, Functor.mapIso_hom,
    pullback_map_app]
  -- The first two factors fix `a`: the first is the identity of `A`, and the second is the
  -- identity at `x` by `ofRepresentationPullbackIso_hom_app_mk_apply`.
  exact congrArg ((classifyingSpaceLocalSystemIsoOfRepresentation k A).inv.app _).hom
    ((ofRepresentationPullbackIso_hom_app_mk_apply (X := TopCat.of (classifyingSpace G))
      (Z := TopCat.of X) _ c hc _ _).trans (ofRepresentationIso_hom_app_apply _ _ _ a))

namespace IsAspherical

omit [PathConnectedSpace X] in
include hX hcΨ in
/-- A pointed map from an aspherical space to Milnor's classifying space which induces an
isomorphism of fundamental groups is a weak homotopy equivalence. -/
private theorem isWeakHomotopyEquivalence_of_mapOfEq : c.IsWeakHomotopyEquivalence := by
  refine (hX.isWeakHomotopyEquivalence_iff
    (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical hc).2 ?_
  have h : ⇑(FundamentalGroup.mapOfEq c hc) =
      (Ψ.trans (classifyingSpaceFundamentalGroupMulEquiv G).symm) := by
    funext γ
    exact (MulEquiv.eq_symm_apply _).2 (hcΨ γ)
  rw [h]
  exact MulEquiv.bijective _

/-- **The homology of an aspherical space with local coefficients is group homology**: for a
path-connected space `X` aspherical at `x`, an identification `Ψ : π₁(X, x) ≃* G`, and a
representation `A` of `G` over `k`, the homology of `X` with coefficients in the local system of
the representation `A ∘ Ψ` of `π₁(X, x)` is the group homology `Hₙ(G, A)`. It is computed through
a pointed map `c : X → BG` inducing `Ψ`, a weak homotopy equivalence, as the composite of the
identification of the local system with the pullback along `c`, the map induced by `c`, and
`classifyingSpaceTwistedHomologyIsoGroupHomology`. -/
def twistedHomologyIsoGroupHomology (n : ℕ) :
    twistedHomology (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) n ≅
      groupHomology A n :=
  have := (isWeakHomotopyEquivalence_of_mapOfEq hX Ψ hc hcΨ).isIso_twistedHomologyMap
    (classifyingSpaceLocalSystem k A) n
  twistedHomologyCoefficientIso
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A) n ≪≫
    asIso (twistedHomologyMap (TopCat.ofHom c) (classifyingSpaceLocalSystem k A) n) ≪≫
    classifyingSpaceTwistedHomologyIsoGroupHomology k A n

/-- The isomorphism `twistedHomologyIsoGroupHomology` is the change of coefficients along
`ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`, followed by the map induced by `c` and
`classifyingSpaceTwistedHomologyIsoGroupHomology`. -/
theorem twistedHomologyIsoGroupHomology_hom (n : ℕ) :
    (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A n).hom =
      twistedHomologyCoefficientMap
          (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom n ≫
        twistedHomologyMap (TopCat.ofHom c) (classifyingSpaceLocalSystem k A) n ≫
        (classifyingSpaceTwistedHomologyIsoGroupHomology k A n).hom := by
  rw [twistedHomologyIsoGroupHomology, Iso.trans_hom, Iso.trans_hom, asIso_hom,
    twistedHomologyCoefficientIso_hom]

variable (N : Type u) [AddCommGroup N] [Module k N]

/-- **The cohomology of an aspherical space with local coefficients is group cohomology**: for a
path-connected space `X` aspherical at `x`, an identification `Ψ : π₁(X, x) ≃* G`, a
representation `A` of `G` over `k` and a `k`-module `N`, the cohomology of `X` with coefficients in
the local system of the representation `A ∘ Ψ` of `π₁(X, x)` and values in `N` is the group
cohomology `Hⁿ(G, Homₖ(A, N))`, with `G` acting trivially on `N`. It is computed through a pointed
map `c : X → BG` inducing `Ψ`, a weak homotopy equivalence, as the composite of the identification
of the local system with the pullback along `c`, the inverse of the map induced by `c`, and
`classifyingSpaceTwistedCohomologyIsoGroupCohomology`. -/
def twistedCohomologyIsoGroupCohomology (n : ℕ) :
    (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedCohomology k
        (ModuleCat.of k N) n ≅
      groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n :=
  have := (isWeakHomotopyEquivalence_of_mapOfEq hX Ψ hc hcΨ).isIso_twistedCohomologyMap k
    (ModuleCat.of k N) (classifyingSpaceLocalSystem k A) n
  (twistedCohomologyCoefficientIso k (ModuleCat.of k N)
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A) n).symm ≪≫
    (asIso (twistedCohomologyMap k (ModuleCat.of k N) (TopCat.ofHom c)
      (classifyingSpaceLocalSystem k A) n)).symm ≪≫
    classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N n

/-- The inverse of `twistedCohomologyIsoGroupCohomology` is the inverse of
`classifyingSpaceTwistedCohomologyIsoGroupCohomology`, followed by the map induced by `c` and the
change of coefficients along `ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`. -/
theorem twistedCohomologyIsoGroupCohomology_inv (n : ℕ) :
    (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).inv =
      (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N n).inv ≫
        twistedCohomologyMap k (ModuleCat.of k N) (TopCat.ofHom c)
          (classifyingSpaceLocalSystem k A) n ≫
        twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom n := by
  rw [twistedCohomologyIsoGroupCohomology, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
    Iso.symm_inv, asIso_hom, twistedCohomologyCoefficientIso_hom, Category.assoc]

end IsAspherical

/-- **The homology of a CW `K(G, 1)` with local coefficients is group homology** (Hatcher,
Section 3.H): for a path-connected Hausdorff CW complex `X` aspherical at `x`, an identification
`Ψ : π₁(X, x) ≃* G` and a representation `A` of `G` over `k`, the homology of `X` with
coefficients in the local system of `A ∘ Ψ` is isomorphic to `Hₙ(G, A)`. See
`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology` for the isomorphism computed through a
chosen pointed map to the classifying space, which needs no CW structure. -/
theorem nonempty_twistedHomology_iso_groupHomology
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [PathConnectedSpace X] {x : X} (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G)
    (A : Rep k G) (n : ℕ) :
    Nonempty (groupHomology A n ≅
      twistedHomology (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) n) := by
  obtain ⟨e, he, -, -, -, heΨ⟩ := hX.exists_basedHomotopyEquiv_classifyingSpace Ψ
  exact ⟨(hX.twistedHomologyIsoGroupHomology Ψ he heΨ A n).symm⟩

/-- **The cohomology of a CW `K(G, 1)` with local coefficients is group cohomology** (Hatcher,
Section 3.H): for a path-connected Hausdorff CW complex `X` aspherical at `x`, an identification
`Ψ : π₁(X, x) ≃* G`, a representation `A` of `G` over `k` and a `k`-module `N`, the cohomology of
`X` with coefficients in the local system of `A ∘ Ψ` and values in `N` is isomorphic to
`Hⁿ(G, Homₖ(A, N))`, with `G` acting trivially on `N`. See
`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology` for the isomorphism computed through a
chosen pointed map to the classifying space, which needs no CW structure. -/
theorem nonempty_twistedCohomology_iso_groupCohomology
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [PathConnectedSpace X] {x : X} (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G)
    (A : Rep k G) (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ) :
    Nonempty (groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n ≅
      (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedCohomology k
        (ModuleCat.of k N) n) := by
  obtain ⟨e, he, -, -, -, heΨ⟩ := hX.exists_basedHomotopyEquiv_classifyingSpace Ψ
  exact ⟨(hX.twistedCohomologyIsoGroupCohomology Ψ he heΨ A N n).symm⟩

end TauCeti

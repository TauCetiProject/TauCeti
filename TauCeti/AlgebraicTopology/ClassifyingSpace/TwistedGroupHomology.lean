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

Both isomorphisms are natural in the coefficients. A morphism `f : A ⟶ A'` of representations
induces the morphism of local systems `L_A ⟶ L_{A'}` which is `f` on every fibre
(`TauCeti.LocalCoefficientSystem.ofRepresentationMap`), and the identification with the pullback
carries it to the pullback of `TauCeti.classifyingSpaceLocalSystemMap f`
(`TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality`). Hence the
homology isomorphism carries the induced map to `groupHomology.map (MonoidHom.id G) f`
(`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_hom_naturality`), and the cohomology
isomorphism carries it to the map induced by precomposition with `f`
(`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_left`). The cohomology
isomorphism is also natural in the module of values `N`
(`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_right`). A short exact
sequence of representations gives a short exact sequence of the local systems `L_{Sᵢ}`, and the
homology isomorphisms carry its connecting map to `groupHomology.δ`
(`TauCeti.IsAspherical.twistedHomologyδ_comp_twistedHomologyIsoGroupHomology_hom`), so they
identify the two long exact sequences. When the module of `A` is projective over `k`, the fibres of
`L_A` are projective, a short exact sequence `0 ⟶ N₁ ⟶ N₂ ⟶ N₃ ⟶ 0` of modules of values has a
Bockstein homomorphism in twisted cohomology, and the cohomology isomorphisms carry it to the
connecting map `groupCohomology.δ` of `0 ⟶ Homₖ(A, N₁) ⟶ Homₖ(A, N₂) ⟶ Homₖ(A, N₃) ⟶ 0`
(`TauCeti.IsAspherical.twistedCohomologyBockstein_comp_twistedCohomologyIsoGroupCohomology_hom`):
the Bockstein homomorphisms commute with the map induced by `c` and with the change of
coefficients, and the compatibility on Milnor's model finishes.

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

* `TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_hom_naturality`,
  `TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_left`,
  `TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_right`: naturality in
  the representation and in the module of values.
* `TauCeti.IsAspherical.twistedHomologyδ_comp_twistedHomologyIsoGroupHomology_hom`: compatibility
  with the connecting maps of a short exact sequence of representations.
* `TauCeti.IsAspherical.twistedCohomologyBockstein_comp_twistedCohomologyIsoGroupCohomology_hom`:
  compatibility with the Bockstein homomorphisms of a short exact sequence of modules of values,
  for a representation on a projective module.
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

/-- For the identity comparison of Milnor's model the map to the pulled-back system is
the inverse of the monodromy identification, up to the identity pullback isomorphism. -/
@[simp, reassoc]
theorem _root_.Rep.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_id_comp :
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem
        (classifyingSpaceFundamentalGroupMulEquiv G) (c := ContinuousMap.id _)
        (ContinuousMap.id_apply _) (fun a ↦ by rw [FundamentalGroup.mapOfEq_id]) A).hom ≫
      (pullbackIdIso (TopCat.of (classifyingSpace G))).hom.app (classifyingSpaceLocalSystem k A) =
    (classifyingSpaceLocalSystemIsoOfRepresentation k A).inv := by
  refine Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom
    (X := TopCat.of (classifyingSpace G)) (FundamentalGroupoid.mk (classifyingSpaceBasepoint G))) ?_
  rw [NatTrans.comp_app, pullbackIdIso_hom_app_app]
  -- The identity pullback has the same fibre at the base point.
  erw [Category.comp_id, ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk]
  rfl

section Naturality

variable {A} {A' : Rep.{u} k G}

/-- **The identification of `L_A` with the pullback is natural in `A`**: for a morphism of
representations `f : A ⟶ A'`, the identifications
`ofRepresentationIsoPullbackClassifyingSpaceLocalSystem` carry the morphism `L_A ⟶ L_{A'}` which is
`f` on every fibre to the pullback along `c` of `classifyingSpaceLocalSystemMap f`. -/
@[reassoc]
theorem ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality (f : A ⟶ A') :
    ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom ≫
        (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A').hom =
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom ≫
        (pullback (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G)) (R := k) c).map
          (classifyingSpaceLocalSystemMap f) := by
  refine Groupoid.natTrans_ext (C := FundamentalGroupoid (TopCat.of X))
    (FundamentalGroupoid.nonempty_hom (X := TopCat.of X) (FundamentalGroupoid.mk x)) ?_
  rw [NatTrans.comp_app, NatTrans.comp_app,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk, pullback_map_app]
  have h := NatTrans.congr_app (classifyingSpaceLocalSystemIsoOfRepresentation_inv_naturality k f)
    (FundamentalGroupoid.mk (c x))
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  refine Eq.trans ?_ h
  -- Both `ofRepresentation` systems have underlying module `A` (resp. `A'`) at every point, so
  -- the fibre of `L_A` over `x` is definitionally the fibre of the system of `A` on `BG` over
  -- `c x`, and both fibre maps send `a` to `f a` (`ofRepresentationMap_app_apply`).
  ext a
  exact congrArg ((classifyingSpaceLocalSystemIsoOfRepresentation k A').inv.app _).hom
    ((ofRepresentationMap_app_apply (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom _ a).trans
      (ofRepresentationMap_app_apply (X := TopCat.of (classifyingSpace G)) _
        (Rep.resMap (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom f).hom _ a).symm)

end Naturality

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

section Naturality

variable {A} {A' : Rep.{u} k G}

/-- **The homology isomorphism is natural in the representation**: for a morphism of
representations `f : A ⟶ A'`, the isomorphisms `Hₙ(X; L_A) ≅ Hₙ(G, A)` and
`Hₙ(X; L_{A'}) ≅ Hₙ(G, A')` of `twistedHomologyIsoGroupHomology` carry the map induced by the
morphism of local systems `L_A ⟶ L_{A'}` which is `f` on every fibre to Mathlib's
`groupHomology.map (MonoidHom.id G) f`. -/
@[reassoc]
theorem twistedHomologyIsoGroupHomology_hom_naturality (f : A ⟶ A') (n : ℕ) :
    twistedHomologyCoefficientMap
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n ≫
        (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A' n).hom =
      (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A n).hom ≫
        groupHomology.map (MonoidHom.id G) f n := by
  rw [twistedHomologyIsoGroupHomology_hom, twistedHomologyIsoGroupHomology_hom,
    ← twistedHomologyCoefficientMap_comp_assoc,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality,
    twistedHomologyCoefficientMap_comp_assoc, Category.assoc, Category.assoc,
    ← classifyingSpaceTwistedHomologyIsoGroupHomology_hom_naturality]
  -- The map induced by `c` commutes with the morphism of local systems on `BG`.
  exact congrArg (twistedHomologyCoefficientMap _ n ≫ ·)
    ((reassoc_of% (twistedHomologyMap_naturality (TopCat.ofHom c)
      (classifyingSpaceLocalSystemMap f) n)) _).symm

/-- The inverse isomorphisms `twistedHomologyIsoGroupHomology` carry Mathlib's
`groupHomology.map (MonoidHom.id G) f` to the map induced by the morphism of local systems
`L_A ⟶ L_{A'}` which is `f` on every fibre. -/
@[reassoc]
theorem twistedHomologyIsoGroupHomology_inv_naturality (f : A ⟶ A') (n : ℕ) :
    groupHomology.map (MonoidHom.id G) f n ≫
        (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A' n).inv =
      (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A n).inv ≫
        twistedHomologyCoefficientMap
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n := by
  rw [Iso.comp_inv_eq, Category.assoc, twistedHomologyIsoGroupHomology_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- **The homology isomorphism respects the connecting maps**: for a short exact sequence
`0 ⟶ S₁ ⟶ S₂ ⟶ S₃ ⟶ 0` of representations of `G`, the local systems `L_{Sᵢ}` form a short exact
sequence, and the isomorphisms `Hₙ(X; L_{Sᵢ}) ≅ Hₙ(G, Sᵢ)` of `twistedHomologyIsoGroupHomology`
carry its connecting map `Hₙ(X; L_{S₃}) ⟶ Hₘ(X; L_{S₁})`, `m + 1 = n`, to Mathlib's
`groupHomology.δ`. Together with `twistedHomologyIsoGroupHomology_hom_naturality`, they identify
the long exact sequence of homology of `X` with local coefficients with that of group homology. -/
@[reassoc]
theorem twistedHomologyδ_comp_twistedHomologyIsoGroupHomology_hom {S : ShortComplex (Rep.{u} k G)}
    (hS : S.ShortExact) (n m : ℕ) (h : m + 1 = n) :
    (shortExact_map_ofRepresentationFunctor (X := TopCat.of X) x
        ((Rep.shortExact_res Ψ.toMonoidHom).2 hS)).twistedHomologyδ n m h ≫
        (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ S.X₁ m).hom =
      (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ S.X₃ n).hom ≫ groupHomology.δ hS n m h := by
  -- The identifications of the `L_{Sᵢ}` with pullbacks, followed by the maps induced by `c`,
  -- commute with the connecting maps of the sequences on `X` and on `BG`.
  have hδ := (shortExact_map_ofRepresentationFunctor (X := TopCat.of X) x
    ((Rep.shortExact_res Ψ.toMonoidHom).2 hS)).twistedHomologyδ_comp_twistedHomologyMap
      (TopCat.ofHom c) (shortExact_map_classifyingSpaceLocalSystemFunctor hS) _ _ _
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality Ψ hc hcΨ S.f)
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality Ψ hc hcΨ S.g) n m h
  rw [twistedHomologyIsoGroupHomology_hom, twistedHomologyIsoGroupHomology_hom]
  simp only [Category.assoc]
  exact ((reassoc_of% hδ) _).trans (congrArg (_ ≫ _ ≫ ·)
    (twistedHomologyδ_comp_classifyingSpaceTwistedHomologyIsoGroupHomology_hom hS n m h))

end Naturality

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

section NaturalityLeft

variable {A} {A' : Rep.{u} k G}

/-- The inverse isomorphisms `twistedCohomologyIsoGroupCohomology` carry Mathlib's map
`groupCohomology.map (MonoidHom.id G)` induced by precomposition with a morphism of representations
`f : A ⟶ A'`, `Homₖ(A', N) ⟶ Homₖ(A, N)`, to the map induced on twisted cohomology by the morphism
of local systems `L_A ⟶ L_{A'}` which is `f` on every fibre. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_inv_naturality_left (f : A ⟶ A') (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) ((MonoidalClosed.pre f).app (Rep.trivial k G N)) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).inv =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A' N n).inv ≫
        twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n := by
  rw [twistedCohomologyIsoGroupCohomology_inv, twistedCohomologyIsoGroupCohomology_inv,
    classifyingSpaceTwistedCohomologyIsoGroupCohomology_inv_naturality_left_assoc,
    twistedCohomologyMap_naturality_assoc, Category.assoc, Category.assoc,
    ← twistedCohomologyCoefficientMap_comp, ← twistedCohomologyCoefficientMap_comp,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality]
  simp only [TopCat.hom_ofHom]

/-- **The cohomology isomorphism is natural in the representation**: for a morphism of
representations `f : A ⟶ A'`, the isomorphisms `Hⁿ(X; L_{A'}, N) ≅ Hⁿ(G, Homₖ(A', N))` and
`Hⁿ(X; L_A, N) ≅ Hⁿ(G, Homₖ(A, N))` of `twistedCohomologyIsoGroupCohomology` carry the map induced
on twisted cohomology by the morphism of local systems `L_A ⟶ L_{A'}` which is `f` on every fibre
to Mathlib's map `groupCohomology.map (MonoidHom.id G)` induced by precomposition with `f`,
`Homₖ(A', N) ⟶ Homₖ(A, N)`. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_hom_naturality_left (f : A ⟶ A') (n : ℕ) :
    twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).hom =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A' N n).hom ≫
        groupCohomology.map (MonoidHom.id G)
          ((MonoidalClosed.pre f).app (Rep.trivial k G N)) n := by
  -- Move both isomorphisms to the other side, turning the statement into the inverse form.
  -- `rw [← Iso.inv_comp_eq]` fails here: its motive is not type-correct, since
  -- `groupCohomology.map (MonoidHom.id G)` expects a morphism out of `Rep.res (MonoidHom.id G) _`.
  apply (Iso.inv_comp_eq _).1
  rw [← Category.assoc]
  apply (Iso.eq_comp_inv _).1
  exact (twistedCohomologyIsoGroupCohomology_inv_naturality_left hX Ψ hc hcΨ N f n).symm

end NaturalityLeft

variable {N} {N' : Type u} [AddCommGroup N'] [Module k N']

/-- The inverse isomorphisms `twistedCohomologyIsoGroupCohomology` carry Mathlib's map
`groupCohomology.map (MonoidHom.id G)` induced by a `k`-linear map `g : N →ₗ[k] N'` of values,
`Homₖ(A, N) ⟶ Homₖ(A, N')`, to the map on twisted cohomology given by postcomposing cochains
with `g`. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_inv_naturality_right (g : N →ₗ[k] N') (n : ℕ) :
    groupCohomology.map (MonoidHom.id G)
          ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N' n).inv =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).inv ≫
        HomologicalComplex.homologyMap
          ((ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedChainComplex
            |>.linearYonedaObjMap k (ModuleCat.ofHom g)) n := by
  rw [twistedCohomologyIsoGroupCohomology_inv, twistedCohomologyIsoGroupCohomology_inv,
    classifyingSpaceTwistedCohomologyIsoGroupCohomology_inv_naturality_right_assoc, Category.assoc,
    Category.assoc]
  -- Postcomposing cochains with `g` commutes with precomposing them with any chain map, here the
  -- map induced by `c` and the change of coefficients along the identification of local systems.
  exact congrArg (_ ≫ ·)
    ((ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map_assoc
      k (twistedChainComplexMap (TopCat.ofHom c) (classifyingSpaceLocalSystem k A))
      (ModuleCat.ofHom g) n _).trans (congrArg (_ ≫ ·)
        (ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map k
          (twistedChainComplexCoefficientMap
            (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom)
          (ModuleCat.ofHom g) n)))

/-- **The cohomology isomorphism is natural in the module of values**: for a `k`-linear map
`g : N →ₗ[k] N'`, the isomorphisms `Hⁿ(X; L_A, N) ≅ Hⁿ(G, Homₖ(A, N))` and
`Hⁿ(X; L_A, N') ≅ Hⁿ(G, Homₖ(A, N'))` of `twistedCohomologyIsoGroupCohomology` carry the map on
twisted cohomology given by postcomposing cochains with `g` to Mathlib's map
`groupCohomology.map (MonoidHom.id G)` induced by the map `Homₖ(A, N) ⟶ Homₖ(A, N')` of internal
homs. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_hom_naturality_right (g : N →ₗ[k] N') (n : ℕ) :
    HomologicalComplex.homologyMap
          ((ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedChainComplex
            |>.linearYonedaObjMap k (ModuleCat.ofHom g)) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N' n).hom =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).hom ≫
        groupCohomology.map (MonoidHom.id G)
          ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) n := by
  -- Move both isomorphisms to the other side, turning the statement into the inverse form.
  -- `rw [← Iso.inv_comp_eq]` fails here: its motive is not type-correct, since
  -- `groupCohomology.map (MonoidHom.id G)` expects a morphism out of `Rep.res (MonoidHom.id G) _`.
  apply (Iso.inv_comp_eq _).1
  rw [← Category.assoc]
  apply (Iso.eq_comp_inv _).1
  exact (twistedCohomologyIsoGroupCohomology_inv_naturality_right hX Ψ hc hcΨ A g n).symm

section Bockstein

variable [Module.Projective k A] {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact)

/-- The inverse isomorphisms `twistedCohomologyIsoGroupCohomology` carry Mathlib's connecting map
`groupCohomology.δ` of the short exact sequence `0 ⟶ Homₖ(A, N₁) ⟶ Homₖ(A, N₂) ⟶ Homₖ(A, N₃) ⟶ 0`
to the Bockstein homomorphism `Hⁿ(X; L_A, N₃) ⟶ Hᵐ(X; L_A, N₁)`, `n + 1 = m`, of a short exact
sequence `0 ⟶ N₁ ⟶ N₂ ⟶ N₃ ⟶ 0` of `k`-modules, when the module of `A` is projective over `k`. -/
@[reassoc]
theorem groupCohomology_δ_comp_twistedCohomologyIsoGroupCohomology_inv (n m : ℕ)
    (h : n + 1 = m := by lia) :
    groupCohomology.δ (Rep.shortExact_map_ihom A (Rep.shortExact_map_trivialFunctor hS)) n m h ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₁ m).inv =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₃ n).inv ≫
        twistedCohomologyBockstein.{u, u, u, u} k
          (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) hS n m h := by
  -- The inverse form of the compatibility on Milnor's model.
  have hBG : groupCohomology.δ (Rep.shortExact_map_ihom A (Rep.shortExact_map_trivialFunctor hS))
      n m h ≫ (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A S.X₁ m).inv =
      (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A S.X₃ n).inv ≫
        twistedCohomologyBockstein.{u, u, u, u} k (classifyingSpaceLocalSystem k A) hS n m h := by
    rw [Iso.comp_inv_eq, Category.assoc,
      twistedCohomologyBockstein_comp_classifyingSpaceTwistedCohomologyIsoGroupCohomology_hom
        (A := A) hS n m h, Iso.inv_hom_id_assoc]
  -- Instance search does not find `projective_pullback_obj_obj` under the binder of the fibres of
  -- the pullback along `c` of a space bundled as `TopCat.of`, so it is supplied here.
  have : ∀ z, Projective (((pullback (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G))
      c).obj (classifyingSpaceLocalSystem k A)).obj z) :=
    fun z ↦ projective_pullback_obj_obj _ _ z
  -- The Bockstein homomorphisms commute with the map induced by `c` and with the change of
  -- coefficients along the identification of `L_A` with the pullback of the system on `BG`.
  rw [twistedCohomologyIsoGroupCohomology_inv, twistedCohomologyIsoGroupCohomology_inv,
    reassoc_of% hBG, twistedCohomologyBockstein_naturality_assoc k hS (TopCat.ofHom c) n m h,
    Category.assoc, Category.assoc]
  simp only [TopCat.hom_ofHom]
  rw [twistedCohomologyBockstein_naturality_coefficient k hS
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom n m h]

/-- **The cohomology isomorphism respects the Bockstein homomorphisms**: for a representation `A`
of `G` whose module is projective over `k` and a short exact sequence `0 ⟶ N₁ ⟶ N₂ ⟶ N₃ ⟶ 0` of
`k`-modules, the isomorphisms `Hⁿ(X; L_A, Nᵢ) ≅ Hⁿ(G, Homₖ(A, Nᵢ))` of
`twistedCohomologyIsoGroupCohomology` carry the Bockstein homomorphism
`Hⁿ(X; L_A, N₃) ⟶ Hᵐ(X; L_A, N₁)`, `n + 1 = m`, of twisted cohomology to Mathlib's connecting map
`groupCohomology.δ` of the short exact sequence of representations
`0 ⟶ Homₖ(A, N₁) ⟶ Homₖ(A, N₂) ⟶ Homₖ(A, N₃) ⟶ 0`. Together with
`twistedCohomologyIsoGroupCohomology_hom_naturality_right`, they identify the long exact sequence of
twisted cohomology in the module of values with that of group cohomology. -/
@[reassoc]
theorem twistedCohomologyBockstein_comp_twistedCohomologyIsoGroupCohomology_hom (n m : ℕ)
    (h : n + 1 = m := by lia) :
    twistedCohomologyBockstein.{u, u, u, u} k
        (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) hS n m h ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₁ m).hom =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₃ n).hom ≫
        groupCohomology.δ (Rep.shortExact_map_ihom A (Rep.shortExact_map_trivialFunctor hS))
          n m h := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact (groupCohomology_δ_comp_twistedCohomologyIsoGroupCohomology_inv hX Ψ hc hcΨ A hS n m h).symm

end Bockstein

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

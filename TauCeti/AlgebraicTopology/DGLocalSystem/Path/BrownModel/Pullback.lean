/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomotopyEquiv
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.PathComponent
public import TauCeti.AlgebraicTopology.Singular.Cubical.Additivity

/-!
# Brown's theorem with pulled-back coefficients

Let `φ : B → B'` be a map of spaces with `φ b = b'`, with `B` path connected, and `q : E → B'` any
map. The DG local system `C_*(F'_q)` of `q` at `b'` (`TauCeti.fibrationLocalSystem`) pulls back
along `φ` to a DG local system `φ^* C_*(F'_q)` on `(B, b)`, the same chains with the loops at `b`
acting through `C_*(Ωφ)` (`TauCeti.DGLocalSystem.pullback`). This file computes the homology of `B`
with these coefficients, computed by a Brown model `M` at `b` (`TauCeti.BrownModel`): it is the
homology of the homotopy pullback of `φ` and `q`, the base change `B ×_{B'} E'_q` along `φ` of the
Moore-path replacement `q' : E'_q → B'` of `q`
(`TauCeti.BrownModel.pullbackFibrationHomologyIso`):

`H^{-n}(φ^* C_*(F'_q) ⊗_{C_*(Ω_b B)} K_m) ≅ H_n(B ×_{B'} E'_q)`.

Three quasi-isomorphisms of coefficients, each preserved by the semi-free twisted complex of `M`,
give it:

* the inclusion of `q` into its Moore-path replacement induces a quasi-isomorphism
  `C_*(F'_q) → C_*(F'_{q'})` (`TauCeti.isQuasiIso_fibrationLocalSystemMap_incl`), and pulling back
  along `φ` keeps it one;
* the base change `B ×_{B'} E'_q → B` of the Hurewicz fibration `q'` has a DG local system
  quasi-isomorphic to `φ^* C_*(F'_{q'})`
  (`TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`);
* over the path-connected `B`, Brown's theorem identifies the homology of `B` with coefficients in
  the DG local system of that base change with the homology of its total space
  (`TauCeti.BrownModel.fibrationHomologyIso`).

No CW structure on `B` or `B'` and no fibration hypothesis on `q` is needed.

The direct map `φ_*` from the homology of `B` with coefficients in `φ^* C_*(F'_q)` to the homology
of `B'` with coefficients in `C_*(F'_q)` (`TauCeti.RowFiniteContinuationCocycle.directMap`), along a
continuation cocycle lifting `φ` between Brown models, is then a map of total spaces: when `B'` is
path connected too, it is the map induced by `B ×_{B'} E'_q → E`, `(y, (e, γ)) ↦ e`
(`TauCeti.BrownModel.homologyMap_directMap_fibrationHomologyIso_hom`). This combines the
identification of direct maps of squares with maps of total spaces
(`TauCeti.BrownModel.homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap`) with
the naturality of the direct map in its coefficients. For maps `ψ : B' → X` and `χ = ψ ∘ φ` to a
space `X` and any `q : E → X`, the direct map with coefficients in `ψ^* C_*(F'_q)`, read through
`χ^* = φ^* ψ^*`, is likewise the map `B ×_X E'_q → B' ×_X E'_q`, `(y, e) ↦ (φ y, e)`, of homotopy
pullbacks (`TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIso_hom`).

Over a base `B` that is not path connected, a Brown model at `b` only sees the path component of
`b`, and Brown's theorem over a path component
(`TauCeti.BrownModel.fibrationHomologyIsoPreimagePathComponent`) replaces the last step: the
homology of `B` with coefficients in `φ^* C_*(F'_q)` is the homology of the part of
`B ×_{B'} E'_q` over the path component of `b`
(`TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent`). The direct maps are again
maps of homotopy pullbacks, now restricted to the parts over the path components of the base points
(`TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIsoPreimagePathComponent_hom`).
That part is a union of path components of `B ×_{B'} E'_q`, so its homology is a direct summand
(`TauCeti.mono_homologyMap_normalizedCubicalChainComplex_map_subtypeVal`), and the comparison
reduces to the one in the whole base change, which needs no connectivity. This is the form needed
for a sequence of spaces approximating a path-connected space whose stages are not path connected,
such as the distance cuts approximating the contractible free loops of a manifold.

This is the form of the fibration theorem with pulled-back coefficients through which Barraud,
Damian, Humilière and Oancea compute, in the proof of their Proposition 5.11, the homology of a
space `Q` with coefficients pulled back along the constant loops `Q → 𝓛₀Q`
(`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop`).

## Main definitions

* `TauCeti.BrownModel.pullbackFibrationHomologyIso`:
  `H^{-n}(φ^* C_*(F'_q) ⊗ K_m) ≅ H_n(B ×_{B'} E'_q)`.
* `TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent`: the same over the path
  component of `b`, for a base that need not be path connected.
* `TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap`: the fibration comparison
  `H^{-n}(φ^* C_*(F'_q) ⊗ K_m) → H_n(B ×_{B'} E'_q)` underlying both, with no connectivity.
* `TauCeti.BrownModel.squareFibrationHomologyIso`: for a commutative square `p' ∘ k = φ ∘ p`, with
  `p : Z → B`, whose morphism of DG local systems `C_*(F'_p) → φ^* C_*(F'_{p'})` is a
  quasi-isomorphism, the isomorphism `H^{-n}(φ^* C_*(F'_{p'}) ⊗ K_m) ≅ H_n(Z)`.

## Main results

* `TauCeti.BrownModel.homologyMap_directMap_fibrationHomologyIso_hom`: the direct map with
  coefficients in `C_*(F'_q)` is the map of total spaces `B ×_{B'} E'_q → E`.
* `TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIso_hom`: the direct map with
  pulled-back coefficients is the map of homotopy pullbacks.
* `TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIsoPreimagePathComponent_hom`:
  the same over the path components of the base points, for bases that need not be path connected.
* `TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationComparisonHomologyMap`: the direct map
  with pulled-back coefficients is the map of homotopy pullbacks under the fibration comparisons,
  with no connectivity.
* `TauCeti.BrownModel.mono_pullbackFibrationComparisonHomologyMap`: the fibration comparison with
  pulled-back coefficients is injective over every base.
* `TauCeti.BrownModel.homologyMap_pullback_map_squareFibrationHomologyIso_hom`: naturality of
  `TauCeti.BrownModel.squareFibrationHomologyIso` in maps of squares.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory HomologicalComplex MooreReplacement

namespace BrownModel

section Pullback

variable {E B B' : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
  [PathConnectedSpace B] {b : B} {b' : B'} {H : Type*} {R : Type} [CommRing R] {P : Type}
  {ind : P → ℤ} (M : BrownModel B b H R P ind) (φ : C(B, B')) (hφ : φ b = b') (q : C(E, B'))

omit [PathConnectedSpace B] in
/-- The twisted complex of a Brown model carries the pullback along `φ` of the quasi-isomorphism
`C_*(F'_q) → C_*(F'_{q'})` induced by the inclusion of `q` into its Moore-path replacement to a
quasi-isomorphism. -/
instance quasiIso_coefficientCochainComplexMap_pullback_fibrationLocalSystemMap_incl :
    QuasiIso (M.cocycle.coefficientCochainComplexMap _ _
      ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R (b := b') (incl q)
        (endpoint_comp_incl q)))) :=
  M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    ((DGRightModuleCat.isQuasiIso_restrictScalars_map_iff _ _).2
      (isQuasiIso_fibrationLocalSystemMap_incl R q b'))

omit [PathConnectedSpace B] in
/-- The twisted complex of a Brown model carries the quasi-isomorphism from the DG local system of
the base change `B ×_{B'} E'_q → B` to the pullback along `φ` of that of `q' : E'_q → B'` to a
quasi-isomorphism. -/
instance quasiIso_coefficientCochainComplexMap_fibrationLocalSystemPullbackSndMap :
    QuasiIso (M.cocycle.coefficientCochainComplexMap _ _
      (fibrationLocalSystemPullbackSndMap R (endpoint q) φ hφ)) :=
  M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_fibrationLocalSystemPullbackSndMap
      (isHurewiczFibration_endpoint.{0} q) φ hφ)

omit [PathConnectedSpace B] in
/-- The fibration comparison of the base change `B ×_{B'} E'_q → B` along `φ` of the Moore-path
replacement `q' : E'_q → B'`, read through the quasi-isomorphism from the DG local system of the
base change to the pullback along `φ` of that of `q'`. -/
private def baseChangeComparisonHomologyMap (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R φ hφ).obj
          (fibrationLocalSystem R (endpoint q) b')).isDGRightModule).homology (-n) ⟶
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of {x : B × MooreReplacement q // φ x.1 = endpoint q x.2})).homology n :=
  (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
      (fibrationLocalSystemPullbackSndMap R (endpoint q) φ hφ)) (-n)).inv ≫
    homologyMap (M.projFibrationComparisonCochainMap
      (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom) (-n) ≫
    (((normalizedCubicalChainComplex R).obj (TopCat.of
      {x : B × MooreReplacement q // φ x.1 = endpoint q x.2})).extendHomologyIso
      ComplexShape.embeddingDownNat rfl).hom

omit [PathConnectedSpace B] in
/-- **The fibration comparison with pulled-back coefficients.** Let `φ : B → B'` be a map with
`φ b = b'`, `q : E → B'` any map and `M` a Brown model at `b`; neither `B` nor `B'` need be path
connected. This is the map from the homology in degree `-n` of the twisted complex of `M` with
coefficients in `φ^* C_*(F'_q)` to the cubical singular homology `H_n` of the base change
`B ×_{B'} E'_q` induced by the inclusion of `q` into its Moore-path replacement, followed by the
inverse of the map induced by the base change square and by the fibration comparison of the base
change. When `B` is path connected it is the isomorphism
`TauCeti.BrownModel.pullbackFibrationHomologyIso`
(`TauCeti.BrownModel.pullbackFibrationHomologyIso_hom_eq_pullbackFibrationComparisonHomologyMap`).
-/
def pullbackFibrationComparisonHomologyMap (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R φ hφ).obj
          (fibrationLocalSystem R q b')).isDGRightModule).homology (-n) ⟶
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of {x : B × MooreReplacement q // φ x.1 = endpoint q x.2})).homology n :=
  homologyMap (M.cocycle.coefficientCochainComplexMap _ _
      ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R (b := b') (incl q)
        (endpoint_comp_incl q)))) (-n) ≫
    M.baseChangeComparisonHomologyMap φ hφ q n

omit [PathConnectedSpace B] in
/-- `TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap` is the map induced by the inclusion
of `q` into its Moore-path replacement, followed by the inverse of the map induced by the base
change square, the fibration comparison of the base change and the identification of the homology
of the reindexed chain complex. -/
theorem pullbackFibrationComparisonHomologyMap_def (n : ℕ) :
    M.pullbackFibrationComparisonHomologyMap φ hφ q n =
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _
          ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R (b := b') (incl q)
            (endpoint_comp_incl q)))) (-n) ≫
        (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemPullbackSndMap R (endpoint q) φ hφ)) (-n)).inv ≫
        homologyMap (M.projFibrationComparisonCochainMap
          (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of
          {x : B × MooreReplacement q // φ x.1 = endpoint q x.2})).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom :=
  (rfl)

/-- **Brown's theorem with pulled-back coefficients.** Let `φ : B → B'` be a map with `φ b = b'`
from a path-connected space, `q : E → B'` any map and `M` a Brown model at `b`. The homology in
degree `-n` of the twisted complex of `M` with coefficients in the pullback `φ^* C_*(F'_q)` of the
DG local system of `q` is isomorphic to the cubical singular homology `H_n` of the base change
`B ×_{B'} E'_q` along `φ` of the Moore-path replacement `q' : E'_q → B'` of `q`, the homotopy
pullback of `φ` and `q`. -/
def pullbackFibrationHomologyIso (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R φ hφ).obj
          (fibrationLocalSystem R q b')).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of {x : B × MooreReplacement q // φ x.1 = endpoint q x.2})).homology n :=
  isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
      ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R (b := b') (incl q)
        (endpoint_comp_incl q)))) (-n) ≪≫
    (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
      (fibrationLocalSystemPullbackSndMap R (endpoint q) φ hφ)) (-n)).symm ≪≫
    M.fibrationHomologyIso (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom n

/-- `TauCeti.BrownModel.pullbackFibrationHomologyIso` is the map induced by the inclusion of `q`
into its Moore-path replacement, followed by the inverse of the map induced by the base change
square and by the fibration comparison of the base change. -/
@[simp]
theorem pullbackFibrationHomologyIso_hom (n : ℕ) :
    (M.pullbackFibrationHomologyIso φ hφ q n).hom =
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _
          ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R (b := b') (incl q)
            (endpoint_comp_incl q)))) (-n) ≫
        (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemPullbackSndMap R (endpoint q) φ hφ)) (-n)).inv ≫
        (M.fibrationHomologyIso
          (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom n).hom :=
  (rfl)

/-- Over a path-connected base, `TauCeti.BrownModel.pullbackFibrationHomologyIso` is the fibration
comparison with pulled-back coefficients
`TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap`. -/
theorem pullbackFibrationHomologyIso_hom_eq_pullbackFibrationComparisonHomologyMap (n : ℕ) :
    (M.pullbackFibrationHomologyIso φ hφ q n).hom =
      M.pullbackFibrationComparisonHomologyMap φ hφ q n := by
  rw [pullbackFibrationHomologyIso_hom, fibrationHomologyIso_hom,
    pullbackFibrationComparisonHomologyMap_def]
  -- The two sides differ only in writing the source of the base change projection as the pullback
  -- object or as its carrier, which agree by unfolding `TopCat.of`.
  rfl

end Pullback

/-! ### Brown's theorem with coefficients pulled back along a square -/

section Square

universe u

variable {Z Z' W W' B B' : Type u} [TopologicalSpace Z] [TopologicalSpace Z']
  [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace B] [TopologicalSpace B']
  {b : B} {b' : B'} {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}
  {p : C(Z, B)} {p' : C(Z', B')} {q : C(W, B)} {q' : C(W', B')}
  {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}
  {M : BrownModel B b H R P ind} (hm : M.cocycle = m)

variable {g : C(B, B')} {hg : g b = b'} {k : C(Z, Z')} {hsq : p'.comp k = g.comp p}
  (hk : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R k g hsq hg))

/-- **Brown's isomorphism with pulled-back coefficients.** For a commutative square `p' ∘ k = g ∘ p`
whose morphism of DG local systems `C_*(F'_p) → g^* C_*(F'_{p'})` is a quasi-isomorphism, as for the
base change of a Hurewicz fibration, the homology in degree `-n` of the twisted complex with
coefficients in the pullback `g^* C_*(F'_{p'})` is the homology `H_n(Z)` of the total space of `p`:
the inverse of the map induced by the square, followed by Brown's isomorphism for `p`. For any map
`p'` and its homotopy pullback along `g`, see `TauCeti.BrownModel.pullbackFibrationHomologyIso`. -/
def squareFibrationHomologyIso [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (m.coefficientCochainComplex ((DGLocalSystem.pullback R g hg).obj
        (fibrationLocalSystem R p' b')).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n :=
  haveI := m.quasiIso_coefficientCochainComplexMap _ _ (hm ▸ M.wellFounded) hk
  (isoOfQuasiIsoAt (m.coefficientCochainComplexMap _ _
    (fibrationLocalSystemSquareMap R k g hsq hg)) (-n)).symm ≪≫
      fibrationHomologyIsoOfCocycleEq hm p n

/-- The map induced by the square on coefficients, followed by Brown's isomorphism with pulled-back
coefficients, is Brown's isomorphism for `p`. -/
@[reassoc (attr := simp)]
theorem homologyMap_coefficientCochainComplexMap_squareFibrationHomologyIso_hom
    [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    homologyMap (m.coefficientCochainComplexMap _ _
        (fibrationLocalSystemSquareMap R k g hsq hg)) (-n) ≫
      (squareFibrationHomologyIso hm hk n).hom = (fibrationHomologyIsoOfCocycleEq hm p n).hom := by
  have := m.quasiIso_coefficientCochainComplexMap _ _ (hm ▸ M.wellFounded) hk
  rw [squareFibrationHomologyIso, Iso.trans_hom, Iso.symm_hom]
  exact isoOfQuasiIsoAt_hom_inv_id_assoc _ _ _

/-- **Naturality of Brown's isomorphism with pulled-back coefficients.** For a map of squares over
`g`, given by `l : Z → W` over `B` and `l' : Z' → W'` over `B'`, the map induced by the pullback
along `g` of the morphism of DG local systems of `l'` is `l_*` on the total spaces over `B`. -/
@[reassoc]
theorem homologyMap_pullback_map_squareFibrationHomologyIso_hom
    {h : C(W, W')} {hsq' : q'.comp h = g.comp q}
    (hh : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h g hsq' hg))
    (l : C(Z, W)) (hl : q.comp l = p) (l' : C(Z', W')) (hl' : q'.comp l' = p')
    (hll' : h.comp l = l'.comp k) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (M.projFibrationComparisonCochainMap q)] (n : ℕ) :
    homologyMap (m.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullback R g hg).map (fibrationLocalSystemMap R l' hl'))) (-n) ≫
      (squareFibrationHomologyIso hm hh n).hom =
    (squareFibrationHomologyIso hm hk n).hom ≫
      homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l)) n := by
  have := m.quasiIso_coefficientCochainComplexMap _ _ (hm ▸ M.wellFounded) hk
  rw [← cancel_epi (homologyMap (m.coefficientCochainComplexMap _ _
    (fibrationLocalSystemSquareMap R k g hsq hg)) (-n)),
    homologyMap_coefficientCochainComplexMap_squareFibrationHomologyIso_hom_assoc,
    ← homologyMap_coefficientCochainComplexMap_fibrationHomologyIsoOfCocycleEq_hom hm l hl,
    ← homologyMap_coefficientCochainComplexMap_squareFibrationHomologyIso_hom hm hh,
    ← Category.assoc, ← Category.assoc,
    ← RowFiniteTwistingCocycle.homologyMap_coefficientCochainComplexMap_comp,
    ← RowFiniteTwistingCocycle.homologyMap_coefficientCochainComplexMap_comp,
    ← DGRightModuleCat.comp_eq_comp, ← DGRightModuleCat.comp_eq_comp,
    fibrationLocalSystemSquareMap_comp_pullback_map R k g hsq hg h hsq' l hl l' hl' hll']

end Square

section PathComponent

variable {E B B' : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B'] {b : B}
  {b' : B'} {H : Type*} {R : Type} [CommRing R] {P : Type} {ind : P → ℤ}
  (M : BrownModel B b H R P ind) (φ : C(B, B')) (hφ : φ b = b') (q : C(E, B'))

/-- **Brown's theorem with pulled-back coefficients over a path component.** Let `φ : B → B'` be a
map with `φ b = b'`, `q : E → B'` any map and `M` a Brown model at `b`; neither `B` nor `B'` need be
path connected. The homology in degree `-n` of the twisted complex of `M` with coefficients in the
pullback `φ^* C_*(F'_q)` of the DG local system of `q` is isomorphic to the cubical singular
homology `H_n` of the part over the path component of `b` of the base change `B ×_{B'} E'_q` along
`φ` of the Moore-path replacement `q' : E'_q → B'` of `q`. When `B` is path connected, that part is
the whole base change, as in `TauCeti.BrownModel.pullbackFibrationHomologyIso`. -/
def pullbackFibrationHomologyIsoPreimagePathComponent (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R φ hφ).obj
          (fibrationLocalSystem R q b')).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of
        ((TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
          pathComponent b))).homology n :=
  isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
      ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R (b := b') (incl q)
        (endpoint_comp_incl q)))) (-n) ≪≫
    (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
      (fibrationLocalSystemPullbackSndMap R (endpoint q) φ hφ)) (-n)).symm ≪≫
    M.fibrationHomologyIsoPreimagePathComponent
      (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom n

/-- **Brown's theorem over a path component, read in the whole base change.** Followed by the map
induced by the inclusion of the part over the path component of `b` into `B ×_{B'} E'_q`, the
isomorphism `TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent` is the
fibration comparison with pulled-back coefficients
`TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap`. -/
@[reassoc]
theorem pullbackFibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap (n : ℕ) :
    (M.pullbackFibrationHomologyIsoPreimagePathComponent φ hφ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtypeVal⟩ :
            C((TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
              pathComponent b, {x : B × MooreReplacement q // φ x.1 = endpoint q x.2})))) n =
      M.pullbackFibrationComparisonHomologyMap φ hφ q n := by
  simp only [pullbackFibrationHomologyIsoPreimagePathComponent,
    pullbackFibrationComparisonHomologyMap, baseChangeComparisonHomologyMap, Iso.trans_hom,
    Iso.symm_hom, isoOfQuasiIsoAt_hom, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) (M.fibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap
    (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom n)

/-- **The fibration comparison with pulled-back coefficients is injective**, whether or not `B` is
path connected. It is Brown's isomorphism over the path component of `b` followed by the inclusion
of the part of `B ×_{B'} E'_q` over that path component
(`TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap`), a
union of path components, whose homology is a direct summand of that of `B ×_{B'} E'_q`. -/
instance mono_pullbackFibrationComparisonHomologyMap (n : ℕ) :
    Mono (M.pullbackFibrationComparisonHomologyMap φ hφ q n) := by
  rw [← pullbackFibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap]
  exact mono_comp' inferInstance (mono_homologyMap_normalizedCubicalChainComplex_map_subtypeVal R
    (S := (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
      pathComponent b) (fun _ _ hyz hy ↦ Joined.mem_pathComponent (hyz.map
        (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom.continuous) hy) n)

end PathComponent

section DirectMap

variable {E B B' : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
  [PathConnectedSpace B] [PathConnectedSpace B'] {b : B} {b' : B'} {H : Type*} {R : Type}
  [CommRing R] {P Q : Type} {ind : P → ℤ} {indQ : Q → ℤ} (M : BrownModel B b H R P ind)
  (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hφ : φ b = b'}

omit [PathConnectedSpace B] [PathConnectedSpace B'] in
/-- The direct map with coefficients in the DG local system of the Moore-path replacement
`q' : E'_q → B'`, followed by the fibration comparison of `q'`, is in homology the fibration
comparison of the base change `B ×_{B'} E'_q → B` followed by the projection to `E'_q`, read
through the quasi-isomorphism of DG local systems of the base change square. -/
private theorem homologyMap_directMap_projFibrationComparisonCochainMap_endpoint
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (q : C(E, B')) (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R (endpoint q) b')) (-n) ≫
        homologyMap (N.projFibrationComparisonCochainMap (endpoint q)) (-n) =
      (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
        (fibrationLocalSystemPullbackSndMap R (endpoint q) φ hφ)) (-n)).inv ≫
        homologyMap (M.projFibrationComparisonCochainMap
          (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom) (-n) ≫
        homologyMap (extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom))
          ComplexShape.embeddingDownNat) (-n) := by
  -- The direct map of the base change square is the map of total spaces in homology.
  have hc := homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap M N ν hk_mem hk
    (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom
    (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))) (-n)
  rw [RowFiniteContinuationCocycle.fibrationDirectMap_eq_comp_directMap,
    homologyMap_comp, homologyMap_comp, homologyMap_comp, Category.assoc] at hc
  rw [Iso.eq_inv_comp, isoOfQuasiIsoAt_hom]
  exact hc

/-- **The direct map with pulled-back coefficients is a map of total spaces.** Let `φ : B → B'` be
a map of path-connected spaces with `φ b = b'`, `q : E → B'` any map, `M` and `N` Brown models at
`b` and `b'`, and `ν` a continuation cocycle from `C_*(Ωφ) ∘ m_M` to `m_N` lifting `φ_* g_M` along
`g_N` up to a homotopy `k`, as given by
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Under the isomorphisms
`H(B; φ^* C_*(F'_q)) ≅ H_n(B ×_{B'} E'_q)` (`TauCeti.BrownModel.pullbackFibrationHomologyIso`) and
`H(B'; C_*(F'_q)) ≅ H_n(E)` (`TauCeti.BrownModel.fibrationHomologyIso`), the
direct map `φ_*` with coefficients in `C_*(F'_q)`
(`TauCeti.RowFiniteContinuationCocycle.directMap`) is the map induced by
`B ×_{B'} E'_q → E'_q → E`, `(y, (e, γ)) ↦ e`. -/
@[reassoc]
theorem homologyMap_directMap_fibrationHomologyIso_hom
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (q : C(E, B')) (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R q b')) (-n) ≫
        (N.fibrationHomologyIso q n).hom =
      (M.pullbackFibrationHomologyIso φ hφ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
          (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom))) n := by
  -- Pass from `q` to its Moore-path replacement `q'`: the comparison of `q` factors through that
  -- of `q'`, and the direct map is natural in the coefficients.
  rw [fibrationHomologyIso_hom, projFibrationComparisonCochainMap_eq_comp_endpoint]
  simp only [homologyMap_comp, Category.assoc]
  rw [← homologyMap_comp_assoc,
    ← RowFiniteContinuationCocycle.coefficientCochainComplexMap_pullback_map_comp_directMap,
    homologyMap_comp_assoc, reassoc_of%
      homologyMap_directMap_projFibrationComparisonCochainMap_endpoint M N ν hk_mem hk q n]
  -- Both sides now begin with the inclusion of `q`, the inverse of the base change square and the
  -- comparison of the base change; split the push-forward along `B ×_{B'} E'_q → E'_q → E` and
  -- move it across the identification of the homology of the reindexed chain complex.
  simp only [pullbackFibrationHomologyIso_hom, fibrationHomologyIso_hom, Category.assoc,
    TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, homologyMap_comp,
    extendHomologyIso_hom_naturality, extendHomologyIso_hom_naturality_assoc]

end DirectMap

section Transition

variable {E B B' X : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace X] {b : B} {b' : B'} {x : X}
  {H : Type*} {R : Type} [CommRing R] {P Q : Type} {ind : P → ℤ} {indQ : Q → ℤ}
  (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hφ : φ b = b'}

/-- The transition lemma `TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIso_hom`
for the Moore-path replacement `q' : E'_q → X` itself, through the quasi-isomorphisms of DG local
systems of its base changes, with the fibration comparisons of the base changes in place of Brown's
isomorphisms, so that neither `B` nor `B'` need be path connected. -/
private theorem homologyMap_directMap_projFibrationComparisonCochainMap_pullbackFst
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (ψ : C(B', X)) (hψ : ψ b' = x) (hχ : (ψ.comp φ) b = x) (q : C(E, X))
    (h : TopCat.of {y : B × MooreReplacement q // (ψ.comp φ) y.1 = endpoint q y.2} ⟶
      TopCat.of {y : B' × MooreReplacement q // ψ y.1 = endpoint q y.2})
    (hsq : (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q))).hom.comp h.hom =
      φ.comp (TopCat.pullbackFst (TopCat.ofHom (ψ.comp φ)) (TopCat.ofHom (endpoint q))).hom)
    (hh : h ≫ TopCat.pullbackSnd (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackSnd (TopCat.ofHom (ψ.comp φ)) (TopCat.ofHom (endpoint q))) (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hψ hφ).hom.app
          (fibrationLocalSystem R (endpoint q) x))) (-n) ≫
      homologyMap (ν.directMap ((DGLocalSystem.pullback R ψ hψ).obj
        (fibrationLocalSystem R (endpoint q) x))) (-n) ≫
        N.baseChangeComparisonHomologyMap ψ hψ q n =
      M.baseChangeComparisonHomologyMap (ψ.comp φ) hχ q n ≫
        homologyMap ((normalizedCubicalChainComplex R).map h) n := by
  simp only [baseChangeComparisonHomologyMap, Category.assoc]
  -- Pasting the base-change squares, in homology.
  have hpaste : homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        (fibrationLocalSystemPullbackSndMap R (endpoint q) (ψ.comp φ) hχ)) (-n) ≫
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hψ hφ).hom.app
          (fibrationLocalSystem R (endpoint q) x))) (-n) =
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemSquareMap R h.hom φ hsq hφ)) (-n) ≫
        homologyMap (M.cocycle.coefficientCochainComplexMap _ _
          ((DGLocalSystem.pullback R φ hφ).map
            (fibrationLocalSystemPullbackSndMap R (endpoint q) ψ hψ))) (-n) := by
    rw [← RowFiniteTwistingCocycle.homologyMap_coefficientCochainComplexMap_comp,
      ← RowFiniteTwistingCocycle.homologyMap_coefficientCochainComplexMap_comp,
      ← DGRightModuleCat.comp_eq_comp, ← DGRightModuleCat.comp_eq_comp,
      fibrationLocalSystemPullbackSndMap_comp_pullbackComp_hom_app R (endpoint q) ψ φ hψ hφ hχ h
        hsq hh]
  -- Paste the base-change squares and move the direct map across the base change along `ψ`.
  rw [Iso.eq_inv_comp, isoOfQuasiIsoAt_hom, reassoc_of% hpaste,
    ν.homologyMap_coefficientCochainComplexMap_pullback_map_comp_directMap_assoc,
    isoOfQuasiIsoAt_hom_inv_id_assoc]
  -- Read the direct map of the square of `h` as the map of total spaces.
  rw [← homologyMap_comp_assoc, ← homologyMap_comp_assoc,
    ← RowFiniteContinuationCocycle.fibrationDirectMap_eq_comp_directMap,
    homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap M N ν hk_mem hk,
    homologyMap_comp_assoc]
  -- The source of `h` is the base change only up to unfolding the coercion of `TopCat.ofHom`,
  -- which `rw` and `simp` do not see through.
  exact congrArg (_ ≫ ·) (extendHomologyIso_hom_naturality
    ((normalizedCubicalChainComplex R).map h) ComplexShape.embeddingDownNat rfl)

/-- **Naturality of the fibration comparison with pulled-back coefficients.** Let `φ : B → B'` be a
map with `φ b = b'`, `ψ : B' → X` and `χ = ψ ∘ φ` maps to a space `X`, `q : E → X` any map, `M` and
`N` Brown models at `b` and `b'`, and `ν` a continuation cocycle lifting `φ` with its homotopy `k`,
as given by `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`; neither `B` nor
`B'` need be path connected. Under the fibration comparisons
`TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap`, the direct map `φ_*` with coefficients
in `ψ^* C_*(F'_q)`, read through `χ^* = φ^* ψ^*`, is the map induced by the map
`h : B ×_X E'_q → B' ×_X E'_q`, `(y, e) ↦ (φ y, e)`, of base changes of the Moore-path replacement
`E'_q → X`. -/
@[reassoc]
theorem homologyMap_directMap_pullbackFibrationComparisonHomologyMap
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (ψ : C(B', X)) (hψ : ψ b' = x) (χ : C(B, X)) (hχ : χ b = x) (hψφ : ψ.comp φ = χ)
    (q : C(E, X))
    (h : TopCat.of {y : B × MooreReplacement q // χ y.1 = endpoint q y.2} ⟶
      TopCat.of {y : B' × MooreReplacement q // ψ y.1 = endpoint q y.2})
    (hh₁ : h ≫ TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackFst (TopCat.ofHom χ) (TopCat.ofHom (endpoint q)) ≫ TopCat.ofHom φ)
    (hh₂ : h ≫ TopCat.pullbackSnd (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackSnd (TopCat.ofHom χ) (TopCat.ofHom (endpoint q))) (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackCompOfEq R ψ φ χ hψ hφ hχ hψφ).hom.app
          (fibrationLocalSystem R q x))) (-n) ≫
      homologyMap (ν.directMap ((DGLocalSystem.pullback R ψ hψ).obj
        (fibrationLocalSystem R q x))) (-n) ≫
        N.pullbackFibrationComparisonHomologyMap ψ hψ q n =
      M.pullbackFibrationComparisonHomologyMap χ hχ q n ≫
        homologyMap ((normalizedCubicalChainComplex R).map h) n := by
  subst hψφ
  simp only [pullbackFibrationComparisonHomologyMap, Category.assoc]
  set e := DGLocalSystem.pullbackComp R ψ φ hψ hφ
  -- Move the inclusion of `q` into its Moore-path replacement across `e`, in homology.
  have hnat : homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        (e.hom.app (fibrationLocalSystem R q x))) (-n) ≫
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullback R φ hφ).map ((DGLocalSystem.pullback R ψ hψ).map
          (fibrationLocalSystemMap R (b := x) (incl q) (endpoint_comp_incl q))))) (-n) =
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _
          ((DGLocalSystem.pullback R (ψ.comp φ) hχ).map
            (fibrationLocalSystemMap R (b := x) (incl q) (endpoint_comp_incl q)))) (-n) ≫
        homologyMap (M.cocycle.coefficientCochainComplexMap _ _
          (e.hom.app (fibrationLocalSystem R (endpoint q) x))) (-n) := by
    rw [← RowFiniteTwistingCocycle.homologyMap_coefficientCochainComplexMap_comp,
      ← RowFiniteTwistingCocycle.homologyMap_coefficientCochainComplexMap_comp,
      ← DGRightModuleCat.comp_eq_comp, ← DGRightModuleCat.comp_eq_comp, e.hom.naturality,
      Functor.comp_map]
  -- Move the inclusion across the direct map and `e`, then apply the transition lemma for the
  -- Moore-path replacement.
  rw [DGLocalSystem.pullbackCompOfEq_rfl,
    ← ν.homologyMap_coefficientCochainComplexMap_pullback_map_comp_directMap_assoc,
    reassoc_of% hnat,
    homologyMap_directMap_projFibrationComparisonCochainMap_pullbackFst M N ν hk_mem hk ψ hψ hχ q
      h (congrArg TopCat.Hom.hom hh₁) hh₂ n]

/-- **Direct maps between stages are maps of homotopy pullbacks.** Let `φ : B → B'` be a map of
path-connected spaces, `ψ : B' → X` and `χ = ψ ∘ φ` maps to a space `X`, `q : E → X` any map, `M`
and `N` Brown models at `b` and `b'`, and `ν` a continuation cocycle lifting `φ` with its homotopy
`k`, as given by `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Under the
isomorphisms `H(B; χ^* C_*(F'_q)) ≅ H_n(B ×_X E'_q)` and `H(B'; ψ^* C_*(F'_q)) ≅ H_n(B' ×_X E'_q)`
(`TauCeti.BrownModel.pullbackFibrationHomologyIso`), the direct map `φ_*` with coefficients in
`ψ^* C_*(F'_q)`, read through `χ^* = φ^* ψ^*`, is the map induced by the map
`h : B ×_X E'_q → B' ×_X E'_q`, `(y, e) ↦ (φ y, e)`, of base changes of the Moore-path
replacement `E'_q → X`. Over bases that are not path connected, the same holds on the parts over
the path components of the base points
(`TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIsoPreimagePathComponent_hom`).
-/
@[reassoc]
theorem homologyMap_directMap_pullbackFibrationHomologyIso_hom [PathConnectedSpace B]
    [PathConnectedSpace B']
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (ψ : C(B', X)) (hψ : ψ b' = x) (χ : C(B, X)) (hχ : χ b = x) (hψφ : ψ.comp φ = χ)
    (q : C(E, X))
    (h : TopCat.of {y : B × MooreReplacement q // χ y.1 = endpoint q y.2} ⟶
      TopCat.of {y : B' × MooreReplacement q // ψ y.1 = endpoint q y.2})
    (hh₁ : h ≫ TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackFst (TopCat.ofHom χ) (TopCat.ofHom (endpoint q)) ≫ TopCat.ofHom φ)
    (hh₂ : h ≫ TopCat.pullbackSnd (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackSnd (TopCat.ofHom χ) (TopCat.ofHom (endpoint q))) (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackCompOfEq R ψ φ χ hψ hφ hχ hψφ).hom.app
          (fibrationLocalSystem R q x))) (-n) ≫
      homologyMap (ν.directMap ((DGLocalSystem.pullback R ψ hψ).obj
        (fibrationLocalSystem R q x))) (-n) ≫
        (N.pullbackFibrationHomologyIso ψ hψ q n).hom =
      (M.pullbackFibrationHomologyIso χ hχ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map h) n := by
  rw [pullbackFibrationHomologyIso_hom_eq_pullbackFibrationComparisonHomologyMap,
    pullbackFibrationHomologyIso_hom_eq_pullbackFibrationComparisonHomologyMap]
  exact homologyMap_directMap_pullbackFibrationComparisonHomologyMap M N ν hk_mem hk ψ hψ χ hχ hψφ q
    h hh₁ hh₂ n

/-- **Direct maps between stages over path components.** Let `φ : B → B'` be a map with
`φ b = b'`, `ψ : B' → X` and `χ = ψ ∘ φ` maps to a space `X`, `q : E → X` any map, `M` and `N`
Brown models at `b` and `b'`, and `ν` a continuation cocycle lifting `φ` with its homotopy `k`, as
given by `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`; neither `B` nor
`B'` need be path connected. Let `h : B ×_X E'_q → B' ×_X E'_q`, `(y, e) ↦ (φ y, e)`, be the map of
base changes of the Moore-path replacement `E'_q → X`, and `h₀` its restriction to the parts over
the path components of `b` and `b'`. Under the isomorphisms of Brown's theorem over these path
components (`TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent`), the direct
map `φ_*` with coefficients in `ψ^* C_*(F'_q)`, read through `χ^* = φ^* ψ^*`, is the map induced by
`h₀`. -/
@[reassoc]
theorem homologyMap_directMap_pullbackFibrationHomologyIsoPreimagePathComponent_hom
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (ψ : C(B', X)) (hψ : ψ b' = x) (χ : C(B, X)) (hχ : χ b = x) (hψφ : ψ.comp φ = χ)
    (q : C(E, X))
    (h : TopCat.of {y : B × MooreReplacement q // χ y.1 = endpoint q y.2} ⟶
      TopCat.of {y : B' × MooreReplacement q // ψ y.1 = endpoint q y.2})
    (hh₁ : h ≫ TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackFst (TopCat.ofHom χ) (TopCat.ofHom (endpoint q)) ≫ TopCat.ofHom φ)
    (hh₂ : h ≫ TopCat.pullbackSnd (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackSnd (TopCat.ofHom χ) (TopCat.ofHom (endpoint q)))
    (h₀ : C((TopCat.pullbackFst (TopCat.ofHom χ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
        pathComponent b,
      (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
        pathComponent b'))
    (hh₀ : ∀ y, (h₀ y).val = h y.val) (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackCompOfEq R ψ φ χ hψ hφ hχ hψφ).hom.app
          (fibrationLocalSystem R q x))) (-n) ≫
      homologyMap (ν.directMap ((DGLocalSystem.pullback R ψ hψ).obj
        (fibrationLocalSystem R q x))) (-n) ≫
        (N.pullbackFibrationHomologyIsoPreimagePathComponent ψ hψ q n).hom =
      (M.pullbackFibrationHomologyIsoPreimagePathComponent χ hχ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h₀)) n := by
  -- The inclusions of the parts over the path components of `b` and `b'`.
  let ι : C((TopCat.pullbackFst (TopCat.ofHom χ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
      pathComponent b, {y : B × MooreReplacement q // χ y.1 = endpoint q y.2}) :=
    ⟨Subtype.val, continuous_subtypeVal⟩
  let ι' : C((TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
      pathComponent b', {y : B' × MooreReplacement q // ψ y.1 = endpoint q y.2}) :=
    ⟨Subtype.val, continuous_subtypeVal⟩
  -- The part over the path component of `b'` is a union of path components of `B' ×_X E'_q`, so
  -- its inclusion is injective in homology, and it suffices to compare both sides after it.
  have : Mono (homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ι')) n) :=
    mono_homologyMap_normalizedCubicalChainComplex_map_subtypeVal R
      (S := (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q))).hom ⁻¹'
        pathComponent b') (fun _ _ hyz hy ↦ Joined.mem_pathComponent (hyz.map
          (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q))).hom.continuous) hy) n
  -- The restriction `h₀` commutes with the inclusions of the parts over the path components.
  have hsq : homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h₀)) n ≫
      homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ι')) n =
      homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ι)) n ≫
        homologyMap ((normalizedCubicalChainComplex R).map h) n := by
    rw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f ↦ homologyMap ((normalizedCubicalChainComplex R).map f) n)
      (TopCat.hom_ext (ContinuousMap.ext hh₀))
  rw [← cancel_mono (homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ι')) n)]
  simp only [Category.assoc]
  -- Read both sides in the whole base changes, where they are the fibration comparisons.
  rw [hsq, pullbackFibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap,
    pullbackFibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap_assoc]
  exact homologyMap_directMap_pullbackFibrationComparisonHomologyMap M N ν hk_mem hk ψ hψ χ hχ hψφ q
    h hh₁ hh₂ n

end Transition

end BrownModel

end TauCeti

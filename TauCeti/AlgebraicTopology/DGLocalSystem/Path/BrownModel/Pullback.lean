/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomotopyEquiv
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap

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
  (`TauCeti.isQuasiIso_fibrationLocalSystemSquareMap_pullbackSnd`);
* over the path-connected `B`, Brown's theorem identifies the homology of `B` with coefficients in
  the DG local system of that base change with the homology of its total space
  (`TauCeti.BrownModel.fibrationHomologyIsoOfPathConnectedSpace`).

No CW structure on `B` or `B'` and no fibration hypothesis on `q` is needed.

The direct map `φ_*` from the homology of `B` with coefficients in `φ^* C_*(F'_q)` to the homology
of `B'` with coefficients in `C_*(F'_q)` (`TauCeti.RowFiniteContinuationCocycle.directMap`), along a
continuation cocycle lifting `φ` between Brown models, is then a map of total spaces: when `B'` is
path connected too, it is the map induced by `B ×_{B'} E'_q → E`, `(y, (e, γ)) ↦ e`
(`TauCeti.BrownModel.homologyMap_directMap_fibrationHomologyIsoOfPathConnectedSpace_hom`). This
combines the identification of direct maps of squares with maps of total spaces
(`TauCeti.BrownModel.homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap`) with
the naturality of the direct map in its coefficients.

This is the form of the fibration theorem with pulled-back coefficients through which Barraud,
Damian, Humilière and Oancea compute, in the proof of their Proposition 5.11, the homology of a
space `Q` with coefficients pulled back along the constant loops `Q → 𝓛₀Q`
(`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop`).

## Main definitions

* `TauCeti.BrownModel.pullbackFibrationHomologyIso`:
  `H^{-n}(φ^* C_*(F'_q) ⊗ K_m) ≅ H_n(B ×_{B'} E'_q)`.

## Main results

* `TauCeti.BrownModel.homologyMap_directMap_fibrationHomologyIsoOfPathConnectedSpace_hom`: the
  direct map with coefficients in `C_*(F'_q)` is the map of total spaces `B ×_{B'} E'_q → E`.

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
instance quasiIso_coefficientCochainComplexMap_fibrationLocalSystemSquareMap_pullbackSnd :
    QuasiIso (M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemSquareMap R
      (p := (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom)
      (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom φ
      (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q)))
      hφ)) :=
  M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_fibrationLocalSystemSquareMap_pullbackSnd
      (isHurewiczFibration_endpoint.{0} q) φ hφ)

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
    (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemSquareMap R
      (p := (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom)
      (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom φ
      (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q)))
      hφ)) (-n)).symm ≪≫
    M.fibrationHomologyIsoOfPathConnectedSpace
      (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom n

/-- `TauCeti.BrownModel.pullbackFibrationHomologyIso` is the map induced by the inclusion of `q`
into its Moore-path replacement, followed by the inverse of the map induced by the base change
square and by the fibration comparison of the base change. -/
theorem pullbackFibrationHomologyIso_hom (n : ℕ) :
    (M.pullbackFibrationHomologyIso φ hφ q n).hom =
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _
          ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R (b := b') (incl q)
            (endpoint_comp_incl q)))) (-n) ≫
        (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemSquareMap R
            (p := (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom)
            (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom φ
            (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom φ)
              (TopCat.ofHom (endpoint q))) hφ)) (-n)).inv ≫
        (M.fibrationHomologyIsoOfPathConnectedSpace
          (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom n).hom :=
  (rfl)

end Pullback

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
        (fibrationLocalSystemSquareMap R
          (p := (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom)
          (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom φ
          (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom φ)
            (TopCat.ofHom (endpoint q))) hφ)) (-n)).inv ≫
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
`H(B'; C_*(F'_q)) ≅ H_n(E)` (`TauCeti.BrownModel.fibrationHomologyIsoOfPathConnectedSpace`), the
direct map `φ_*` with coefficients in `C_*(F'_q)`
(`TauCeti.RowFiniteContinuationCocycle.directMap`) is the map induced by
`B ×_{B'} E'_q → E'_q → E`, `(y, (e, γ)) ↦ e`. -/
@[reassoc]
theorem homologyMap_directMap_fibrationHomologyIsoOfPathConnectedSpace_hom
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
        (N.fibrationHomologyIsoOfPathConnectedSpace q n).hom =
      (M.pullbackFibrationHomologyIso φ hφ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
          (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom))) n := by
  -- Pass from `q` to its Moore-path replacement `q'`, through the naturality of the direct map in
  -- the coefficients, then use the base change square of `q'`.
  rw [fibrationHomologyIsoOfPathConnectedSpace_hom,
    projFibrationComparisonCochainMap_eq_comp_endpoint, homologyMap_comp, homologyMap_comp,
    Category.assoc, ← homologyMap_comp_assoc,
    ← RowFiniteContinuationCocycle.coefficientCochainComplexMap_pullback_map_comp_directMap,
    homologyMap_comp_assoc, Category.assoc, reassoc_of%
      homologyMap_directMap_projFibrationComparisonCochainMap_endpoint M N ν hk_mem hk q n,
    pullbackFibrationHomologyIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, isoOfQuasiIsoAt_hom,
    fibrationHomologyIsoOfPathConnectedSpace_hom]
  simp only [Category.assoc]
  congr 3
  rw [← homologyMap_comp_assoc, ← extendMap_comp, ← CategoryTheory.Functor.map_comp,
    ← TopCat.ofHom_comp, extendHomologyIso_hom_naturality]

end DirectMap

end BrownModel

end TauCeti

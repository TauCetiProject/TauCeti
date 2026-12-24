/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftMap
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Augmentation
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Pullback
public import TauCeti.CategoryTheory.Shift.ShiftMap

/-!
# Umkehr maps on the homology of total spaces, through Brown models

Let `p' ∘ k = g ∘ p` be a commutative square, of maps `p : Z → B` and `p' : Z' → B'` over a based
map `g : (B, b) → (B', b')`, whose morphism of DG local systems `C_*(F'_p) → g^* C_*(F'_{p'})`
(`TauCeti.fibrationLocalSystemSquareMap`) is a quasi-isomorphism. The main example is the base
change `Z = B ×_{B'} Z'` of a Hurewicz fibration `p'`
(`TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`). For Brown models `M` at `b` and `N` at
`b'`, Brown's theorem (`TauCeti.BrownModel.fibrationHomologyIso`) computes `H_n(Z')` as the homology
of `B'` with coefficients in `C_*(F'_{p'})`, and `H_n(Z)` as the homology of `B` with coefficients
in `C_*(F'_p)`, or equally in the pulled-back system `g^* C_*(F'_{p'})`
(`TauCeti.BrownModel.squareFibrationHomologyIso`).

So a cochain map of degree `s`

`u : C(B'; C_*(F'_{p'})) ⟶ C(B; g^* C_*(F'_{p'}))⟦s⟧`

between the twisted complexes of `N` and `M` gives a map `H_n(Z') → H_{n - s}(Z)` on the homology of
the total spaces (`TauCeti.BrownModel.fibrationUmkehrMap`). When `u` is the Umkehr map of the bases,
closed manifolds, then `s = dim B' - dim B`, and this is the base-induced Umkehr map
`H_n(Z') → H_{n + dim B - dim B'}(Z)`. Neither the total spaces nor the fibres need be manifolds.
This file proves the formal properties of the construction, from the
corresponding properties of `u`:

* it is natural in maps of squares over `g` (`TauCeti.BrownModel.fibrationUmkehrMap_naturality`);
* it only depends on the map which `u` induces in homology
  (`TauCeti.BrownModel.fibrationUmkehrMap_congr`);
* it is the identity when `u` is the identification of the coefficients with their pullback along
  the identity (`TauCeti.BrownModel.fibrationUmkehrMap_id`);
* when `s = 0` and `u` followed by a map `d` which is `k_*` on total spaces is multiplication by
  `r`, then the map followed by `k_*` is multiplication by `r`
  (`TauCeti.BrownModel.fibrationUmkehrMap_comp_homologyMap_eq_smul`).

The cocycles of the Brown models are given up to equations `M.cocycle = m`: the cocycle of the Brown
model of a Morse function is the Barraud–Cornea cocycle only through a theorem
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel_cocycle`), and the Umkehr maps of the bases are
defined on the complexes of the Barraud–Cornea cocycles.

## Main definitions

* `TauCeti.BrownModel.fibrationUmkehrMap`: the map `H_n(Z') → H_{n'}(Z)` of a cochain map of
  degree `n - n'`, through Brown's isomorphisms `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq`
  and `TauCeti.BrownModel.squareFibrationHomologyIso`.

## Main results

* `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_hom_fibrationUmkehrMap`: the square which
  characterizes `fibrationUmkehrMap`.
* The naturality, congruence, identity and transfer laws listed above.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7 and 10.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.12).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace TauCeti

universe u

namespace BrownModel

variable {Z Z' W W' B B' : Type u} [TopologicalSpace Z] [TopologicalSpace Z']
  [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace B] [TopologicalSpace B']
  {b : B} {b' : B'} {H H' : Type*} {R : Type u} [CommRing R] {P Q : Type u} {ind : P → ℤ}
  {indQ : Q → ℤ} {p : C(Z, B)} {p' : C(Z', B')} {q : C(W, B)} {q' : C(W', B')}
  {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}
  {m' : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B' b' R)
    (cubicalChainGrading (MooreLoopSpace B' b') R)
    (cubicalChainDifferential (MooreLoopSpace B' b') R) Q indQ}

/-! ### The Umkehr map on total spaces -/

section Umkehr

variable {M : BrownModel B b H R P ind} (hm : M.cocycle = m)
  {N : BrownModel B' b' H' R Q indQ} (hm' : N.cocycle = m')
  {g : C(B, B')} {hg : g b = b'} {k : C(Z, Z')} {hsq : p'.comp k = g.comp p}
  (hk : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R k g hsq hg))
  {s : ℤ}

/-- **The Umkehr map on total spaces.** Let `p' ∘ k = g ∘ p` be a commutative square whose morphism
of DG local systems `C_*(F'_p) → g^* C_*(F'_{p'})` is a quasi-isomorphism, and `u` a cochain map of
degree `s` from the twisted complex over `B'` with coefficients in `C_*(F'_{p'})` to the one over
`B` with coefficients in `g^* C_*(F'_{p'})`. This is the map `H_n(Z') → H_{n'}(Z)`, `n' = n - s`,
which `u` induces under Brown's isomorphisms `H^{-n}(B'; C_*(F'_{p'})) ≅ H_n(Z')`
(`fibrationHomologyIsoOfCocycleEq`) and `H^{-n'}(B; g^* C_*(F'_{p'})) ≅ H_{n'}(Z)`
(`squareFibrationHomologyIso`). -/
def fibrationUmkehrMap [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p')]
    (u : m'.coefficientCochainComplex (fibrationLocalSystem R p' b').isDGRightModule ⟶
      (m.coefficientCochainComplex ((DGLocalSystem.pullback R g hg).obj
        (fibrationLocalSystem R p' b')).isDGRightModule)⟦s⟧) (n n' : ℕ) (hn : (n' : ℤ) + s = n) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Z')).homology n ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n' :=
  (fibrationHomologyIsoOfCocycleEq hm' p' n).inv ≫
    (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap u (-n) (-n') (by omega) ≫
      (squareFibrationHomologyIso hm hk n').hom

variable [QuasiIso (M.projFibrationComparisonCochainMap p)]
  [QuasiIso (N.projFibrationComparisonCochainMap p')]
  (u : m'.coefficientCochainComplex (fibrationLocalSystem R p' b').isDGRightModule ⟶
    (m.coefficientCochainComplex ((DGLocalSystem.pullback R g hg).obj
      (fibrationLocalSystem R p' b')).isDGRightModule)⟦s⟧)

/-- **The square which characterizes the Umkehr map on total spaces**: under Brown's isomorphisms it
is the map which `u` induces in homology. -/
@[reassoc (attr := simp)]
theorem fibrationHomologyIsoOfCocycleEq_hom_fibrationUmkehrMap (n n' : ℕ)
    (hn : (n' : ℤ) + s = n) :
    (fibrationHomologyIsoOfCocycleEq hm' p' n).hom ≫
        fibrationUmkehrMap hm hm' hk u n n' hn =
      (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap u (-n) (-n') (by omega) ≫
        (squareFibrationHomologyIso hm hk n').hom := by
  rw [fibrationUmkehrMap, Iso.hom_inv_id_assoc]

/-- The Umkehr map on total spaces only depends on the map which `u` induces in homology; in
particular chain homotopic maps `u` and `v` have the same Umkehr map. -/
theorem fibrationUmkehrMap_congr
    {u v : m'.coefficientCochainComplex (fibrationLocalSystem R p' b').isDGRightModule ⟶
      (m.coefficientCochainComplex ((DGLocalSystem.pullback R g hg).obj
        (fibrationLocalSystem R p' b')).isDGRightModule)⟦s⟧}
    (n n' : ℕ) (hn : (n' : ℤ) + s = n) (huv : homologyMap u (-n) = homologyMap v (-n)) :
    fibrationUmkehrMap hm hm' hk u n n' hn = fibrationUmkehrMap hm hm' hk v n n' hn := by
  rw [fibrationUmkehrMap, fibrationUmkehrMap, CochainComplex.homologyFunctor_shiftMap_eq,
    CochainComplex.homologyFunctor_shiftMap_eq, huv]

/-- **The Umkehr map on total spaces is natural in maps of squares over `g`.** Let `l : Z → W` over
`B` and `l' : Z' → W'` over `B'` form a map from the square `p' ∘ k = g ∘ p` to the square
`q' ∘ h = g ∘ q`, and let `u` and `v` be cochain maps of degree `s` for the two squares, which
commute with the maps induced by `l'` on the coefficients, as the components of a transformation
natural in the DG local system do. Then `l'_*` followed by the Umkehr map of `v` is the Umkehr map
of `u` followed by `l_*`. -/
@[reassoc]
theorem fibrationUmkehrMap_naturality (n n' : ℕ) (hn : (n' : ℤ) + s = n)
    [QuasiIso (M.projFibrationComparisonCochainMap q)]
    [QuasiIso (N.projFibrationComparisonCochainMap q')]
    {h : C(W, W')} {hsq' : q'.comp h = g.comp q}
    (hh : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h g hsq' hg))
    (l : C(Z, W)) (hl : q.comp l = p) (l' : C(Z', W')) (hl' : q'.comp l' = p')
    (hll' : h.comp l = l'.comp k)
    (v : m'.coefficientCochainComplex (fibrationLocalSystem R q' b').isDGRightModule ⟶
      (m.coefficientCochainComplex ((DGLocalSystem.pullback R g hg).obj
        (fibrationLocalSystem R q' b')).isDGRightModule)⟦s⟧)
    (huv : m'.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R l' hl') ≫ v =
      u ≫ (m.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullback R g hg).map (fibrationLocalSystemMap R l' hl')))⟦s⟧') :
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l')) n ≫
        fibrationUmkehrMap hm hm' hh v n n' hn =
      fibrationUmkehrMap hm hm' hk u n n' hn ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l)) n' := by
  have hS := congrArg (fun w ↦ (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap w
    (-n : ℤ) (-n' : ℤ) (by omega)) huv
  dsimp only at hS
  rw [Functor.shiftMap_comp, Functor.shiftMap_comp', CochainComplex.homologyFunctor_shift_map,
    CochainComplex.homologyFunctor_shift_map] at hS
  rw [← cancel_epi (fibrationHomologyIsoOfCocycleEq hm' p' n).hom,
    fibrationHomologyIsoOfCocycleEq_hom_fibrationUmkehrMap_assoc,
    ← homologyMap_coefficientCochainComplexMap_fibrationHomologyIsoOfCocycleEq_hom_assoc hm' l' hl',
    fibrationHomologyIsoOfCocycleEq_hom_fibrationUmkehrMap,
    ← homologyMap_pullback_map_squareFibrationHomologyIso_hom hm hk hh l hl l' hl' hll',
    reassoc_of% hS]

/-- **The transfer law.** Suppose that `u` has degree `s = 0`, that `d` is a cochain map back, from
the twisted complex over `B` with coefficients in `g^* C_*(F'_{p'})` to the one over `B'` with
coefficients in `C_*(F'_{p'})`, which is the map `k_*` on total spaces, as the direct map of the
square is, and that `u` followed by `d` is multiplication by `r` in homology. Then the Umkehr map of
`u` followed by `k_*` is multiplication by `r` on `H_n(Z')`. -/
@[reassoc]
theorem fibrationUmkehrMap_comp_homologyMap_eq_smul (n : ℕ) (hs : s = 0)
    (d : m.coefficientCochainComplex ((DGLocalSystem.pullback R g hg).obj
        (fibrationLocalSystem R p' b')).isDGRightModule ⟶
      m'.coefficientCochainComplex (fibrationLocalSystem R p' b').isDGRightModule)
    (hd : homologyMap (m.coefficientCochainComplexMap _ _
          (fibrationLocalSystemSquareMap R k g hsq hg) ≫ d) (-n) ≫
        (fibrationHomologyIsoOfCocycleEq hm' p' n).hom =
      (fibrationHomologyIsoOfCocycleEq hm p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n)
    (r : R) (hr : homologyMap (u ≫
      (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ) s hs).hom.app _ ≫ d) (-n) = r • 𝟙 _) :
    fibrationUmkehrMap hm hm' hk u n n (by omega) ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n = r • 𝟙 _ := by
  have := m.quasiIso_coefficientCochainComplexMap _ _ (hm ▸ M.wellFounded) hk
  -- `k_*` read on the homology with pulled-back coefficients is `d`.
  have hd' : (squareFibrationHomologyIso hm hk n).hom ≫
      homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n =
        homologyMap d (-n) ≫ (fibrationHomologyIsoOfCocycleEq hm' p' n).hom := by
    rw [← cancel_epi (homologyMap (m.coefficientCochainComplexMap _ _
      (fibrationLocalSystemSquareMap R k g hsq hg)) (-n)),
      homologyMap_coefficientCochainComplexMap_squareFibrationHomologyIso_hom_assoc, ← hd,
      homologyMap_comp, Category.assoc]
  rw [← cancel_epi (fibrationHomologyIsoOfCocycleEq hm' p' n).hom,
    fibrationHomologyIsoOfCocycleEq_hom_fibrationUmkehrMap_assoc, hd',
    Functor.shiftMap_eq_map_comp_shiftFunctorZero' _ _ hs,
    CochainComplex.homologyFunctor_shift_map, ← homologyMap_comp_assoc, Category.assoc, hr,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]

end Umkehr

section Identity

variable {M : BrownModel B b H R P ind} (hm : M.cocycle = m)

/-- **The Umkehr map along the identity is the identity.** For the identity square of `p : Z → B`, a
cochain map `u` which in homology is the identification `C_*(F'_p) ≅ id^* C_*(F'_p)` of
`TauCeti.DGLocalSystem.pullbackId`, up to the identification of the shift by `s = 0` with the
identity, gives the identity of `H_n(Z)`. -/
theorem fibrationUmkehrMap_id [QuasiIso (M.projFibrationComparisonCochainMap p)]
    (hk : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R (b := b) (.id Z) (.id B)
      (p := p) (p' := p) (by rw [ContinuousMap.comp_id, ContinuousMap.id_comp])
      (ContinuousMap.id_apply b))) {s : ℤ} (hs : s = 0)
    (u : m.coefficientCochainComplex (fibrationLocalSystem R p b).isDGRightModule ⟶
      (m.coefficientCochainComplex
        ((DGLocalSystem.pullback R (.id B) (ContinuousMap.id_apply b)).obj
          (fibrationLocalSystem R p b)).isDGRightModule)⟦s⟧) (n : ℕ)
    (hu : homologyMap u (-n) = homologyMap (m.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackId R).inv.app (fibrationLocalSystem R p b)) ≫
      (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ) s hs).inv.app _) (-n)) :
    fibrationUmkehrMap hm hm hk u n n (by omega) = 𝟙 _ := by
  have hsq : fibrationLocalSystemSquareMap R (b := b) (.id Z) (.id B) (p := p) (p' := p)
      (by rw [ContinuousMap.comp_id, ContinuousMap.id_comp]) (ContinuousMap.id_apply b) =
        (DGLocalSystem.pullbackId R).inv.app (fibrationLocalSystem R p b) := by
    rw [← cancel_mono ((DGLocalSystem.pullbackId R).hom.app (fibrationLocalSystem R p b)),
      fibrationLocalSystemSquareMap_id R (.id Z) (ContinuousMap.comp_id p),
      fibrationLocalSystemMap_id, Iso.inv_hom_id_app]
    rfl
  rw [fibrationUmkehrMap_congr hm hm hk n n _ hu, ← cancel_epi
    (fibrationHomologyIsoOfCocycleEq hm p n).hom,
    fibrationHomologyIsoOfCocycleEq_hom_fibrationUmkehrMap,
    Functor.shiftMap_eq_map_comp_shiftFunctorZero' _ _ hs, Category.assoc,
    ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, ← hsq,
    CochainComplex.homologyFunctor_shift_map]
  simp only [Functor.id_obj, Category.comp_id]
  exact homologyMap_coefficientCochainComplexMap_squareFibrationHomologyIso_hom hm hk n

end Identity

section DirectMap

variable {Z Z' B B' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace B]
  [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*} {R : Type} [CommRing R] {P Q : Type}
  {ind : P → ℤ} {indQ : Q → ℤ} {p : C(Z, B)} {p' : C(Z', B')}
  {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}
  {m' : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B' b' R)
    (cubicalChainGrading (MooreLoopSpace B' b') R)
    (cubicalChainDifferential (MooreLoopSpace B' b') R) Q indQ}
  {M : BrownModel B b H R P ind} (hm : M.cocycle = m) {N : BrownModel B' b' H R Q indQ}
  (hm' : N.cocycle = m')

/-- **Direct maps preserving augmentations are maps of total spaces**, for cocycles equal to those
of the models: for a continuation cocycle `ν` over `g : (B, b) → (B', b')` preserving the
augmentations of the generators of index zero, the map induced by a commutative square
`p' ∘ k = g ∘ p` on the coefficients, followed by the direct map of `ν`, is `k_*` under Brown's
isomorphisms. This is
`TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq`,
and it provides the hypothesis `hd` of
`TauCeti.BrownModel.fibrationUmkehrMap_comp_homologyMap_eq_smul`. -/
theorem homologyMap_directMap_fibrationHomologyIsoOfCocycleEq_hom_of_augmentation_eq
    {g : C(B, B')} {hg : g b = b'}
    (ν : RowFiniteContinuationCocycle (m.map (loopChainMap R g hg)) m')
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)))
    (k : C(Z, Z')) (hsq : p'.comp k = g.comp p) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p')] (n : ℕ) :
    homologyMap (m.coefficientCochainComplexMap _ _ (fibrationLocalSystemSquareMap R k g hsq hg) ≫
        ν.directMap (fibrationLocalSystem R p' b')) (-n) ≫
        (fibrationHomologyIsoOfCocycleEq hm' p' n).hom =
      (fibrationHomologyIsoOfCocycleEq hm p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n := by
  subst hm hm'
  rw [fibrationHomologyIsoOfCocycleEq_rfl, fibrationHomologyIsoOfCocycleEq_rfl,
    ← RowFiniteContinuationCocycle.fibrationDirectMap_eq_comp_directMap]
  exact M.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq N ν hε k hsq n

end DirectMap

end BrownModel

end TauCeti

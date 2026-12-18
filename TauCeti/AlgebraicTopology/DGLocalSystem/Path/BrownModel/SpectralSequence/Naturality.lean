/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.Fibration
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Serre

/-!
# Naturality of Brown's theorem on spectral sequences

Let `C ⊆ B` be a CW complex containing the path component of `b`, and `h : E → E''` a map over
`B`, from `p : E → B` to `p'' : E'' → B`. On the side of the twisted complexes, `h` acts on the
coefficients through the map `C_*(F'_b) → C_*(F''_b)` of DG local systems induced by the map of
fibres (`TauCeti.fibrationLocalSystemMap`), and so on the index spectral sequences
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap`). On the side of the
total spaces it acts on the Serre spectral sequences by push-forward of chains. This file shows that
Brown's comparison of spectral sequences intertwines the two actions:

* for any Brown model, the morphism from the index spectral sequence to the Serre spectral sequence
  on cubical chains of the Moore-path replacement `E' → B`
  (`TauCeti.BrownModel.serreSpectralSequenceMap`) commutes with the actions of `h`, which acts on
  the replacements by `(e, γ) ↦ (h e, γ)` (`TauCeti.MooreReplacement.mapOver`)
  (`TauCeti.BrownModel.serreSpectralSequenceMap_comp_cubicalSerreSpectralSequenceMapOver`);
* for Brown's model of `C` and Serre fibrations `p` and `p''`, the isomorphism from the index
  spectral sequence to the Serre spectral sequence of `p` on singular chains
  (`TauCeti.brownModelFibrationSerreSpectralSequenceIso`) is natural in `h`
  (`TauCeti.brownModelFibrationSerreSpectralSequenceIso_hom_naturality`).

So the action of a map over `B` on the Serre spectral sequence, on every page from the first one
on, is read off from its action on the DG local systems of fibre chains. On the second page:

* the identification of the second page of the Serre spectral sequence on cubical chains of the
  Moore-path replacement with the homology of the classical complex of Brown's cocycle
  (`TauCeti.brownModelSerreSecondPageXIso`) carries the action of `h` to the map induced by the
  morphism of DG local systems of fibre chains on the classical complexes
  (`TauCeti.brownModelSerreSecondPageXIso_hom_naturality`);
* with the naturality of the cellular comparison in the coefficients
  (`TauCeti.brownModelTwistedCellularHomologyIso_hom_naturality`), the identification
  `E²_{n,q} ≅ H_n(C; L|_C)` of `TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`
  carries the action of `h` to the change of coefficients along any morphism `η : L ⟶ L''` of
  local systems that is the map `H_q(F'_b) → H_q(F''_b)` induced by `h` on the fibres at `b`
  (`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`), in every
  column `n ≥ 0` and every row `q`.

For the row `q = 0` and the Serre spectral sequence on singular chains, the corresponding statement
is `TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement

universe u

namespace BrownModel

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] {b : B} {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}
  {C D : Set B} [RelCWComplex C D] (M : BrownModel B b H R P ind)
  (hM : ∀ x, M.comparison x ∈ pathFromChainSkeleton b C H R (ind x))
  (hm : ∀ x y, ind x ≤ ind y → M.cocycle.m x y = 0)

/-- **Brown's comparison of spectral sequences is natural in maps over `B`.** Let `h : E → E''`
be a map over `B`, from `p` to `p''`. The morphism of index spectral sequences induced by the map
of DG local systems `TauCeti.fibrationLocalSystemMap`, followed by the comparison of `p''`, is the
comparison of `p` followed by the morphism of Serre spectral sequences on cubical chains induced by
the map `TauCeti.MooreReplacement.mapOver h hh` of the Moore-path replacements. -/
@[reassoc]
theorem serreSpectralSequenceMap_comp_cubicalSerreSpectralSequenceMapOver {p : C(E, B)}
    {p'' : C(E'', B)} (h : C(E, E'')) (hh : p''.comp h = p) :
    M.serreSpectralSequenceMap p hM hm ≫
        TopCat.cubicalSerreSpectralSequenceMapOver C R (p := TopCat.ofHom (endpoint p))
          (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (mapOver h hh))
          (TopCat.hom_ext (endpoint_comp_mapOver h hh)) =
      M.cocycle.indexSpectralSequenceCoefficientMap _ _ hm (fibrationLocalSystemMap R h hh) ≫
        M.serreSpectralSequenceMap p'' hM hm := by
  have key := M.coefficientCochainComplexMap_comp_fibrationComparisonCochainMap h hh
  dsimp only [TopCat.cubicalSerreSpectralSequenceMapOver, TopCat.cubicalSerreSpectralSequenceMap]
  rw [serreSpectralSequenceMap_def, serreSpectralSequenceMap_def,
    cubicalFilteredSpaceSpectralSequenceMap_def,
    RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_eq,
    ← Abelian.SpectralObject.spectralSequenceMap_comp,
    ← Abelian.SpectralObject.spectralSequenceMap_comp, ← CochainComplex.spectralObjectMap_comp,
    ← CochainComplex.spectralObjectMap_comp]
  congr 2
  ext a : 2
  rw [← cancel_mono (CochainComplex.filtrationFunctorArrow _ _ a)]
  dsimp only [fibrationComparisonFiltrationMap]
  simp only [TopCat.hom_ofHom, NatTrans.comp_app, Category.assoc, chainFiltrationMap_app_comp,
    NatTrans.id_app, Category.comp_id, CochainComplex.filtrationFunctorArrow,
    CochainComplex.filtrationFunctorMap_app_comp_assoc,
    CochainComplex.filtrationFunctorMap_app_comp,
    RowFiniteTwistingCocycle.indexFiltrationCoefficientMap_app_comp_assoc, key]

end BrownModel

section Brown

variable {E E'' B : Type} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] {b : B} {C : Set B} [CWComplex C] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)

/-- **Brown's theorem on spectral sequences for a Serre fibration is natural in maps over `B`.**
Let `C ⊆ B` be a CW complex containing the path component of `b` and `h : E → E''` a map over `B`
between Serre fibrations `p` and `p''`. The isomorphism of
`TauCeti.brownModelFibrationSerreSpectralSequenceIso` from the index spectral sequence of Brown's
model of `C`, with coefficients in the chains on the fibre of the Moore-path replacement, to the
Serre spectral sequence on singular chains carries the morphism of index spectral sequences induced
by the map of DG local systems `TauCeti.fibrationLocalSystemMap` to the morphism of Serre spectral
sequences induced by `h`. -/
@[reassoc]
theorem brownModelFibrationSerreSpectralSequenceIso_hom_naturality {p : C(E, B)}
    {p'' : C(E'', B)} (hp : TopCat.serreFibrations (TopCat.ofHom p))
    (hp'' : TopCat.serreFibrations (TopCat.ofHom p'')) (h : C(E, E'')) (hh : p''.comp h = p) :
    (brownModelFibrationSerreSpectralSequenceIso (H := H) (R := R) τ hC hp).hom ≫
        TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p) (p' := TopCat.ofHom p'')
          (f := TopCat.ofHom h) (TopCat.hom_ext hh) =
      (brownModel H R τ hC).cocycle.indexSpectralSequenceCoefficientMap _ _
          (fun _ _ hle ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le hle)
          (fibrationLocalSystemMap R h hh) ≫
        (brownModelFibrationSerreSpectralSequenceIso τ hC hp'').hom := by
  -- Compose with the isomorphism induced by the inclusion of `p''` into its Moore-path
  -- replacement, and move `h` across the inclusions to the map of replacements.
  have := TopCat.isIso_serreSpectralSequenceMapOver_mooreReplacementIncl (C := C) R hp''
  have hsq : TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p)
        (p' := TopCat.ofHom p'') (f := TopCat.ofHom h) (TopCat.hom_ext hh) ≫
      TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p'')
        (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (incl p''))
        (TopCat.hom_ext (endpoint_comp_incl p'')) =
      TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p)
          (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
          (TopCat.hom_ext (endpoint_comp_incl p)) ≫
        TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom (endpoint p))
          (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (mapOver h hh))
          (TopCat.hom_ext (endpoint_comp_mapOver h hh)) := by
    rw [← filteredSpaceSpectralSequenceMap_comp, ← filteredSpaceSpectralSequenceMap_comp]
    · congr 1
      rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, mapOver_comp_incl]
    all_goals exact fun q x hx ↦ by simpa [mem_preimageSkeleton_iff, ← hh] using hx
  rw [← cancel_mono (TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p'')
      (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (incl p''))
      (TopCat.hom_ext (endpoint_comp_incl p''))), Category.assoc, Category.assoc, hsq,
    brownModelFibrationSerreSpectralSequenceIso_hom_comp_assoc,
    brownModelFibrationSerreSpectralSequenceIso_hom_comp,
    ← filteredSpaceCubicalSpectralSequenceIso_hom_naturality,
    BrownModel.serreSpectralSequenceMap_comp_cubicalSerreSpectralSequenceMapOver_assoc]

/-- **The second page of the Serre spectral sequence through Brown's model is natural in maps over
`B`.** Let `h : E → E''` be a map over `B`, from `p` to `p''`. The identifications
`TauCeti.brownModelSerreSecondPageXIso` of the second pages of the Serre spectral sequences on
cubical chains of the Moore-path replacements with the homology of the classical complexes of
Brown's cocycle carry the morphism of Serre spectral sequences induced by
`TauCeti.MooreReplacement.mapOver h hh` to the map induced on homology by the morphism of classical
complexes of `TauCeti.fibrationLocalSystemMap`, which applies the map
`H^{i + 2j + 1}(C_*(F'_b)) → H^{i + 2j + 1}(C_*(F''_b))` of fibre chains to every value of a
family. -/
@[reassoc]
theorem brownModelSerreSecondPageXIso_hom_naturality {p : C(E, B)} {p'' : C(E'', B)}
    (h : C(E, E'')) (hh : p''.comp h = p) (i j : ℤ) :
    ((TopCat.cubicalSerreSpectralSequenceMapOver C R (p := TopCat.ofHom (endpoint p))
          (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (mapOver h hh))
          (TopCat.hom_ext (endpoint_comp_mapOver h hh))).hom 3).f (i, j) ≫
        (brownModelSerreSecondPageXIso (H := H) τ hC p'' i j).hom =
      (brownModelSerreSecondPageXIso (H := H) τ hC p i j).hom ≫
        HomologicalComplex.homologyMap ((brownModel H R τ hC).cocycle.indexCohomologyComplexMap _ _
          (fun _ _ hle ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le hle) (i + 2 * j + 1)
          (fibrationLocalSystemMap R h hh)) (j + 1) := by
  have hsq := BrownModel.serreSpectralSequenceMap_comp_cubicalSerreSpectralSequenceMapOver
    (brownModel H R τ hC) (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
    (fun _ _ hle ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le hle) h hh
  rw [← brownModelSerreSpectralSequenceIso_hom, ← brownModelSerreSpectralSequenceIso_hom] at hsq
  have hsq' : TopCat.cubicalSerreSpectralSequenceMapOver C R (p := TopCat.ofHom (endpoint p))
        (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (mapOver h hh))
        (TopCat.hom_ext (endpoint_comp_mapOver h hh)) ≫
        (brownModelSerreSpectralSequenceIso (H := H) τ hC p'').inv =
      (brownModelSerreSpectralSequenceIso (H := H) τ hC p).inv ≫
        (brownModel H R τ hC).cocycle.indexSpectralSequenceCoefficientMap _ _
          (fun _ _ hle ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le hle)
          (fibrationLocalSystemMap R h hh) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hsq, Iso.inv_hom_id_assoc]
  have hsq₃ := congrArg (fun φ ↦ (φ.hom 3).f (i, j)) hsq'
  simp only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] at hsq₃
  simp only [brownModelSerreSecondPageXIso_eq, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.comp_map, SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map]
  rw [reassoc_of% hsq₃, Category.assoc]
  open RowFiniteTwistingCocycle in
  rw [indexSpectralSequenceCoefficientMap_hom_three_f_comp_secondPageXIsoCohomology_hom]

/-- **The second page of the Serre spectral sequence with local coefficients is natural in maps
over `B`.** Let `h : E → E''` be a map over `B`, from `p` to `p''`, and let `L` and `L''` be local
systems on `B` whose fibres at `b` are identified, by `e` and `e''`, with the homology
`H_q(F'_b)` and `H_q(F''_b)` of the fibres of the Moore-path replacements, as representations of
the fundamental group. Let `η : L ⟶ L''` intertwine `e` and `e''` with the map
`H_q(F'_b) → H_q(F''_b)` induced by `h`. Then the identifications
`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology` of the second pages
`E²_{n,q}` of the Serre spectral sequences on cubical chains of the Moore-path replacements with
`H_n(C; L|_C)` and `H_n(C; L''|_C)` carry the morphism of Serre spectral sequences induced by
`TauCeti.MooreReplacement.mapOver h hh` to the change of coefficients along the restriction of
`η` to `C`, in every column `n ≥ 0` and every row. -/
@[reassoc]
theorem cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality
    {L L'' : LocalCoefficientSystem.{0, 0, 0} R (TopCat.of B)} {p : C(E, B)} {p'' : C(E'', B)}
    (h : C(E, E'')) (hh : p''.comp h = p) (i j : ℤ) (n : ℕ) (hn : (n : ℤ) = j + 1)
    (e : (L.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1)))
    (e'' : (L''.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p'' b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1)))
    (η : L ⟶ L'')
    (hη : ∀ x, e'' (η.app (FundamentalGroupoid.mk b) x) =
      DGRightModuleHom.cohomologyGradingMap
        (hM := cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (hN := cubicalChainModule_isDGRightModule (Fiber p'' b) (MooreLoopSpace B b) R)
        (fibrationLocalSystemMap R h hh) (i + 2 * j + 1) (e x)) :
    -- The default proof of the page bound `2 ≤ 3` by `lia` times out in this context, so the
    -- bound is proved directly.
    ((TopCat.cubicalSerreSpectralSequenceMapOver C R (p := TopCat.ofHom (endpoint p))
          (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (mapOver h hh))
          (TopCat.hom_ext (endpoint_comp_mapOver h hh))).hom 3 (by decide)).f (i, j) ≫
        (cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p'' i j n hn e'').hom =
      (cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p i j n hn e).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
            η) n := by
  simp only [cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_eq, Iso.trans_hom,
    Category.assoc]
  rw [brownModelSerreSecondPageXIso_hom_naturality_assoc,
    brownModelTwistedCellularHomologyIso_hom_naturality_assoc (X := TopCat.of B) τ PUnit.{1} hC _
      _ e e'' _ η hη,
    twistedCellularSingularHomologyIso_hom_naturality_coefficient]

end Brown

end TauCeti

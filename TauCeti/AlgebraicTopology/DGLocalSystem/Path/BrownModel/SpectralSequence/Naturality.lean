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
on, is read off from its action on the DG local systems of fibre chains. On the second page this
identifies the action of `h` with a change of coefficients, in every row `q`:

* through Brown's model, the map induced by `h` on the second page is the map induced on the
  homology of the classical complex of Brown's cocycle by the map of fibre chains, applied to every
  coefficient (`TauCeti.brownModelSerreSecondPageXIso_hom_naturality`);
* let `η : L ⟶ K` be a morphism of local systems on `B` matching the identifications of the fibres
  `L_b` and `K_b` with the homology `H_q(F'_b)` and `H_q(F''_b)` of the fibres with the map induced
  by `h`. Under the identifications `E²_{n,q} ≅ H_n(C; L|_C)` and `E²_{n,q} ≅ H_n(C; K|_C)` of
  `TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`, the map induced by `h` on
  the second page is the change of coefficients along `η`
  (`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`). This
  combines the first statement with the naturality in the coefficients of the identification of
  the classical complex with the cellular chains
  (`TauCeti.brownModelTwistedCellularHomologyIso_hom_naturality`).

On Serre spectral sequences, a map over `B` commutes with the inclusions of `p` and `p''` into
their Moore-path replacements, where it acts by `TauCeti.MooreReplacement.mapOver`
(`TauCeti.TopCat.serreSpectralSequenceMapOver_comp_serreSpectralSequenceMapOver_incl`). This carries
statements about the replacements to the Serre spectral sequences of `p` and `p''` themselves, on
singular chains: so the naturality of
`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology` is carried to the identification
of the whole second page of a Serre fibration
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`). For the row
`q = 0` the corresponding statement is
`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`.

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

section MooreReplacement

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] {C D : Set B} [RelCWComplex C D] (R : Type u) [Ring R]

/-- **The inclusions into the Moore-path replacements commute with a map over `B` on Serre spectral
sequences.** For a map `h : E → E''` over `B`, from `p` to `p''`, the morphism of Serre spectral
sequences induced by `h` followed by the one induced by the inclusion of `p''` into its Moore-path
replacement is the morphism induced by the inclusion of `p` followed by the one induced by the map
`TauCeti.MooreReplacement.mapOver h hh` of the replacements. -/
@[reassoc]
theorem TopCat.serreSpectralSequenceMapOver_comp_serreSpectralSequenceMapOver_incl
    {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E'')) (hh : p''.comp h = p) :
    TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p) (p' := TopCat.ofHom p'')
        (f := TopCat.ofHom h) (TopCat.hom_ext hh) ≫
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

end MooreReplacement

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
  rw [← cancel_mono (TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p'')
      (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (incl p''))
      (TopCat.hom_ext (endpoint_comp_incl p''))), Category.assoc, Category.assoc,
    TopCat.serreSpectralSequenceMapOver_comp_serreSpectralSequenceMapOver_incl,
    brownModelFibrationSerreSpectralSequenceIso_hom_comp_assoc,
    brownModelFibrationSerreSpectralSequenceIso_hom_comp,
    ← filteredSpaceCubicalSpectralSequenceIso_hom_naturality,
    BrownModel.serreSpectralSequenceMap_comp_cubicalSerreSpectralSequenceMapOver_assoc]


open RowFiniteTwistingCocycle in
/-- **The second page through Brown's model is natural in maps over `B`.** Let `C ⊆ B` be a CW
complex containing the path component of `b` and `h : E → E''` a map over `B`, from `p` to `p''`.
Under the identifications `TauCeti.brownModelSerreSecondPageXIso` of the second page of the Serre
spectral sequences on cubical chains of the Moore-path replacements with the homology of the
classical complexes of Brown's cocycle on the cohomology of the fibre chains, the map induced by `h`
on the second page is the map induced on homology by the map of fibre chains
`TauCeti.fibrationLocalSystemMap`, applied to every coefficient
(`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplexMap`). -/
@[reassoc]
theorem brownModelSerreSecondPageXIso_hom_naturality {p : C(E, B)} {p'' : C(E'', B)}
    (h : C(E, E'')) (hh : p''.comp h = p) (i j : ℤ) :
    ((TopCat.cubicalSerreSpectralSequenceMapOver (B := TopCat.of B) C R
        (p := TopCat.ofHom (endpoint p)) (p' := TopCat.ofHom (endpoint p''))
        (f := TopCat.ofHom (mapOver h hh)) (TopCat.hom_ext (endpoint_comp_mapOver h hh))).hom 3).f
        (i, j) ≫
        (brownModelSerreSecondPageXIso (C := C) (H := H) (R := R) τ hC p'' i j).hom =
      (brownModelSerreSecondPageXIso (C := C) (H := H) (R := R) τ hC p i j).hom ≫
        HomologicalComplex.homologyMap ((brownModel H R τ hC).cocycle.indexCohomologyComplexMap
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
          (cubicalChainModule_isDGRightModule (Fiber p'' b) (MooreLoopSpace B b) R)
          (fun _ _ hle ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le hle) (i + 2 * j + 1)
          (fibrationLocalSystemMap R h hh)) (j + 1) := by
  -- Brown's comparison of `p''` after the map of Moore-path replacements, read through the
  -- inverses of the two comparisons.
  have key := (brownModelSerreSpectralSequenceIso (H := H) (R := R) τ hC p).inv ≫=
    BrownModel.serreSpectralSequenceMap_comp_cubicalSerreSpectralSequenceMapOver_assoc
      (brownModel H R τ hC) (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
      (fun _ _ hle ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le hle) h hh
      (brownModelSerreSpectralSequenceIso (H := H) (R := R) τ hC p'').inv
  rw [← brownModelSerreSpectralSequenceIso_hom, ← brownModelSerreSpectralSequenceIso_hom,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at key
  have key3 := congrArg (fun φ ↦ (φ.hom 3).f (i, j)) key
  simp only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] at key3
  rw [brownModelSerreSecondPageXIso_eq, brownModelSerreSecondPageXIso_eq, Iso.trans_hom,
    Iso.trans_hom, Category.assoc,
    ← indexSpectralSequenceCoefficientMap_hom_three_f_comp_secondPageXIsoCohomology_hom]
  simp only [Functor.mapIso_hom, Iso.symm_hom, Functor.comp_map,
    SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map]
  rw [reassoc_of% key3]

/-- **The second page of the Serre spectral sequence is homology with local coefficients, naturally
in maps over `B`.** Let `C ⊆ B` be a CW complex containing the path component of `b` and
`h : E → E''` a map over `B`, from `p` to `p''`. Let `η : L ⟶ K` be a morphism of local systems on
`B` matching the identifications `e` of `L_b` with the homology `H_q(F'_b)` of the fibre of the
Moore-path replacement of `p` and `e''` of `K_b` with `H_q(F''_b)` with the map induced by `h` on
the homology of the fibres: `η_b ∘ e⁻¹ = e''⁻¹ ∘ H_q(h)`. Then under the identifications
`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology` of `E²_{n,q}` with
`H_n(C; L|_C)` and with `H_n(C; K|_C)`, the map induced by `h` on the second page of the Serre
spectral sequences on cubical chains of the Moore-path replacements is the change of coefficients
along `η`. -/
@[reassoc]
theorem cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality
    {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E'')) (hh : p''.comp h = p)
    {L K : LocalCoefficientSystem.{0, 0, 0} R (TopCat.of B)} (η : L ⟶ K) (i j : ℤ) (n : ℕ)
    (hn : (n : ℤ) = j + 1)
    (e : (L.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1)))
    (e'' : (K.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p'' b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1)))
    (hη : ∀ v, η.app (FundamentalGroupoid.mk b) (e.symm v) =
      e''.symm ((fibrationLocalSystemMap (b := b) R h hh).cohomologyGradingMap (i + 2 * j + 1) v)) :
    -- The page bound `2 ≤ 3` is given as a term: its default tactic would run before the
    -- coefficients `e''` of the right-hand factor are elaborated.
    ((TopCat.cubicalSerreSpectralSequenceMapOver (B := TopCat.of B) C R
        (p := TopCat.ofHom (endpoint p)) (p' := TopCat.ofHom (endpoint p''))
        (f := TopCat.ofHom (mapOver h hh)) (TopCat.hom_ext (endpoint_comp_mapOver h hh))).hom 3
        (Int.le.intro 1 rfl)).f (i, j) ≫
        (cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology (C := C) (R := R) (L := K) τ hC
          p'' i j n hn e'').hom =
      (cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology (C := C) (R := R) (L := L) τ hC p
          i j n hn e).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (Y := TopCat.of B)
            (ContinuousMap.subtypeVal C)).map η) n := by
  rw [cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_eq,
    cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_eq, Iso.trans_hom, Iso.trans_hom,
    Iso.trans_hom, Iso.trans_hom, brownModelSerreSecondPageXIso_hom_naturality_assoc,
    brownModelTwistedCellularHomologyIso_hom_naturality_assoc (X := TopCat.of B) τ PUnit.{1} hC _ e
      _ e'' (fibrationLocalSystemMap R h hh) η hη n (j + 1) hn,
    twistedCellularSingularHomologyIso_hom_naturality_coefficient, Category.assoc, Category.assoc]

end Brown

end TauCeti

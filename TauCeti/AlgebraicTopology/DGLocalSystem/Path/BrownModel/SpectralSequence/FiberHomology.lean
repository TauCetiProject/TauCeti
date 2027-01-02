/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.Naturality
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Cubical.FilteredSpace
public import TauCeti.AlgebraicTopology.Singular.Fibration.MooreReplacement
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv

/-!
# The second page of the Serre spectral sequence of a fibration

Let `p : E → B` be a Serre fibration and `C ⊆ B` a CW complex containing the path component of
a point `b`. The classical computation of the second page of the Serre spectral sequence of `p`,
with the local system of fibre homology `H_q(F) : b' ↦ H_q(p⁻¹(b'); R)` and path transport as its
monodromy, is

`E²_{n,q} ≅ H_n(C; H_q(F)|_C)`.

This file proves it in every column `n ≥ 0` and every row `q ≥ 0`, for the Serre spectral
sequence of `p` itself on singular chains
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`), with the same local system
`TauCeti.TopCat.serreFiberLocalSystemOn` as the identifications of the column `n = 0`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`) and of the row `q = 0`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`), which hold for every
Serre fibration over a relative CW complex but only along that column or row. So for a Serre
fibration over a CW base the whole second page is `E²_{n,q} ≅ H_n(C; H_q(F)|_C)`.

The identification is first made for a Hurewicz fibration
(`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology`), as the
composite of:

* the isomorphism of the Serre spectral sequence of `p` with that of its Moore-path replacement
  `E' → B`, induced by the fibre homotopy equivalence `E → E'`
  (`TauCeti.FiberHomotopyEquiv.isIso_serreSpectralSequenceMapOver`), and the comparison of
  simplicial with cubical chains (`TauCeti.filteredSpaceCubicalSpectralSequenceIso`);
* the identification of the second page of the Serre spectral sequence on cubical chains of
  `E' → B`, in every column, with the homology of `C` with coefficients in any local system
  `L` whose fibre at `b` is the homology of the fibre `F'_b` as a representation of the fundamental
  group (`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`), which goes through
  Brown's model of `C`;
* a change of coefficients (`TopPair.twistedHomologyCoefficientIso`).

The local system `L` is the one of fibre homology. For a lifting function `Λ` of `p`, the
homology of `C_*(F'_b)` in degree `-q` is the homology `H_q(p⁻¹(b))` of the fibre, with the
fundamental group acting through the transport of `Λ`
(`TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq`), and the local system of transport
of `Λ` on cubical chains is the local system of fibre homology of the Serre fibration `p` on
singular chains (`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`). A Hurewicz
fibration has a lifting function (`TauCeti.IsHurewiczFibration.nonempty_liftingFunction`); the
statement does not depend on its choice.

A Serre fibration need not have a lifting function, and the inclusion `E → E'` into its Moore-path
replacement need not be a fibre homotopy equivalence. It is still a weak homotopy equivalence on
every fibre, so it induces an isomorphism of Serre spectral sequences
(`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver_mooreReplacementIncl`) and an isomorphism of
the local systems of fibre homology
(`TauCeti.TopCat.isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl`). The end point map
`E' → B` is a Hurewicz fibration (`TauCeti.MooreReplacement.isHurewiczFibration_endpoint`), so
the identification for Hurewicz fibrations applies to it, and these two isomorphisms carry it to
`p` (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`).

The identification is natural in maps over `B`. A map `h : E → E''` over `B` between Serre
fibrations acts on `E²_{n,q}` as the change of coefficients along the morphism
`H_q(p⁻¹(b'); R) ⟶ H_q(p''⁻¹(b'); R)` of local systems of fibre homology that it induces
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`), in every
column and every row. For Hurewicz fibrations
(`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`)
this combines the naturality of Brown's identification on cubical chains of the Moore-path
replacements (`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`)
with the naturality of the identification of the cohomology of the fibre chains with fibre homology
(`TauCeti.fiberLocalSystemCohomologyEquiv_fiberLocalSystemMap_app`) and of the comparison of
simplicial and cubical fibre homology
(`CommSq.serreFiberLocalSystemMap_comp_serreFiberLocalSystemIsoFiberLocalSystem_hom`).
A Serre fibration is then reduced to its Moore-path replacement, on which `h` acts by
`TauCeti.MooreReplacement.mapOver`.

## Main definitions

* `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology`: for a Hurewicz
  fibration `p`, the object `E²_{n,q}` of the second page of the Serre spectral sequence is
  `H_n(C; H_q(F)|_C)`, in every column `n` and every row `q`, through a lifting function of `p`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`: the same for a Serre
  fibration `p`, through its Moore-path replacement.

## Main results

* `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology_eq`,
  `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology_eq`: the isomorphisms are the
  composites of the comparisons above.
* `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`,
  `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`: they carry
  the map induced on the second page by a map over `B` to the change of coefficients along the
  induced morphism of local systems of fibre homology.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, *Spectral Sequences*, Chapter 1, Theorem 1.3 and its form with local coefficients.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

open MooreReplacement

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] (R : Type u) [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

namespace IsHurewiczFibration

/-- **The second page of the Serre spectral sequence of a Hurewicz fibration.** Let `C ⊆ B` be a
CW complex containing the path component of `b`, with Moore paths `τ` from `b` to the centres of
its cells, and `p : E → B` a Hurewicz fibration. The object at `pq` of the second page (Mathlib's
page `3`) of the Serre spectral sequence of `p` on singular chains, with `pq.2 = n - 1` and
`pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, is the singular homology
`H_n(C; H_q(F)|_C)` of `C` with coefficients in the local system of fibre homology
`b' ↦ H_q(p⁻¹(b'); R)` of `p`, restricted to `C`. This holds in every column `n` and every row
`q`. -/
def serreSpectralSequenceSecondPageXIsoTwistedHomology (hp : IsHurewiczFibration.{u} p)
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((TopCat.serreSpectralSequence C (TopCat.ofHom p) (ModuleCat.of R R)).page 3).X pq ≅
      (complexBasePair C).twistedHomology
        (TopCat.serreFiberLocalSystemOn (B := TopCat.of B) C R
          (mem_serreFibrations (p := TopCat.ofHom p) hp) q) n :=
  let Λ : LiftingFunction (TopCat.ofHom p).hom := hp.nonempty_liftingFunction.some
  haveI := (fiberHomotopyEquiv hp).isIso_serreSpectralSequenceMapOver (C := C) (ModuleCat.of R R)
    (p := TopCat.ofHom p) (p' := TopCat.ofHom (endpoint p))
  ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
      (asIso (TopCat.serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p)
        (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (fiberHomotopyEquiv hp).toFun)
        (TopCat.hom_ext (fiberHomotopyEquiv hp).comp_toFun)) ≪≫
        (filteredSpaceCubicalSpectralSequenceIso R
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p)))).symm) ≪≫
    cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p pq.1 pq.2 n (by lia)
      (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ b q (by lia)) ≪≫
    (complexBasePair C).twistedHomologyCoefficientIso
      ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).mapIso
        (TopCat.serreFiberLocalSystemIsoFiberLocalSystem
          (mem_serreFibrations (p := TopCat.ofHom p) hp) q Λ R).symm)
      n

/-- `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology` is the
composite, on the second page, of the isomorphism of Serre spectral sequences induced by the fibre
homotopy equivalence `TauCeti.MooreReplacement.fiberHomotopyEquiv` from `p` to its Moore-path
replacement and of the inverse of the comparison
`TauCeti.filteredSpaceCubicalSpectralSequenceIso` of cubical and simplicial chains, followed by
`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology` for the identification
`TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq` of the coefficients with fibre
homology, and the change of coefficients along
`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`, all for the lifting function of `p`
chosen by `TauCeti.IsHurewiczFibration.nonempty_liftingFunction`. -/
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_eq (hp : IsHurewiczFibration.{u} p)
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    hp.serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC n q pq hb ha =
      haveI := (fiberHomotopyEquiv hp).isIso_serreSpectralSequenceMapOver (C := C)
        (ModuleCat.of R R)
        (p := TopCat.ofHom p) (p' := TopCat.ofHom (endpoint p))
      ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
          (asIso (TopCat.serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p)
            (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (fiberHomotopyEquiv hp).toFun)
            (TopCat.hom_ext (fiberHomotopyEquiv hp).comp_toFun)) ≪≫
            (filteredSpaceCubicalSpectralSequenceIso R
              (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p)))).symm) ≪≫
        cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p pq.1 pq.2 n (by lia)
          (fiberLocalSystemCohomologyRepresentationEquivOfEq R
            (p := TopCat.ofHom p) hp.nonempty_liftingFunction.some b q (by lia)) ≪≫
        (complexBasePair C).twistedHomologyCoefficientIso
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).mapIso
            (TopCat.serreFiberLocalSystemIsoFiberLocalSystem
              (mem_serreFibrations (p := TopCat.ofHom p) hp) q hp.nonempty_liftingFunction.some
              R).symm)
          n :=
  (rfl)

end IsHurewiczFibration

namespace TopCat

/-- **The second page of the Serre spectral sequence of a Serre fibration.** Let `C ⊆ B` be a CW
complex containing the path component of `b`, with Moore paths `τ` from `b` to the centres of its
cells, and `p : E → B` a Serre fibration. The object at `pq` of the second page (Mathlib's page
`3`) of the Serre spectral sequence of `p` on singular chains, with `pq.2 = n - 1` and
`pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, is the singular homology
`H_n(C; H_q(F)|_C)` of `C` with coefficients in the local system of fibre homology
`b' ↦ H_q(p⁻¹(b'); R)` of `p`, restricted to `C`. This holds in every column `n` and every row
`q`. -/
def serreSpectralSequenceSecondPageXIsoTwistedHomology (hp : serreFibrations (TopCat.ofHom p))
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((serreSpectralSequence C (TopCat.ofHom p) (ModuleCat.of R R)).page 3).X pq ≅
      (complexBasePair C).twistedHomology
        (serreFiberLocalSystemOn (B := TopCat.of B) C R hp q) n :=
  haveI := isIso_serreSpectralSequenceMapOver_mooreReplacementIncl (C := C) (ModuleCat.of R R) hp
  have := isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl (B := TopCat.of B) C R hp q
  (((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
      (asIso (serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p)
        (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
        (TopCat.hom_ext (endpoint_comp_incl p)))) :
      ((serreSpectralSequence C (TopCat.ofHom p) (ModuleCat.of R R)).page 3).X pq ≅
        ((serreSpectralSequence C (TopCat.ofHom (endpoint p)) (ModuleCat.of R R)).page 3).X pq) ≪≫
    (isHurewiczFibration_endpoint p).serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC n q
      pq hb ha ≪≫
    (complexBasePair C).twistedHomologyCoefficientIso
      (asIso (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp
        (mem_serreFibrations_endpoint p) (TopCat.hom_ext (endpoint_comp_incl p)) q)).symm n

/-- `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology` is the composite, on the
second page, of the isomorphism of Serre spectral sequences induced by the inclusion `E → E'` of
`p` into its Moore-path replacement, of
`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology` for the end point
map `E' → B`, and of the change of coefficients along the inverse of the isomorphism of local
systems of fibre homology induced by the inclusion. -/
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_eq
    (hp : serreFibrations (TopCat.ofHom p)) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp n q pq hb ha =
      haveI := isIso_serreSpectralSequenceMapOver_mooreReplacementIncl (C := C)
          (ModuleCat.of R R) hp
      haveI := isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl (B := TopCat.of B) C R hp q
      (((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
          (asIso (serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p)
            (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
            (TopCat.hom_ext (endpoint_comp_incl p)))) :
          ((serreSpectralSequence C (TopCat.ofHom p) (ModuleCat.of R R)).page 3).X pq ≅
            ((serreSpectralSequence C (TopCat.ofHom (endpoint p))
                (ModuleCat.of R R)).page 3).X pq) ≪≫
        (isHurewiczFibration_endpoint p).serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC
          n q pq hb ha ≪≫
        (complexBasePair C).twistedHomologyCoefficientIso
          (asIso (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp
            (mem_serreFibrations_endpoint p) (TopCat.hom_ext (endpoint_comp_incl p)) q)).symm n :=
  (rfl)

end TopCat

section Naturality

variable {E'' : Type u} [TopologicalSpace E''] {p'' : C(E'', B)}

/-- The morphism of local systems of cubical fibre homology induced by a map `h` over `B`, for
lifting functions `Λ` and `Λ''` of `p` and `p''`. -/
private def fiberLocalSystemMapOver (Λ : LiftingFunction (TopCat.ofHom p).hom)
    (Λ'' : LiftingFunction (TopCat.ofHom p'').hom) (h : C(E, E'')) (hh : p''.comp h = p) (q : ℕ) :
    fiberLocalSystem Λ R q ⟶ fiberLocalSystem Λ'' R q :=
  CommSq.fiberLocalSystemMap
      (⟨by rw [Category.comp_id]; exact TopCat.hom_ext hh⟩ :
        CommSq (TopCat.ofHom h) (TopCat.ofHom p) (TopCat.ofHom p'') (𝟙 (TopCat.of B)))
      Λ Λ'' R q ≫
    (LocalCoefficientSystem.pullbackIdIso.{u, u, u} (R := R) (TopCat.of B)).hom.app
      (fiberLocalSystem Λ'' R q)

omit [T2Space B] in
/-- Under the identifications of fibre homology with the cohomology of the DG local systems, the
morphism `fiberLocalSystemMapOver` is the map induced by `TauCeti.fibrationLocalSystemMap`. -/
private theorem fiberLocalSystemMapOver_app_symm (Λ : LiftingFunction (TopCat.ofHom p).hom)
    (Λ'' : LiftingFunction (TopCat.ofHom p'').hom) (h : C(E, E'')) (hh : p''.comp h = p) (q : ℕ)
    {k : ℤ} (hk : k = -(q : ℤ))
    (v : (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).cohomologyGrading
      k) :
    (fiberLocalSystemMapOver R Λ Λ'' h hh q).app (FundamentalGroupoid.mk b)
        ((fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ b q hk).symm v) =
      (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ'' b q hk).symm
        ((fibrationLocalSystemMap (b := b) R h hh).cohomologyGradingMap k v) := by
  have sq : CommSq (TopCat.ofHom h) (TopCat.ofHom p) (TopCat.ofHom p'') (𝟙 (TopCat.of B)) :=
    ⟨by rw [Category.comp_id]; exact TopCat.hom_ext hh⟩
  -- The identity `pullbackIdIso` factor does not change the value at `b`.
  have happ (y) : (fiberLocalSystemMapOver R Λ Λ'' h hh q).app (FundamentalGroupoid.mk b) y =
      (sq.fiberLocalSystemMap Λ Λ'' R q).app (FundamentalGroupoid.mk b) y := by
    rw [fiberLocalSystemMapOver, NatTrans.comp_app,
      LocalCoefficientSystem.pullbackIdIso_hom_app_app]
    rfl
  apply EquivLike.injective (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ'' b q hk)
  rw [Representation.Equiv.apply_symm_apply]
  refine Subtype.ext ?_
  rw [coe_fiberLocalSystemCohomologyRepresentationEquivOfEq_apply,
    DGRightModuleHom.coe_cohomologyGradingMap_apply, happ,
    fiberLocalSystemCohomologyEquiv_fiberLocalSystemMap_app,
    ← coe_fiberLocalSystemCohomologyRepresentationEquivOfEq_apply R Λ b q hk,
    Representation.Equiv.apply_symm_apply]
  -- The map of `sq.fiberLocalSystemMap` is `TopCat.Hom.hom (TopCat.ofHom h)`, which is `h`.
  simp only [TopCat.hom_ofHom]

omit [T2Space B] [CWComplex C] in
/-- Restricted to `C`, `fiberLocalSystemMapOver` corresponds to
`TauCeti.TopCat.serreFiberLocalSystemOnMap` under the comparisons of simplicial and cubical fibre
homology. -/
private theorem pullback_map_fiberLocalSystemMapOver_comp
    (hp : TopCat.serreFibrations (TopCat.ofHom p))
    (hp'' : TopCat.serreFibrations (TopCat.ofHom p''))
    (Λ : LiftingFunction (TopCat.ofHom p).hom) (Λ'' : LiftingFunction (TopCat.ofHom p'').hom)
    (h : C(E, E'')) (hh : p''.comp h = p) (q : ℕ) :
    (LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
        (fiberLocalSystemMapOver R Λ Λ'' h hh q) ≫
      (LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
        (TopCat.serreFiberLocalSystemIsoFiberLocalSystem hp'' q Λ'' R).inv =
      (LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
          (TopCat.serreFiberLocalSystemIsoFiberLocalSystem hp q Λ R).inv ≫
        TopCat.serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp hp'' (TopCat.hom_ext hh) q := by
  have sq : CommSq (TopCat.ofHom h) (TopCat.ofHom p) (TopCat.ofHom p'') (𝟙 (TopCat.of B)) :=
    ⟨by rw [Category.comp_id]; exact TopCat.hom_ext hh⟩
  -- On `B`, this is the naturality of the comparison of simplicial and cubical fibre homology.
  have hB : fiberLocalSystemMapOver R Λ Λ'' h hh q ≫
      (TopCat.serreFiberLocalSystemIsoFiberLocalSystem hp'' q Λ'' R).inv =
      (TopCat.serreFiberLocalSystemIsoFiberLocalSystem hp q Λ R).inv ≫
        sq.serreFiberLocalSystemMap hp hp'' (ModuleCat.of R R) q ≫
        (LocalCoefficientSystem.pullbackIdIso.{u, u, u} (R := R) (TopCat.of B)).hom.app
          (TopCat.serreFiberLocalSystem hp'' (ModuleCat.of R R) q) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, fiberLocalSystemMapOver,
      ← reassoc_of% (sq.serreFiberLocalSystemMap_comp_serreFiberLocalSystemIsoFiberLocalSystem_hom
        hp hp'' q Λ Λ'' R), Category.assoc]
    congr 1
    exact (LocalCoefficientSystem.pullbackIdIso (TopCat.of B)).hom.naturality
      (TopCat.serreFiberLocalSystemIsoFiberLocalSystem hp'' q Λ'' R).hom
  rw [← Functor.map_comp, hB, Functor.map_comp, TopCat.serreFiberLocalSystemOnMap_def,
    TopCat.serreFiberLocalSystemMapOver_def]
  -- The two sides differ only in the implicit target object of the composite:
  -- `TopCat.serreFiberLocalSystemOn C R hp'' q` on the right restricts along
  -- `⟨Subtype.val, continuous_subtypeVal⟩`, the left along `ContinuousMap.subtypeVal C`, which is
  -- the same map by definition.
  rfl

omit [CWComplex C] in
/-- On Serre spectral sequences, a map `h` over `B` followed by the inclusion of `p''` into its
Moore-path replacement and the comparison with cubical chains is the inclusion of `p`, the
comparison with cubical chains, and the map `mapOver h hh` of the Moore-path replacements. -/
private theorem serreSpectralSequenceMapOver_comp_comp_inv_eq {D : Set B} [RelCWComplex C D]
    (h : C(E, E'')) (hh : p''.comp h = p) :
    TopCat.serreSpectralSequenceMapOver C
        (ModuleCat.of R R) (p := TopCat.ofHom p) (p' := TopCat.ofHom p'')
        (f := TopCat.ofHom h) (TopCat.hom_ext hh) ≫
      TopCat.serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p'')
        (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (incl p''))
        (TopCat.hom_ext (endpoint_comp_incl p'')) ≫
      (filteredSpaceCubicalSpectralSequenceIso R
        (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p'')))).inv =
      TopCat.serreSpectralSequenceMapOver C (ModuleCat.of R R) (p := TopCat.ofHom p)
          (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
          (TopCat.hom_ext (endpoint_comp_incl p)) ≫
        (filteredSpaceCubicalSpectralSequenceIso R
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p)))).inv ≫
        TopCat.cubicalSerreSpectralSequenceMapOver C R (p := TopCat.ofHom (endpoint p))
          (p' := TopCat.ofHom (endpoint p'')) (f := TopCat.ofHom (mapOver h hh))
          (TopCat.hom_ext (endpoint_comp_mapOver h hh)) := by
  rw [TopCat.serreSpectralSequenceMapOver_comp_serreSpectralSequenceMapOver_incl_assoc (D := D)
      (ModuleCat.of R R)
    h hh]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, filteredSpaceCubicalSpectralSequenceIso_hom_naturality,
    Iso.inv_hom_id_assoc]

namespace IsHurewiczFibration

/-- **The second page of the Serre spectral sequence of a Hurewicz fibration, as homology with
local coefficients, is natural in maps over the base.** Let `h : E → E''` be a map over `B`
between Hurewicz fibrations `p` and `p''`. The identifications `E²_{n,q} ≅ H_n(C; H_q(F)|_C)` of
`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology` carry the morphism
of Serre spectral sequences induced by `h` to the change of coefficients along the morphism
`TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems of fibre homology, which acts on
the fibre over each point `b` of `C` by the map `H_q(p⁻¹(b); R) ⟶ H_q(p''⁻¹(b); R)` induced by
`h`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality
    (hp : IsHurewiczFibration.{u} p) (hp'' : IsHurewiczFibration.{u} p'') (h : C(E, E''))
    (hh : p''.comp h = p) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    ((TopCat.serreSpectralSequenceMapOver C
        (ModuleCat.of R R) (p := TopCat.ofHom p) (p' := TopCat.ofHom p'')
        (f := TopCat.ofHom h) (TopCat.hom_ext hh)).hom 3).f pq ≫
        (hp''.serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC n q pq hb ha).hom =
      (hp.serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC n q pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          (TopCat.serreFiberLocalSystemOnMap (B := TopCat.of B) C R
            (mem_serreFibrations (p := TopCat.ofHom p) hp)
            (mem_serreFibrations (p := TopCat.ofHom p'') hp'') (TopCat.hom_ext hh) q) n := by
  obtain ⟨i, j⟩ := pq
  have hSS := congrArg (fun φ ↦ (φ.hom 3).f (i, j))
    (serreSpectralSequenceMapOver_comp_comp_inv_eq (C := C) R h hh)
  simp only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] at hSS
  rw [serreSpectralSequenceSecondPageXIsoTwistedHomology_eq,
    serreSpectralSequenceSecondPageXIsoTwistedHomology_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, Functor.comp_map,
    fiberHomotopyEquiv_toFun,
    SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map, SpectralSequence.comp_hom,
    HomologicalComplex.comp_f, TopPair.twistedHomologyCoefficientIso_hom, Category.assoc]
  -- On the second pages: Brown's identification is natural in `h`, with the coefficients changed
  -- along the morphism of local systems of cubical fibre homology induced by `h`.
  have hk : i + 2 * j + 1 = -(q : ℤ) := by simp only at hb ha; lia
  have key := cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality
    (C := C) τ hC h hh
    (fiberLocalSystemMapOver R hp.nonempty_liftingFunction.some hp''.nonempty_liftingFunction.some
      h hh q) i j n (by simp only at hb; lia)
    (fiberLocalSystemCohomologyRepresentationEquivOfEq R (p := TopCat.ofHom p)
      hp.nonempty_liftingFunction.some b q hk)
    (fiberLocalSystemCohomologyRepresentationEquivOfEq R (p := TopCat.ofHom p'')
      hp''.nonempty_liftingFunction.some b q hk) ?hη
  case hη => exact fiberLocalSystemMapOver_app_symm R _ _ h hh q hk
  -- The definitions compose through `X pq = X (pq.1, pq.2)`, and the target
  -- `TopCat.serreFiberLocalSystemOn` restricts along `⟨Subtype.val, continuous_subtypeVal⟩` while
  -- Brown's identification on `C` restricts along `ContinuousMap.subtypeVal C`. These agree only
  -- definitionally, so `rw` cannot abstract the composites and the remaining steps use `erw`.
  erw [reassoc_of% hSS, reassoc_of% key]
  -- On the coefficients: the cubical and simplicial morphisms of fibre homology correspond.
  have hcoef := pullback_map_fiberLocalSystemMapOver_comp (C := C) R
    (mem_serreFibrations (p := TopCat.ofHom p) hp)
    (mem_serreFibrations (p := TopCat.ofHom p'') hp'')
    (hp.nonempty_liftingFunction.some : LiftingFunction (TopCat.ofHom p).hom)
    (hp''.nonempty_liftingFunction.some : LiftingFunction (TopCat.ofHom p'').hom) h hh q
  have hcoef' := ((complexBasePair C).twistedHomologyCoefficientMap_comp _ _ _ n).symm.trans
    ((congrArg (fun φ ↦ (complexBasePair C).twistedHomologyCoefficientMap φ n) hcoef).trans
      ((complexBasePair C).twistedHomologyCoefficientMap_comp _ _ _ n))
  erw [hcoef']
  -- What remains is a reassociation, but its implicit objects mix the same two presentations of
  -- the inclusion `C → B`, so `rw [Category.assoc]` does not apply and `rfl` closes it.
  rfl

end IsHurewiczFibration

namespace TopCat

/-- **The second page of the Serre spectral sequence of a Serre fibration, as homology with local
coefficients, is natural in maps over the base.** Let `C ⊆ B` be a CW complex containing the path
component of `b` and `h : E → E''` a map over `B` between Serre fibrations `p` and `p''`. The
identifications `E²_{n,q} ≅ H_n(C; H_q(F)|_C)` of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology` carry the morphism of Serre
spectral sequences induced by `h` to the change of coefficients along the morphism
`TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems of fibre homology, which acts on
the fibre over each point `b'` of `C` by the map `H_q(p⁻¹(b'); R) ⟶ H_q(p''⁻¹(b'); R)` induced by
`h`. This holds in every column `n` and every row `q`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality
    (hp : serreFibrations (TopCat.ofHom p)) (hp'' : serreFibrations (TopCat.ofHom p''))
    (h : C(E, E'')) (hh : p''.comp h = p) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    ((serreSpectralSequenceMapOver C
        (ModuleCat.of R R) (p := TopCat.ofHom p) (p' := TopCat.ofHom p'')
        (f := TopCat.ofHom h) (TopCat.hom_ext hh)).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp'' n q pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp n q pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp hp'' (TopCat.hom_ext hh) q) n := by
  -- Move `h` across the inclusions into the Moore-path replacements, where it acts by the map
  -- `mapOver h hh` between Hurewicz fibrations.
  have hSS := congrArg (fun φ ↦ (φ.hom 3).f pq)
    (serreSpectralSequenceMapOver_comp_serreSpectralSequenceMapOver_incl (C := C) (D := ∅)
      (ModuleCat.of R R) h hh)
  simp only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] at hSS
  -- On the coefficients, the inclusions commute with `h` and `mapOver h hh`.
  have hcoef : serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp
        (mem_serreFibrations_endpoint p) (TopCat.hom_ext (endpoint_comp_incl p)) q ≫
        serreFiberLocalSystemOnMap (B := TopCat.of B) C R (mem_serreFibrations_endpoint p)
          (mem_serreFibrations_endpoint p'') (TopCat.hom_ext (endpoint_comp_mapOver h hh)) q =
      serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp hp'' (TopCat.hom_ext hh) q ≫
        serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp'' (mem_serreFibrations_endpoint p'')
          (TopCat.hom_ext (endpoint_comp_incl p'')) q := by
    rw [serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnMap,
      serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnMap]
    congr 1
    exact TopCat.hom_ext (mapOver_comp_incl h hh)
  have := isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl (B := TopCat.of B) C R hp q
  have := isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl (B := TopCat.of B) C R hp'' q
  have hcoef' : serreFiberLocalSystemOnMap (B := TopCat.of B) C R (mem_serreFibrations_endpoint p)
        (mem_serreFibrations_endpoint p'') (TopCat.hom_ext (endpoint_comp_mapOver h hh)) q ≫
        inv (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp''
          (mem_serreFibrations_endpoint p'') (TopCat.hom_ext (endpoint_comp_incl p'')) q) =
      inv (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp
          (mem_serreFibrations_endpoint p) (TopCat.hom_ext (endpoint_comp_incl p)) q) ≫
        serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp hp'' (TopCat.hom_ext hh) q := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, hcoef, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [serreSpectralSequenceSecondPageXIsoTwistedHomology_eq,
    serreSpectralSequenceSecondPageXIsoTwistedHomology_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, Functor.comp_map,
    SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map,
    TopPair.twistedHomologyCoefficientIso_hom, asIso_inv, Category.assoc]
  rw [reassoc_of% hSS,
    IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality_assoc R
      τ hC (isHurewiczFibration_endpoint p) (isHurewiczFibration_endpoint p'') (mapOver h hh)
      (endpoint_comp_mapOver h hh),
    ← TopPair.twistedHomologyCoefficientMap_comp, ← TopPair.twistedHomologyCoefficientMap_comp,
    hcoef']

end TopCat

end Naturality

end TauCeti

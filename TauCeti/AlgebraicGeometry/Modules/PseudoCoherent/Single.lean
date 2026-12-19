/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Affine
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Complex

import TauCeti.Algebra.Module.PseudoCoherent.Homology
import TauCeti.AlgebraicGeometry.Cohomology.SectionsHomology
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
import TauCeti.CategoryTheory.ObjectProperty.Homology

/-!
# Pseudo-coherent complexes concentrated in one degree

An `𝒪_X`-module `F` on a scheme `X`, placed in a single degree `n`, is a pseudo-coherent object of
the derived category `D(𝒪_X)` if and only if `F` is a pseudo-coherent module sheaf, that is, `F` has
local resolutions `⋯ → 𝒪_U^{a₁} → 𝒪_U^{a₀} → F|_U → 0` by free modules of finite rank
(`TauCeti.AlgebraicGeometry.PseudoCoherence.isPseudoCoherentComplex_singleFunctor_obj_iff`;
compare Stacks, Section 36.10, Tag 08E4).

The forward direction, `isPseudoCoherentComplex_singleFunctor_obj`, places the local resolutions
in nonpositive degrees. For the converse, a pseudo-coherent `F[-n]` is represented, on an affine
open `U`, by a bounded above complex `P` of free `𝒪_U`-modules of finite rank, whose cohomology is
that of `F[-n]`: `P` is exact outside degree `n` and `Hⁿ(P) ≅ F|_U`. On an affine scheme global
sections are exact on quasi-coherent modules, so `Γ(U, P)` is a bounded above complex of finite
free `Γ(U, 𝒪_U)`-modules, exact outside degree `n`, with `Hⁿ(Γ(U, P)) ≅ Γ(U, F)`. This module is
pseudo-coherent by `TauCeti.Huber.IsPseudoCoherentOver.homology`, and a quasi-coherent module on
an affine scheme with pseudo-coherent global sections has a finite free resolution.

## Main results

* `AlgebraicGeometry.Scheme.Modules.hasFiniteFreeResolution_homology`: on an affine scheme, the
  cohomology sheaf `Hⁿ(P)` of a bounded above complex `P` of free modules of finite rank that is
  exact outside degree `n` has a finite free resolution.
* `TauCeti.AlgebraicGeometry.PseudoCoherence.isPseudoCoherentComplex_singleFunctor_obj_iff`: a
  module sheaf placed in one degree is a pseudo-coherent complex if and only if it is a
  pseudo-coherent module sheaf.

## References

* [Stacks: Section 36.10](https://stacks.math.columbia.edu/tag/08E4), pseudo-coherent complexes
  on schemes, and Stacks, Section 15.66, pseudo-coherent modules and complexes.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

open TauCeti.AlgebraicGeometry.Scheme.Modules
  (preservesLeftHomologyOf_sectionsFunctor_of_isQuasicoherent)

/-- On an affine scheme, let `P` be a bounded above complex of free modules of finite rank that is
exact in every degree except `n`. Then its cohomology sheaf `Hⁿ(P)` has a finite free resolution:
global sections take `P` to a complex of finite free modules with the same cohomology, whose
cohomology in degree `n` is pseudo-coherent. -/
theorem hasFiniteFreeResolution_homology [IsAffine X] (P : CochainComplex X.Modules ℤ) (N n : ℤ)
    [P.IsStrictlyLE N]
    (hfree : ∀ i, ∃ ι : Type u, Finite ι ∧
      Nonempty (P.X i ≅ SheafOfModules.free (R := X.ringCatSheaf) ι))
    (hP : ∀ i ≠ n, P.ExactAt i) : (P.homology n).HasFiniteFreeResolution := by
  have hqc (i : ℤ) : (P.X i).IsQuasicoherent := by
    obtain ⟨ι, _, ⟨e⟩⟩ := hfree i
    exact (isQuasicoherent X).prop_of_iso e.symm (isPseudoCoherent_free ι).isQuasicoherent
  have : (P.homology n).IsQuasicoherent :=
    (isQuasicoherent X).prop_homology_of_prop_X_prev_X_next P n (hqc _) (hqc _) (hqc _)
  let G := sectionsFunctor (⊤ : X.Opens)
  -- Global sections preserve the cohomology of `P`, a complex of quasi-coherent modules.
  have (i : ℤ) : G.PreservesLeftHomologyOf (P.sc i) := by
    have : (P.sc i).X₁.IsQuasicoherent := hqc _
    have : (P.sc i).X₂.IsQuasicoherent := hqc i
    exact preservesLeftHomologyOf_sectionsFunctor_of_isQuasicoherent _
  let PΓ := (G.mapHomologicalComplex _).obj P
  let e (i : ℤ) : PΓ.homology i ≅ G.obj (P.homology i) := (P.sc i).mapHomologyIso G
  have : CochainComplex.IsStrictlyLE PΓ N := (CochainComplex.isStrictlyLE_iff _ N).2 fun i hi ↦
    G.map_isZero (P.isZero_of_isStrictlyLE N i hi)
  -- The terms of `Γ(X, P)` are finite free modules.
  have hfree' (i : ℤ) : Module.Free Γ(X, ⊤) (PΓ.X i) ∧ Module.Finite Γ(X, ⊤) (PΓ.X i) := by
    obtain ⟨ι, _, ⟨e'⟩⟩ := hfree i
    let e'' : PΓ.X i ≃ₗ[Γ(X, ⊤)]
        Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X ι).obj, ⊤) :=
      (G.mapIso e').toLinearEquiv
    exact ⟨.of_equiv e''.symm, .equiv e''.symm⟩
  refine hasFiniteFreeResolution_of_isPseudoCoherentOver_sections
    ((TauCeti.Huber.IsPseudoCoherentOver.homology PΓ N n (fun i ↦ (hfree' i).2)
      (fun i ↦ have := (hfree' i).1; inferInstance) fun i hi ↦ ?_).of_equiv (e n).toLinearEquiv)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (G.map_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hP i hi))).of_iso
    (e i)

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.PseudoCoherence

open _root_.AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- **A module sheaf in one degree is a pseudo-coherent complex if and only if it is
pseudo-coherent.** For an `𝒪_X`-module `F` and `n : ℤ`, the object `F[-n]` of `D(𝒪_X)` is
pseudo-coherent exactly when `F` has local resolutions by free modules of finite rank (Stacks,
Section 36.10, Tag 08E4). -/
theorem isPseudoCoherentComplex_singleFunctor_obj_iff (F : X.Modules) (n : ℤ) :
    IsPseudoCoherentComplex ((singleFunctor X.Modules n).obj F) ↔ F.IsPseudoCoherent := by
  refine ⟨fun h ↦ isPseudoCoherent_iff.2 fun x ↦ ?_,
    fun hF ↦ isPseudoCoherentComplex_singleFunctor_obj hF n⟩
  obtain ⟨U, hU, hx, P, ⟨N, hN⟩, hfree, ⟨e⟩⟩ := h.exists_isAffineOpen x
  let := HasDerivedCategory.standard U.toScheme.Modules
  have : IsAffine U.toScheme := hU
  -- `P` and `F|_U` placed in degree `n` are isomorphic in `D(𝒪_U)`, so have the same cohomology.
  let G := F.restrict U.ι
  let e' : Q.obj P ≅ Q.obj ((HomologicalComplex.single _ (.up ℤ) n).obj G) :=
    e.symm ≪≫ ((restrictFunctor U.ι).mapDerivedCategorySingleFunctor n).app F ≪≫
      (singleFunctorIsoCompQ _ n).app G
  let eH (i : ℤ) : P.homology i ≅ ((HomologicalComplex.single _ (.up ℤ) n).obj G).homology i :=
    ((homologyFunctorFactors _ i).app P).symm ≪≫ (homologyFunctor _ i).mapIso e' ≪≫
      (homologyFunctorFactors _ i).app _
  refine ⟨U, hx, (hasFiniteFreeResolution_homology P N n hfree fun i hi ↦ ?_).of_iso
    (eH n ≪≫ HomologicalComplex.singleObjHomologySelfIso _ n G)⟩
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.isZero_single_obj_homology _ n G i hi).of_iso (eH i)

end TauCeti.AlgebraicGeometry.PseudoCoherence

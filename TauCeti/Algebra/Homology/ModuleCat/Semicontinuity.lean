/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.KernelQuotient
public import TauCeti.RingTheory.Spectrum.Prime.Semicontinuity

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Semicontinuity of the fibre homology of a complex of modules

Let `K` be a complex of modules over a commutative ring `R`. For a prime `p` of `R`, extending
scalars to the residue field `κ(p)` gives the fibre `κ(p) ⊗_R K`, a complex of `κ(p)`-vector
spaces. This file shows that if the term of `K` in degree `j` is a finite `R`-module and the next
term is projective, then the dimension of the homology of `κ(p) ⊗_R K` in degree `j` is an upper
semicontinuous function of `p ∈ Spec R`
(`HomologicalComplex.upperSemicontinuous_finrank_homology_extendScalars`).

This is the form in which the algebraic semicontinuity theorem
`LinearMap.upperSemicontinuous_finrank_fiber_homology` applies to a complex in `ModuleCat R`,
whose base change is taken with `ModuleCat.extendScalars`. In particular it applies in every degree
to a complex of finite projective modules, such as one computing the cohomology of the fibres of a
flat family of coherent sheaves.

The cardinal rank of fibre homology is defined at every prime, even for infinite-dimensional
fibres. It is preserved by pullback of prime spectra along any ring map and is computed by
the homology after extension to any field-valued point at the prime.

The homology in degree `j` is the homology of the short complex of the terms in degrees
`c.prev j`, `j` and `c.next j` (`HomologicalComplex.homologyIsoSc'`); after extension of scalars
this is identified, through `ModuleCat.extendScalarsAlgebraMapIso`, with the short complex of the
base changes `κ(p) ⊗_R K.X i` of the terms, whose homology is computed by kernels and ranges
(`CategoryTheory.ShortComplex.moduleCatHomologyIso`).

## Main results

* `HomologicalComplex.finrank_homology_extendScalars_eq`: the dimension of the fibre homology in
  this kernel modulo image form.
* `HomologicalComplex.upperSemicontinuous_finrank_homology_extendScalars`: upper semicontinuity
  of the dimension of the fibre homology.
* `HomologicalComplex.fiberHomologyRank`: cardinal rank of the homology over the residue field.
* `HomologicalComplex.fiberHomologyRank_extendScalars`: invariance of fibre rank under pullback.
* `HomologicalComplex.rank_homology_extendScalars_eq_fiberHomologyRank`: computation of fibre
  rank at field-valued points.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, the proof of Theorem III.12.8.
* D. Mumford, *Abelian Varieties*, §5, Corollary (a).
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)


/-- The fibre homology dimension of `K` in degree `j` agrees with that of the kernel modulo
image form. -/
lemma finrank_homology_extendScalars_eq {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (p : PrimeSpectrum R) :
    finrank p.asIdeal.ResidueField
        ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
          c).obj K).homology j) =
      finrank p.asIdeal.ResidueField
        ((LinearMap.ker ((K.d j k).hom.baseChange p.asIdeal.ResidueField)).map
          (LinearMap.range ((K.d i j).hom.baseChange p.asIdeal.ResidueField)).mkQ) := by
  exact (K.homologyExtendScalarsLinearEquiv p.asIdeal.ResidueField hi hk).finrank_eq

/-- **Semicontinuity of fibre homology.** Let `K` be a complex of modules over a commutative ring
`R` whose term in degree `j` is finite and whose term in the next degree is projective. Then the
dimension of the homology in degree `j` of the fibre `κ(p) ⊗_R K` is an upper semicontinuous
function of `p ∈ Spec R`. -/
theorem upperSemicontinuous_finrank_homology_extendScalars {j k : ι} (hk : c.next j = k)
    [Module.Finite R (K.X j)] [Module.Projective R (K.X k)] :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology j) := by
  convert LinearMap.upperSemicontinuous_finrank_fiber_homology (K.d (c.prev j) j).hom
    (K.d j k).hom K.hom_d_comp_hom_d using 2 with p
  exact K.finrank_homology_extendScalars_eq rfl hk p

/-- A finite term gives finite homology after extending scalars to a Noetherian ring. -/
theorem finite_homology_extendScalars {S : Type u} [CommRing S] [IsNoetherianRing S]
    (f : R →+* S) (i : ι) [Module.Finite R (K.X i)] :
    Module.Finite S
      ((((ModuleCat.extendScalars f).mapHomologicalComplex c).obj K).homology i) := by
  let L := ((ModuleCat.extendScalars f).mapHomologicalComplex c).obj K
  have : Module.Finite S (L.sc i).X₂ := ModuleCat.finite_extendScalars_obj f (K.X i)
  exact (L.sc i).finite_homology

/-- Extending the coefficient field of a complex preserves the cardinal rank of its homology. -/
theorem rank_homology_extendScalars_comp {F E : Type u} [Field F] [Field E]
    (f : R →+* F) (g : F →+* E) (i : ι) :
    Module.rank E
        ((((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex c).obj K).homology i) =
      Module.rank F
        ((((ModuleCat.extendScalars f).mapHomologicalComplex c).obj K).homology i) := by
  let : Algebra F E := g.toAlgebra
  let G := ModuleCat.extendScalars (algebraMap F E)
  let L := ((ModuleCat.extendScalars f).mapHomologicalComplex c).obj K
  rw [← RingHom.algebraMap_toAlgebra g]
  let e := (Functor.mapHomologicalComplexCompIso
    (ModuleCat.extendScalarsComp f (algebraMap F E)).symm c).app K
  let eH := HomologicalComplex.homologyMapIso e i
  let eG := (G.mapHomologicalComplexCompHomologyFunctorIso c i).app L
  exact (((eH.symm ≪≫ eG) ≪≫
    (ModuleCat.extendScalarsAlgebraMapIso (S := E) (L.homology i))).toLinearEquiv.rank_eq).trans
      (by rw [Module.rank_baseChange, Cardinal.lift_id])

/-- The cardinal-valued rank of the homology after extending scalars to the residue field. -/
noncomputable def fiberHomologyRank (i : ι) (p : PrimeSpectrum R) : Cardinal.{u} :=
  Module.rank p.asIdeal.ResidueField
    ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
      c).obj K).homology i)

/-- Compute the rank using the homology of the native extension of scalars. -/
theorem fiberHomologyRank_def (i : ι) (p : PrimeSpectrum R) :
    K.fiberHomologyRank i p =
      Module.rank p.asIdeal.ResidueField
        ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
          c).obj K).homology i) := by
  rw [fiberHomologyRank]

/-- In a finite term, the cardinal fibre homology rank is the natural-number dimension. -/
theorem fiberHomologyRank_eq_finrank (i : ι) (p : PrimeSpectrum R) [Module.Finite R (K.X i)] :
    K.fiberHomologyRank i p = (finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i) : Cardinal) := by
  have := K.finite_homology_extendScalars (algebraMap R p.asIdeal.ResidueField) i
  rw [K.fiberHomologyRank_def, Module.finrank_eq_rank]

/-- The homology of a fibre vanishes exactly when its cardinal rank is zero. -/
theorem fiberHomologyRank_eq_zero_iff (i : ι) (p : PrimeSpectrum R) :
    K.fiberHomologyRank i p = 0 ↔
      Subsingleton ((((ModuleCat.extendScalars
        (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex c).obj K).homology i) := by
  rw [K.fiberHomologyRank_def, rank_zero_iff]

/-- Extending a complex to another ring preserves the fibre homology cardinal rank at the
image of each prime. No flatness of the ring map is needed. -/
@[simp]
theorem fiberHomologyRank_extendScalars {S : Type u} [CommRing S] (f : R →+* S) (i : ι)
    (p : PrimeSpectrum S) :
    fiberHomologyRank
      (((ModuleCat.extendScalars f).mapHomologicalComplex c).obj K)
      i p = K.fiberHomologyRank i (PrimeSpectrum.comap f p) := by
  let q := PrimeSpectrum.comap f p
  let g := Ideal.ResidueField.map q.asIdeal p.asIdeal f (PrimeSpectrum.comap_asIdeal f p)
  let k := algebraMap S p.asIdeal.ResidueField
  have hcomp : g.comp (algebraMap R q.asIdeal.ResidueField) = k.comp f := by
    ext r
    exact Ideal.ResidueField.map_algebraMap q.asIdeal p.asIdeal f
      (PrimeSpectrum.comap_asIdeal f p) r
  let e := (Functor.mapHomologicalComplexCompIso
    (ModuleCat.extendScalarsComp f k).symm c).app K
  rw [fiberHomologyRank_def, fiberHomologyRank_def]
  refine (HomologicalComplex.homologyMapIso e i).toLinearEquiv.rank_eq.trans ?_
  rw [← hcomp]
  exact K.rank_homology_extendScalars_comp (algebraMap R q.asIdeal.ResidueField) g i

/-- A field-valued point computes the same homology cardinal rank as the residue field at its
kernel. The field of definition can be larger than the residue field. -/
theorem rank_homology_extendScalars_eq_fiberHomologyRank {F : Type u} [Field F]
    (f : R →+* F) {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f) (i : ι) :
    Module.rank F ((((ModuleCat.extendScalars f).mapHomologicalComplex c).obj
      K).homology i) = K.fiberHomologyRank i p := by
  let : Algebra R F := f.toAlgebra
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower p.asIdeal hp.symm
  have hf : f = (algebraMap p.asIdeal.ResidueField F).comp (algebraMap R p.asIdeal.ResidueField) :=
    IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField F
  rw [hf, K.fiberHomologyRank_def]
  exact K.rank_homology_extendScalars_comp _ _ i

end HomologicalComplex

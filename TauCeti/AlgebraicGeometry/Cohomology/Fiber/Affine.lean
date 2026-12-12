/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Comparison with affine residue fibres

Over the spectrum of a ring, compare cohomology finranks on the scheme-theoretic
residue fibre and the fibre defined by the residue field of the prime ideal.
This identifies the intrinsic fibre finrank with the affine presentation used in
semicontinuity and local constancy of the Euler characteristic.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.IsPullback Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- On a quasi-compact quasi-separated residue fibre over an affine base, the
`n`-th cohomology finrank of a quasi-coherent restriction agrees with the finrank
computed over the residue field of the corresponding prime ideal. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology_pullback_residueField
    (M : X.Modules) (s : PrimeSpectrum R)
    [hc : CompactSpace ((X ↘ Spec (.of R)).fiber s)]
    [hs : QuasiSeparatedSpace ((X ↘ Spec (.of R)).fiber s)]
    [hm : ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι s)).obj M).IsQuasicoherent]
    (n : ℕ) :
    let f := X ↘ Spec (.of R)
    let K := s.asIdeal.ResidueField
    let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
    fiberCohomologyFinrank M f n s = Module.finrank K (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (pullback.fst f η)).obj M) n) := by
  let f := X ↘ Spec (.of R)
  let K := s.asIdeal.ResidueField
  let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let ξ := (Spec (.of R)).fromSpecResidueField s
  let e := Scheme.Spec.residueFieldIso (.of R) s
  let κ := (Spec (.of R)).residueField s
  -- Synthesize on a generic scheme before specializing, so the field uses the residue ring.
  let residueField (T : Scheme.{u}) (x : T) : Field (T.residueField x) := inferInstance
  let : Field κ := residueField (Spec (.of R)) s
  let : Algebra κ K := e.hom.hom.toAlgebra
  let a := Spec.map e.hom
  have ha : a ≫ ξ = η := by
    have hξ : Spec.map e.inv ≫ η = ξ :=
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) s
    rw [← hξ, ← Category.assoc]
    simp [a, ← Spec.map_comp]
  have hlarge : IsPullback (pullback.snd f η) (pullback.fst f η) (a ≫ ξ) f := by
    rw [ha]
    exact (IsPullback.of_hasPullback f η).flip
  let hsmall := (IsPullback.of_hasPullback f ξ).flip
  let H := (hlarge.of_bot' hsmall).flip
  let j := hsmall.lift (pullback.snd f η ≫ a) (pullback.fst f η)
    (by rw [Category.assoc, hlarge.w])
  let := f.fiberOverSpecResidueField s
  let F : (Limits.pullback f ξ).Modules := (Scheme.Modules.pullback (f.fiberι s)).obj M
  have hj : j ≫ f.fiberι s = pullback.fst f η := hsmall.lift_snd _ _ _
  let iso : (Scheme.Modules.pullback j).obj F ≅
      (Scheme.Modules.pullback (pullback.fst f η)).obj M :=
    (Scheme.Modules.pullbackComp j (f.fiberι s)).app M ≪≫
      (Scheme.Modules.pullbackCongr hj).app M
  -- Use the pullback presentation occurring in the comparison square.
  let : CompactSpace ↥(Limits.pullback f ξ : Scheme.{u}) := hc
  let : QuasiSeparatedSpace ↥(Limits.pullback f ξ : Scheme.{u}) := hs
  let : SheafOfModules.IsQuasicoherent.{u} F := hm
  have hdim := finrank_cohomology_pullback_eq_of_isPullback (k := κ) (K := K) H F n
  exact (fiberCohomologyFinrank_def M f n s).trans
    (hdim.symm.trans (finrank_cohomology_congr K iso n))

end AlgebraicGeometry.Scheme.Modules

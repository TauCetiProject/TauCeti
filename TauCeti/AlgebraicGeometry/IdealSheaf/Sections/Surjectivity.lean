/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Restriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections

/-!
# Surjectivity of restriction to a closed subscheme

It suffices that tensoring the ideal inclusion with the pulled-back coefficients preserves
injectivity. Over an affine base the surjectivity criterion gives an epimorphism whenever
the target is quasi-coherent.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S T P P' : Scheme.{u}} {p : P ⟶ S} {g : T ⟶ S} {p' : P' ⟶ T} {g' : P' ⟶ P}
  (w : CommSq g' p' p g) (I : P'.IdealSheafData) (M : P.Modules)
  [Mono (I.tensorSheafι ((Scheme.Modules.pullback g').obj M))]
  (hs : Function.Surjective (((pushforwardBaseChange w).app M).app ⊤))
  (hI : Subsingleton (Cohomology (((Scheme.Modules.pullback g').obj M) ⊗ I.sheaf) 1))

include hs hI

/-- If ambient sections lift along base change, the tensor ideal inclusion is mono and its
source has vanishing first cohomology, global sections restrict surjectively. -/
theorem surjective_closedFamilySectionRestriction_app_top :
    Function.Surjective ((I.closedFamilySectionRestriction w M).app ⊤) := by
  let N := (Scheme.Modules.pullback g').obj M
  let η := (pullbackPushforwardAdjunction I.subschemeι).unit
  have hη : Function.Surjective ((η.app N).app ⊤) := by
    have : Mono (I.subschemeι.ker.tensorSheafι N) := by rw [I.ker_subschemeι]; infer_instance
    have hv : Subsingleton (Cohomology (N ⊗ I.subschemeι.ker.sheaf) 1) := by
      rw [I.ker_subschemeι]
      exact hI
    exact sections_surjective (I.subschemeι.shortExact_tensorKerSequence N) hv
  rw [closedFamilySectionRestriction_def, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  have hsurj : Function.Surjective (((pushforward p').map (η.app N)).app ⊤) := by
    rw [pushforward_map_app]
    exact (congrArg (fun U ↦ Function.Surjective ((η.app N).app U)) p'.preimage_top).mpr hη
  exact ((ConcreteCategory.bijective_of_isIso
    (((pushforwardComp I.subschemeι p').hom.app _).app ⊤)).surjective.comp
      hsurj).comp hs

/-- Over an affine base, the lifting criterion gives an epimorphism if the direct image of
the restricted coefficients is quasi-coherent. -/
theorem epi_closedFamilySectionRestriction [IsAffine T]
    [((pushforward (I.subschemeι ≫ p')).obj ((Scheme.Modules.pullback I.subschemeι).obj
      ((Scheme.Modules.pullback g').obj M))).IsQuasicoherent] :
    Epi (I.closedFamilySectionRestriction w M) :=
  (I.closedFamilySectionRestriction w M).epi_of_forall_surjective_app
    (fun _ : Unit ↦ isAffineOpen_top T) (by simp)
    (fun _ ↦ I.surjective_closedFamilySectionRestriction_app_top w M hs hI)

/-- For quasi-coherent restricted coefficients on a quasi-compact, quasi-separated closed family,
the direct image is automatically quasi-coherent. -/
theorem epi_closedFamilySectionRestriction_of_quasiCompact [IsAffine T]
    [QuasiCompact (I.subschemeι ≫ p')] [QuasiSeparated (I.subschemeι ≫ p')]
    [((Scheme.Modules.pullback I.subschemeι).obj
      ((Scheme.Modules.pullback g').obj M)).IsQuasicoherent] :
    Epi (I.closedFamilySectionRestriction w M) := by
  let N := (Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj M)
  let f := I.subschemeι ≫ p'
  have : ((pushforward f).obj N).IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward N f
  exact I.epi_closedFamilySectionRestriction w M hs hI

end AlgebraicGeometry.Scheme.IdealSheafData

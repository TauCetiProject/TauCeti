/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Effective divisors for rigidified line bundles

Let `I` be a relative effective Cartier divisor on a smooth proper family of geometrically
connected curves over a Noetherian affine base, with `I` meeting every fibre. For a line bundle
rigidified along `I`, lift the unit section specified by the rigidification. If the degree
remaining after subtracting `I` exceeds the canonical degree, the lift cuts out a relative
effective Cartier divisor disjoint from `I`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.RigidifiedLineBundle

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]

/-- A high degree rigidified line bundle admits a section that realizes its given rigidification
and cuts out a relative effective Cartier divisor avoiding the rigidifying divisor. -/
theorem exists_zeroIdealSheaf_of_high_degree {I : X.IdealSheafData}
    (P : RigidifiedLineBundle I.subschemeι)
    (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (hsurj : Surjective (I.subschemeι ≫ X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (Module.finrank p.asIdeal.ResidueField
        (Cohomology (InvertibleSheaf.trivial
          (Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField))).obj 1) :
        ℤ) - 2 < (P.lineBundle.residueFiber p).eulerDegree p.asIdeal.ResidueField -
          (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p) :
    ∃ s : Γ(P.lineBundle.obj, ⊤),
      I.subschemeι.pullbackSectionsLE P.lineBundle.obj ⊤ ⊤ I.subschemeι.preimage_top.ge s =
        ((Scheme.Modules.pullback I.subschemeι).obj P.lineBundle.obj).unitHomEquivTop
          P.rigidification.inv ∧
      ∃ h : (P.lineBundle.zeroIdealSheaf s).IsRelativeEffectiveCartier (X ↘ Spec (.of R)),
        Disjoint ((P.lineBundle.zeroIdealSheaf s).support : Set X) I.support ∧
        LineBundleClass.mk h.isEffectiveCartier.toInvertibleSheaf =
          (LineBundleClass.mk P.lineBundle)⁻¹ := by
  let f := X ↘ Spec (.of R)
  let L := P.lineBundle
  let M := (Scheme.Modules.pullback I.subschemeι).obj L.obj
  let t := M.unitHomEquivTop P.rigidification.inv
  obtain ⟨s, hs⟩ :=
    L.surjective_pullbackSectionsLE_of_high_degree_on_closedFibers_of_smooth I hI hL t
  let one : Γ(SheafOfModules.unit I.subscheme.ringCatSheaf, ⊤) := (1 : Γ(I.subscheme, ⊤))
  have ht : M.nonvanishingLocus t = ⊤ :=
    (congrArg M.nonvanishingLocus
      ((M.unitHomEquivTop_apply _).trans (Hom.app_apply _ ⊤ one).symm)).trans
      ((nonvanishingLocus_hom_app P.rigidification.symm one).trans
        ((nonvanishingLocus_unit (1 : Γ(I.subscheme, ⊤))).trans I.subscheme.basicOpen_one))
  have havoids : ∀ z : I.subscheme, I.subschemeι z ∈ L.obj.nonvanishingLocus s := by
    intro z
    rw [← hs, I.subschemeι.nonvanishingLocus_pullbackSectionsLE_top] at ht
    -- Membership of the image is membership in the preimage open; `ht` computes that open.
    exact (show z ∈ I.subschemeι ⁻¹ᵁ L.obj.nonvanishingLocus s from
      ht ▸ TopologicalSpace.Opens.mem_top z)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hfib (p : Spec (.of R)) : (f.fiberι p).pullbackSections L.obj ⊤ s ≠ 0 := by
    obtain ⟨z, hz⟩ := hsurj.surj p
    have hp := IsPullback.of_hasPullback f ((Spec (.of R)).fromSpecResidueField p)
    exact hp.pullbackSections_ne_zero
      ⟨p, ⟨I.subschemeι z, havoids z, hz⟩, ⟨default, Scheme.fromSpecResidueField_apply _ _⟩⟩
  let φ := L.sectionFunctional s
  have hmono (p : Spec (.of R)) := L.mono_pullback_sectionFunctional (f.fiberι p) (hfib p)
  have hJ := L.dual.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono f φ hmono
  refine ⟨s, hs, L.imageIdealSheaf_sectionFunctional s ▸ hJ, Set.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hIx
    rw [← I.range_subschemeι] at hIx
    obtain ⟨z, rfl⟩ := hIx
    exact (L.notMem_support_zeroIdealSheaf_iff s _).mpr (havoids z) hx
  · have : Mono φ := L.dual.mono_of_fiber_mono f φ hmono
    refine (LineBundleClass.mk_toInvertibleSheaf_congr _
      (L.dual.isEffectiveCartier_imageIdealSheaf φ) ?_).trans ?_
    · exact (L.imageIdealSheaf_sectionFunctional s).symm
    · rw [L.dual.mk_toInvertibleSheaf_imageIdealSheaf φ, LineBundleClass.inv_mk]

end TauCeti.AlgebraicGeometry.RigidifiedLineBundle

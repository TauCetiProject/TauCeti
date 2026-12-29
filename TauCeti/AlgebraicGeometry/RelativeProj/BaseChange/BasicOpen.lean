/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.BasicOpen

/-!
# Standard opens of a relative `Proj` under base change

Let `A` be a graded algebra on a scheme `Y` with quasi-coherent homogeneous components and let
`g : X ⟶ Y` be a morphism of schemes. The projection `Proj_X(g^* A) ⟶ Proj_Y(A)` of the base
change pulls the standard open `D₊(b)` of a section `b` of `A` over an open `U` back to the standard
open of the pullback of `b` to a section of `g^* A` over `g⁻¹ U`
(`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.`
`relativeProjPullbackHom_preimage_relativeProjBasicOpen`). On the chart over an affine open
`V ≤ g⁻¹ U'`, with `U' ≤ U` affine, both are the standard open of the pullback of `b|_{U'}` to `V`,
since the morphism of projective spectra induced by a graded ring homomorphism `ψ` pulls `D₊(c)`
back to `D₊(ψ c)` (`AlgebraicGeometry.Proj.map_preimage_basicOpen`).

## References

* [The Stacks Project, Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NM)
-/

public section

open CategoryTheory DirectSum

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry CategoryTheory.CommMon Scheme.AffineZariskiSite

universe u

variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra Y) (g : X ⟶ Y)

/-- **Standard opens under base change.** For `g : X ⟶ Y`, the projection
`Proj_X(g^* A) ⟶ Proj_Y(A)` pulls the standard open `D₊(b)` of a section `b` of `A` over `U` back
to the standard open of the pullback of `b` to a section of `g^* A` over `g⁻¹ U`. -/
@[simp]
theorem relativeProjPullbackHom_preimage_relativeProjBasicOpen {U : Y.Opens}
    (b : ⨁ n, Γ(A.obj.X n, U)) :
    relativeProjPullbackHom A g ⁻¹ᵁ A.obj.relativeProjBasicOpen b =
      ((pullback g).obj A).obj.relativeProjBasicOpen (pullbackGradedSections g A le_rfl b) := by
  -- On the chart over an affine `V ≤ g⁻¹ U'`, with `U' ≤ U` affine, both are the standard open of
  -- the pullback of `b|_{U'}` to `V`.
  have hchart (U' : Y.AffineZariskiSite) (hU' : U'.toOpens ≤ U) (V : X.AffineZariskiSite)
      (hV : V.toOpens ≤ g ⁻¹ᵁ U'.toOpens)
      (z : Proj (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens)) :
      relativeProjPullbackHom A g (((pullback g).obj A).obj.relativeProjCover.f V z) ∈
          A.obj.relativeProjBasicOpen b ↔
        z ∈ Proj.basicOpen _ (((pullback g).obj A).obj.restrictGradedSections
          (homOfLE (hV.trans (g.preimage_mono hU'))) (pullbackGradedSections g A le_rfl b)) := by
    have e : relativeProjPullbackHom A g (((pullback g).obj A).obj.relativeProjCover.f V z) =
        A.obj.relativeProjCover.f U' (Proj.map (pullbackGradedSectionsGradedHom g A hV)
          (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U'.property V.property) z) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congr($(relativeProjCover_f_relativeProjPullbackHom A g V U' hV) z).trans
          (Scheme.Hom.comp_apply _ _ _))
    rw [e]
    refine (Scheme.Hom.mem_preimage (A.obj.relativeProjCover.f U')).symm.trans ?_
    rw [relativeProjCover_f_preimage_relativeProjBasicOpen b U' hU']
    refine (Scheme.Hom.mem_preimage (Proj.map _ _)).symm.trans ?_
    rw [Proj.map_preimage_basicOpen, pullbackGradedSectionsGradedHom_apply,
      pullbackGradedSections_restrictGradedSections, restrictGradedSections_pullbackGradedSections]
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hxU : x ∈ ((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ g ⁻¹ᵁ U := by
      rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
        ← relativeProjPullbackHom_relativeProjToBase, Scheme.Hom.comp_apply]
      exact relativeProjBasicOpen_le b hx
    obtain ⟨U', hU', V, hV, z, rfl⟩ := exists_relativeProjCover_f_eq_of_mem_preimage A g hxU
    exact (mem_relativeProjBasicOpen_iff _ _).mpr
      ⟨V, hV.trans (g.preimage_mono hU'), z, (hchart U' hU' V hV z).mp hx, rfl⟩
  · obtain ⟨U', hU', V, hV, z, rfl⟩ :=
      exists_relativeProjCover_f_eq_of_mem_preimage A g (relativeProjBasicOpen_le _ hx)
    have hz : z ∈ ((pullback g).obj A).obj.relativeProjCover.f V ⁻¹ᵁ
        ((pullback g).obj A).obj.relativeProjBasicOpen (pullbackGradedSections g A le_rfl b) :=
      (Scheme.Hom.mem_preimage _).mpr hx
    rw [relativeProjCover_f_preimage_relativeProjBasicOpen _ V (hV.trans (g.preimage_mono hU'))]
      at hz
    exact (hchart U' hU' V hV z).mpr hz

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

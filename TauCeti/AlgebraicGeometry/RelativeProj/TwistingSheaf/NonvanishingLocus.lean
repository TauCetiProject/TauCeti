/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.RelativeProj.BasicOpen
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Nonvanishing loci of the tautological sections of a relative `Proj`

Let `A` be a graded algebra on a scheme `X` with quasi-coherent homogeneous components, such that
over every affine open `U` the standard opens `D₊(f)` of the elements `f` of degree one cover the
chart `Proj (⨁ n, Γ(Aₙ, U))`, for instance an algebra generated in degree one. Then the twisting
sheaves `𝒪(n)` of `Proj_X(A)` are invertible. A section `a` of `Aⱼ` over an open `U` gives the
section `a / 1` of `𝒪(j)` over the preimage of `U`
(`CategoryTheory.CommMon.relativeProjToTwistingSheaf`), and this file shows that its nonvanishing
locus is the standard open `D₊(a)` of the relative `Proj`
(`CategoryTheory.CommMon.nonvanishingLocus_relativeProjToTwistingSheaf_app`). On each chart this
is the corresponding statement for `Proj` of a graded ring
(`AlgebraicGeometry.Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf`).

So for such algebras the standard opens are intrinsic: a morphism `g : T ⟶ Proj_X(A)` pulls `D₊(a)`
back to the nonvanishing locus of the pullback of `a / 1`. Without the covering hypothesis this
fails: for `A = 𝒪_X[s, z]` with `s` in degree one and `z` in degree two, `s / 1` generates `𝒪(1)`
at the point `s = 0` of `D₊(z)`, which does not lie in `D₊(s)`.

## References

* [The Stacks Project, Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NM)
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5.
-/

public section

open CategoryTheory DirectSum

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry Scheme.AffineZariskiSite

universe u

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
  (h : ∀ U : X.Opens, IsAffineOpen U →
    ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)

include h in
/-- `nonvanishingLocus_relativeProjToTwistingSheaf_app` over an affine open. -/
private theorem nonvanishingLocus_relativeProjToTwistingSheaf_app_of_isAffineOpen {j : ℕ}
    (V : X.AffineZariskiSite) (a : Γ(A.X j, V.toOpens)) :
    haveI := A.isInvertible_relativeProjTwistingSheaf_of_iSup_eq_top h j
    (A.relativeProjTwistingSheaf j).nonvanishingLocus
        ((A.relativeProjToTwistingSheaf (j := j) rfl).app V.toOpens a) =
      A.relativeProjBasicOpen (DirectSum.of (fun n ↦ Γ(A.X n, V.toOpens)) j a) := by
  have := A.isInvertible_relativeProjTwistingSheaf_of_iSup_eq_top h j
  have := Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun f : A.gradedSectionsGrading V.toOpens 1 ↦ (f : ⨁ n, Γ(A.X n, V.toOpens)))
    (fun f ↦ f.property) (h V.toOpens V.property) j
  let ι : Proj (A.gradedSectionsGrading V.toOpens) ⟶ A.relativeProj := A.relativeProjCover.f V
  have : IsOpenImmersion ι := A.isOpenImmersion_relativeProjCover_f V
  let W := A.relativeProjToBase ⁻¹ᵁ V.toOpens
  let s : Γ(A.relativeProjTwistingSheaf j, W) :=
    (A.relativeProjToTwistingSheaf (j := j) rfl).app V.toOpens a
  let r : A.gradedSectionsGrading V.toOpens j :=
    ⟨DirectSum.of _ j a, A.of_mem_gradedSectionsGrading j a⟩
  -- The chart over `V` covers the preimage of `V`, which contains the nonvanishing locus.
  have hrange : (A.relativeProjTwistingSheaf j).nonvanishingLocus s ≤ ι.opensRange :=
    (Scheme.Modules.nonvanishingLocus_le _).trans (A.relativeProjToBase_preimage V).le
  have htop : ι ⁻¹ᵁ W = ⊤ :=
    (congrArg (ι ⁻¹ᵁ ·) (A.relativeProjToBase_preimage V)).trans (Scheme.Hom.preimage_opensRange ι)
  -- On the chart, the pullback of `s` is the section `r / 1` of the twisting sheaf of the chart,
  -- restricted from `⊤` to the preimage of `W`, which is `⊤`.
  have hchart : ι ⁻¹ᵁ (A.relativeProjTwistingSheaf j).nonvanishingLocus s =
      Proj.basicOpen (A.gradedSectionsGrading V.toOpens) (r : ⨁ n, Γ(A.X n, V.toOpens)) := calc
    _ = ((Scheme.Modules.pullback ι).obj (A.relativeProjTwistingSheaf j)).nonvanishingLocus
          (ι.pullbackSections _ W s) := (ι.nonvanishingLocus_pullbackSections s).symm
    _ = (Proj.twistingSheaf (A.gradedSectionsGrading V.toOpens) j).nonvanishingLocus
          ((A.pullbackRelativeProjTwistingSheafIso j V).hom.app _ (ι.pullbackSections _ W s)) :=
        (Scheme.Modules.nonvanishingLocus_hom_app _ _).symm
    _ = (Proj.twistingSheaf (A.gradedSectionsGrading V.toOpens) j).nonvanishingLocus
          ((Proj.twistingSheaf (A.gradedSectionsGrading V.toOpens) j).presheaf.map
            (homOfLE le_top : ι ⁻¹ᵁ W ⟶ ⊤).op (Proj.toTwistingSheaf _ rfl ⊤ r)) :=
        congrArg _ ((A.pullbackRelativeProjTwistingSheafIso_hom_app_pullbackSections j V W s).trans
          (A.π_app_relativeProjToTwistingSheaf_app (j := j) rfl V a))
    _ = ι ⁻¹ᵁ W ⊓ Proj.basicOpen _ (r : ⨁ n, Γ(A.X n, V.toOpens)) := by
        rw [Scheme.Modules.nonvanishingLocus_map,
          Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf _ (fun f ↦ f.property)
            (h V.toOpens V.property)]
    _ = _ := by rw [htop, top_inf_eq]
  rw [relativeProjBasicOpen_eq_image, ← inf_eq_right.mpr hrange,
    ← Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact congrArg (ι ''ᵁ ·) hchart

include h in
/-- **The nonvanishing locus of a tautological section is a standard open.** When the standard
opens of the elements of degree one cover every affine chart, so that the twisting sheaves of
`Proj_X(A)` are invertible, the section `a / 1` of `𝒪(j)` attached to a section `a` of `Aⱼ` over
`U` vanishes nowhere exactly on the standard open `D₊(a)`. -/
theorem nonvanishingLocus_relativeProjToTwistingSheaf_app {j : ℕ} {U : X.Opens}
    (a : Γ(A.X j, U)) :
    haveI := A.isInvertible_relativeProjTwistingSheaf_of_iSup_eq_top h j
    (A.relativeProjTwistingSheaf j).nonvanishingLocus
        ((A.relativeProjToTwistingSheaf (j := j) rfl).app U a) =
      A.relativeProjBasicOpen (DirectSum.of (fun n ↦ Γ(A.X n, U)) j a) := by
  have := A.isInvertible_relativeProjTwistingSheaf_of_iSup_eq_top h j
  let s : Γ(A.relativeProjTwistingSheaf j, A.relativeProjToBase ⁻¹ᵁ U) :=
    (A.relativeProjToTwistingSheaf (j := j) rfl).app U a
  -- Over an affine open `V ≤ U` both sides are the corresponding loci of the restriction `a|_V`.
  have hV (V : X.AffineZariskiSite) (hVU : V.toOpens ≤ U) :
      A.relativeProjToBase ⁻¹ᵁ V.toOpens ⊓ (A.relativeProjTwistingSheaf j).nonvanishingLocus s =
        A.relativeProjToBase ⁻¹ᵁ V.toOpens ⊓
          A.relativeProjBasicOpen (DirectSum.of (fun n ↦ Γ(A.X n, U)) j a) := by
    have hnat := Scheme.Modules.Hom.naturality_apply (A.relativeProjToTwistingSheaf (j := j) rfl)
      (homOfLE hVU) a
    rw [Scheme.Modules.pushforward_obj_presheaf_map] at hnat
    rw [← Scheme.Modules.nonvanishingLocus_map
      ((TopologicalSpace.Opens.map A.relativeProjToBase.base).map (homOfLE hVU)) s]
    -- `hnat` is typed in the sections `Γ(π_* 𝒪(j), U)` of the pushforward, and `s` in the
    -- sections `Γ(𝒪(j), π⁻¹ U)`, which agree only up to unfolding `Scheme.Modules.pushforward`
    erw [← hnat]
    rw [nonvanishingLocus_relativeProjToTwistingSheaf_app_of_isAffineOpen A h V, inf_comm,
      ← relativeProjBasicOpen_restrictGradedSections (homOfLE hVU), restrictGradedSections_of]
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨V, hVU, z, rfl⟩ := A.exists_relativeProjCover_f_eq_of_mem
      (Scheme.Modules.nonvanishingLocus_le (M := A.relativeProjTwistingSheaf j) s hx)
    exact ((hV V hVU).le ⟨A.relativeProjCover_f_mem_relativeProjToBase_preimage V z, hx⟩).2
  · obtain ⟨V, hVU, z, rfl⟩ :=
      A.exists_relativeProjCover_f_eq_of_mem (relativeProjBasicOpen_le _ hx)
    exact ((hV V hVU).ge ⟨A.relativeProjCover_f_mem_relativeProjToBase_preimage V z, hx⟩).2

end CategoryTheory.CommMon

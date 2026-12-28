/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.BasicOpen
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Functions on the standard opens of a relative `Proj` as ratios of tautological sections

Let `A` be a graded algebra on a scheme `X` with quasi-coherent homogeneous components, let `U` be
an affine open of `X` and let `s` be a section of `Aₙ` over `U`. The functions on the standard open
`D₊(s)` of `Proj_X(A)` are the fractions `a / sᵏ` with `a` a section of `A_{kn}` over `U`
(`CategoryTheory.CommMon.relativeProjAwayToSection`, bijective for `n > 0` by
`CategoryTheory.CommMon.bijective_relativeProjAwayToSection`).

These functions are ratios of tautological sections: on `D₊(s)`, the function `a / sᵏ` carries
the section `sᵏ / 1` of the twisting sheaf `𝒪(kn)` to the section `a / 1`
(`CategoryTheory.CommMon.relativeProjAwayToSection_mk_smul`), as it does on `Proj` of a graded
ring (`AlgebraicGeometry.Proj.awayToSection_mk_smul_toTwistingSheaf_pow`). This is how a morphism
to the relative `Proj` is computed on functions: it pulls back a ratio of tautological sections to
the ratio of their pullbacks.

## Main results

* `CategoryTheory.CommMon.relativeProjAwayToSection_mk_smul`: on `D₊(s)`, the function `a / sᵏ`
  carries `sᵏ / 1` to `a / 1`.

## References

* The Stacks Project, [Tag 01NM](https://stacks.math.columbia.edu/tag/01NM) (relative `Proj`)
  and [Tag 01MM](https://stacks.math.columbia.edu/tag/01MM) (invertible sheaves on `Proj`).
-/

public section

noncomputable section

open CategoryTheory DirectSum

universe u

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry Scheme.AffineZariskiSite

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- The chart over `U` pulls the restriction to `D₊(b)` of the section `c / 1` of `𝒪(j)` back to
the section `c / 1` of the twisting sheaf `𝒪(j)` of `Proj` of `⨁ n, Γ(Aₙ, U)`. -/
private theorem pullbackRelativeProjTwistingSheafIso_hom_app_pullbackSections_map
    (U : X.AffineZariskiSite) (b : ⨁ n, Γ(A.X n, U.toOpens)) (j : ℕ) (c : Γ(A.X j, U.toOpens)) :
    (A.pullbackRelativeProjTwistingSheafIso _ U).hom.app
        (A.relativeProjCover.f U ⁻¹ᵁ A.relativeProjBasicOpen b)
        ((A.relativeProjCover.f U).pullbackSections (A.relativeProjTwistingSheaf (j : ℤ)) _
          ((A.relativeProjTwistingSheaf (j : ℤ)).presheaf.map
            (homOfLE (A.relativeProjBasicOpen_le b)).op
            ((A.relativeProjToTwistingSheaf (j := j) rfl).app U.toOpens c))) =
      Proj.toTwistingSheaf _ rfl (A.relativeProjCover.f U ⁻¹ᵁ A.relativeProjBasicOpen b)
        ⟨DirectSum.of _ j c, A.of_mem_gradedSectionsGrading j c⟩ := by
  refine (congrArg _ ((A.relativeProjCover.f U).pullbackSections_restrict _ _
    (homOfLE (A.relativeProjBasicOpen_le b)) _).symm).trans
      ((Scheme.Modules.Hom.naturality_apply _ _ _).trans ?_)
  refine (congrArg _ ((A.pullbackRelativeProjTwistingSheafIso_hom_app_pullbackSections _ U _
    _).trans (A.π_app_relativeProjToTwistingSheaf_app _ U c))).trans ?_
  exact Proj.res_toTwistingSheaf _ _ _

/-- **Functions on a standard open are ratios of tautological sections.** For a section `s` of
`Aₙ` and a section `a` of `A_{kn}` over an affine open `U`, the function `a / sᵏ` on the standard
open `D₊(s)` of `Proj_X(A)` carries the restriction of the section `sᵏ / 1` of `𝒪(kn)` to the
restriction of `a / 1`. -/
theorem relativeProjAwayToSection_mk_smul (U : X.AffineZariskiSite) {n : ℕ}
    (s : Γ(A.X n, U.toOpens)) (k : ℕ) (a : Γ(A.X (k • n), U.toOpens)) :
    A.relativeProjAwayToSection U (DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s)
        (HomogeneousLocalization.Away.mk _ (A.of_mem_gradedSectionsGrading n s) k
          (DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) (k • n) a)
          (A.of_mem_gradedSectionsGrading (k • n) a)) •
      (A.relativeProjTwistingSheaf (k • n : ℕ)).presheaf.map
        (homOfLE (A.relativeProjBasicOpen_le (DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s))).op
        ((A.relativeProjToTwistingSheaf (j := k • n) rfl).app U.toOpens
          (GradedMonoid.GMonoid.gnpow (A := fun i ↦ Γ(A.X i, U.toOpens)) k s)) =
    (A.relativeProjTwistingSheaf (k • n : ℕ)).presheaf.map
        (homOfLE (A.relativeProjBasicOpen_le (DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s))).op
        ((A.relativeProjToTwistingSheaf (j := k • n) rfl).app U.toOpens a) := by
  set b := DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s
  let ι : Proj (A.gradedSectionsGrading U.toOpens) ⟶ A.relativeProj := A.relativeProjCover.f U
  have : IsOpenImmersion ι := A.isOpenImmersion_relativeProjCover_f U
  let V := Proj.basicOpen (A.gradedSectionsGrading U.toOpens) b
  have hD : A.relativeProjBasicOpen b = ι ''ᵁ V := A.relativeProjBasicOpen_eq_image U b
  have hpre : ι ⁻¹ᵁ A.relativeProjBasicOpen b = V := by
    rw [hD]
    exact ι.preimage_image_eq V
  -- Both sides are compared after pulling back along the chart `ι` over `U` and identifying the
  -- pulled-back twisting sheaf with the twisting sheaf of the chart.
  apply (ι.bijective_pullbackSections_of_le_opensRange _ (U := A.relativeProjBasicOpen b)
    (hD ▸ ι.image_le_opensRange V)).injective
  apply Function.LeftInverse.injective (g := (A.pullbackRelativeProjTwistingSheafIso _ U).inv.app _)
    (Iso.modules_hom_inv_id_app_apply _ _)
  refine (congrArg _ (map_smulₛₗ _ _ _)).trans ?_
  refine ((Scheme.Modules.Hom.app_smul _ _ _).trans ?_).trans
    (pullbackRelativeProjTwistingSheafIso_hom_app_pullbackSections_map A U b (k • n) a).symm
  refine (congrArg _
    (pullbackRelativeProjTwistingSheafIso_hom_app_pullbackSections_map A U b (k • n) _)).trans ?_
  -- restrict the relation on the standard open `D₊(s)` of the chart
  have hb : b ∈ A.gradedSectionsGrading U.toOpens n := A.of_mem_gradedSectionsGrading n s
  have hbk : b ^ k ∈ A.gradedSectionsGrading U.toOpens (k • n) := by
    rw [DirectSum.ofPow]
    exact A.of_mem_gradedSectionsGrading _ _
  have hchart := Proj.awayToSection_mk_smul_toTwistingSheaf_pow (n := ((k • n : ℕ) : ℤ)) rfl hb k
    hbk ⟨_, A.of_mem_gradedSectionsGrading (k • n) a⟩ (A.of_mem_gradedSectionsGrading (k • n) a)
  have hpow : (⟨b ^ k, hbk⟩ : A.gradedSectionsGrading U.toOpens (k • n)) =
      ⟨DirectSum.of _ (k • n) (GradedMonoid.GMonoid.gnpow (A := fun i ↦ Γ(A.X i, U.toOpens)) k s),
        A.of_mem_gradedSectionsGrading _ _⟩ :=
    Subtype.ext (DirectSum.ofPow (A := fun i ↦ Γ(A.X i, U.toOpens)) s k)
  rw [hpow] at hchart
  have := congrArg ((Proj.twistingSheaf _ ((k • n : ℕ) : ℤ)).presheaf.map (eqToHom hpre).op) hchart
  rw [Scheme.Modules.map_smul, Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf] at this
  rw [show CommRingCat.Hom.hom (ι.app (A.relativeProjBasicOpen b)) _ = _ from
    relativeProjCover_f_app_relativeProjAwayToSection A U b _]
  exact this

end CategoryTheory.CommMon

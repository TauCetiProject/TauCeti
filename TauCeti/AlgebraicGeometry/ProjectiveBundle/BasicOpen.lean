/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Standard opens of a projective bundle

Let `E` be a quasi-coherent module on a scheme `S` and `π : P(E) ⟶ S` its projective bundle. A
section `e` of `E` over an open `U` of `S` gives the *tautological section*
`τ(e) ∈ Γ(𝒪(1), π⁻¹ U)`, the image of the pullback of `e` under the tautological quotient
`π^* E ⟶ 𝒪(1)` (`ProjectiveBundles.projectiveBundle.tautologicalSection`). Its nonvanishing locus is
the *standard open* `D₊(e) ⊆ π⁻¹ U` (`ProjectiveBundles.projectiveBundle.basicOpen`). Both are
compatible with restricting `e` to a smaller open
(`ProjectiveBundles.projectiveBundle.tautologicalSection_res`,
`ProjectiveBundles.projectiveBundle.basicOpen_res`). If `e` lies in the span of sections `x k` of
`E` over `U`, then `D₊(e)` is contained in the union of the `D₊(x k)`
(`ProjectiveBundles.projectiveBundle.basicOpen_le_iSup_of_mem_span`).

Over an affine open `U`, the preimage `π⁻¹ U` is the chart `Proj (Sym Γ(E, U))`, on which `τ(e)` is
the section `e / 1` of `𝒪(1)` (`ProjectiveBundles.projectiveBundle.π_app_tautologicalSection`).
Hence `D₊(e)` is the image of the standard open `D₊(e)` of that
chart (`ProjectiveBundles.projectiveBundle.basicOpen_eq_image`). In particular it is affine
(`ProjectiveBundles.projectiveBundle.isAffineOpen_basicOpen`), and these opens cover `P(E)`
(`ProjectiveBundles.projectiveBundle.iSup_basicOpen_eq_top`), because `Sym Γ(E, U)` is generated in
degree one.

On `D₊(e)` the section `τ(e)` is a basis of `𝒪(1)`
(`ProjectiveBundles.projectiveBundle.smul_tautologicalSectionRes_eq_zero_iff`), and over an affine
open `U` the coordinate `m / e` is the function `a` with `τ(m) = a • τ(e)`
(`ProjectiveBundles.projectiveBundle.exists_fromSpec_basicOpen`).

The standard opens are intrinsic: a morphism `g : X ⟶ P(E)` pulls `D₊(e)` back to the nonvanishing
locus of the pullback of `τ(e)` (`ProjectiveBundles.projectiveBundle.preimage_basicOpen`).
Morphisms to `P(E)` are therefore tested on the standard opens, for instance to show that they are
immersions.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

open CategoryTheory AlgebraicGeometry Limits HomogeneousLocalization

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

variable (S : Scheme.{u}) (E : S.Modules) [E.IsQuasicoherent]

/-- The **tautological section** `τ(e)` of `𝒪(1)` over `π⁻¹ U` attached to a section `e` of `E`
over `U`: the image of the pullback of `e` under the tautological quotient `π^* E ⟶ 𝒪(1)`. Over an
affine open `U` it is the section `e / 1` on the chart `Proj (Sym Γ(E, U))`. -/
noncomputable def tautologicalSection (U : S.Opens) (e : Γ(E, U)) :
    Γ((twistingSheaf S E 1).obj, projection S E ⁻¹ᵁ U) :=
  (universalQuotient S E).app _ ((projection S E).pullbackSections E U e)

/-- The tautological section is the tautological quotient applied to the pulled-back section. -/
theorem tautologicalSection_def (U : S.Opens) (e : Γ(E, U)) :
    tautologicalSection S E U e =
      (universalQuotient S E).app _ ((projection S E).pullbackSections E U e) :=
  (rfl)

/-- The **standard open** `D₊(e)` of the projective bundle attached to a section `e` of `E` over
`U`: the nonvanishing locus of the tautological section `τ(e)`, that is, the locus where `τ(e)`
generates `𝒪(1)`. -/
noncomputable def basicOpen (U : S.Opens) (e : Γ(E, U)) : (projectiveBundle S E).Opens :=
  (twistingSheaf S E 1).obj.nonvanishingLocus (tautologicalSection S E U e)

/-- The standard open is the nonvanishing locus of the tautological section. -/
theorem basicOpen_def (U : S.Opens) (e : Γ(E, U)) :
    basicOpen S E U e = (twistingSheaf S E 1).obj.nonvanishingLocus (tautologicalSection S E U e) :=
  (rfl)

/-- The standard open of a section over `U` lies over `U`. -/
theorem basicOpen_le (U : S.Opens) (e : Γ(E, U)) : basicOpen S E U e ≤ projection S E ⁻¹ᵁ U :=
  Scheme.Modules.nonvanishingLocus_le _

/-- The restriction of the tautological section `τ(m)` to the standard open `D₊(e)`. -/
noncomputable def tautologicalSectionRes (U : S.Opens) (e m : Γ(E, U)) :
    Γ((twistingSheaf S E 1).obj, basicOpen S E U e) :=
  (twistingSheaf S E 1).obj.presheaf.map (homOfLE (basicOpen_le S E U e)).op
    (tautologicalSection S E U m)

/-- The section `τ(m)` on `D₊(e)` is the restriction of the tautological section. -/
theorem tautologicalSectionRes_def (U : S.Opens) (e m : Γ(E, U)) :
    tautologicalSectionRes S E U e m =
      (twistingSheaf S E 1).obj.presheaf.map (homOfLE (basicOpen_le S E U e)).op
        (tautologicalSection S E U m) :=
  (rfl)

/-- The section `τ(m)` on `D₊(e)` is the tautological quotient applied to the pullback of `m` to
`D₊(e)`. -/
theorem tautologicalSectionRes_eq_app_pullbackSectionsLE (U : S.Opens) (e m : Γ(E, U)) :
    tautologicalSectionRes S E U e m =
      (universalQuotient S E).app _
        ((projection S E).pullbackSectionsLE E U _ (basicOpen_le S E U e) m) := by
  rw [tautologicalSectionRes_def, Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Modules.Hom.naturality_apply, tautologicalSection_def]

/-- The section `τ(e)` generates `𝒪(1)` on all of `D₊(e)`. -/
theorem basicOpen_le_nonvanishingLocus_tautologicalSectionRes (U : S.Opens) (e : Γ(E, U)) :
    basicOpen S E U e ≤
      (twistingSheaf S E 1).obj.nonvanishingLocus (tautologicalSectionRes S E U e e) := by
  rw [tautologicalSectionRes_def, Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl (basicOpen_def S E U e).le

/-- The section `τ(e)` is a basis of `𝒪(1)` on `D₊(e)`: a function killing it is zero. -/
theorem smul_tautologicalSectionRes_eq_zero_iff (U : S.Opens) (e : Γ(E, U))
    (a : Γ(projectiveBundle S E, basicOpen S E U e)) :
    a • tautologicalSectionRes S E U e e = 0 ↔ a = 0 :=
  ⟨fun h ↦ Scheme.Modules.injective_smul_of_le_nonvanishingLocus (M := (twistingSheaf S E 1).obj)
    (s := tautologicalSectionRes S E U e e)
    (basicOpen_le_nonvanishingLocus_tautologicalSectionRes S E U e) (h.trans (zero_smul _ _).symm),
    fun h ↦ (congrArg (· • _) h).trans (zero_smul _ _)⟩

/-- If `e` lies in the span of the sections `x k` of `E` over `U`, then the standard open `D₊(e)` is
contained in the union of the standard opens `D₊(x k)`. -/
theorem basicOpen_le_iSup_of_mem_span {U : S.Opens} {ι : Type*} (x : ι → Γ(E, U)) {e : Γ(E, U)}
    (he : e ∈ Submodule.span Γ(S, U) (Set.range x)) :
    basicOpen S E U e ≤ ⨆ k, basicOpen S E U (x k) := by
  -- The tautological section is a semilinear map, so it preserves membership in the span.
  let τ := (Scheme.Modules.Hom.appₗ (universalQuotient S E) (projection S E ⁻¹ᵁ U)).comp
    ((projection S E).pullbackSections E U)
  have hτ (t : Γ(E, U)) : τ t = tautologicalSection S E U t :=
    (Scheme.Modules.Hom.appₗ_apply _ _ _).trans (tautologicalSection_def S E U t).symm
  have hle : Submodule.span Γ(S, U) (Set.range x) ≤
      (Submodule.span _ (Set.range fun k ↦ tautologicalSection S E U (x k))).comap τ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦ Submodule.subset_span ⟨k, (hτ _).symm⟩)
  exact Scheme.Modules.nonvanishingLocus_le_iSup_of_mem_span _ _ (hτ e ▸ hle he)

/-- **Preimages of standard opens.** A morphism `g : X ⟶ P(E)` pulls the standard open `D₊(e)`
back to the nonvanishing locus of the pullback `g^* τ(e)` of the tautological section. -/
theorem preimage_basicOpen {X : Scheme.{u}} (g : X ⟶ projectiveBundle S E) (U : S.Opens)
    (e : Γ(E, U)) :
    g ⁻¹ᵁ basicOpen S E U e =
      ((Scheme.Modules.pullback g).obj (twistingSheaf S E 1).obj).nonvanishingLocus
        (g.pullbackSections _ _ (tautologicalSection S E U e)) :=
  (g.nonvanishingLocus_pullbackSections _).symm

/-- **Tautological sections restrict.** Restricting `τ(e)` from `π⁻¹ U` to `π⁻¹ U'`, along an
inclusion `U' ⟶ U`, gives the tautological section of the restriction of `e` to `U'`. -/
@[simp]
theorem tautologicalSection_res {U U' : S.Opens} (i : U' ⟶ U) (e : Γ(E, U)) :
    (twistingSheaf S E 1).obj.presheaf.map
        ((TopologicalSpace.Opens.map (projection S E).base).map i).op
        (tautologicalSection S E U e) =
      tautologicalSection S E U' (E.presheaf.map i.op e) := by
  rw [tautologicalSection_def, tautologicalSection_def, ← Scheme.Modules.Hom.naturality_apply]
  exact congrArg ((universalQuotient S E).app _)
    (Scheme.Hom.pullbackSections_restrict _ _ _ i e)

/-- **Standard opens restrict.** The standard open of the restriction of `e` to `U'`, along an
inclusion `U' ⟶ U`, is the part of `D₊(e)` lying over `U'`. -/
@[simp]
theorem basicOpen_res {U U' : S.Opens} (i : U' ⟶ U) (e : Γ(E, U)) :
    basicOpen S E U' (E.presheaf.map i.op e) = projection S E ⁻¹ᵁ U' ⊓ basicOpen S E U e := by
  rw [basicOpen_def, ← tautologicalSection_res, Scheme.Modules.nonvanishingLocus_map,
    basicOpen_def]

/-- **The tautological section is `e / 1` on the chart.** Over an affine open `U` of `S`, the
tautological section `τ(e)` corresponds, on the chart `Proj (Sym Γ(E, U))`, to the section `e / 1`
of its twisting sheaf `𝒪(1)` given by the image of `e` in degree one. -/
theorem π_app_tautologicalSection (U : S.AffineZariskiSite) (e : Γ(E, U.toOpens)) :
    (((symAlg S E).relativeProjTwistingSheafGlueData 1).π U).app _
        (tautologicalSection S E U.toOpens e) =
      Proj.toTwistingSheaf _ Nat.cast_one
        (colimit.ι (symAlg S E).relativeProjGluingData.functor U ⁻¹ᵁ
          (projection S E ⁻¹ᵁ U.toOpens))
        (chartDegreeOne S E U e) := by
  have h := π_app_universalQuotient_app_pullbackSectionsLE S E U e
    (le_refl (projection S E ⁻¹ᵁ U.toOpens))
  rwa [Scheme.Hom.pullbackSectionsLE_self] at h

/-- **Standard opens are standard opens of the charts.** Over an affine open `U` of `S`, the
standard open `D₊(e)` of `P(E)` is the image, under the chart `Proj (Sym Γ(E, U)) ⟶ P(E)`, of the
standard open of the image of `e` in degree one. -/
theorem basicOpen_eq_image (U : S.AffineZariskiSite) (e : Γ(E, U.toOpens)) :
    basicOpen S E U.toOpens e =
      (symAlg S E).relativeProjCover.f U ''ᵁ
        Proj.basicOpen _ (chartDegreeOne S E U e).val := by
  let ι : Proj ((symAlg S E).gradedSectionsGrading U.toOpens) ⟶ projectiveBundle S E :=
    (symAlg S E).relativeProjCover.f U
  have : IsOpenImmersion ι := (symAlg S E).isOpenImmersion_relativeProjCover_f U
  let N := Proj.twistingSheaf ((symAlg S E).gradedSectionsGrading U.toOpens) 1
  -- the pullback of `𝒪(1)` to the chart is the twisting sheaf `𝒪(1)` of the chart
  let ψ : (Scheme.Modules.pullback ι).obj (twistingSheaf S E 1).obj ⟶ N :=
    ((Scheme.Modules.pullbackPushforwardAdjunction ι).homEquiv _ N).symm
      (((symAlg S E).relativeProjTwistingSheafGlueData 1).π U)
  have : IsIso ψ := (symAlg S E).isIso_homEquiv_symm_π 1 U
  have hcover := iSup_basicOpen_symAlg_eq_top S E U.toOpens U.property
  have : SheafOfModules.isInvertible _ N :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top _ (fun i ↦ i.property) hcover 1
  have hrange : projection S E ⁻¹ᵁ U.toOpens = ι.opensRange :=
    (symAlg S E).relativeProjToBase_preimage U
  have htop : ι ⁻¹ᵁ (projection S E ⁻¹ᵁ U.toOpens) = ⊤ :=
    top_le_iff.mp fun x _ ↦ hrange.ge ⟨x, rfl⟩
  -- the preimage of `D₊(e)` in the chart is the standard open of `e / 1`
  have hpre : ι ⁻¹ᵁ basicOpen S E U.toOpens e = Proj.basicOpen _
      (chartDegreeOne S E U e).val := by
    rw [basicOpen, ← ι.nonvanishingLocus_pullbackSections,
      ← Scheme.Modules.nonvanishingLocus_hom_app (asIso ψ)]
    have h₁ : (asIso ψ).hom.app _ (ι.pullbackSections _ _ (tautologicalSection S E U.toOpens e)) =
        (((symAlg S E).relativeProjTwistingSheafGlueData 1).π U).app _
          (tautologicalSection S E U.toOpens e) :=
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply ι ψ _ _).symm.trans
        (congrArg (fun φ : (twistingSheaf S E 1).obj ⟶ (Scheme.Modules.pushforward ι).obj N ↦
          φ.app (projection S E ⁻¹ᵁ U.toOpens) (tautologicalSection S E U.toOpens e))
          (Equiv.apply_symm_apply _ _))
    -- `τ(e)` is `e / 1` on the chart, the restriction of the global section `e / 1`
    rw [h₁, π_app_tautologicalSection]
    refine (congrArg N.nonvanishingLocus
      (Proj.res_toTwistingSheaf _ (homOfLE le_top) _).symm).trans ?_
    rw [Scheme.Modules.nonvanishingLocus_map]
    refine (congrArg (_ ⊓ ·) (Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf _
      (fun i ↦ i.property) hcover 1 (chartDegreeOne S E U e))).trans ?_
    exact inf_eq_right.mpr (le_top.trans htop.ge)
  -- `D₊(e)` lies in the image of the chart, so it is the image of its preimage
  refine ((inf_eq_right.mpr (hrange ▸ basicOpen_le S E U.toOpens e)).symm.trans
    (ι.image_preimage_eq_opensRange_inf _).symm).trans ?_
  exact congrArg (ι ''ᵁ ·) hpre

/-- **Standard opens over affine opens are affine.** -/
theorem isAffineOpen_basicOpen (U : S.AffineZariskiSite) (e : Γ(E, U.toOpens)) :
    IsAffineOpen (basicOpen S E U.toOpens e) := by
  rw [basicOpen_eq_image]
  exact (Proj.isAffineOpen_basicOpen _ _ (chartDegreeOne S E U e).property
    one_pos).image_of_isOpenImmersion (H := (symAlg S E).isOpenImmersion_relativeProjCover_f U) _

/-- **The standard opens over affine opens cover the projective bundle.** Every point lies on a
chart `Proj (Sym Γ(E, U))`, which is covered by the standard opens of its elements of degree one,
and these are the images of sections of `E` over `U`. -/
theorem iSup_basicOpen_eq_top :
    ⨆ (U : S.AffineZariskiSite) (e : Γ(E, U.toOpens)), basicOpen S E U.toOpens e = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  obtain ⟨U, y, rfl⟩ : ∃ U : S.AffineZariskiSite, ∃ y : Proj ((symAlg S E).gradedSectionsGrading
      U.toOpens), (symAlg S E).relativeProjCover.f U y = x :=
    (symAlg S E).relativeProjCover.exists_eq x
  obtain ⟨⟨b, hb⟩, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_basicOpen_symAlg_eq_top S E U.toOpens U.property).ge (Set.mem_univ y))
  obtain ⟨e, he⟩ := chartDegreeOne_surjective S E U ⟨b, hb⟩
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨U, TopologicalSpace.Opens.mem_iSup.mpr ⟨e, ?_⟩⟩
  rw [basicOpen_eq_image, he]
  exact ⟨y, hy, rfl⟩

/-- The standard open `D₊(e)`, as an affine open, for a section `e` over an affine open `U`. -/
noncomputable abbrev affineBasicOpen (i : Σ U : S.AffineZariskiSite, Γ(E, U.toOpens)) :
    (projectiveBundle S E).affineOpens :=
  ⟨basicOpen S E i.1.toOpens i.2, isAffineOpen_basicOpen S E i.1 i.2⟩

/-- The standard opens `D₊(e)`, for sections `e` over affine opens, form an open cover of
`P(E)`. -/
theorem isOpenCover_affineBasicOpen :
    TopologicalSpace.IsOpenCover fun i ↦ (affineBasicOpen S E i).val :=
  .mk (by rw [iSup_sigma]; exact iSup_basicOpen_eq_top S E)

/-- **Coordinates on a standard open.** Let `e` be a section of `E` over an affine open `U`. The
standard open `D₊(e)` is the image of the standard open of the chart of `P(E)` over `U`; under this
identification the coordinate `m / e` is the function `a` with `τ(m) = a • τ(e)`. -/
theorem exists_fromSpec_basicOpen (U : S.AffineZariskiSite) (e : Γ(E, U.toOpens)) :
    ∃ σ : CommRingCat.of (Away ((symAlg S E).gradedSectionsGrading U.toOpens)
          (chartDegreeOne S E U e).val) ⟶ Γ(projectiveBundle S E, basicOpen S E U.toOpens e),
      (isAffineOpen_basicOpen S E U e).fromSpec =
          Spec.map σ ≫ Proj.awayι _ _ (chartDegreeOne S E U e).property one_pos ≫ chart S E U ∧
        ∀ m, σ (Away.mk _ (chartDegreeOne S E U e).property 1 (chartDegreeOne S E U m)
            (by rw [one_smul]; exact (chartDegreeOne S E U m).property)) •
          tautologicalSectionRes S E U.toOpens e e = tautologicalSectionRes S E U.toOpens e m := by
  let j := chart S E U
  have : IsOpenImmersion j := isOpenImmersion_chart S E U
  let V := basicOpen S E U.toOpens e
  have hV : V = j ''ᵁ Proj.basicOpen _ (chartDegreeOne S E U e).val := basicOpen_eq_image S E U e
  have hr : V ≤ j.opensRange := hV.le.trans (j.image_le_opensRange _)
  have hle : j ⁻¹ᵁ V ≤ Proj.basicOpen _ (chartDegreeOne S E U e).val := by
    rw [hV, j.preimage_image_eq]
  have := j.isIso_app V hr
  have hVa : IsAffineOpen V := isAffineOpen_basicOpen S E U e
  have hWa : IsAffineOpen (j ⁻¹ᵁ V) := by
    rw [hV, j.preimage_image_eq]
    exact Proj.isAffineOpen_basicOpen _ _ (chartDegreeOne S E U e).property one_pos
  let ρ := Proj.awayToSection _ (chartDegreeOne S E U e).val ≫
    (Proj ((symAlg S E).gradedSectionsGrading U.toOpens)).presheaf.map (homOfLE hle).op
  refine ⟨ρ ≫ inv (j.app V), ?_, fun m ↦ ?_⟩
  · have h := IsAffineOpen.SpecMap_appLE_fromSpec j hVa hWa le_rfl
    rw [Scheme.Hom.appLE_eq_app, Proj.fromSpec_eq_SpecMap_awayToSection_awayι
      (chartDegreeOne S E U e).property one_pos hWa hle, Category.assoc] at h
    rw [Spec.map_comp, Category.assoc, ← h, ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id,
      Category.id_comp]
  · -- compare after the projection to the chart, which is bijective on sections over `V`
    let D := (symAlg S E).relativeProjTwistingSheafGlueData 1
    refine (D.bijective_π_app
      ((symAlg S E).bijective_relativeProjTwistingSheafGlueData_map_app 1) hr).1 ?_
    have hπ (n : Γ(E, U.toOpens)) := (congrArg ((D.π U).app V)
      (tautologicalSectionRes_eq_app_pullbackSectionsLE S E U.toOpens e n)).trans
        (π_app_universalQuotient_app_pullbackSectionsLE S E U n (basicOpen_le S E U.toOpens e))
    refine (Scheme.Modules.Hom.app_smul _ _ _).trans ((pushforward_obj_smul j _ _ _).trans ?_)
    refine Eq.trans ?_ (hπ m).symm
    have hσ (x) : j.app V ((ρ ≫ inv (j.app V)) x) = ρ x := by
      rw [← ConcreteCategory.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine (congrArg₂ (fun (r : Γ(Proj ((symAlg S E).gradedSectionsGrading U.toOpens), j ⁻¹ᵁ V))
      (t : Γ(Proj.twistingSheaf ((symAlg S E).gradedSectionsGrading U.toOpens) 1, j ⁻¹ᵁ V)) ↦
        r • t) (hσ _) (hπ e)).trans ?_
    -- restrict `awayMk_smul_toTwistingSheaf_one` from the standard open to `j ⁻¹ᵁ V`
    have h := congrArg ((Proj.twistingSheaf _ 1).presheaf.map (homOfLE hle).op)
      (Proj.twistingSheaf.awayMk_smul_toTwistingSheaf_one (chartDegreeOne S E U e)
        (chartDegreeOne S E U m))
    rw [Scheme.Modules.map_smul, Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf] at h
    exact h

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

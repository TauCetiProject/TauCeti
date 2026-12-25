/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.DegreeOne
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FromSpec
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# The universal quotient under the identification of `G(1, E)` with `P(E)`

Let `E` be a quasi-coherent module on a scheme `X`. The isomorphism `P(E) ≅ G(1, E)`
(`AlgebraicGeometry.Scheme.Modules.grassmannianOneIso`) is glued from the charts over the affine
opens of `X`. This file shows that it is the morphism classifying the tautological quotient
`π^* E ⟶ 𝒪(1)` on `P(E)`. It follows that a morphism `a : T ⟶ P(E)` corresponds to the point of
`G(1, E)` classifying the invertible quotient attached to `a`, and that `𝒪(1)` pulls back to the
universal quotient of `G(1, E)`, compatibly with the projections from the pullback of `E`.

The two morphisms `P(E) ⟶ G(1, E)` are compared on the standard opens `D₊(e)`, for `e` a section of
`E` over an affine open `U`. On `D₊(e)` the tautological section `τ(m)` is `(m / e) • τ(e)`, and
`τ(e)` is a basis of `𝒪(1)`. So the kernel of the tautological quotient is the point of the chart of
`G(1, Γ(E, U))` at `e` given by `m ↦ m / e`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.projectiveBundleTwistIso`: the isomorphism `a^* 𝒪(1) ≅ Q`
  when `a : T ⟶ P(E)` corresponds to the point of `G(1, E)` classifying `q : g^* E ⟶ Q`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianOneTwistIso`: the pullback of `𝒪(1)` along
  `G(1, E) ≅ P(E)` is the universal quotient of `G(1, E)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.grassmannianOneIso_inv_eq_grassmannianClassifyingHom`:
  `P(E) ≅ G(1, E)` is the morphism classifying the tautological quotient.
* `AlgebraicGeometry.Scheme.Modules.comp_grassmannianOneIso_inv`: its effect on points.
* `AlgebraicGeometry.Scheme.Modules.Hom.quotientOfMap_projectiveBundleTwistIso_hom` and
  `AlgebraicGeometry.Scheme.Modules.quotientOfMap_grassmannianOneTwistIso_hom`: the isomorphisms
  above are compatible with the projections from the pullback of `E`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Module.Grassmannian TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.ProjectiveBundles HomogeneousLocalization

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

variable (S : Scheme.{u}) (E : S.Modules) [E.IsQuasicoherent]

/-- The restriction of the tautological section `τ(m)` to the standard open `D₊(e)`. -/
private def tautologicalSectionRes (U : S.AffineZariskiSite) (e m : Γ(E, U.toOpens)) :
    Γ((twistingSheaf S E 1).obj, basicOpen S E U.toOpens e) :=
  (universalQuotient S E).app _
    ((projection S E).pullbackSectionsLE E U.toOpens _ (basicOpen_le S E U.toOpens e) m)

private theorem basicOpen_le_nonvanishingLocus_tautologicalSectionRes (U : S.AffineZariskiSite)
    (e : Γ(E, U.toOpens)) : basicOpen S E U.toOpens e ≤
      (twistingSheaf S E 1).obj.nonvanishingLocus (tautologicalSectionRes S E U e e) := by
  have h : tautologicalSectionRes S E U e e = (twistingSheaf S E 1).obj.presheaf.map
      (homOfLE (basicOpen_le S E U.toOpens e)).op (tautologicalSection S E U.toOpens e) := by
    rw [tautologicalSectionRes, Scheme.Hom.pullbackSectionsLE_apply,
      Scheme.Modules.Hom.naturality_apply, tautologicalSection_def]
  rw [h, Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl (basicOpen_def S E U.toOpens e).le

/-- The standard open `D₊(e)`, as an affine open, for a section `e` over an affine open `U`. -/
private abbrev affineBasicOpen (i : Σ U : S.AffineZariskiSite, Γ(E, U.toOpens)) :
    (projectiveBundle S E).affineOpens :=
  ⟨basicOpen S E i.1.toOpens i.2, isAffineOpen_basicOpen S E i.1 i.2⟩

private theorem isOpenCover_affineBasicOpen :
    TopologicalSpace.IsOpenCover fun i ↦ (affineBasicOpen S E i).val :=
  .mk (by rw [iSup_sigma]; exact iSup_basicOpen_eq_top S E)

/-- The section `τ(e)` is a basis of `𝒪(1)` on `D₊(e)`: a function killing it is zero. -/
private theorem smul_tautologicalSectionRes_eq_zero_iff (U : S.AffineZariskiSite)
    (e : Γ(E, U.toOpens)) (a : Γ(projectiveBundle S E, basicOpen S E U.toOpens e)) :
    a • tautologicalSectionRes S E U e e = 0 ↔ a = 0 :=
  ⟨fun h ↦ Scheme.Modules.injective_smul_of_le_nonvanishingLocus (M := (twistingSheaf S E 1).obj)
    (s := tautologicalSectionRes S E U e e)
    (basicOpen_le_nonvanishingLocus_tautologicalSectionRes S E U e) (h.trans (zero_smul _ _).symm),
    fun h ↦ (congrArg (· • _) h).trans (zero_smul _ _)⟩

/-- **Coordinates on a standard open.** Let `e` be a section of `E` over an affine open `U`. The
standard open `D₊(e)` is the image of the standard open of the chart of `P(E)` over `U`; under this
identification the coordinate `m / e` is the function `a` with `τ(m) = a • τ(e)`. -/
private theorem exists_fromSpec_basicOpen (U : S.AffineZariskiSite) (e : Γ(E, U.toOpens)) :
    ∃ σ : CommRingCat.of (Away ((symAlg S E).gradedSectionsGrading U.toOpens)
          (chartDegreeOne S E U e).val) ⟶ Γ(projectiveBundle S E, basicOpen S E U.toOpens e),
      (isAffineOpen_basicOpen S E U e).fromSpec =
          Spec.map σ ≫ Proj.awayι _ _ (chartDegreeOne S E U e).property one_pos ≫ chart S E U ∧
        ∀ m, σ (Away.mk _ (chartDegreeOne S E U e).property 1 (chartDegreeOne S E U m)
            (by rw [one_smul]; exact (chartDegreeOne S E U m).property)) •
          tautologicalSectionRes S E U e e = tautologicalSectionRes S E U e m := by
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
    have hπ (n : Γ(E, U.toOpens)) := π_app_universalQuotient_app_pullbackSectionsLE S E U n
      (basicOpen_le S E U.toOpens e)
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

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]

/-- The standard chart of `Proj ℬ` at `t = f s` followed by `Proj.map f` factors through the chart
at `s` by the map sending `a / s` to `f a / t`. -/
private theorem exists_awayι_comp_map {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A]
    [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) {s : A} {t : B}
    (hs : s ∈ 𝒜 1) (ht : t ∈ ℬ 1) (hst : f s = t) :
    ∃ θ : Away 𝒜 s →+* Away ℬ t,
      Proj.awayι ℬ t ht one_pos ≫ Proj.map f hf =
          Spec.map (CommRingCat.ofHom θ) ≫ Proj.awayι 𝒜 s hs one_pos ∧
        ∀ (a : A) (ha : a ∈ 𝒜 (1 • 1)),
          θ (Away.mk 𝒜 hs 1 a ha) = Away.mk ℬ ht 1 (f a) (f.map_mem ha) := by
  subst hst
  exact ⟨Away.map f s, Proj.awayι_comp_map f hf one_pos s hs, fun a ha ↦ Away.map_mk f s hs 1 a ha⟩

private theorem comp_eq_SpecMap_comp {P P' Q T Z : Scheme.{u}} {A B C D : CommRingCat.{u}}
    (α : D ⟶ C) (θ : C ⟶ B) (σ : B ⟶ A) {w : Spec A ⟶ P} {a : Spec B ⟶ P'} {c : P' ⟶ P}
    {i : P ⟶ Z} {m : P' ⟶ Q} {t : Q ⟶ T} {γ : T ⟶ Z} {b : Spec C ⟶ Q} {d : Spec D ⟶ T}
    (h₁ : w = Spec.map σ ≫ a ≫ c) (h₂ : c ≫ i = m ≫ t ≫ γ) (h₃ : a ≫ m = Spec.map θ ≫ b)
    (h₄ : b ≫ t = Spec.map α ≫ d) : w ≫ i = Spec.map (α ≫ θ ≫ σ) ≫ d ≫ γ := by
  simp only [h₁, h₂, Category.assoc, Spec.map_comp, reassoc_of% h₃, reassoc_of% h₄]

/-- On `D₊(e)`, the isomorphism `P(E) ≅ G(1, E)` is the morphism to the chart of `G(1, Γ(E, U))` at
`e` given by `m ↦ m / e`. -/
private theorem exists_fromSpec_grassmannianOneIso_inv (U : X.AffineZariskiSite)
    (e : Γ(E, U.toOpens)) :
    ∃ κ : ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) →+*
        Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e),
      (projectiveBundle.isAffineOpen_basicOpen X E U e).fromSpec ≫ (grassmannianOneIso E).inv =
          Spec.map (CommRingCat.ofHom κ) ≫ chartι Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) ≫
            grassmannianι E 1 ⟨U.toOpens, U.property⟩ ∧
        ∀ m, κ (ChartAlgebra.universalLinearMap _ (fun _ : Fin 1 ↦ e) m 0) •
          projectiveBundle.tautologicalSectionRes X E U e e =
            projectiveBundle.tautologicalSectionRes X E U e m := by
  obtain ⟨σ, hσ, hτ⟩ := projectiveBundle.exists_fromSpec_basicOpen X E U e
  obtain ⟨θ, hθ, hθm⟩ := exists_awayι_comp_map _
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse ⟨E, inferInstance⟩
        U.property).surjective)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ e)
    (projectiveBundle.chartDegreeOne X E U e).property
    (gradedSymmetricAlgebraSectionsGradedHom_ι ⟨E, inferInstance⟩ U.property e)
  let α : CommRingCat.of (ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e)) ⟶ _ :=
    (ChartAlgebra.awayEquiv Γ(X, U.toOpens) e).toRingEquiv.toCommRingCatIso.hom
  refine ⟨(α ≫ CommRingCat.ofHom θ ≫ σ).hom, ?_, fun m ↦ ?_⟩
  · exact comp_eq_SpecMap_comp α (CommRingCat.ofHom θ) σ hσ
      ((chart_grassmannianOneIso_inv E ⟨U.toOpens, U.property⟩).trans
        (congrArg (· ≫ _) (projectiveBundle.sectionsProjIso_inv _ _)))
      hθ (awayι_toProjIso_inv Γ(X, U.toOpens) e)
  · rw [← hτ m]
    refine congrArg (· • _) ?_
    refine congrArg σ ((congrArg θ (ChartAlgebra.awayEquiv_universalLinearMap _ e m 0)).trans ?_)
    refine (hθm _ _).trans ?_
    congr 1
    exact gradedSymmetricAlgebraSectionsGradedHom_ι ⟨E, inferInstance⟩ U.property m

/-- A ring map describing `P(E) ≅ G(1, E)` on `D₊(e)` restricts to the structure map on
`Γ(X, U)`. -/
private theorem comp_algebraMap_eq_appLE_of_fromSpec (U : X.AffineZariskiSite)
    (e : Γ(E, U.toOpens)) (hVU : projectiveBundle.basicOpen X E U.toOpens e ≤
      projectiveBundle.projection X E ⁻¹ᵁ U.toOpens)
    (κ : ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) →+*
      Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e))
    (hκ : (projectiveBundle.isAffineOpen_basicOpen X E U e).fromSpec ≫ (grassmannianOneIso E).inv =
      Spec.map (CommRingCat.ofHom κ) ≫ chartι Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) ≫
        grassmannianι E 1 ⟨U.toOpens, U.property⟩) :
    κ.comp (algebraMap Γ(X, U.toOpens) _) =
      ((projectiveBundle.projection X E).appLE _ _ hVU).hom := by
  have h := congrArg (· ≫ grassmannianToBase E 1) hκ
  simp only [Category.assoc, grassmannianOneIso_inv_toBase, grassmannianι_toBase,
    chartι_toSpec_assoc] at h
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec _ U.property _ hVU, ← Spec.map_comp_assoc] at h
  have h' := Spec.map_injective ((cancel_mono _).1 h)
  exact (congrArg CommRingCat.Hom.hom h').symm

/-- **The isomorphism `P(E) ≅ G(1, E)` classifies the tautological quotient `π^* E ⟶ 𝒪(1)`.** -/
theorem grassmannianOneIso_inv_eq_grassmannianClassifyingHom :
    (grassmannianOneIso E).inv = Hom.grassmannianClassifyingHom (k := 1)
      (Q := (InvertibleSheaf.toFiniteLocallyFree _).obj (projectiveBundle.twistingSheaf X E 1))
      (projectiveBundle.universalQuotient X E)
      (InvertibleSheaf.rank_toFiniteLocallyFree_apply _) := by
  refine Scheme.hom_ext_of_isOpenCover_fromSpec
    (projectiveBundle.isOpenCover_affineBasicOpen X E) fun ⟨U, e⟩ ↦ ?_
  obtain ⟨κ, hκ, hκm⟩ := exists_fromSpec_grassmannianOneIso_inv E U e
  have hVU := projectiveBundle.basicOpen_le X E U.toOpens e
  refine hκ.trans ((Hom.fromSpec_grassmannianClassifyingHom _ _
    (W := ⟨U.toOpens, U.property⟩) (V := ⟨_, projectiveBundle.isAffineOpen_basicOpen X E U e⟩)
    hVU).trans ?_).symm
  let := ((projectiveBundle.projection X E).appLE _ _ hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback (projectiveBundle.projection X E)).obj E,
    projectiveBundle.basicOpen X E U.toOpens e)
    ((projectiveBundle.projection X E).appLE _ _ hVU).hom
  have := IsScalarTower.of_compHom Γ(X, U.toOpens)
    Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e)
    Γ((pullback (projectiveBundle.projection X E)).obj E,
      projectiveBundle.basicOpen X E U.toOpens e)
  have hκa := comp_algebraMap_eq_appLE_of_fromSpec E U e hVU κ hκ
  let κ' : ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) →ₐ[Γ(X, U.toOpens)]
      Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e) :=
    { κ with commutes' := RingHom.congr_fun hκa }
  refine Eq.trans ?_ ((congrArg (· ≫ _) (toSchemeHom_chartHomEquiv (fun _ : Fin 1 ↦ e) κ')).trans
    (Category.assoc _ _ _))
  refine congrArg (toSchemeHom · ≫ _) ?_
  rw [IsBaseChange.grassmannianEquiv_self_baseChange]
  ext x
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, Hom.toSubmodule_grassmannianQuotientPoint,
    toSubmodule_chartHomEquiv_apply]
  refine (Submodule.mem_map_equiv _).trans ?_
  rw [LinearEquiv.symm_symm, LinearMap.mem_ker, LinearMap.mem_ker]
  let L := (κ'.toLinearMap.compLeft (Fin 1) ∘ₗ
    ChartAlgebra.universalLinearMap Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e)).liftBaseChange
      Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e)
  have key (x) : (projectiveBundle.universalQuotient X E).appₗ
        (projectiveBundle.basicOpen X E U.toOpens e)
        (((projectiveBundle.projection X E).isBaseChange_pullbackSectionsLE_appLE E U.property
          (projectiveBundle.isAffineOpen_basicOpen X E U e) hVU).equiv x) =
      L x 0 • projectiveBundle.tautologicalSectionRes X E U e e := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply, add_smul]
    | tmul a m =>
      have hL : L (a ⊗ₜ m) 0 = a • κ (ChartAlgebra.universalLinearMap _ (fun _ : Fin 1 ↦ e) m 0) :=
        congrFun (LinearMap.liftBaseChange_tmul _ _ _ _) 0
      rw [hL, smul_assoc, hκm m]
      exact (congrArg _ (IsBaseChange.equiv_tmul _ _ _)).trans
        ((LinearMap.map_smul _ a _).trans (congrArg (a • ·)
          ((Hom.appₗ_apply _ _ _).trans (congrArg _
            (congrFun (LinearMap.coe_toLinearMapOfCompHom _ _) m)))))
  refine (Eq.congr_left (key x)).trans
    ((projectiveBundle.smul_tautologicalSectionRes_eq_zero_iff X E U e _).trans
      ⟨fun h ↦ funext fun i ↦ Subsingleton.elim 0 i ▸ h, fun h ↦ congrFun h 0⟩)

section Classifying

variable {E} {T : Scheme.{u}} {g : T ⟶ X} {Q : FiniteLocallyFreeSheaf T}
  (q : (pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = 1)
  (a : T ⟶ projectiveBundle X E)

/-- **`P(E) ≅ G(1, E)` on points.** Let `a : T ⟶ P(E)` be a morphism over `g : T ⟶ X`, and let
`q : g^* E ⟶ Q` be the invertible quotient `g^* E ⟶ a^* 𝒪(1)` attached to `a`, followed by an
isomorphism `e : a^* 𝒪(1) ≅ Q`. Then `P(E) ≅ G(1, E)` sends `a` to the point classifying `q`. -/
theorem comp_grassmannianOneIso_inv (ha : a ≫ projectiveBundle.projection X E = g)
    (e : (pullback a).obj (projectiveBundle.twistingSheaf X E 1).obj ≅ Q.obj)
    (h : projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ ha ≫ e.hom = q) :
    a ≫ (grassmannianOneIso E).inv = q.grassmannianClassifyingHom hk := by
  rw [grassmannianOneIso_inv_eq_grassmannianClassifyingHom]
  refine Hom.comp_grassmannianClassifyingHom _ _ a ha q hk e ?_
  rw [← h, projectiveBundle.quotientOfMap_def]
  simp only [Category.assoc]
  rfl

variable (h : a ≫ (grassmannianOneIso E).inv = q.grassmannianClassifyingHom hk)

include h in
/-- A morphism to `P(E)` corresponding to the point of `G(1, E)` classifying a quotient of `g^* E`
lies over `g`. -/
theorem Hom.comp_projection_of_comp_grassmannianOneIso_inv :
    a ≫ projectiveBundle.projection X E = g := by
  rw [← grassmannianOneIso_inv_toBase, reassoc_of% h, q.grassmannianClassifyingHom_toBase]

/-- The invertible quotient of `g^* E` attached to `a : T ⟶ P(E)`, with target a finite locally
free sheaf. -/
private def quotientOfMapFiniteLocallyFree (ha : a ≫ projectiveBundle.projection X E = g) :
    (pullback g).obj E ⟶ ((InvertibleSheaf.toFiniteLocallyFree T).obj
      (projectiveBundle.quotientLine ⟨E, inferInstance⟩ a)).obj :=
  projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ ha ≫
    eqToHom (InvertibleSheaf.pullback_obj_obj _ _).symm

private instance (ha : a ≫ projectiveBundle.projection X E = g) :
    Epi (quotientOfMapFiniteLocallyFree a ha) := by
  rw [quotientOfMapFiniteLocallyFree]
  exact epi_comp _ _

/-- **The point classifying `q` pulls `𝒪(1)` back to the target of `q`.** Let `a : T ⟶ P(E)`
correspond, under `P(E) ≅ G(1, E)`, to the point classifying an invertible quotient `q : g^* E ⟶ Q`.
Then `a^* 𝒪(1)` is `Q`, compatibly with the projections from `g^* E`
(`AlgebraicGeometry.Scheme.Modules.Hom.quotientOfMap_projectiveBundleTwistIso_hom`). -/
def Hom.projectiveBundleTwistIso :
    (pullback a).obj (projectiveBundle.twistingSheaf X E 1).obj ≅ Q.obj :=
  have ha := q.comp_projection_of_comp_grassmannianOneIso_inv hk a h
  eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm ≪≫
    (Hom.grassmannianClassifiedQuotientIsoOfEq (quotientOfMapFiniteLocallyFree a ha)
      (InvertibleSheaf.rank_toFiniteLocallyFree_apply _) (a ≫ (grassmannianOneIso E).inv)
      (by rw [Category.assoc, grassmannianOneIso_inv_toBase, ha])
      (comp_grassmannianOneIso_inv _ _ a ha
        (eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm) rfl)).symm ≪≫
    q.grassmannianClassifiedQuotientIsoOfEq hk _ _ h

/-- The isomorphism `a^* 𝒪(1) ≅ Q` carries the invertible quotient `g^* E ⟶ a^* 𝒪(1)` attached to
`a` to `q`. -/
@[reassoc (attr := simp)]
theorem Hom.quotientOfMap_projectiveBundleTwistIso_hom :
    projectiveBundle.quotientOfMap ⟨E, inferInstance⟩
        (q.comp_projection_of_comp_grassmannianOneIso_inv hk a h) ≫
        (q.projectiveBundleTwistIso hk a h).hom = q := by
  have ha := q.comp_projection_of_comp_grassmannianOneIso_inv hk a h
  have h₁ : projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ ha ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj _ _).symm = quotientOfMapFiniteLocallyFree a ha :=
    rfl
  have h₂ := (Iso.comp_inv_eq _).2
    (Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom
    (quotientOfMapFiniteLocallyFree a ha) (InvertibleSheaf.rank_toFiniteLocallyFree_apply _)
    (a ≫ (grassmannianOneIso E).inv)
    (by rw [Category.assoc, grassmannianOneIso_inv_toBase, ha])
    (comp_grassmannianOneIso_inv _ _ a ha
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm) rfl)).symm
  rw [Hom.projectiveBundleTwistIso, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, reassoc_of% h₁]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    (q.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom hk _ _ h))

end Classifying

/-- **The pullback of `𝒪(1)` to `G(1, E)` is the universal quotient**, compatibly with the
projections (`quotientOfMap_grassmannianOneTwistIso_hom`). -/
def grassmannianOneTwistIso :
    (pullback (grassmannianOneIso E).hom).obj (projectiveBundle.twistingSheaf X E 1).obj ≅
      (grassmannianUniversalQuotient E 1).obj :=
  (grassmannianUniversalQuotientπ E 1).projectiveBundleTwistIso
    (rank_grassmannianUniversalQuotient E 1) (grassmannianOneIso E).hom
    (by rw [Iso.hom_inv_id, grassmannianClassifyingHom_grassmannianUniversalQuotientπ])

/-- The isomorphism of `grassmannianOneTwistIso` carries the pullback of the tautological quotient
of `P(E)` to the universal quotient map of `G(1, E)`. -/
@[reassoc (attr := simp)]
theorem quotientOfMap_grassmannianOneTwistIso_hom :
    projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ (grassmannianOneIso_hom_projection E) ≫
      (grassmannianOneTwistIso E).hom = grassmannianUniversalQuotientπ E 1 :=
  Hom.quotientOfMap_projectiveBundleTwistIso_hom _ _ _ _

end AlgebraicGeometry.Scheme.Modules

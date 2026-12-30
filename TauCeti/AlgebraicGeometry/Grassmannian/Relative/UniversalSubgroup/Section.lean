/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.UniversalSubgroup.HomExt

import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Affine
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Quotient
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.RingTheory.Grassmannian.HopfIdeal

/-!
# Closed subgroup schemes of `G` are classified by sections of the Hopf-ideal locus

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, let `k` be
a natural number, let `L` be the closed subscheme of Hopf ideals of the relative Grassmannian
`G(k, π_* 𝒪_G)` (`CategoryTheory.Over.grassmannianHopfIdealLocus`), and let `Z ⊆ G ×_X L` be the
universal family over it (`CategoryTheory.Over.grassmannianHopfIdealLocusFamilyToGrp`). This file
shows that every closed subgroup scheme `V(I)` of `G` which is finite locally free of constant rank
`k` over `X` is the inverse image of `Z` along `G ⟶ G ×_X L` for exactly one section `s : X ⟶ L`
of `L ⟶ X` (`CategoryTheory.Over.existsUnique_comap_grassmannianHopfIdealLocusFamilyToGrp_eq`).
This is the classification of such subgroup schemes by the points of `L` with values in the base
`X` itself; for a general `X`-scheme `T` the injectivity half is
`CategoryTheory.Over.grassmannianHopfIdealLocus_hom_ext`.

The section is the classifying section of the quotient `π_* 𝒪_G ⟶ (π ∘ ι)_* 𝒪_{V(I)}` given by
restriction of functions along the inclusion `ι : V(I) ⟶ G`, which is finite locally free of rank
`k` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSection`). It factors through `L` because
over each affine open `U = Spec R` of `X`, the ideal of `V(I) ×_X U` in the affine group scheme
`G ×_X U` over `Spec R` is a Hopf ideal
(`AlgebraicGeometry.Scheme.IdealSheafData.isHopfIdeal_ideal_top`), and this ideal is the image of
the kernel of the quotient over `U`. Over the same affine charts the inverse image of the universal
quotient closed subscheme along the section is cut out by that ideal
(`AlgebraicGeometry.Scheme.Hom.comap_grassmannianUniversalIdeal_eq_ofIdealTop`), so it is `I`.

## Main results

* `CategoryTheory.Over.existsUnique_comap_grassmannianHopfIdealLocusFamilyToGrp_eq`: a closed
  subgroup scheme of `G`, finite locally free of constant rank `k` over `X`, is the inverse image of
  the universal family along exactly one section of the Hopf-ideal locus.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §6.5, for the parameter scheme
  of finite locally free subgroup schemes.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its universal quotient.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian MonoidalCategory
  Scheme.IdealSheafData TauCeti.AlgebraicGeometry

namespace CategoryTheory.Over

variable {X : Scheme.{u}} {G : Over X} [IsAffineHom G.hom] {k : ℕ} (I : G.left.IdealSheafData)
  [IsFinite (I.subschemeι ≫ G.hom)] [AlgebraicGeometry.Flat (I.subschemeι ≫ G.hom)]
  [LocallyOfFinitePresentation (I.subschemeι ≫ G.hom)]

/-- The functions on the closed subscheme `V(I)` of `G`, pushed forward to `X`: a finite locally
free sheaf on `X`. -/
private noncomputable abbrev subschemeFunctions : FiniteLocallyFreeSheaf X :=
  ⟨(I.subschemeι ≫ G.hom).pushforwardStructureAlgebra.X, by
    rw [Scheme.Hom.pushforwardStructureAlgebra_X]
    exact Scheme.Modules.isFiniteLocallyFree_pushforward_unit _⟩

/-- Restriction of functions from `G` to the closed subscheme `V(I)`, pushed forward to `X`. -/
private noncomputable def restrictFunctions :
    G.hom.pushforwardStructureAlgebra.X ⟶ (subschemeFunctions I).obj :=
  (Scheme.Hom.pushforwardStructureAlgebraMap I.subschemeι rfl).hom.hom

omit [IsAffineHom G.hom] in
/-- Restriction of functions is restriction of sections along the inclusion of `V(I)`. -/
private theorem restrictFunctions_app (U : X.Opens)
    (x : Γ(G.hom.pushforwardStructureAlgebra.X, U)) :
    (restrictFunctions I).app U x = I.subschemeι.app (G.hom ⁻¹ᵁ U) x := by
  have h := Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply I.subschemeι rfl U x
  rw [CommMon.sectionsAlgHom_apply, Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
    at h
  refine h.trans ((RingEquiv.symm_apply_eq _).2 ?_)
  refine Eq.trans ?_ (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply _ _ _).symm
  rw [Scheme.Hom.app_eq_appLE]
  -- the two sides differ only in how the open `G.hom ⁻¹ᵁ U` is presented
  rfl

/-- Restriction of functions to a closed subscheme is surjective. -/
private instance : Epi (restrictFunctions I) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU y ↦ ?_
  obtain ⟨x, hx⟩ := Scheme.Hom.app_surjective I.subschemeι (G.hom ⁻¹ᵁ U) (hU.preimage G.hom) y
  exact ⟨x, (restrictFunctions_app I U x).trans hx⟩

omit [IsAffineHom G.hom] in
/-- The functions on `V(I)` have rank `k` when `V(I)` has rank `k` over `X`. -/
private theorem rank_subschemeFunctions (hk : ∀ x, (I.subschemeι ≫ G.hom).finrank x = k)
    (x : X) : (subschemeFunctions I).rank x = k := by
  have : subschemeFunctions I = (FiniteLocallyFreeSheaf.pushforward (I.subschemeι ≫ G.hom)).obj
      (𝟙_ (FiniteLocallyFreeSheaf I.subscheme)) :=
    ObjectProperty.FullSubcategory.ext
      (FiniteLocallyFreeSheaf.pushforward_obj_obj _ (𝟙_ (FiniteLocallyFreeSheaf I.subscheme))).symm
  rw [this]
  exact (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply _ x).trans (hk x)

/-- Over an affine open `U` of `X`, the ideal of `V(I) ×_X U` in `G ×_X U` is the image of the
kernel of restriction of functions over `U`. -/
private theorem restrictScalars_ideal_comap_pullbackFst (U : X.affineOpens) :
    ((I.comap (pullback.fst G.hom U.property.fromSpec)).ideal
        ⟨⊤, isAffineOpen_top _⟩).restrictScalars Γ(X, U.val) =
      (LinearMap.ker ((restrictFunctions I).appₗ U.val)).map
        (G.hom.pushforwardSectionsLinearEquiv U.property).toLinearMap := by
  have hle :=
    (Scheme.Hom.isPullback_pullbackFst_fromSpec G.hom U.property).toCommSq.top_le_preimage_preimage
  rw [I.ideal_comap_of_le (pullback.fst G.hom U.property.fromSpec)
    ⟨G.hom ⁻¹ᵁ U.val, U.property.preimage G.hom⟩ ⟨⊤, isAffineOpen_top _⟩ hle]
  let σ := G.hom.pushforwardStructureAlgebraSectionsRingEquiv U.val
  let φ := (pullback.fst G.hom U.property.fromSpec).appLE
    (⟨G.hom ⁻¹ᵁ U.val, U.property.preimage G.hom⟩ : G.left.affineOpens).val
    (⟨⊤, isAffineOpen_top _⟩ : (Limits.pullback G.hom U.property.fromSpec).affineOpens).val hle
  have he (x : Γ(G.hom.pushforwardStructureAlgebra.X, U.val)) :
      G.hom.pushforwardSectionsLinearEquiv U.property x = φ (σ x) :=
    (Scheme.Hom.pushforwardSectionsLinearEquiv_apply _ _ x).trans
      (congrArg φ (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply _ _ x).symm)
  have hker (x : Γ(G.hom.pushforwardStructureAlgebra.X, U.val)) :
      x ∈ LinearMap.ker ((restrictFunctions I).appₗ U.val) ↔
        σ x ∈ I.ideal ⟨G.hom ⁻¹ᵁ U.val, U.property.preimage G.hom⟩ := by
    rw [LinearMap.mem_ker, Scheme.Modules.Hom.appₗ_apply, restrictFunctions_app,
      ← I.ker_subschemeι_app ⟨G.hom ⁻¹ᵁ U.val, U.property.preimage G.hom⟩, RingHom.mem_ker,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
    -- the sections of `π_* 𝒪_G` over `U` are those of `𝒪_G` over `π ⁻¹ U`
    rfl
  have hφ : Function.Surjective φ := fun y ↦
    ⟨σ ((G.hom.pushforwardSectionsLinearEquiv U.property).symm y),
      (he _).symm.trans (LinearEquiv.apply_symm_apply _ y)⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hφ).1 hy
    refine ⟨σ.symm x, (hker _).2 (by rwa [RingEquiv.apply_symm_apply]), ?_⟩
    rw [LinearEquiv.coe_toLinearMap, he, RingEquiv.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, he]
    exact Ideal.mem_map_of_mem _ ((hker x).1 hx)

/-- Over an affine open `U` of `X`, the ideal of `V(I) ×_X U` in `G ×_X U` is the image of the
kernel of the point classified by restriction of functions over `U`. -/
private theorem restrictScalars_ideal_comap_pullbackFst_eq_map_toSubmodule
    (hk : ∀ x, (I.subschemeι ≫ G.hom).finrank x = k) (U : X.affineOpens) :
    ((I.comap (pullback.fst G.hom U.property.fromSpec)).ideal
        ⟨⊤, isAffineOpen_top _⟩).restrictScalars Γ(X, U.val) =
      ((restrictFunctions I).grassmannianQuotientPoint (rank_subschemeFunctions I hk)
        U).toSubmodule.map (G.hom.pushforwardSectionsLinearEquiv U.property).toLinearMap := by
  rw [restrictScalars_ideal_comap_pullbackFst,
    Scheme.Modules.Hom.toSubmodule_grassmannianQuotientPoint]

omit [IsFinite (I.subschemeι ≫ G.hom)] [AlgebraicGeometry.Flat (I.subschemeι ≫ G.hom)]
  [LocallyOfFinitePresentation (I.subschemeι ≫ G.hom)] in
/-- Over an affine open `U` of `X`, the ideal of `V(I) ×_X U` in the affine group scheme `G ×_X U`
over `Spec Γ(X, U)` is a Hopf ideal when `V(I)` is a subgroup scheme of `G`. -/
private theorem isHopfIdeal_ideal_comap_pullbackFst [GrpObj G]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ G.hom) ⟶ G))
    (U : X.affineOpens) :
    ((I.comap (pullback.fst G.hom U.property.fromSpec)).ideal
      ⟨⊤, isAffineOpen_top _⟩).IsHopfIdeal Γ(X, U.val) := by
  have h := TauCeti.GroupScheme.exists_grpObj_isMonHom_comap
    (G' := ((Over.pullback U.property.fromSpec).mapGrp.obj (Grp.mk G)).X)
    (g := pullback.fst G.hom U.property.fromSpec) pullback.condition
    (TauCeti.GroupScheme.pullback_mul_left_fst (G := G) U.property.fromSpec) I hI
  exact Scheme.IdealSheafData.isHopfIdeal_ideal_top (R := Γ(X, U.val)) _ h

/-- The classifying section of restriction of functions to a closed subgroup scheme factors
through the Hopf-ideal locus, uniquely. -/
private theorem existsUnique_grassmannianHopfIdealLocus_section [GrpObj G]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ G.hom) ⟶ G))
    (hk : ∀ x, (I.subschemeι ≫ G.hom).finrank x = k) :
    ∃! s : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme,
      s ≫ (G.grassmannianHopfIdealLocus k).subschemeι =
        (restrictFunctions I).grassmannianSection (rank_subschemeFunctions I hk) := by
  rw [grassmannianHopfIdealLocus_def]
  refine Scheme.Modules.Hom.existsUnique_grassmannianHopfSection _ _ _ _ _ _ fun U ↦ ?_
  have := isHopfIdeal_ideal_comap_pullbackFst I hI U
  exact Module.Grassmannian.hopfIdealLocus_grassmannianCongr_baseChange_self_eq_bot _ _ _
    (restrictScalars_ideal_comap_pullbackFst_eq_map_toSubmodule I hk U)

/-- The charts `G ×_X U ⟶ G` over the affine opens `U` of `X` are open immersions. -/
private instance (U : X.affineOpens) :
    IsOpenImmersion (pullback.fst G.hom U.property.fromSpec) := by
  -- the instance for `IsAffineOpen.fromSpec` is not found from the membership `U.property`
  have := U.property.isOpenImmersion_fromSpec
  infer_instance

omit [IsAffineHom G.hom] in
/-- The charts `G ×_X U ⟶ G` over the affine opens `U` of `X` cover `G`. -/
private theorem iSup_opensRange_pullbackFst_fromSpec :
    ⨆ U : X.affineOpens, (pullback.fst G.hom U.property.fromSpec).opensRange = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_affineOpens_eq_top X).ge
    (Set.mem_univ (G.hom x)))
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨U, ?_⟩
  have := U.property.isOpenImmersion_fromSpec
  rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange]
  exact U.property.range_fromSpec.ge hU

/-- The inverse image of the universal quotient closed subscheme along the classifying section of
restriction of functions to `V(I)` is `V(I)`. -/
private theorem comap_grassmannianUniversalIdeal_grassmannianSection
    (hk : ∀ x, (I.subschemeι ≫ G.hom).finrank x = k) :
    (G.hom.grassmannianUniversalIdeal k).comap
      (pullback.lift (G.hom ≫ (restrictFunctions I).grassmannianSection
        (rank_subschemeFunctions I hk)) (𝟙 G.left) (by simp)) = I := by
  -- compare the two ideal sheaves on the charts `G ×_X U`, through `Spec (Γ(X, U) ⊗ H) ≅ G ×_X U`
  refine ext_of_comap_iSup_opensRange_eq_top
    (fun U : X.affineOpens ↦ pullback.fst G.hom U.property.fromSpec)
    iSup_opensRange_pullbackFst_fromSpec fun U ↦ ?_
  let H := Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
  let ψ : Γ(X, U.val) ⊗[Γ(X, U.val)] H ≃ₐ[Γ(X, U.val)] H := Algebra.TensorProduct.lid _ _
  have hψ : CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[Γ(X, U.val)] Γ(X, U.val) ⊗[Γ(X, U.val)] H).toRingHom =
      ψ.toRingEquiv.symm.toCommRingCatIso.hom := by
    ext h
    simp [ψ]
  have : IsIso (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[Γ(X, U.val)] Γ(X, U.val) ⊗[Γ(X, U.val)] H).toRingHom)) := by
    rw [hψ]
    infer_instance
  refine comap_injective_of_isIso (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[Γ(X, U.val)] Γ(X, U.val) ⊗[Γ(X, U.val)] H).toRingHom) ≫
    (Limits.pullback G.hom U.property.fromSpec).isoSpec.inv) ?_
  dsimp only
  rw [← comap_comp, ← comap_comp]
  refine (Scheme.Hom.comap_grassmannianUniversalIdeal_eq_ofIdealTop U
    ((restrictFunctions I).grassmannianQuotientPoint (rank_subschemeFunctions I hk) U
      |>.baseChange Γ(X, U.val)) _ ?_ (by simp)).trans ?_
  · -- the chart maps to the Grassmannian through the point classified over `U`
    simp only [Category.assoc, pullback.lift_fst]
    rw [pullback.condition_assoc, Scheme.Hom.isoSpec_inv_pullbackSnd_assoc G.hom U.property,
      Scheme.Modules.Hom.fromSpec_grassmannianSection, ← Spec.map_comp_assoc]
    congr 2
    ext r
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  · rw [← IsAffineOpen.fromSpec_top, comap_SpecMap_fromSpec_eq_ofIdealTop]
    -- the image of the classified point is the extension of the ideal of `V(I) ×_X U`
    have h := toSubmodule_grassmannianCongr_baseChange_self_eq_restrictScalars_map _ _ _
      (restrictScalars_ideal_comap_pullbackFst_eq_map_toSubmodule I hk U)
    refine congrArg (fun J : Ideal _ ↦ ofIdealTop (J.map (Scheme.ΓSpecIso _).inv.hom)) ?_
    exact (congrArg (fun S ↦ Ideal.span (SetLike.coe S)) h).trans (Ideal.span_eq _)
variable (G) in
/-- **Closed subgroup schemes of `G` are classified by sections of the Hopf-ideal locus.** Let `L`
be the closed subscheme of Hopf ideals of `G(k, π_* 𝒪_G)` and `Z ⊆ G ×_X L` the universal family
over it. A closed subgroup scheme `V(I)` of `G` which is finite locally free of constant rank `k`
over `X` is the inverse image of `Z` along `G ⟶ G ×_X L` for exactly one section `s` of
`L ⟶ X`. -/
theorem existsUnique_comap_grassmannianHopfIdealLocusFamilyToGrp_eq [GrpObj G]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ G.hom) ⟶ G))
    (hk : ∀ x, (I.subschemeι ≫ G.hom).finrank x = k) :
    ∃! s : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme,
      ∃ hs : s ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase _ k = 𝟙 X,
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.lift (𝟙 G.left) (G.hom ≫ s) (by simp [hs])) = I := by
  -- the inverse image of `Z` along a section is that of the universal quotient closed subscheme
  have hcomp (s : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme)
      (hs : s ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase _ k = 𝟙 X) :
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.lift (𝟙 G.left) (G.hom ≫ s) (by simp [hs])) =
      (G.hom.grassmannianUniversalIdeal k).comap
        (pullback.lift (G.hom ≫ s ≫ (G.grassmannianHopfIdealLocus k).subschemeι) (𝟙 G.left)
          (by simp [hs])) := by
    refine (congrArg (fun J ↦ Scheme.IdealSheafData.comap J
      (pullback.lift (𝟙 G.left) (G.hom ≫ s) (by simp [hs])))
      (ker_grassmannianHopfIdealLocusFamilyToGrp_left G k)).trans
      ((comap_comp _ _ _).symm.trans (congrArg _ ?_))
    exact pullback.hom_ext (by simp) (by simp)
  obtain ⟨s, hs₀, -⟩ := existsUnique_grassmannianHopfIdealLocus_section I hI hk
  have hs : s ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
      Scheme.Modules.grassmannianToBase _ k = 𝟙 X := by
    rw [reassoc_of% hs₀, Scheme.Modules.Hom.grassmannianSection_toBase]
  have hsI : (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
      (pullback.lift (𝟙 G.left) (G.hom ≫ s) (by simp [hs])) = I := by
    rw [hcomp s hs]
    convert comap_grassmannianUniversalIdeal_grassmannianSection I hk using 3
    rw [hs₀]
  refine ⟨s, ⟨hs, hsI⟩, fun s' ⟨hs', h'⟩ ↦ ?_⟩
  · -- both sections pull the universal family back to `I`, so they agree by injectivity
    have hmap (f : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme)
        (hf : f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k = 𝟙 X) :
        pullback.map G.hom (𝟙 X) G.hom ((G.grassmannianHopfIdealLocus k).subschemeι ≫
            Scheme.Modules.grassmannianToBase _ k) (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]) =
          pullback.fst G.hom (𝟙 X) ≫ pullback.lift (𝟙 G.left) (G.hom ≫ f) (by simp [hf]) :=
      pullback.hom_ext (by simp) (by simp [pullback.condition_assoc])
    refine grassmannianHopfIdealLocus_hom_ext (g := 𝟙 X) hs' hs
      ((congrArg (Scheme.IdealSheafData.comap _) (hmap s' hs')).trans
        (Eq.trans ?_ (congrArg (Scheme.IdealSheafData.comap _) (hmap s hs)).symm))
    refine (comap_comp _ _ _).trans (Eq.trans ?_ (comap_comp _ _ _).symm)
    exact congrArg (Scheme.IdealSheafData.comap · _) (h'.trans hsI.symm)

end CategoryTheory.Over

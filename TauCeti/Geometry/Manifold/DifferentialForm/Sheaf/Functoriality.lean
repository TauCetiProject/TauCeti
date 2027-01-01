/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Resolution
public import TauCeti.Topology.Sheaves.Cohomology.Comap
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# Functoriality of the sheaves of smooth forms

The sheaves `Ω^k(-; F)` of smooth forms on a manifold, and the de Rham complex they form, are
functorial in two ways.

* A continuous linear map `L : F →L[ℝ] G` of coefficient spaces induces
  `Ω^k_M(-; F) ⟶ Ω^k_M(-; G)`, by applying `L` to the values of a form.
* A smooth map `f : M → N` induces `Ω^k_N(-; F) ⟶ f_* Ω^k_M(-; F)`, by pulling a form on an open
  subset `U` of `N` back to `f⁻¹ U`.

Both commute with the exterior derivative, and both are compatible with the inclusion of the
constant sheaf into the `0`-forms. So they are morphisms of the de Rham resolutions of constant
sheaves, which is what makes the comparison of sheaf cohomology with de Rham cohomology natural.

## Main declarations

* `TauCeti.smoothFormSheaf.mapCoeff`, `TauCeti.smoothDeRhamSheafComplex.mapCoeff`: change of
  coefficients.
* `TauCeti.smoothFormSheaf.comap`, `TauCeti.smoothDeRhamSheafComplex.comap`: pullback along a
  smooth map.
* `TauCeti.smoothFormSheaf.constantSheaf_map_comp_ofConstantSheaf`,
  `TauCeti.smoothFormSheaf.ofConstantSheaf_comp_comap`: compatibility with constants.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Sections 2 and 8.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

universe u v w

/-! ### Change of coefficients -/

section Coeff

variable {E : Type v} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace smoothFormSheaf

/-- **Change of coefficients on the sheaves of smooth forms**: the morphism
`Ω^k(-; F) ⟶ Ω^k(-; G)` applying a continuous linear map `L : F →L[ℝ] G` to the values of a
form. -/
def mapCoeff [IsManifold I 1 M] (L : F →L[ℝ] G) (k : ℕ) :
    smoothFormSheaf I M F k ⟶ smoothFormSheaf I M G k :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        (SmoothForm.mapCoeff (I := I) (M := (U.unop : Opens M)) L).toAddMonoidHom
      naturality _ _ f := AddCommGrpCat.ext fun φ ↦
        (SmoothForm.mpullback_mapCoeff L (Opens.inclusion f.unop.le)
          (contMDiff_inclusion f.unop.le) φ).symm }

/-- On sections, `TauCeti.smoothFormSheaf.mapCoeff` is `TauCeti.SmoothForm.mapCoeff`. -/
@[simp]
theorem mapCoeff_hom_app_apply [IsManifold I 1 M] (L : F →L[ℝ] G) (k : ℕ)
    (U : (Opens (TopCat.of M))ᵒᵖ) (φ : SmoothForm I (U.unop : Opens M) F k) :
    (mapCoeff I M L k).hom.app U φ = SmoothForm.mapCoeff L φ :=
  (rfl)

/-- The exterior derivative commutes with change of coefficients. -/
@[reassoc]
theorem d_comp_mapCoeff [IsManifold I 2 M] (L : F →L[ℝ] G) (k : ℕ) :
    d I M F k ≫ mapCoeff I M L (k + 1) = mapCoeff I M L k ≫ d I M G k := by
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦ ?_
  rw [Sheaf.comp_hom_app_apply, Sheaf.comp_hom_app_apply]
  exact ((congrArg _ (d_hom_app_apply I M F k U φ)).trans
    (SmoothForm.mextDerivₗ_mapCoeff L φ).symm).trans (d_hom_app_apply I M G k U _).symm

end smoothFormSheaf

/-- Change of coefficients as a morphism of de Rham complexes of sheaves. -/
def smoothDeRhamSheafComplex.mapCoeff [IsManifold I 2 M] (L : F →L[ℝ] G) :
    smoothDeRhamSheafComplex I M F ⟶ smoothDeRhamSheafComplex I M G :=
  CochainComplex.ofHom (smoothFormSheaf.mapCoeff I M L)
    (fun k ↦ by
      rw [smoothDeRhamSheafComplex_d, smoothDeRhamSheafComplex_d]
      exact smoothFormSheaf.d_comp_mapCoeff I M L k)

/-- In degree `k`, change of coefficients on the de Rham complex of sheaves is change of
coefficients on `k`-forms. -/
@[simp]
theorem smoothDeRhamSheafComplex.mapCoeff_f [IsManifold I 2 M] (L : F →L[ℝ] G) (k : ℕ) :
    (smoothDeRhamSheafComplex.mapCoeff I M L).f k = smoothFormSheaf.mapCoeff I M L k :=
  (rfl)

/-- On global sections of the de Rham complex of sheaves, change of coefficients is
`TauCeti.SmoothForm.mapCoeff` on the forms on `M`. -/
theorem smoothDeRhamSheafComplex.mapCoeff_f_hom_app_globalSectionsEquiv_symm [IsManifold I 2 M]
    (L : F →L[ℝ] G) (k : ℕ) (φ : SmoothForm I M F k) :
    ((smoothDeRhamSheafComplex.mapCoeff I M L).f k).hom.app (op ⊤)
        ((globalSectionsEquiv I M F k).symm φ) =
      (globalSectionsEquiv I M G k).symm (SmoothForm.mapCoeff L φ) := by
  rw [mapCoeff_f, globalSectionsEquiv_symm_eq, globalSectionsEquiv_symm_eq,
    smoothFormSheaf.globalSectionsEquiv_symm_apply, smoothFormSheaf.globalSectionsEquiv_symm_apply]
  exact (smoothFormSheaf.mapCoeff_hom_app_apply I M L k (op ⊤) _).trans
    (SmoothForm.mpullback_mapCoeff L _ contMDiff_subtypeVal φ).symm

end Coeff

/-! ### Pullback along a smooth map -/

section Comap

variable {E E' : Type u} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N} (hf : ContMDiff I I' ∞ f)

namespace smoothFormSheaf

/-- **Pullback of forms as a morphism of sheaves**: for a smooth map `f : M → N`, the morphism
`Ω^k_N(-; F) ⟶ f_* Ω^k_M(-; F)` sending a form on an open subset `U` of `N` to its pullback to
`f⁻¹ U`. -/
def comap [IsManifold I 1 M] [IsManifold I' 1 N] (k : ℕ) : smoothFormSheaf I' N F k ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (smoothFormSheaf I M F k) :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom (SmoothForm.mpullback
        (M := (⟨f ⁻¹' (U.unop : Opens N), (U.unop : Opens N).isOpen.preimage hf.continuous⟩ :
          Opens M)) (M' := (U.unop : Opens N)) (k := k) (F := F)
        (((U.unop : Opens N) : Set N).restrictPreimage f)
        (ContMDiff.restrictPreimage hf (U.unop : Opens N))).toAddMonoidHom
      naturality U V g := AddCommGrpCat.ext fun φ ↦ by
        have h₁ := contMDiff_inclusion (I := I') (n := ∞) g.unop.le
        have h₂ : ContMDiff I I ∞ (Opens.inclusion
            (U := (⟨f ⁻¹' (V.unop : Opens N), (V.unop : Opens N).isOpen.preimage hf.continuous⟩ :
              Opens M))
            (V := (⟨f ⁻¹' (U.unop : Opens N), (U.unop : Opens N).isOpen.preimage hf.continuous⟩ :
              Opens M)) (Set.preimage_mono g.unop.le)) := contMDiff_inclusion _
        exact SmoothForm.mpullback_mpullback_of_comp_eq
          (ContMDiff.restrictPreimage hf (V.unop : Opens N)) h₁ h₂
          (ContMDiff.restrictPreimage hf (U.unop : Opens N)) rfl φ }

/-- On sections over `U`, `TauCeti.smoothFormSheaf.comap` is the pullback of forms along the
restriction `f⁻¹ U → U` of `f`. -/
theorem comap_hom_app_apply [IsManifold I 1 M] [IsManifold I' 1 N] (k : ℕ) (U : Opens N)
    (φ : SmoothForm I' U F k) :
    (comap F hf k).hom.app (op U) φ = SmoothForm.mpullback
      (M := (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M)) (M' := U)
      ((U : Set N).restrictPreimage f) (ContMDiff.restrictPreimage hf U) φ :=
  (rfl)

/-- The exterior derivative commutes with pullback. -/
@[reassoc]
theorem d_comp_comap [IsManifold I 2 M] [IsManifold I' 2 N] (k : ℕ) :
    d I' N F k ≫ comap F hf (k + 1) = comap F hf k ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        (d I M F k) := by
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦ ?_
  rw [Sheaf.comp_hom_app_apply, Sheaf.comp_hom_app_apply]
  have h := SmoothForm.mextDerivₗ_mpullback _ (ContMDiff.restrictPreimage hf (U.unop : Opens N)) k φ
  refine ((congrArg _ (d_hom_app_apply I' N F k U φ)).trans ?_).trans
    (d_hom_app_apply I M F k (op ⟨f ⁻¹' (U.unop : Opens N), _⟩) _).symm
  exact (comap_hom_app_apply F hf (k + 1) U.unop _).trans
    (h.symm.trans (congrArg _ (comap_hom_app_apply F hf k U.unop φ).symm))

end smoothFormSheaf

/-- **Pullback of forms as a morphism of complexes of sheaves**: for a smooth map `f : M → N`, the
morphism from the de Rham complex of sheaves of `N` to the direct image of that of `M`. -/
def smoothDeRhamSheafComplex.comap [IsManifold I 2 M] [IsManifold I' 2 N] :
    smoothDeRhamSheafComplex I' N F ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
        (TopCat.ofHom ⟨f, hf.continuous⟩)).mapHomologicalComplex _).obj
          (smoothDeRhamSheafComplex I M F) where
  f k := smoothFormSheaf.comap F hf k
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [Functor.mapHomologicalComplex_obj_d, smoothDeRhamSheafComplex_d, smoothDeRhamSheafComplex_d]
    exact (smoothFormSheaf.d_comp_comap F hf i).symm

/-- In degree `k`, pullback on the de Rham complex of sheaves is pullback of `k`-forms. -/
@[simp]
theorem smoothDeRhamSheafComplex.comap_f [IsManifold I 2 M] [IsManifold I' 2 N] (k : ℕ) :
    (smoothDeRhamSheafComplex.comap F hf).f k = smoothFormSheaf.comap F hf k :=
  (rfl)

/-- On global sections of the de Rham complexes of sheaves, pullback is the pullback along `f` of
the forms on `N`. -/
theorem smoothDeRhamSheafComplex.comap_f_hom_app_globalSectionsEquiv_symm [IsManifold I 2 M]
    [IsManifold I' 2 N] (k : ℕ) (φ : SmoothForm I' N F k) :
    ((smoothDeRhamSheafComplex.comap F hf).f k).hom.app (op ⊤)
        ((globalSectionsEquiv I' N F k).symm φ) =
      (globalSectionsEquiv I M F k).symm (SmoothForm.mpullback f hf φ) := by
  rw [comap_f, globalSectionsEquiv_symm_eq, globalSectionsEquiv_symm_eq,
    smoothFormSheaf.globalSectionsEquiv_symm_apply, smoothFormSheaf.globalSectionsEquiv_symm_apply]
  exact (smoothFormSheaf.comap_hom_app_apply F hf k ⊤ _).trans
    (SmoothForm.mpullback_mpullback_of_comp_eq (ContMDiff.restrictPreimage hf (⊤ : Opens N))
      contMDiff_subtypeVal (contMDiff_subtypeVal (U := (⊤ : Opens M))) hf rfl φ)

end Comap

/-! ### Compatibility with constants -/

section Constant

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

namespace smoothFormSheaf

variable [IsManifold I 1 M]

/-- Including constants into the `0`-forms is compatible with change of coefficients along
`L : F →L[ℝ] G`. -/
theorem constantSheaf_map_comp_ofConstantSheaf {F G : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).map
        (AddCommGrpCat.ofHom (L : F →+ G)) ≫ ofConstantSheaf I M G =
      ofConstantSheaf I M F ≫ mapCoeff I M L 0 := by
  refine constantSheaf_hom_ext _ (NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun (c : F) ↦ ?_))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    toSheafify_comp_constantSheaf_map_hom_assoc, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ofConstantSheaf_hom_app_toSheafify_app]
  have h : SmoothForm.ofFunction (ContMDiffMap.const (L c) : C^∞⟮I, (U.unop : Opens M); 𝓘(ℝ, G), G⟯)
      = SmoothForm.mapCoeff L (SmoothForm.ofFunction (ContMDiffMap.const c)) := by
    ext x v
    simp
  exact h.trans ((mapCoeff_hom_app_apply I M L 0 U _).symm.trans (congrArg _
    (ofConstantSheaf_hom_app_toSheafify_app I M F U c).symm))

section Comap

variable {I} {M} {E' : Type u} {H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' 1 N]

/-- Including constants into the `0`-forms is compatible with pullback along a smooth map
`f : M → N`: constants on `N` pull back to constants on `M`, in the sense of
`TopCat.Hom.constantSheafComap`. -/
theorem ofConstantSheaf_comp_comap (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → N} (hf : ContMDiff I I' ∞ f) :
    ofConstantSheaf I' N F ≫ comap F hf 0 =
      TopCat.Hom.constantSheafComap (TopCat.ofHom ⟨f, hf.continuous⟩) (AddCommGrpCat.of F) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (ofConstantSheaf I M F) := by
  refine constantSheaf_hom_ext _ (NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun (c : F) ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, Sheaf.comp_hom_app_apply, Sheaf.comp_hom_app_apply,
    ofConstantSheaf_hom_app_toSheafify_app]
  have h : SmoothForm.mpullback _ (ContMDiff.restrictPreimage hf (U.unop : Opens N))
      (SmoothForm.ofFunction (ContMDiffMap.const c)) = SmoothForm.ofFunction (ContMDiffMap.const c :
        C^∞⟮I, (⟨f ⁻¹' (U.unop : Opens N), (U.unop : Opens N).isOpen.preimage hf.continuous⟩ :
          Opens M); 𝓘(ℝ, F), F⟯) := by
    ext x v
    simp
  refine (comap_hom_app_apply F hf 0 U.unop _).trans
    (h.trans ((ofConstantSheaf_hom_app_toSheafify_app I M F _ c).symm.trans ?_))
  exact congrArg _ (TopCat.Hom.constantSheafComap_hom_app_toSheafify_app
    (TopCat.ofHom ⟨f, hf.continuous⟩) (AddCommGrpCat.of F) U.unop c).symm

end Comap

end smoothFormSheaf

namespace smoothDeRhamSheafComplex

/-- Change of coefficients on the de Rham complex of sheaves lifts the map of constant sheaves. -/
theorem augmentation_comp_mapCoeff_f [IsManifold I 2 M] {F G : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    augmentation I M F ≫ (mapCoeff I M L).f 0 =
      (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).map
        (AddCommGrpCat.ofHom (L : F →+ G)) ≫ augmentation I M G := by
  rw [mapCoeff_f, augmentation_eq, augmentation_eq]
  exact (smoothFormSheaf.constantSheaf_map_comp_ofConstantSheaf I M L).symm

variable {I M} in
/-- Pullback on the de Rham complexes of sheaves lifts the pullback of constants. -/
theorem augmentation_comp_comap_f [IsManifold I 2 M] {E' : Type u} {H' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' 2 N] (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N}
    (hf : ContMDiff I I' ∞ f) :
    augmentation I' N F ≫ (comap F hf).f 0 =
      TopCat.Hom.constantSheafComap (TopCat.ofHom ⟨f, hf.continuous⟩) (AddCommGrpCat.of F) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (augmentation I M F) := by
  rw [comap_f, augmentation_eq, augmentation_eq]
  exact smoothFormSheaf.ofConstantSheaf_comp_comap F hf

end smoothDeRhamSheafComplex

end Constant

end TauCeti

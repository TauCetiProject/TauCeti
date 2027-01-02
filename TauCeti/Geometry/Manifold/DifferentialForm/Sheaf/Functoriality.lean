/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Resolution
public import TauCeti.Topology.Sheaves.ConstantSheaf
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Functoriality of the sheaves of smooth forms

The sheaves `Ω^k(-; F)` of smooth forms on a manifold, and the de Rham complex they form, are
functorial in two ways.

* A continuous linear map `L : F →L[ℝ] G` of coefficient spaces induces
  `Ω^k_M(-; F) ⟶ Ω^k_M(-; G)`, by applying `L` to the values of a form.
* A smooth map `f : M → N` induces `Ω^k_N(-; F) ⟶ f_* Ω^k_M(-; F)`, by pulling a form on an open
  subset `U` of `N` back to `f⁻¹ U`.

Both commute with the exterior derivative, and both are compatible with the inclusion of the
constant sheaf into the `0`-forms. So they are morphisms of the de Rham complexes of sheaves,
augmented by the constant sheaves. If the manifolds are smooth and the coefficient spaces are
complete, the augmented complexes are resolutions
(`TauCeti.smoothDeRhamSheafComplex.exact_augmentation_d`,
`TauCeti.exactAt_smoothDeRhamSheafComplex_succ`), and the comparison of sheaf cohomology with
de Rham cohomology is natural.

## Main declarations

* `TauCeti.smoothFormSheaf.mapCoeff`, `TauCeti.smoothDeRhamSheafComplex.mapCoeff`: change of
  coefficients.
* `TauCeti.smoothFormSheaf.comap`, `TauCeti.smoothDeRhamSheafComplex.comap`: pullback along a
  smooth map.
* `TauCeti.smoothFormSheaf.mapCoeff_id`, `TauCeti.smoothFormSheaf.mapCoeff_comp`,
  `TauCeti.smoothFormSheaf.comap_id`, `TauCeti.smoothFormSheaf.comap_comp`: functoriality, with the
  same statements for `TauCeti.smoothDeRhamSheafComplex`.
* `TauCeti.smoothFormSheaf.mapCoeff_comp_comap`,
  `TauCeti.smoothDeRhamSheafComplex.mapCoeff_comp_comap`: change of coefficients commutes with
  pullback.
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

/-- Change of coefficients along the identity is the identity. -/
@[simp]
theorem mapCoeff_id [IsManifold I 1 M] (k : ℕ) :
    mapCoeff I M (ContinuousLinearMap.id ℝ F) k = 𝟙 (smoothFormSheaf I M F k) :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦
    (mapCoeff_hom_app_apply I M _ k U φ).trans (LinearMap.congr_fun SmoothForm.mapCoeff_id φ)

/-- Change of coefficients along a composite is the composite of the changes of coefficients. -/
theorem mapCoeff_comp [IsManifold I 1 M] {G' : Type w} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L' : G →L[ℝ] G') (L : F →L[ℝ] G) (k : ℕ) :
    mapCoeff I M (L'.comp L) k = mapCoeff I M L k ≫ mapCoeff I M L' k := by
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦ ?_
  rw [Sheaf.comp_hom_app_apply]
  exact (mapCoeff_hom_app_apply I M _ k U φ).trans (SmoothForm.mapCoeff_mapCoeff L' L φ).symm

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
      -- The terms agree by definition (`smoothDeRhamSheafComplex_X`), and rewriting them would
      -- change the types of the differentials.
      exact smoothFormSheaf.d_comp_mapCoeff I M L k)

/-- In degree `k`, change of coefficients on the de Rham complex of sheaves is change of
coefficients on `k`-forms. -/
@[simp]
theorem smoothDeRhamSheafComplex.mapCoeff_f [IsManifold I 2 M] (L : F →L[ℝ] G) (k : ℕ) :
    (smoothDeRhamSheafComplex.mapCoeff I M L).f k = smoothFormSheaf.mapCoeff I M L k :=
  (rfl)

/-- Change of coefficients along the identity on the de Rham complex of sheaves is the identity. -/
@[simp]
theorem smoothDeRhamSheafComplex.mapCoeff_id [IsManifold I 2 M] :
    smoothDeRhamSheafComplex.mapCoeff I M (ContinuousLinearMap.id ℝ F) =
      𝟙 (smoothDeRhamSheafComplex I M F) :=
  HomologicalComplex.hom_ext _ _ fun k ↦ by
    rw [mapCoeff_f, HomologicalComplex.id_f]
    -- The terms agree by definition, as in `smoothDeRhamSheafComplex.mapCoeff`.
    exact smoothFormSheaf.mapCoeff_id I M k

/-- Change of coefficients along a composite on the de Rham complex of sheaves is the composite of
the changes of coefficients. -/
theorem smoothDeRhamSheafComplex.mapCoeff_comp [IsManifold I 2 M] {G' : Type w}
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (L' : G →L[ℝ] G') (L : F →L[ℝ] G) :
    smoothDeRhamSheafComplex.mapCoeff I M (L'.comp L) =
      smoothDeRhamSheafComplex.mapCoeff I M L ≫ smoothDeRhamSheafComplex.mapCoeff I M L' :=
  HomologicalComplex.hom_ext _ _ fun k ↦ by
    rw [HomologicalComplex.comp_f, mapCoeff_f, mapCoeff_f, mapCoeff_f]
    -- The terms agree by definition, as in `smoothDeRhamSheafComplex.mapCoeff`.
    exact smoothFormSheaf.mapCoeff_comp I M L' L k

/-- On global sections of the de Rham complex of sheaves, change of coefficients is
`TauCeti.SmoothForm.mapCoeff` on the forms on `M`. Not `@[simp]`:
`TauCeti.smoothDeRhamSheafComplex.mapCoeff_f` rewrites the left-hand side first. -/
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

variable {E E' : Type v} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type v} {H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {P : Type u} [TopologicalSpace P] [ChartedSpace H'' P]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N} (hf : ContMDiff I I' ∞ f)

namespace smoothFormSheaf

/-- **Pullback of forms as a morphism of sheaves**: for a smooth map `f : M → N`, the morphism
`Ω^k_N(-; F) ⟶ f_* Ω^k_M(-; F)` sending a form on an open subset `U` of `N` to its pullback to
`f⁻¹ U`. -/
def comap [IsManifold I 1 M] [IsManifold I' 1 N] (k : ℕ) : smoothFormSheaf I' N F k ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w} (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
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
        -- The restriction map of the direct image is that of `smoothFormSheaf I M F k` along
        -- `(Opens.map f).map g`, which is the pullback along the inclusion in `h₂`, by definition.
        exact SmoothForm.mpullback_mpullback_of_comp_eq
          (ContMDiff.restrictPreimage hf (V.unop : Opens N)) h₁ h₂
          (ContMDiff.restrictPreimage hf (U.unop : Opens N)) rfl φ }

/-- On sections over `U`, `TauCeti.smoothFormSheaf.comap` is the pullback of forms along the
restriction `f⁻¹ U → U` of `f`. Not `@[simp]`: `simp` rewrites the sections of the direct image in
the type of the left-hand side first. -/
theorem comap_hom_app_apply [IsManifold I 1 M] [IsManifold I' 1 N] (k : ℕ) (U : Opens N)
    (φ : SmoothForm I' U F k) :
    (comap F hf k).hom.app (op U) φ = SmoothForm.mpullback
      (M := (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M)) (M' := U)
      ((U : Set N).restrictPreimage f) (ContMDiff.restrictPreimage hf U) φ :=
  (rfl)

/-- Pullback along the identity is the identity. The direct image along the identity of a sheaf is
the sheaf itself, by definition (`TopCat.Sheaf.pushforward_obj_of_eq_id`). -/
@[simp]
theorem comap_id [IsManifold I 1 M] (k : ℕ) :
    comap F (contMDiff_id (I := I) (M := M)) k = 𝟙 (smoothFormSheaf I M F k) :=
  -- The restriction of `id` to `id⁻¹ U → U` is `id`, by definition.
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦
    (comap_hom_app_apply F contMDiff_id k U.unop φ).trans
      (LinearMap.congr_fun (SmoothForm.mpullback_id (M := (U.unop : Opens M))) φ)

/-- Pullback along `g ∘ f` is pullback along `g` followed by pullback along `f`. The direct image
along `g ∘ f` is the direct image along `g` of that along `f`, by definition
(`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem comap_comp [IsManifold I 1 M] [IsManifold I' 1 N] [IsManifold I'' 1 P] {g : N → P}
    (hg : ContMDiff I' I'' ∞ g) (k : ℕ) :
    comap F (hg.comp hf) k = comap F hg k ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w} (TopCat.ofHom ⟨g, hg.continuous⟩)).map
        (comap F hf k) := by
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦ ?_
  let V : Opens N := ⟨g ⁻¹' (U.unop : Opens P), (U.unop : Opens P).isOpen.preimage hg.continuous⟩
  have hfg := SmoothForm.mpullback_mpullback _ _ (ContMDiff.restrictPreimage hf V)
    (ContMDiff.restrictPreimage hg (U.unop : Opens P)) φ
  rw [← comap_hom_app_apply F hg k U.unop φ] at hfg
  -- The sections over `U` of a direct image along `g` are the sections over `V = g⁻¹ U`
  -- (`TopCat.Presheaf.pushforward_map_app'`), and the restriction of `g ∘ f` to the preimage of `U`
  -- is the composite of the restrictions of `f` and `g` in `hfg`, both by definition.
  exact (comap_hom_app_apply F (hg.comp hf) k U.unop φ).trans <| hfg.symm.trans <|
    (comap_hom_app_apply F hf k V _).symm.trans
      (Sheaf.comp_hom_app_apply (comap F hg k) ((TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w}
        (TopCat.ofHom ⟨g, hg.continuous⟩)).map (comap F hf k)) φ).symm

variable {F} in
/-- A morphism `a` of sheaves of forms on `N` and a morphism `b` of sheaves of forms on `M` commute
with pullback along `f : M → N` if they do so on the forms on each open subset `U` of `N`. -/
private theorem comp_comap_eq_comap_comp [IsManifold I 1 M] [IsManifold I' 1 N] {G : Type w}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k l : ℕ}
    (a : smoothFormSheaf I' N F k ⟶ smoothFormSheaf I' N G l)
    (b : smoothFormSheaf I M F k ⟶ smoothFormSheaf I M G l)
    (h : ∀ (U : Opens N) (φ : SmoothForm I' U F k),
      SmoothForm.mpullback (M := (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M)) (M' := U)
          ((U : Set N).restrictPreimage f) (ContMDiff.restrictPreimage hf U)
          (a.hom.app (op U) φ) =
        b.hom.app (op ⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩)
          (SmoothForm.mpullback
            (M := (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M)) (M' := U)
            ((U : Set N).restrictPreimage f) (ContMDiff.restrictPreimage hf U) φ)) :
    a ≫ comap G hf l = comap F hf k ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w} (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        b := by
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦ ?_
  rw [Sheaf.comp_hom_app_apply, Sheaf.comp_hom_app_apply, TopCat.Sheaf.pushforward_map,
    TopCat.Presheaf.pushforward_map_app']
  -- `(Opens.map f).obj U` is `⟨f ⁻¹' U, _⟩` by definition (`TopologicalSpace.Opens.map_def`), so
  -- the sections over it are the forms on `f⁻¹ U` in `comap_hom_app_apply`.
  exact (comap_hom_app_apply G hf l U.unop _).trans
    ((h U.unop φ).trans (congrArg _ (comap_hom_app_apply F hf k U.unop φ).symm))

/-- The exterior derivative commutes with pullback. -/
@[reassoc]
theorem d_comp_comap [IsManifold I 2 M] [IsManifold I' 2 N] (k : ℕ) :
    d I' N F k ≫ comap F hf (k + 1) = comap F hf k ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w} (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        (d I M F k) :=
  comp_comap_eq_comap_comp hf _ _ fun U φ ↦
    (congrArg _ (d_hom_app_apply I' N F k (op U) φ)).trans <|
      (SmoothForm.mextDerivₗ_mpullback _ (ContMDiff.restrictPreimage hf U) k φ).symm.trans
        (d_hom_app_apply I M F k _ _).symm

variable {F} in
/-- Change of coefficients commutes with pullback. -/
@[reassoc]
theorem mapCoeff_comp_comap [IsManifold I 1 M] [IsManifold I' 1 N] {G : Type w}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (k : ℕ) :
    mapCoeff I' N L k ≫ comap G hf k = comap F hf k ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w} (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        (mapCoeff I M L k) :=
  comp_comap_eq_comap_comp hf _ _ fun U φ ↦
    (congrArg _ (mapCoeff_hom_app_apply I' N L k (op U) φ)).trans <|
      (SmoothForm.mpullback_mapCoeff L _ (ContMDiff.restrictPreimage hf U) φ).trans
        (mapCoeff_hom_app_apply I M L k _ _).symm

end smoothFormSheaf

/-- **Pullback of forms as a morphism of complexes of sheaves**: for a smooth map `f : M → N`, the
morphism from the de Rham complex of sheaves of `N` to the direct image of that of `M`. -/
def smoothDeRhamSheafComplex.comap [IsManifold I 2 M] [IsManifold I' 2 N] :
    smoothDeRhamSheafComplex I' N F ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w}
        (TopCat.ofHom ⟨f, hf.continuous⟩)).mapHomologicalComplex _).obj
          (smoothDeRhamSheafComplex I M F) where
  f k := smoothFormSheaf.comap F hf k
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [Functor.mapHomologicalComplex_obj_d, smoothDeRhamSheafComplex_d, smoothDeRhamSheafComplex_d]
    -- The terms of the complexes are sheaves of forms and direct images of sheaves of forms, by
    -- definition (`smoothDeRhamSheafComplex_X`, `Functor.mapHomologicalComplex_obj_X`).
    exact (smoothFormSheaf.d_comp_comap F hf i).symm

/-- In degree `k`, pullback on the de Rham complex of sheaves is pullback of `k`-forms. -/
@[simp]
theorem smoothDeRhamSheafComplex.comap_f [IsManifold I 2 M] [IsManifold I' 2 N] (k : ℕ) :
    (smoothDeRhamSheafComplex.comap F hf).f k = smoothFormSheaf.comap F hf k :=
  (rfl)

/-- Pullback along the identity on the de Rham complex of sheaves is the identity. -/
@[simp]
theorem smoothDeRhamSheafComplex.comap_id [IsManifold I 2 M] :
    smoothDeRhamSheafComplex.comap F (contMDiff_id (I := I) (M := M)) =
      𝟙 (smoothDeRhamSheafComplex I M F) :=
  HomologicalComplex.hom_ext _ _ fun k ↦ by
    rw [comap_f, HomologicalComplex.id_f]
    -- The terms agree by definition, as in `smoothDeRhamSheafComplex.comap`.
    exact smoothFormSheaf.comap_id F k

/-- Pullback along `g ∘ f` on the de Rham complexes of sheaves is pullback along `g` followed by
pullback along `f`. -/
theorem smoothDeRhamSheafComplex.comap_comp [IsManifold I 2 M] [IsManifold I' 2 N]
    [IsManifold I'' 2 P] {g : N → P} (hg : ContMDiff I' I'' ∞ g) :
    smoothDeRhamSheafComplex.comap F (hg.comp hf) = smoothDeRhamSheafComplex.comap F hg ≫
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w}
        (TopCat.ofHom ⟨g, hg.continuous⟩)).mapHomologicalComplex _).map
          (smoothDeRhamSheafComplex.comap F hf) :=
  HomologicalComplex.hom_ext _ _ fun k ↦ by
    rw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, comap_f, comap_f, comap_f]
    -- The terms agree by definition, as in `smoothDeRhamSheafComplex.comap`.
    exact smoothFormSheaf.comap_comp F hf hg k

variable {F} in
/-- Change of coefficients on the de Rham complexes of sheaves commutes with pullback. -/
@[reassoc]
theorem smoothDeRhamSheafComplex.mapCoeff_comp_comap [IsManifold I 2 M] [IsManifold I' 2 N]
    {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    smoothDeRhamSheafComplex.mapCoeff I' N L ≫ smoothDeRhamSheafComplex.comap G hf =
      smoothDeRhamSheafComplex.comap F hf ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{max u v w}
          (TopCat.ofHom ⟨f, hf.continuous⟩)).mapHomologicalComplex _).map
            (smoothDeRhamSheafComplex.mapCoeff I M L) :=
  HomologicalComplex.hom_ext _ _ fun k ↦ by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      comap_f, comap_f, mapCoeff_f, mapCoeff_f]
    -- The terms agree by definition, as in `smoothDeRhamSheafComplex.comap`.
    exact smoothFormSheaf.mapCoeff_comp_comap hf L k

/-- On global sections of the de Rham complexes of sheaves, pullback is the pullback along `f` of
the forms on `N`. Not `@[simp]`: `TauCeti.smoothDeRhamSheafComplex.comap_f` rewrites the left-hand
side first. -/
theorem smoothDeRhamSheafComplex.comap_f_hom_app_globalSectionsEquiv_symm [IsManifold I 2 M]
    [IsManifold I' 2 N] (k : ℕ) (φ : SmoothForm I' N F k) :
    ((smoothDeRhamSheafComplex.comap F hf).f k).hom.app (op ⊤)
        ((globalSectionsEquiv I' N F k).symm φ) =
      (globalSectionsEquiv I M F k).symm (SmoothForm.mpullback f hf φ) := by
  rw [comap_f, globalSectionsEquiv_symm_eq, globalSectionsEquiv_symm_eq,
    smoothFormSheaf.globalSectionsEquiv_symm_apply, smoothFormSheaf.globalSectionsEquiv_symm_apply]
  -- The open subset `f⁻¹ ⊤` of `M` is `⊤` by definition.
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
  -- The map of constant sheaves sends the constant `c` to the constant `L c`.
  have hL := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_comp_constantSheaf_map_hom
    (Opens.grothendieckTopology (TopCat.of M)) (AddCommGrpCat.ofHom (L : F →+ G))) U) c
  have h : SmoothForm.ofFunction (ContMDiffMap.const (L c) : C^∞⟮I, (U.unop : Opens M); 𝓘(ℝ, G), G⟯)
      = SmoothForm.mapCoeff L (SmoothForm.ofFunction (ContMDiffMap.const c)) := by
    ext x v
    simp
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hL
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Sheaf.comp_hom_app_apply, hL]
  refine (ofConstantSheaf_hom_app_toSheafify_app I M G U (L c)).trans ?_
  refine (h.trans (mapCoeff_hom_app_apply I M L 0 U _).symm).trans ?_
  exact congrArg _ (ofConstantSheaf_hom_app_toSheafify_app I M F U c).symm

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
  -- The pullback of constants sends the constant `c` on `U` to the constant `c` on `f⁻¹ U`.
  have hc := TopCat.Hom.constantSheafComap_hom_app_toSheafify_app
    (TopCat.ofHom ⟨f, hf.continuous⟩) (AddCommGrpCat.of F) U.unop c
  have h : SmoothForm.mpullback _ (ContMDiff.restrictPreimage hf (U.unop : Opens N))
      (SmoothForm.ofFunction (ContMDiffMap.const c)) = SmoothForm.ofFunction (ContMDiffMap.const c :
        C^∞⟮I, (⟨f ⁻¹' (U.unop : Opens N), (U.unop : Opens N).isOpen.preimage hf.continuous⟩ :
          Opens M); 𝓘(ℝ, F), F⟯) :=
    SmoothForm.mpullback_ofFunction_const _ _ c
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Sheaf.comp_hom_app_apply,
    TopCat.Sheaf.pushforward_map, TopCat.Presheaf.pushforward_map_app']
  refine (congrArg _ (ofConstantSheaf_hom_app_toSheafify_app I' N F U c)).trans ?_
  refine ((comap_hom_app_apply F hf 0 U.unop _).trans h).trans ?_
  -- `hc` is about sections over `(Opens.map f).obj U`, which is the open subset `⟨f ⁻¹' U, _⟩` of
  -- `h` by definition (`TopologicalSpace.Opens.map_def`).
  exact (ofConstantSheaf_hom_app_toSheafify_app I M F _ c).symm.trans (congrArg _ hc.symm)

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
  -- The terms agree by definition, as in `smoothDeRhamSheafComplex.mapCoeff`.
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
  -- The terms agree by definition, as in `smoothDeRhamSheafComplex.comap`.
  exact smoothFormSheaf.ofConstantSheaf_comp_comap F hf

end smoothDeRhamSheafComplex

end Constant

end TauCeti

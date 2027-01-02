/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Diffeomorph
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# The sheaves of smooth differential forms and the de Rham complex of sheaves

Let `M` be a manifold modelled on `E` and `F` a normed space, for instance `ℝ` or `ℂ`. Smooth
`F`-valued `k`-forms on the open subsets of `M`, with restriction of forms, are a presheaf of
abelian groups `Ω^k(-; F)` (`TauCeti.smoothFormPresheaf I M F k`). A form is a family of alternating
maps on the tangent spaces, and smoothness is a local condition, so this presheaf is a sheaf
(`TauCeti.smoothFormSheaf I M F k`), with no sheafification needed: its sections over `U` are the
smooth forms `SmoothForm I U F k`.

The exterior derivative commutes with restriction, so it is a morphism of sheaves
`d : Ω^k(-; F) ⟶ Ω^(k+1)(-; F)` (`TauCeti.smoothFormSheaf.d`), and `d ∘ d = 0`. The resulting
cochain complex of sheaves is `TauCeti.smoothDeRhamSheafComplex I M F`. In degree zero, `Ω⁰(-; F)`
is the sheaf of smooth `F`-valued functions (`TauCeti.smoothFormSheafZeroIso`).

The complex is defined for every normed space `F` and every manifold of class `C²`. If `M` is smooth
and `F` is complete, it is a resolution of the constant sheaf `F`; this is proved in
`TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Resolution`.

## Main definitions

* `TauCeti.smoothFormPresheaf`, `TauCeti.smoothFormSheaf`: the sheaf of smooth `F`-valued
  `k`-forms.
* `TauCeti.smoothFormSheaf.globalSectionsEquiv`: its global sections are the smooth forms on `M`.
* `TauCeti.smoothFormSheaf.d`: the exterior derivative as a morphism of sheaves.
* `TauCeti.smoothDeRhamSheafComplex`: the de Rham complex of sheaves.
* `TauCeti.smoothDeRhamSheafComplex.globalSectionsEquiv`: its global sections are the smooth forms
  on `M`, with the exterior derivative as differential.
* `TauCeti.smoothFormSheafZeroIso`: `0`-forms are functions.

## Main results

* `TauCeti.smoothFormPresheaf_isSheaf`: smooth forms are a sheaf.
* `TauCeti.smoothFormSheaf.d_comp_d`: `d ∘ d = 0`.

## References

* The proof that smooth forms are a sheaf, by comparison with the subsheaf cut out by a local
  predicate, follows `TauCeti.formModPresheaf.isSheaf` in
  `TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.ModPresheaf`.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Sections 2 and 8.
* Frank W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer, 1983, Chapter 5, §5.28.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

section General

variable {E : Type v} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The sheaf of smooth forms -/

section Sheaf

variable [IsManifold I 1 M] (k : ℕ)

/-- **The presheaf of smooth `F`-valued `k`-forms** on a manifold `M`: the sections over an open
subset `U` are the smooth forms on `U`, and restriction is pullback along the inclusion. -/
@[expose] def smoothFormPresheaf : TopCat.Presheaf AddCommGrpCat.{max u v w} (TopCat.of M) where
  obj U := AddCommGrpCat.of (SmoothForm I (U.unop : Opens M) F k)
  map f := AddCommGrpCat.ofHom (SmoothForm.mpullback (Opens.inclusion f.unop.le)
    (contMDiff_inclusion f.unop.le)).toAddMonoidHom
  map_id _ := AddCommGrpCat.ext fun φ ↦ SmoothForm.mpullback_refl φ
  map_comp f g := AddCommGrpCat.ext fun φ ↦
    (SmoothForm.mpullback_mpullback (Opens.inclusion g.unop.le) (Opens.inclusion f.unop.le)
      (contMDiff_inclusion g.unop.le) (contMDiff_inclusion f.unop.le) φ).symm

/-- The sections of `TauCeti.smoothFormPresheaf` over an open subset `U` are the smooth forms on
`U`. -/
@[simp]
theorem smoothFormPresheaf_obj (U : (Opens (TopCat.of M))ᵒᵖ) :
    (smoothFormPresheaf I M F k).obj U = AddCommGrpCat.of (SmoothForm I (U.unop : Opens M) F k) :=
  (rfl)

variable {I M F k}

/-- Restriction of smooth forms is pullback along the inclusion of open subsets. -/
@[simp]
theorem smoothFormPresheaf_map_apply {U V : (Opens (TopCat.of M))ᵒᵖ} (f : U ⟶ V)
    (φ : SmoothForm I (U.unop : Opens M) F k) :
    (smoothFormPresheaf I M F k).map f φ =
      SmoothForm.mpullback (Opens.inclusion f.unop.le) (contMDiff_inclusion f.unop.le) φ :=
  (rfl)

/-- Restriction of smooth forms does not change their values. -/
theorem smoothFormPresheaf_map_val_apply {U V : (Opens (TopCat.of M))ᵒᵖ} (f : U ⟶ V)
    (φ : SmoothForm I (U.unop : Opens M) F k) (x : (V.unop : Opens M)) :
    Subtype.val (p := (· ∈ smoothBundleForms I F (Bundle.Trivial (V.unop : Opens M) F) k))
      ((smoothFormPresheaf I M F k).map f φ) x = φ.val (Opens.inclusion f.unop.le x) := by
  rw [smoothFormPresheaf_map_apply, SmoothForm.coe_mpullback, mpullback_inclusion_apply]

variable (I M F k)

/-- Smoothness, as a local predicate on families of alternating maps on the tangent spaces. -/
private def smoothFormLocalPredicate :
    TopCat.LocalPredicate fun x : TopCat.of M ↦ TangentSpace I (x : M) [⋀^Fin k]→L[ℝ] F where
  pred {U} φ := IsSmoothForm I ∞ (M := (U : Opens M)) φ
  res {U V} i φ hφ :=
    (funext (mpullback_inclusion_apply (I := I) i.le φ)) ▸
      hφ.mpullback (contMDiff_inclusion (n := ∞) i.le)
  locality {U} φ hφ := by
    choose V hV i hi using hφ
    exact IsSmoothForm.of_mpullback_inclusion (U := V) (fun x ↦ (i x).le) (fun x ↦ ⟨x, hV x⟩)
      fun x ↦ (funext (mpullback_inclusion_apply (I := I) (i x).le φ)).symm ▸ hi x

/-- The families satisfying the local predicate over `U` are the smooth forms on `U`. -/
private def smoothFormSectionsEquiv (U : (Opens (TopCat.of M))ᵒᵖ) :
    (TopCat.subpresheafToTypes (smoothFormLocalPredicate I M F k).toPrelocalPredicate).obj U ≃
      (smoothFormPresheaf I M F k ⋙ forget AddCommGrpCat.{max u v w}).obj U :=
  Equiv.subtypeEquivRight fun φ : RoughForm I (U.unop : Opens M) F k ↦
    ⟨IsSmoothForm.mem_smoothBundleForms, fun h ↦ SmoothForm.isSmoothForm ⟨φ, h⟩⟩

/-- **Smooth forms are a sheaf.** -/
theorem smoothFormPresheaf_isSheaf : (smoothFormPresheaf I M F k).IsSheaf := by
  have : Limits.HasLimitsOfSize.{u, u} AddCommGrpCat.{max u v w} :=
    AddCommGrpCat.hasLimitsOfSize.{u, max u v w, u}
  have : Limits.ReflectsLimitsOfSize.{u, u} (forget AddCommGrpCat.{max u v w}) :=
    Limits.reflectsLimits_of_reflectsIsomorphisms
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{max u v w}) ?_
  -- The underlying presheaf of sets is the subsheaf cut out by the local predicate.
  refine TopCat.Presheaf.isSheaf_of_iso (NatIso.ofComponents (fun U ↦
      (smoothFormSectionsEquiv I M F k U).toIso) fun f ↦ ?_)
    (TopCat.subsheafToTypes (smoothFormLocalPredicate I M F k)).property
  refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  rw [types_comp_apply, types_comp_apply]
  -- `smoothFormSectionsEquiv` keeps the family, so both sides are `φ` at the points of the smaller
  -- open subset.
  exact Subtype.ext (funext fun x ↦ (smoothFormPresheaf_map_val_apply f
    (smoothFormSectionsEquiv I M F k _ φ) x).symm)

/-- **The sheaf `Ω^k(-; F)` of smooth `F`-valued `k`-forms** on a manifold `M`. -/
@[expose] def smoothFormSheaf : TopCat.Sheaf AddCommGrpCat.{max u v w} (TopCat.of M) :=
  ⟨smoothFormPresheaf I M F k, smoothFormPresheaf_isSheaf I M F k⟩

/-- The presheaf underlying the sheaf of smooth forms is `TauCeti.smoothFormPresheaf`. -/
@[simp]
theorem smoothFormSheaf_obj : (smoothFormSheaf I M F k).obj = smoothFormPresheaf I M F k :=
  (rfl)

namespace smoothFormSheaf

/-- **The global sections of `Ω^k(-; F)` are the smooth forms on `M`**, by pullback along the
inclusion of the open subset `⊤`. -/
def globalSectionsEquiv : (smoothFormSheaf I M F k).obj.obj (op ⊤) ≃+ SmoothForm I M F k :=
  (SmoothForm.mpullbackEquiv ℝ
    (Diffeomorph.ofTop (I := I) (n := ∞) (⊤ : Opens M) rfl)).symm.toAddEquiv

/-- The smooth form of a global section is its pullback along the identification of `M` with the
open subset `⊤`. -/
@[simp]
theorem globalSectionsEquiv_apply (s : SmoothForm I (⊤ : Opens M) F k) :
    globalSectionsEquiv I M F k s =
      SmoothForm.mpullback (Diffeomorph.ofTop (I := I) (n := ∞) (⊤ : Opens M) rfl).symm
        (Diffeomorph.ofTop (I := I) (n := ∞) (⊤ : Opens M) rfl).symm.contMDiff s :=
  SmoothForm.mpullbackEquiv_symm_apply ℝ _ s

/-- The global section of a smooth form is its pullback along the inclusion of the open subset
`⊤`. -/
@[simp]
theorem globalSectionsEquiv_symm_apply (φ : SmoothForm I M F k) :
    (globalSectionsEquiv I M F k).symm φ =
      SmoothForm.mpullback (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtypeVal φ := by
  refine (SmoothForm.mpullbackEquiv_apply ℝ _ φ).trans ?_
  exact SmoothForm.mpullback_congr _ contMDiff_subtypeVal Diffeomorph.coe_ofTop φ

end smoothFormSheaf

end Sheaf

/-! ### The exterior derivative and the de Rham complex -/

section Complex

variable [IsManifold I 2 M]

namespace smoothFormSheaf

/-- **The exterior derivative as a morphism of sheaves** `Ω^k(-; F) ⟶ Ω^(k+1)(-; F)`: over every
open subset it is the exterior derivative of smooth forms. -/
def d (k : ℕ) : smoothFormSheaf I M F k ⟶ smoothFormSheaf I M F (k + 1) :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom (mextDerivₗ (M := (U.unop : Opens M)) I k).toAddMonoidHom
      naturality _ _ f := by
        exact AddCommGrpCat.ext fun φ ↦ SmoothForm.mextDerivₗ_mpullback
          (Opens.inclusion f.unop.le) (contMDiff_inclusion f.unop.le) k φ }

/-- On sections, the morphism `d` is the exterior derivative of smooth forms. -/
@[simp]
theorem d_hom_app_apply (k : ℕ) (U : (Opens (TopCat.of M))ᵒᵖ)
    (φ : SmoothForm I (U.unop : Opens M) F k) :
    (d I M F k).hom.app U φ = mextDerivₗ I k φ :=
  (rfl)

/-- The exterior derivative squares to zero on the sheaves of smooth forms. -/
@[reassoc (attr := simp)]
theorem d_comp_d (k : ℕ) : d I M F k ≫ d I M F (k + 1) = 0 :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun φ ↦
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I) (M := (U.unop : Opens M)) (F := F) k) φ

end smoothFormSheaf

/-- **The de Rham complex of sheaves** `Ω⁰(-; F) ⟶ Ω¹(-; F) ⟶ ⋯` of a manifold, with the exterior
derivative as differential. -/
@[expose] def smoothDeRhamSheafComplex :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{max u v w} (TopCat.of M)) ℕ :=
  CochainComplex.of (smoothFormSheaf I M F) (smoothFormSheaf.d I M F)
    (smoothFormSheaf.d_comp_d I M F)

/-- The terms of the de Rham complex of sheaves are the sheaves of smooth forms. -/
@[simp]
theorem smoothDeRhamSheafComplex_X (k : ℕ) :
    (smoothDeRhamSheafComplex I M F).X k = smoothFormSheaf I M F k :=
  (rfl)

/-- The differential of the de Rham complex of sheaves is the exterior derivative. -/
@[simp]
theorem smoothDeRhamSheafComplex_d (k : ℕ) :
    (smoothDeRhamSheafComplex I M F).d k (k + 1) = smoothFormSheaf.d I M F k :=
  CochainComplex.of_d _ _ _

namespace smoothDeRhamSheafComplex

/-- **The global sections of the de Rham complex of sheaves in degree `k` are the smooth `k`-forms
on `M`**: `TauCeti.smoothFormSheaf.globalSectionsEquiv`, for the degree-`k` term of the complex. -/
def globalSectionsEquiv (k : ℕ) :
    ((smoothDeRhamSheafComplex I M F).X k).obj.obj (op ⊤) ≃+ SmoothForm I M F k :=
  smoothFormSheaf.globalSectionsEquiv I M F k

/-- The global sections of the degree-`k` term of the de Rham complex of sheaves are identified with
the smooth forms as those of the sheaf of `k`-forms. This is stated for the equivalences and not for
their values, since `simp` does not recognize the values: it rewrites the space of the sheaf in
their types. -/
@[simp]
theorem globalSectionsEquiv_eq (k : ℕ) :
    globalSectionsEquiv I M F k = smoothFormSheaf.globalSectionsEquiv I M F k :=
  (rfl)

/-- The global section of a smooth form in the de Rham complex of sheaves is its global section in
the sheaf of smooth forms. This is `TauCeti.smoothDeRhamSheafComplex.globalSectionsEquiv_eq` on
values, with the right-hand side a section of the sheaf of forms, for use with `rw`. -/
theorem globalSectionsEquiv_symm_eq (k : ℕ) (φ : SmoothForm I M F k) :
    (globalSectionsEquiv I M F k).symm φ = (smoothFormSheaf.globalSectionsEquiv I M F k).symm φ :=
  (rfl)

/-- On global sections, the differential of the de Rham complex of sheaves is the exterior
derivative of smooth forms on `M`. Not `@[simp]`: `TauCeti.smoothDeRhamSheafComplex_d` rewrites the
differential first. -/
theorem d_hom_app_globalSectionsEquiv_symm (k : ℕ) (φ : SmoothForm I M F k) :
    ((smoothDeRhamSheafComplex I M F).d k (k + 1)).hom.app (op ⊤)
        ((globalSectionsEquiv I M F k).symm φ) =
      (globalSectionsEquiv I M F (k + 1)).symm (mextDerivₗ I k φ) := by
  rw [smoothDeRhamSheafComplex_d, globalSectionsEquiv_symm_eq, globalSectionsEquiv_symm_eq,
    smoothFormSheaf.globalSectionsEquiv_symm_apply, smoothFormSheaf.globalSectionsEquiv_symm_apply]
  exact (smoothFormSheaf.d_hom_app_apply I M F k (op ⊤) _).trans
    (SmoothForm.mextDerivₗ_mpullback _ _ k φ)

/-- The global section of a smooth form is killed by the differential of the de Rham complex of
sheaves exactly when the form is closed. Not `@[simp]`: `TauCeti.smoothDeRhamSheafComplex_d`
rewrites the differential first. -/
theorem d_hom_app_globalSectionsEquiv_symm_eq_zero_iff {k : ℕ} {φ : SmoothForm I M F k} :
    ((smoothDeRhamSheafComplex I M F).d k (k + 1)).hom.app (op ⊤)
        ((globalSectionsEquiv I M F k).symm φ) = 0 ↔ mextDerivₗ I k φ = 0 := by
  rw [d_hom_app_globalSectionsEquiv_symm, EmbeddingLike.map_eq_zero_iff]

end smoothDeRhamSheafComplex

end Complex

end General

/-! ### Forms of degree zero -/

section DegreeZero

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M F : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The sheaf of smooth `0`-forms is the sheaf of smooth functions**, by evaluation on the empty
tuple of tangent vectors. -/
def smoothFormSheafZeroIso :
    smoothFormSheaf I M F 0 ≅ smoothSheafAddCommGroup I 𝓘(ℝ, F) M F :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U ↦ AddEquiv.toAddCommGrpIso (X := (smoothFormSheaf I M F 0).obj.obj U)
      (Y := (smoothSheafAddCommGroup I 𝓘(ℝ, F) M F).obj.obj U)
      (SmoothForm.ofFunctionEquiv (I := I) (M := (U.unop : Opens M)) (F := F)).symm.toAddEquiv)
    fun f ↦ AddCommGrpCat.ext fun φ ↦ ContMDiffMap.ext fun x ↦
      (SmoothForm.ofFunctionEquiv_symm_apply _ x).trans <|
        (congrArg (fun α ↦ α 0) (smoothFormPresheaf_map_val_apply f φ x)).trans
          (SmoothForm.ofFunctionEquiv_symm_apply φ (Opens.inclusion f.unop.le x)).symm

/-- The function of a smooth `0`-form under `TauCeti.smoothFormSheafZeroIso` is its value on the
empty tuple of tangent vectors. -/
@[simp]
theorem smoothFormSheafZeroIso_hom_app_apply (U : (Opens (TopCat.of M))ᵒᵖ)
    (φ : SmoothForm I (U.unop : Opens M) F 0) :
    (smoothFormSheafZeroIso I M F).hom.hom.app U φ = SmoothForm.ofFunctionEquiv.symm φ := by
  rfl

/-- The smooth `0`-form of a smooth function under `TauCeti.smoothFormSheafZeroIso` is
`TauCeti.SmoothForm.ofFunction`. -/
@[simp]
theorem smoothFormSheafZeroIso_inv_app_apply (U : (Opens (TopCat.of M))ᵒᵖ)
    (f : C^∞⟮I, (U.unop : Opens M); 𝓘(ℝ, F), F⟯) :
    (smoothFormSheafZeroIso I M F).inv.hom.app U f = SmoothForm.ofFunction f :=
  SmoothForm.ofFunctionEquiv_apply f

end DegreeZero

end TauCeti

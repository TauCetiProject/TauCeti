/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Basic
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Holomorphic
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.LocalExactness
import TauCeti.Topology.Sheaves.Exact

/-!
# The Dolbeault resolution

Let `M` be a complex manifold with finite-dimensional model and `F` a complex Banach space. The
sheaves `ℰ^(p,q)` of smooth `F`-valued forms of type `(p,q)` form a complex
`ℰ^(p,0) ⟶ ℰ^(p,1) ⟶ ⋯` with the operators `∂bar` as differentials
(`TauCeti.dolbeaultSheafComplex`). By the Dolbeault–Grothendieck lemma every point has arbitrarily
small neighbourhoods on which `∂bar`-closed forms of type `(p,q+1)` are exact, so this complex is
exact in positive degrees. It is therefore a resolution of the kernel of
`∂bar : ℰ^(p,0) ⟶ ℰ^(p,1)`.

For `p = 0` and `F = ℂ` the kernel is the sheaf `𝒪` of holomorphic functions: a smooth function
satisfies `∂bar f = 0` exactly when it is holomorphic. This gives the resolution
`0 ⟶ 𝒪 ⟶ ℰ^(0,0) ⟶ ℰ^(0,1) ⟶ ⋯`.

## Main declarations

* `TauCeti.dolbeaultSheafComplex.augmentation_comp_d`,
  `TauCeti.dolbeaultSheafComplex.exact_augmentation`: an exact sequence `G ⟶ ℰ^(p,0) ⟶ ℰ^(p,1)`
  gives an exact sequence of `G` and the first two terms of the Dolbeault complex of sheaves.
* `TauCeti.typeFormsSheaf.exact_delBar`: the sequence `ℰ^(p,q) ⟶ ℰ^(p,q+1) ⟶ ℰ^(p,q+2)` is exact.
* `TauCeti.dolbeaultSheafComplex.exactAt_succ`: the Dolbeault complex of sheaves is exact in
  positive degrees.
* `TauCeti.typeFormsSheaf.holomorphicInclusion`: the inclusion `𝒪 ⟶ ℰ^(0,0)`, a monomorphism
  killed by `∂bar`.
* `TauCeti.typeFormsSheaf.exact_holomorphicInclusion`: the sequence `𝒪 ⟶ ℰ^(0,0) ⟶ ℰ^(0,1)` is
  exact.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §3.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter IV, Section 6.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

universe u v w

/-! ### Augmentations of the Dolbeault complex -/

section Augmentation

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℕ}
  {G : TopCat.Sheaf (ModuleCat.{max u v w} ℂ) (TopCat.of M)} {ι : G ⟶ typeFormsSheaf E M F p 0}

/-- A morphism `ι : G ⟶ ℰ^(p,0)` killed by `∂bar`, as a morphism into the term of degree zero of
the Dolbeault complex of sheaves, is killed by the differential. -/
theorem dolbeaultSheafComplex.augmentation_comp_d
    (hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0) :
    (ι ≫ (dolbeaultSheafComplexXIso p 0).inv) ≫ (dolbeaultSheafComplex E M F p).d 0 1 = 0 := by
  rw [Category.assoc, (Iso.eq_comp_inv _).2 (dolbeaultSheafComplex_d p 0), Category.assoc,
    Iso.inv_hom_id_assoc, reassoc_of% hι, Limits.zero_comp]

/-- If `G ⟶ ℰ^(p,0) ⟶ ℰ^(p,1)` is exact, then so is the sequence of `G` and the terms of degrees
zero and one of the Dolbeault complex of sheaves. -/
theorem dolbeaultSheafComplex.exact_augmentation
    {hι : ι ≫ typeFormsSheaf.delBar E M F p 0 = 0}
    (hG : (ShortComplex.mk ι (typeFormsSheaf.delBar E M F p 0) hι).Exact) :
    (ShortComplex.mk _ _ (augmentation_comp_d hι)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).2 hG
  exact ShortComplex.isoMk (Iso.refl _) (dolbeaultSheafComplexXIso p 0)
    (dolbeaultSheafComplexXIso p 1) (by simp) (dolbeaultSheafComplex_d p 0).symm

end Augmentation

/-! ### Exactness in positive degrees -/

section Exact

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The Dolbeault–Grothendieck lemma for sheaves**: the sequence
`ℰ^(p,q) ⟶ ℰ^(p,q+1) ⟶ ℰ^(p,q+2)` of sheaves of forms on a finite-dimensional complex manifold, with
coefficients in a complex Banach space, is exact. -/
theorem typeFormsSheaf.exact_delBar (p q : ℕ) :
    (ShortComplex.mk (typeFormsSheaf.delBar E M F p q) (typeFormsSheaf.delBar E M F p (q + 1))
      typeFormsSheaf.delBar_comp_delBar).Exact := by
  -- sheafification in the universe of the forms, which may be larger than that of `M`
  let : SmallCategory (SmallModel.{max u v w} (Opens (TopCat.of M))) :=
    smallCategorySmallModel.{max u v w} _
  have : HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{max u v w} :=
    hasSheafifyEssentiallySmallSite.{u, _, u, _, max u v w} _ _
  have : HasSheafify (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{max u v w} ℂ) :=
    hasSheafifyEssentiallySmallSite.{u, _, u, _, max u v w} _ _
  -- the open subsets on which closed forms of type `(p,q+1)` are exact form a basis
  let B : Set (Opens M) := {U | ∀ η : (ofComplexManifold E U).typeForms (F := F) p (q + 1),
    (ofComplexManifold E U).delBarType p (q + 1) η = 0 →
      ∃ ξ, (ofComplexManifold E U).delBarType p q ξ = η}
  have hB : Opens.IsBasis B := Opens.isBasis_iff_nbhd.2 fun {V x} hx ↦ by
    obtain ⟨U, hUV, hxU, hU⟩ :=
      SmoothForm.exists_opens_forall_exists_delBar_eq (E := E) (F := F) hx
    refine ⟨U, fun η hη ↦ ?_, hxU, hUV⟩
    obtain ⟨ξ, hξ, hξη⟩ := hU (k := p + q) ((mem_typeForms _ p (q + 1) _).1 η.property)
      ((mem_closedForms p (q + 1) η).1 ((mem_closedForms_iff_delBarType_eq_zero _ _ _).2 hη))
    exact ⟨⟨ξ, (mem_typeForms _ _ _ _).2 hξ⟩, Subtype.ext ((coe_delBarType _ _ _ _).trans hξη)⟩
  refine TopCat.Sheaf.exact_of_isBasis_moduleCat.{u, 0, max u v w} hB
    fun U hU (s : (typeFormsSheaf E M F p (q + 1)).obj.obj (op U)) hs ↦ ?_
  obtain ⟨ξ, hξ⟩ := hU (typeFormsSheaf.sectionsEquiv U s) <| by
    rw [← typeFormsSheaf.sectionsEquiv_delBar]
    exact (congrArg _ hs).trans (map_zero _)
  refine ⟨(typeFormsSheaf.sectionsEquiv U).symm ξ, (typeFormsSheaf.sectionsEquiv U).injective ?_⟩
  refine (typeFormsSheaf.sectionsEquiv_delBar U _).trans ?_
  rw [LinearEquiv.apply_symm_apply, hξ]

/-- **The Dolbeault complex of sheaves is exact in positive degrees**, on a finite-dimensional
complex manifold and with coefficients in a complex Banach space. So it is a resolution of the
kernel of its first differential, the sheaf of `∂bar`-closed forms of type `(p,0)`. -/
theorem dolbeaultSheafComplex.exactAt_succ (p q : ℕ) :
    (dolbeaultSheafComplex E M F p).ExactAt (q + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
  let e : (dolbeaultSheafComplex E M F p).sc' q (q + 1) (q + 2) ≅
      ShortComplex.mk (typeFormsSheaf.delBar E M F p q) (typeFormsSheaf.delBar E M F p (q + 1))
        typeFormsSheaf.delBar_comp_delBar :=
    ShortComplex.isoMk (dolbeaultSheafComplexXIso p q) (dolbeaultSheafComplexXIso p (q + 1))
      (dolbeaultSheafComplexXIso p (q + 2)) (dolbeaultSheafComplex_d p q).symm
      (dolbeaultSheafComplex_d p (q + 1)).symm
  exact (ShortComplex.exact_iff_of_iso e).2 (typeFormsSheaf.exact_delBar p q)

end Exact

/-! ### Holomorphic functions -/

namespace typeFormsSheaf

/-- A section over `U` of the sheaf of forms of type `(0,0)` is killed by `∂bar` exactly when it is
a holomorphic function. -/
theorem delBar_app_eq_zero_iff_mdifferentiable {E : Type v} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens M)
    (s : (typeFormsSheaf E M F 0 0).obj.obj (op U)) :
    (delBar E M F 0 0).hom.app (op U) s = 0 ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) fun x : U ↦ (sectionsEquiv U s).val.val x 0 := by
  rw [← delBar_ofComplexManifold_eq_zero_iff, ← (sectionsEquiv U).map_eq_zero_iff,
    sectionsEquiv_delBar, ← mem_closedForms_iff_delBarType_eq_zero, mem_closedForms]

variable {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A holomorphic function on `U`, as a smooth function of the underlying real manifold. -/
private def toContMDiffMap {U : Opens M}
    (s : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U)) :
    C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨s, by simpa only [modelWithCornersSelf_restrictScalars] using
    ((holomorphicStructureSheafModules.contMDiff s).of_le le_top).restrictScalars ℝ⟩

private theorem coe_ofFunction_toContMDiffMap {U : Opens M}
    (s : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U)) :
    (SmoothForm.ofFunction (toContMDiffMap s)).val = RoughForm.ofFunction 𝓘(ℝ, E) s :=
  SmoothForm.coe_ofFunction (toContMDiffMap s)

variable (E M) in
/-- The inclusion of the holomorphic functions on `U` into the smooth functions, seen as forms of
type `(0,0)`. -/
private def holomorphicInclusionApp (U : Opens M) :
    (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U) →ₗ[ℂ]
      (ofComplexManifold E U).typeForms (F := ℂ) 0 0 where
  toFun s := ⟨SmoothForm.ofFunction (toContMDiffMap s),
    (mem_typeForms _ _ _ _).2 (SmoothForm.isOfType_zero_zero _ _)⟩
  map_add' s t := Subtype.ext <| Subtype.ext <| (coe_ofFunction_toContMDiffMap _).trans <|
    (congrArg _ (funext (holomorphicStructureSheafModules.add_apply s t))).trans <|
      (RoughForm.ofFunction_add _ _).trans <| congrArg₂ (· + ·)
        (coe_ofFunction_toContMDiffMap s).symm (coe_ofFunction_toContMDiffMap t).symm
  map_smul' c s := Subtype.ext <| Subtype.ext <| (coe_ofFunction_toContMDiffMap _).trans <|
    (congrArg _ (funext (holomorphicStructureSheafModules.smul_apply c s))).trans <|
      (RoughForm.ofFunction_smul c _).trans <|
        congrArg (c • ·) (coe_ofFunction_toContMDiffMap s).symm

variable (E M) in
/-- The inclusion of holomorphic functions on the sections over `U`. -/
private def holomorphicInclusionHom (U : Opens M) :
    (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U) ⟶
      (typeFormsSheaf E M ℂ 0 0).obj.obj (op U) :=
  ModuleCat.ofHom ((sectionsEquiv U).symm.toLinearMap ∘ₗ holomorphicInclusionApp E M U)

private theorem sectionsEquiv_holomorphicInclusionHom (U : Opens M)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U)) :
    (sectionsEquiv U (holomorphicInclusionHom E M U s)).val.val = RoughForm.ofFunction 𝓘(ℝ, E) s :=
  (congrArg (fun φ ↦ φ.val.val)
    ((sectionsEquiv U).apply_symm_apply (holomorphicInclusionApp E M U s))).trans
      (coe_ofFunction_toContMDiffMap s)

variable (E M) in
/-- The inclusion `𝒪 ⟶ ℰ^(0,0)` of the sheaf of holomorphic functions on a complex manifold into the
sheaf of smooth complex-valued functions, seen as forms of type `(0,0)`. -/
def holomorphicInclusion :
    holomorphicStructureSheafModules 𝓘(ℂ, E) M ⟶ typeFormsSheaf E M ℂ 0 0 where
  hom :=
    { app U := holomorphicInclusionHom E M U.unop
      naturality U V f := ConcreteCategory.hom_ext _ _ fun s ↦ section_ext fun x ↦ by
        -- a composite of maps of modules is the composite of the functions, by definition
        refine (congrFun (sectionsEquiv_holomorphicInclusionHom V.unop _) x).trans <|
          Eq.trans ?_ (sectionsEquiv_map_val_apply f.unop _ x).symm
        refine Eq.trans ?_
          (congrFun (sectionsEquiv_holomorphicInclusionHom U.unop s) (Opens.inclusion _ x)).symm
        exact ContinuousAlternatingMap.ext fun v ↦ (RoughForm.ofFunction_apply _ x v).trans <|
          (holomorphicStructureSheafModules.map_apply 𝓘(ℂ, E) M f s x).trans
            (RoughForm.ofFunction_apply s (Opens.inclusion f.unop.le x) v).symm }

/-- The form of type `(0,0)` given by a holomorphic function `s` is the `0`-form of `s`. -/
@[simp]
theorem sectionsEquiv_holomorphicInclusion (U : Opens M)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U)) :
    (sectionsEquiv U ((holomorphicInclusion E M).hom.app (op U) s)).val.val =
      RoughForm.ofFunction 𝓘(ℝ, E) s :=
  sectionsEquiv_holomorphicInclusionHom U s

/-- The value at `x` of the form of type `(0,0)` given by a holomorphic function `s` is `s x`. -/
theorem sectionsEquiv_holomorphicInclusion_apply (U : Opens M)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U)) (x : U) :
    (sectionsEquiv U ((holomorphicInclusion E M).hom.app (op U) s)).val.val x 0 = s x := by
  rw [sectionsEquiv_holomorphicInclusion, RoughForm.ofFunction_apply]

instance : Mono (holomorphicInclusion E M) :=
  Sheaf.mono_of_injective _ fun U s t h ↦ holomorphicStructureSheafModules.ext fun x ↦
    (sectionsEquiv_holomorphicInclusion_apply U.unop s x).symm.trans <|
      congr((sectionsEquiv U.unop $h).val.val x 0).trans
        (sectionsEquiv_holomorphicInclusion_apply U.unop t x)

/-- Holomorphic functions are killed by `∂bar`. -/
@[reassoc (attr := simp)]
theorem holomorphicInclusion_comp_delBar :
    holomorphicInclusion E M ≫ delBar E M ℂ 0 0 = 0 :=
  -- on sections, a composite of morphisms of sheaves is the composite of the functions, and the
  -- zero morphism is the zero function, by definition
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    (delBar_app_eq_zero_iff_mdifferentiable U.unop _).2 <|
      (congrArg _ (funext (sectionsEquiv_holomorphicInclusion_apply U.unop s))).mpr
        (holomorphicStructureSheafModules.mdifferentiable s)

/-- **A smooth function is holomorphic exactly when `∂bar f = 0`**, for sheaves: the sequence
`𝒪 ⟶ ℰ^(0,0) ⟶ ℰ^(0,1)` on a finite-dimensional complex manifold is exact. -/
theorem exact_holomorphicInclusion [FiniteDimensional ℂ E] :
    (ShortComplex.mk (holomorphicInclusion E M) (delBar E M ℂ 0 0)
      holomorphicInclusion_comp_delBar).Exact := by
  refine TopCat.Sheaf.exact_of_isBasis_moduleCat.{u, 0, u} (B := Set.univ)
    (Opens.isBasis_iff_nbhd.2 fun hx ↦ ⟨_, Set.mem_univ _, hx, le_rfl⟩)
    fun U _ (s : (typeFormsSheaf E M ℂ 0 0).obj.obj (op U)) hs ↦ ?_
  have : IsManifold 𝓘(ℂ, E) 1 M := .of_le (n := ∞) (by simp)
  have hs' := (delBar_app_eq_zero_iff_mdifferentiable U s).1 hs
  refine ⟨holomorphicStructureSheafModules.ofContMDiff _ hs'.contMDiff, section_ext fun x ↦ ?_⟩
  refine (congrFun (sectionsEquiv_holomorphicInclusion U _) x).trans ?_
  rw [funext (holomorphicStructureSheafModules.ofContMDiff_apply _ hs'.contMDiff)]
  exact (congrFun (RoughForm.eq_ofFunction (sectionsEquiv U s).val.val) x).symm

end typeFormsSheaf

end TauCeti

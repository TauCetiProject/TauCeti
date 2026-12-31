/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Basic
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Exactness in positive degrees -/

section Exact

variable [FiniteDimensional ℂ E] [CompleteSpace F]

/-- **The Dolbeault–Grothendieck lemma for sheaves**: the sequence
`ℰ^(p,q) ⟶ ℰ^(p,q+1) ⟶ ℰ^(p,q+2)` of sheaves of forms on a complex manifold is exact. -/
theorem typeFormsSheaf.exact_delBar (p q : ℕ) :
    (ShortComplex.mk (typeFormsSheaf.delBar E M F p q) (typeFormsSheaf.delBar E M F p (q + 1))
      typeFormsSheaf.delBar_comp_delBar).Exact := by
  refine (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).reflects_exact_of_faithful _ ?_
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
  refine TopCat.Sheaf.exact_of_isBasis hB
    fun U hU (s : (typeFormsSheaf E M F p (q + 1)).obj.obj (op U)) hs ↦ ?_
  obtain ⟨ξ, hξ⟩ := hU (typeFormsSheaf.sectionsEquiv U s) <| by
    rw [← typeFormsSheaf.sectionsEquiv_delBar]
    exact (congrArg _ hs).trans (map_zero _)
  refine ⟨(typeFormsSheaf.sectionsEquiv U).symm ξ, (typeFormsSheaf.sectionsEquiv U).injective ?_⟩
  refine (typeFormsSheaf.sectionsEquiv_delBar U _).trans ?_
  rw [LinearEquiv.apply_symm_apply, hξ]

/-- **The Dolbeault complex of sheaves is exact in positive degrees.** So it is a resolution of the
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

variable (E M) in
/-- The inclusion of the holomorphic functions on `U` into the smooth functions, seen as forms of
type `(0,0)`. -/
private def holomorphicInclusionApp (U : Opens M) :
    (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U) →ₗ[ℂ]
      (ofComplexManifold E U).typeForms (F := ℂ) 0 0 where
  toFun s := ⟨⟨RoughForm.ofFunction 𝓘(ℝ, E) s, (isSmoothForm_ofFunction_iff.2 <| by
      simpa only [modelWithCornersSelf_restrictScalars] using
        ((holomorphicStructureSheafModules.contMDiff s).of_le le_top).restrictScalars
          ℝ).mem_smoothBundleForms⟩,
    (mem_typeForms _ _ _ _).2 (SmoothForm.isOfType_zero_zero _ _)⟩
  map_add' s t := Subtype.ext <| Subtype.ext <|
    (congrArg _ (funext (holomorphicStructureSheafModules.add_apply s t))).trans <|
      RoughForm.ofFunction_add _ _
  map_smul' c s := Subtype.ext <| Subtype.ext <|
    (congrArg _ (funext (holomorphicStructureSheafModules.smul_apply c s))).trans <|
      RoughForm.ofFunction_smul c _

variable (E M) in
/-- The inclusion of holomorphic functions on the sections over `U`. -/
private def holomorphicInclusionHom (U : Opens M) :
    (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U) ⟶
      (typeFormsSheaf E M ℂ 0 0).obj.obj (op U) :=
  ModuleCat.ofHom ((sectionsEquiv U).symm.toLinearMap ∘ₗ holomorphicInclusionApp E M U)

private theorem sectionsEquiv_holomorphicInclusionHom (U : Opens M)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U)) :
    (sectionsEquiv U (holomorphicInclusionHom E M U s)).val.val = RoughForm.ofFunction 𝓘(ℝ, E) s :=
  congrArg (fun φ ↦ φ.val.val)
    ((sectionsEquiv U).apply_symm_apply (holomorphicInclusionApp E M U s))

variable (E M) in
/-- The inclusion `𝒪 ⟶ ℰ^(0,0)` of the sheaf of holomorphic functions on a complex manifold into the
sheaf of smooth complex-valued functions, seen as forms of type `(0,0)`. -/
def holomorphicInclusion :
    holomorphicStructureSheafModules 𝓘(ℂ, E) M ⟶ typeFormsSheaf E M ℂ 0 0 where
  hom :=
    { app U := holomorphicInclusionHom E M U.unop
      naturality U V f := ConcreteCategory.hom_ext _ _ fun s ↦ section_ext fun x ↦ by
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

instance : Mono (holomorphicInclusion E M) := by
  have (U : (Opens (TopCat.of M))ᵒᵖ) : Mono ((holomorphicInclusion E M).hom.app U) := by
    refine (ModuleCat.mono_iff_injective _).2 fun s t h ↦
      holomorphicStructureSheafModules.ext fun x ↦ ?_
    exact (sectionsEquiv_holomorphicInclusion_apply U.unop s x).symm.trans <|
      congr((sectionsEquiv U.unop $h).val.val x 0).trans
        (sectionsEquiv_holomorphicInclusion_apply U.unop t x)
  have : Mono (holomorphicInclusion E M).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map this

/-- A section over `U` of the sheaf of forms of type `(0,0)` is killed by `∂bar` exactly when it is
a holomorphic function. -/
theorem delBar_app_eq_zero_iff_mdifferentiable (U : Opens M)
    (s : (typeFormsSheaf E M F 0 0).obj.obj (op U)) :
    (delBar E M F 0 0).hom.app (op U) s = 0 ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) fun x : U ↦ (sectionsEquiv U s).val.val x 0 := by
  rw [← delBar_ofComplexManifold_eq_zero_iff, ← (sectionsEquiv U).map_eq_zero_iff,
    sectionsEquiv_delBar, ← mem_closedForms_iff_delBarType_eq_zero, mem_closedForms]

/-- Holomorphic functions are killed by `∂bar`. -/
@[reassoc (attr := simp)]
theorem holomorphicInclusion_comp_delBar :
    holomorphicInclusion E M ≫ delBar E M ℂ 0 0 = 0 :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    (delBar_app_eq_zero_iff_mdifferentiable U.unop _).2 <|
      (congrArg _ (funext (sectionsEquiv_holomorphicInclusion_apply U.unop s))).mpr
        (holomorphicStructureSheafModules.mdifferentiable s)

/-- **A smooth function is holomorphic exactly when `∂bar f = 0`**, for sheaves: the sequence
`𝒪 ⟶ ℰ^(0,0) ⟶ ℰ^(0,1)` on a complex manifold is exact. -/
theorem exact_holomorphicInclusion [FiniteDimensional ℂ E] :
    (ShortComplex.mk (holomorphicInclusion E M) (delBar E M ℂ 0 0)
      holomorphicInclusion_comp_delBar).Exact := by
  refine (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).reflects_exact_of_faithful _ ?_
  refine TopCat.Sheaf.exact_of_isBasis (B := Set.univ)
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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Cech
public import TauCeti.Topology.Sheaves.Cech.OneVanishing

/-!
# The Dolbeault sequence and holomorphic de Rham sheaves

On an open set `U` of the complex plane, the holomorphic functions are the smooth functions
annihilated by the Cauchy-Riemann operator `\bar∂`. This file packages this as an exact
sequence of sheaves of complex vector spaces on `U`,
`0 ⟶ 𝒪 ⟶ ℰ ⟶ ℰ`, where `𝒪` is the holomorphic structure sheaf, `ℰ` is the sheaf of smooth
complex-valued functions and the last map is `f ↦ \bar∂ f` (`TauCeti.dolbeaultSequence`).

The sheaf `ℰ` is fine, so it has no higher Čech cohomology. By the Dolbeault lemma on open
subsets of the plane, the equation `\bar∂ g = f` can be solved with `g` smooth on `U` for every
smooth `f` on `U`, so the structure sheaf of `U` has zero degree one Čech cohomology:
`H¹(U, 𝒪) = 0`. In the theory of Riemann surfaces this gives, in particular, the acyclicity of
coordinate discs for the structure sheaf in degree one.

Sections of the sheaves over an open set `V` of `U` are functions on `V`. Their Wirtinger
derivatives are computed after extending them by zero to the whole plane, which does not change
them near the points of the open set `V`.

On a complex manifold, the holomorphic de Rham complex is a complex of sheaves of complex
vector spaces. Its sections are the `∂bar`-closed forms of type `(p,0)`, with exterior
differentiation as differential. The sheaf condition follows by gluing smooth forms and checking
type and `∂bar`-closedness locally. Degree zero is the holomorphic structure sheaf, and
holomorphic maps induce pullbacks to the pushforward of the source complex.

## Main definitions

* `TauCeti.dolbeaultInclusion U`: the inclusion `𝒪 ⟶ ℰ` of holomorphic into smooth functions.
* `TauCeti.dolbeaultDbar U`: the Cauchy-Riemann operator `ℰ ⟶ ℰ`, `f ↦ \bar∂ f`.
* `TauCeti.dolbeaultSequence U`: the sequence `𝒪 ⟶ ℰ ⟶ ℰ`.

* `TauCeti.holomorphicFormsPresheaf`, `TauCeti.holomorphicFormsSheaf`: holomorphic forms by degree.
* `TauCeti.holomorphicFormsSheafD`: exterior differentiation of holomorphic forms.
* `TauCeti.holomorphicDeRhamSheafComplex`: the holomorphic de Rham complex of sheaves.

## Main results

* `TauCeti.holomorphicFormsPresheaf_isSheaf`: holomorphic forms satisfy the sheaf condition.
* `TauCeti.holomorphicFormsZeroSheafIso`: degree zero is the holomorphic structure sheaf.
* `TauCeti.holomorphicDeRhamSheafComplex.pullback`: pullback to the pushforward along a
  holomorphic map.

* `TauCeti.dolbeaultSequence_exact`: the sequence is exact, and its first map is a monomorphism.
* `TauCeti.isZero_cechCohomology_one_holomorphicStructureSheafModules`: `H¹(U, 𝒪) = 0` for
  every open set `U ⊆ ℂ`.

## References

* [HodgeConjecture, HolomorphicDeRham.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean)
  provides the precedent for the holomorphic de Rham sheaf complex. The construction here uses
  Tau Ceti's native smooth forms and their open-cover gluing theorem.

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  Theorem 13.4 (`H¹(X, 𝒪) = 0` for discs) and Corollary 13.3.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Theorem 1.4.4 (solvability of `\bar∂ g = f` on open subsets of `ℂ`).
-/

public noncomputable section

open CategoryTheory Filter Limits Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable (U : Opens ℂ)

/-! ### Functions on open sets of `U` as functions on the plane -/

section Ambient

variable {U} {V : Opens (TopCat.of U)}

/-- A function on an open set `V` of `U`, extended by zero to the whole plane. -/
private abbrev amb (f : V → ℂ) : ℂ → ℂ :=
  Subtype.val.extend (Subtype.val.extend f 0 : U → ℂ) 0

private lemma amb_apply (f : V → ℂ) (y : V) : amb f ((y : U) : ℂ) = f y := by
  rw [amb, Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]

/-- The points of the plane lying in `V`. -/
private def planeSet (V : Opens (TopCat.of U)) : Set ℂ :=
  Subtype.val '' (V : Set U)

private lemma isOpen_planeSet (V : Opens (TopCat.of U)) : IsOpen (planeSet V) :=
  U.isOpen.isOpenMap_subtypeVal _ V.isOpen

private lemma mem_planeSet (y : V) : ((y : U) : ℂ) ∈ planeSet V := ⟨y, y.property, rfl⟩

private lemma planeSet_nhds (y : V) : planeSet V ∈ 𝓝 ((y : U) : ℂ) :=
  (isOpen_planeSet V).mem_nhds (mem_planeSet y)

private lemma exists_of_mem_planeSet {z : ℂ} (hz : z ∈ planeSet V) :
    ∃ y : V, ((y : U) : ℂ) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨⟨w, hw⟩, rfl⟩

/-- Smoothness of a function on `V` at a point is smoothness of its extension by zero. -/
private lemma contMDiffAt_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {n : ℕ∞ω} (f : V → ℂ) (y : V) :
    ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n f y ↔ ContDiffAt 𝕜 n (amb f) ((y : U) : ℂ) := by
  rw [← contMDiffAt_extend_subtypeVal_iff (0 : TopCat.of U → ℂ),
    ← contMDiffAt_extend_subtypeVal_iff (U := U) (x := (y : U)) (0 : ℂ → ℂ),
    contMDiffAt_iff_contDiffAt]

/-- Restriction to a smaller open set does not change the extension by zero near its points. -/
private lemma amb_comp_inclusion_eventuallyEq {V' : Opens (TopCat.of U)} (h : V' ≤ V)
    (f : V → ℂ) (y : V') :
    amb (f ∘ Opens.inclusion h) =ᶠ[𝓝 ((y : U) : ℂ)] amb f := by
  filter_upwards [planeSet_nhds y] with z hz
  obtain ⟨w, rfl⟩ := exists_of_mem_planeSet hz
  rw [amb_apply, Function.comp_apply]
  exact (amb_apply f (Opens.inclusion h w)).symm

private lemma amb_add (f g : V → ℂ) : amb (f + g) = amb f + amb g := by
  rw [amb, ← add_zero (0 : TopCat.of U → ℂ), Function.extend_add, ← add_zero (0 : ℂ → ℂ),
    Function.extend_add]

private lemma amb_smul (c : ℂ) (f : V → ℂ) : amb (c • f) = c • amb f := by
  rw [amb, ← smul_zero (A := TopCat.of U → ℂ) c, Function.extend_smul,
    ← smul_zero (A := ℂ → ℂ) c, Function.extend_smul]

end Ambient

/-! ### The Cauchy-Riemann operator on sections -/

section Sections

variable {U} {V : Opens (TopCat.of U)}

/-- The Cauchy-Riemann operator `f ↦ \bar∂ f` on functions on `V`, computed on the extension by
zero. -/
private def dbarFun (f : V → ℂ) (y : V) : ℂ :=
  conjWirtingerDeriv (amb f) ((y : U) : ℂ) 1

private lemma contMDiff_dbarFun {f : V → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (dbarFun f) := fun y ↦ by
  rw [contMDiffAt_iff]
  -- near `y`, the Wirtinger derivative of the extension is the extension of `dbarFun f`
  refine (((contMDiffAt_iff f y).1 (hf y)).conjWirtingerDeriv_apply (m := ∞) le_rfl
    1).congr_of_eventuallyEq ?_
  filter_upwards [planeSet_nhds y] with z hz
  obtain ⟨w, rfl⟩ := exists_of_mem_planeSet hz
  rw [amb_apply]
  rfl

private lemma differentiableAt_amb {f : V → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (y : V) :
    DifferentiableAt ℝ (amb f) ((y : U) : ℂ) :=
  ((contMDiffAt_iff f y).1 (hf y)).differentiableAt (by simp)

private lemma dbarFun_add {f g : V → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) : dbarFun (f + g) = dbarFun f + dbarFun g := by
  funext y
  rw [dbarFun, amb_add, conjWirtingerDeriv_add (differentiableAt_amb hf y)
    (differentiableAt_amb hg y)]
  rfl

private lemma dbarFun_smul (c : ℂ) {f : V → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    dbarFun (c • f) = c • dbarFun f := by
  funext y
  rw [Pi.smul_apply, dbarFun, dbarFun, amb_smul, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply,
    fderiv_const_smul (differentiableAt_amb hf y), smul_apply,
    smul_apply, smul_comm Complex.I c, ← smul_add, smul_comm]

/-- A smooth function on `V` with vanishing `\bar∂` is holomorphic. -/
private lemma contMDiff_of_dbarFun_eq_zero {f : V → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (h : dbarFun f = 0) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := fun y ↦ by
  rw [contMDiffAt_iff]
  refine (Complex.analyticAt_iff_eventually_differentiableAt.2 ?_).contDiffAt
  filter_upwards [planeSet_nhds y] with z hz
  obtain ⟨w, rfl⟩ := exists_of_mem_planeSet hz
  exact (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (differentiableAt_amb hf w)).2
    (congrFun h w)

private lemma dbarFun_eq_zero {f : V → ℂ} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    dbarFun f = 0 := by
  funext y
  exact congrFun (congrArg DFunLike.coe
    (((contMDiffAt_iff f y).1 (hf y)).differentiableAt (by simp)).conjWirtingerDeriv_eq_zero) 1

private lemma contMDiff_real_of_holomorphic {f : V → ℂ} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := fun y ↦ by
  rw [contMDiffAt_iff]
  exact (((contMDiffAt_iff f y).1 (hf y)).restrict_scalars ℝ).of_le le_top

end Sections

/-! ### The Dolbeault sequence -/

section Sequence

/-- The sections of the sheaf of smooth functions on `U`, as smooth functions. -/
private abbrev secE (V : Opens (TopCat.of U)) :=
  smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ (M := U) V

/-- The Cauchy-Riemann operator on the smooth sections over `V`. -/
private def dbarLinear (V : Opens (TopCat.of U)) :
    (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj.obj (op V) →ₗ[ℂ]
      (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj.obj (op V) where
  toFun s := (secE U V).symm ⟨dbarFun (secE U V s).val,
    mem_smoothSections_iff.2 (contMDiff_dbarFun (mem_smoothSections_iff.1 (secE U V s).property))⟩
  map_add' s t := by
    refine smoothSheafModule.ext fun y ↦ ?_
    simp only [LinearEquiv.apply_symm_apply, map_add, Submodule.coe_add]
    rw [dbarFun_add (mem_smoothSections_iff.1 (secE U V s).property)
      (mem_smoothSections_iff.1 (secE U V t).property)]
  map_smul' c s := by
    refine smoothSheafModule.ext fun y ↦ ?_
    simp only [LinearEquiv.apply_symm_apply, map_smul, Submodule.coe_smul, RingHom.id_apply]
    rw [dbarFun_smul c (mem_smoothSections_iff.1 (secE U V s).property)]

private lemma secE_dbarLinear (V : Opens (TopCat.of U))
    (s : (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj.obj (op V)) :
    (secE U V (dbarLinear U V s)).val = dbarFun (secE U V s).val := by
  simp [dbarLinear]

/-- **The Cauchy-Riemann operator** `f ↦ \bar∂ f` on the sheaf of smooth functions on an open set
`U` of the complex plane. -/
def dolbeaultDbar :
    (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj ⟶ (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj where
  app V := ModuleCat.ofHom (dbarLinear U V.unop)
  naturality V V' h := by
    induction V using Opposite.rec
    induction V' using Opposite.rec
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    refine smoothSheafModule.ext fun y ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    rw [← Quiver.Hom.op_unop h, smoothSheafModule.sectionsEquiv_map, secE_dbarLinear,
      secE_dbarLinear, smoothSheafModule.sectionsEquiv_map]
    -- the extensions by zero of a function and of its restriction agree near `y`
    exact congrFun (congrArg DFunLike.coe
      (amb_comp_inclusion_eventuallyEq h.unop.le _ y).conjWirtingerDeriv_eq) 1

/-- The Cauchy-Riemann operator on sections: the Wirtinger derivative `\bar∂ f` of a smooth
function `f` on `V`, computed after extending `f` by zero to the plane. -/
theorem sectionsEquiv_dolbeaultDbar_app (V : Opens (TopCat.of U))
    (s : (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj.obj (op V)) (y : V) :
    (smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V ((dolbeaultDbar U).app (op V) s)).val y =
      conjWirtingerDeriv (Subtype.val.extend (Subtype.val.extend
        (smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V s).val 0 : U → ℂ) 0) ((y : U) : ℂ) 1 :=
  congrFun (secE_dbarLinear U V s) y

private lemma secE_dolbeaultDbar_app (V : Opens (TopCat.of U))
    (s : (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj.obj (op V)) :
    (secE U V ((dolbeaultDbar U).app (op V) s)).val = dbarFun (secE U V s).val :=
  secE_dbarLinear U V s

/-- The inclusion of the holomorphic sections over `V` into the smooth sections. -/
private def inclLinear (V : Opens (TopCat.of U)) :
    (holomorphicStructureSheafModules 𝓘(ℂ) U).obj.obj (op V) →ₗ[ℂ]
      (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj.obj (op V) where
  toFun s := (secE U V).symm ⟨s, mem_smoothSections_iff.2 (contMDiff_real_of_holomorphic
    (holomorphicStructureSheafModules.contMDiff s))⟩
  map_add' s t := by
    refine smoothSheafModule.ext fun y ↦ ?_
    simp
  map_smul' c s := by
    refine smoothSheafModule.ext fun y ↦ ?_
    simp

private lemma secE_inclLinear (V : Opens (TopCat.of U))
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) U).obj.obj (op V)) :
    (secE U V (inclLinear U V s)).val = s := by
  simp [inclLinear]

/-- **The inclusion of holomorphic into smooth functions** on an open set `U` of the complex
plane, as a morphism from the structure sheaf `𝒪` to the sheaf `ℰ` of smooth functions. -/
def dolbeaultInclusion :
    (holomorphicStructureSheafModules 𝓘(ℂ) U).obj ⟶ (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj where
  app V := ModuleCat.ofHom (inclLinear U V.unop)
  naturality V V' h := by
    induction V using Opposite.rec
    induction V' using Opposite.rec
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    refine smoothSheafModule.ext fun y ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    rw [← Quiver.Hom.op_unop h, smoothSheafModule.sectionsEquiv_map, secE_inclLinear,
      secE_inclLinear]
    exact holomorphicStructureSheafModules.map_apply _ _ _ _ _

/-- The inclusion of holomorphic into smooth functions does not change the function. -/
@[simp]
theorem sectionsEquiv_dolbeaultInclusion_app (V : Opens (TopCat.of U))
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) U).obj.obj (op V)) :
    (smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V ((dolbeaultInclusion U).app (op V) s)).val =
      s :=
  secE_inclLinear U V s

/-- **The Dolbeault sequence** `𝒪 ⟶ ℰ ⟶ ℰ` on an open set `U` of the complex plane: holomorphic
functions include into smooth functions, followed by the Cauchy-Riemann operator. -/
def dolbeaultSequence : ShortComplex ((Opens (TopCat.of U))ᵒᵖ ⥤ ModuleCat.{0} ℂ) :=
  ShortComplex.mk (dolbeaultInclusion U) (dolbeaultDbar U) <| by
    ext V s
    induction V using Opposite.rec with | op V
    refine smoothSheafModule.ext fun y ↦ ?_
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, secE_dolbeaultDbar_app,
      sectionsEquiv_dolbeaultInclusion_app, NatTrans.app_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply, map_zero,
      dbarFun_eq_zero (holomorphicStructureSheafModules.contMDiff s)]
    rfl

instance : Mono (dolbeaultSequence U).f := by
  have (V : (Opens (TopCat.of U))ᵒᵖ) : Mono ((dolbeaultSequence U).f.app V) := by
    refine (ModuleCat.mono_iff_injective _).2 fun s t h ↦ ?_
    induction V using Opposite.rec with | op V
    have h' : (secE U V (inclLinear U V s)).val = (secE U V (inclLinear U V t)).val :=
      congrArg (fun r ↦ (secE U V r).val) h
    exact holomorphicStructureSheafModules.ext (congrFun
      ((secE_inclLinear U V s).symm.trans (h'.trans (secE_inclLinear U V t))))
  exact NatTrans.mono_of_mono_app _

/-- The first object of the Dolbeault sequence is the structure sheaf. -/
@[simp]
theorem dolbeaultSequence_X₁ :
    (dolbeaultSequence U).X₁ = (holomorphicStructureSheafModules 𝓘(ℂ) U).obj := (rfl)

/-- The middle object of the Dolbeault sequence is the sheaf of smooth functions. -/
@[simp]
theorem dolbeaultSequence_X₂ :
    (dolbeaultSequence U).X₂ = (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj := (rfl)

/-- The last object of the Dolbeault sequence is the sheaf of smooth functions. -/
@[simp]
theorem dolbeaultSequence_X₃ :
    (dolbeaultSequence U).X₃ = (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj := (rfl)

/-- The first map of the Dolbeault sequence is the inclusion of holomorphic functions, up to the
identifications `dolbeaultSequence_X₁` and `dolbeaultSequence_X₂` of its objects. -/
@[simp]
theorem dolbeaultSequence_f :
    (dolbeaultSequence U).f = eqToHom (dolbeaultSequence_X₁ U) ≫ dolbeaultInclusion U ≫
      eqToHom (dolbeaultSequence_X₂ U).symm := by
  -- the objects agree definitionally, so both `eqToHom`s are identities
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The second map of the Dolbeault sequence is the Cauchy-Riemann operator, up to the
identifications `dolbeaultSequence_X₂` and `dolbeaultSequence_X₃` of its objects. -/
@[simp]
theorem dolbeaultSequence_g :
    (dolbeaultSequence U).g = eqToHom (dolbeaultSequence_X₂ U) ≫ dolbeaultDbar U ≫
      eqToHom (dolbeaultSequence_X₃ U).symm := by
  -- the objects agree definitionally, so both `eqToHom`s are identities
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Exactness of the Dolbeault sequence.** A smooth function on an open set of the complex plane
is holomorphic exactly when its Wirtinger derivative `\bar∂ f` vanishes. -/
theorem dolbeaultSequence_exact : (dolbeaultSequence U).Exact := by
  refine ShortComplex.exact_of_forall_evaluation _ fun V ↦ ?_
  induction V using Opposite.rec with | op V
  rw [ShortComplex.moduleCat_exact_iff]
  intro s hs
  have hs' : dbarFun (secE U V s).val = 0 := by
    have h : (secE U V (dbarLinear U V s)).val = (secE U V 0).val :=
      congrArg (fun r ↦ (secE U V r).val) hs
    exact (secE_dbarLinear U V s).symm.trans (h.trans (by rw [map_zero]; rfl))
  refine ⟨holomorphicStructureSheafModules.ofContMDiff (secE U V s).val
    (contMDiff_of_dbarFun_eq_zero (mem_smoothSections_iff.1 (secE U V s).property) hs'),
    smoothSheafModule.ext fun y ↦ ?_⟩
  exact (congrFun (sectionsEquiv_dolbeaultInclusion_app U V _) y).trans
    (holomorphicStructureSheafModules.ofContMDiff_apply _ _ y)

end Sequence

/-! ### Degree one cohomology of the structure sheaf -/

section Cohomology

/-- A smooth function on `U` is the restriction of a function on the plane that is smooth on
`U`. -/
private lemma contDiffOn_amb {f : (⊤ : Opens (TopCat.of U)) → ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) : ContDiffOn ℝ ∞ (amb f) U :=
  fun z hz ↦ ((contMDiffAt_iff f ⟨⟨z, hz⟩, trivial⟩).1 (hf _)).contDiffWithinAt

/-- A function on the plane that is smooth on `U` restricts to a smooth function on `U`. -/
private lemma contMDiff_restrict {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun y : (⊤ : Opens (TopCat.of U)) ↦ g ((y : U) : ℂ) :=
  fun y ↦ (contMDiffAt_iff _ y).2 <|
    (hg.contDiffAt (U.isOpen.mem_nhds (y : U).property)).congr_of_eventuallyEq (by
      filter_upwards [planeSet_nhds y] with z hz
      obtain ⟨w, rfl⟩ := exists_of_mem_planeSet hz
      exact amb_apply _ w)

/-- The Cauchy-Riemann operator is surjective on global smooth sections, by the Dolbeault lemma on
the open set `U`. -/
private lemma surjective_dolbeaultDbar_app_top :
    Function.Surjective ((dolbeaultSequence U).g.app (op ⊤)) := by
  intro (s : (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).obj.obj (op ⊤))
  obtain ⟨g, hg, hgf⟩ := U.isOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq
    (n := ⊤) le_top (contDiffOn_amb U (mem_smoothSections_iff.1 (secE U ⊤ s).property))
  refine ⟨(secE U ⊤).symm ⟨_, mem_smoothSections_iff.2 (contMDiff_restrict U hg)⟩,
    smoothSheafModule.ext fun y ↦ ?_⟩
  have h : (secE U ⊤ (dbarLinear U ⊤ ((secE U ⊤).symm
      ⟨_, mem_smoothSections_iff.2 (contMDiff_restrict U hg)⟩))).val y = (secE U ⊤ s).val y := by
    rw [secE_dbarLinear, LinearEquiv.apply_symm_apply, dbarFun, ← amb_apply (secE U ⊤ s).val y,
      ← hgf _ (y : U).property]
    -- the extension by zero of the restriction of `g` agrees with `g` near `y`
    refine congrFun (congrArg DFunLike.coe (Filter.EventuallyEq.conjWirtingerDeriv_eq ?_)) 1
    filter_upwards [planeSet_nhds y] with z hz
    obtain ⟨w, rfl⟩ := exists_of_mem_planeSet hz
    exact amb_apply _ w
  exact h

/-- **`H¹(U, 𝒪) = 0` for open subsets of the plane.** The structure sheaf of an open set
`U ⊆ ℂ` has no degree one Čech cohomology. -/
theorem isZero_cechCohomology_one_holomorphicStructureSheafModules :
    IsZero ((Topology.cechCohomology (TopCat.of U) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) U).obj) := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact Topology.isZero_cechCohomology_one_of_exact (dolbeaultSequence U)
    (dolbeaultSequence_exact U) (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).property
    (smoothSheafModule 𝓘(ℝ, ℂ) U ℂ ℂ).property (surjective_dolbeaultDbar_app_top U)
    (smoothSheafModule.isZero_cechCohomology_obj_succ 𝓘(ℝ, ℂ) U ℂ ℂ 0)

end Cohomology

end TauCeti

open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open CategoryTheory Opposite TopologicalSpace SmoothAlmostComplexStructure Dolbeault

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Holomorphic forms on open subsets of a complex manifold, with pullback restrictions. -/
@[expose] def holomorphicFormsPresheaf (p : ℕ) :
    TopCat.Presheaf (ModuleCat.{max u v} ℂ) (TopCat.of M) where
  obj U := ModuleCat.of ℂ (closedForms E U.unop ℂ p 0)
  map f := ModuleCat.ofHom <| closedForms.mpullback (contMDiff_inclusion f.unop.le)
    (isPseudoholomorphic_ofComplexManifold_inclusion f.unop.le) p 0
  map_id U := by
    apply ModuleCat.hom_ext
    -- The presheaf map is wrapped in a module morphism. Its underlying map is pullback.
    change closedForms.mpullback (f := id) contMDiff_id
      (isPseudoholomorphic_id (ofComplexManifold E (U.unop : Opens M))) p 0 = _
    exact closedForms.mpullback_id p 0
  map_comp f g := by
    apply ModuleCat.hom_ext
    -- Unwrap composition in ModuleCat and use that inclusions compose definitionally.
    change closedForms.mpullback (contMDiff_inclusion (leOfHom (g.unop ≫ f.unop)))
      (isPseudoholomorphic_ofComplexManifold_inclusion (leOfHom (g.unop ≫ f.unop))) p 0 =
      (closedForms.mpullback (contMDiff_inclusion g.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion g.unop.le) p 0).comp
        (closedForms.mpullback (contMDiff_inclusion f.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion f.unop.le) p 0)
    exact closedForms.mpullback_comp (contMDiff_inclusion g.unop.le)
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) g.unop.le)
      (contMDiff_inclusion f.unop.le)
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) f.unop.le) p 0

/-- Exterior differentiation is a morphism of presheaves of holomorphic forms. -/
def holomorphicFormsPresheafD (p : ℕ) :
    holomorphicFormsPresheaf (E := E) (M := M) p ⟶
      holomorphicFormsPresheaf (E := E) (M := M) (p + 1) where
  app U := ModuleCat.ofHom (holomorphicFormD (E := E) (M := U.unop) p)
  naturality U V h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    -- Naturality in ModuleCat is equality of the underlying linear maps.
    change holomorphicFormD (E := E) (M := V.unop) p
      (closedForms.mpullback (contMDiff_inclusion h.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h.unop.le) p 0 φ) =
      closedForms.mpullback (contMDiff_inclusion h.unop.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h.unop.le) (p + 1) 0
        (holomorphicFormD (E := E) (M := U.unop) p φ)
    exact holomorphicFormD_mpullback (contMDiff_inclusion h.unop.le)
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h.unop.le) p φ

/-- Successive exterior derivatives of presheaves compose to zero. -/
@[simp]
theorem holomorphicFormsPresheafD_comp_holomorphicFormsPresheafD (p : ℕ) :
    (holomorphicFormsPresheafD (E := E) (M := M) p) ≫
      (holomorphicFormsPresheafD (E := E) (M := M) (p + 1)) = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact holomorphicFormD_comp_holomorphicFormD p

/-- Sections over `U` are the `∂bar`-closed forms of type `(p,0)` on `U`. -/
def holomorphicFormsPresheafSectionsIso (p : ℕ) (U : Opens M) :
    (holomorphicFormsPresheaf (E := E) (M := M) p).obj (op U) ≅
      ModuleCat.of ℂ (closedForms E U ℂ p 0) := Iso.refl _

/-- Restriction of presheaf sections is pullback along inclusion. -/
theorem holomorphicFormsPresheaf_restrict (p : ℕ) {U V : Opens M} (h : V ≤ U) :
    (holomorphicFormsPresheafSectionsIso (E := E) p U).inv ≫
      (holomorphicFormsPresheaf (E := E) (M := M) p).map (homOfLE h).op ≫
        (holomorphicFormsPresheafSectionsIso (E := E) p V).hom =
      ModuleCat.ofHom (closedForms.mpullback (contMDiff_inclusion h)
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h) p 0) := by
  simp only [holomorphicFormsPresheafSectionsIso, Iso.refl_inv, Iso.refl_hom]
  rfl

/-- The presheaf differential on sections is holomorphic exterior differentiation. -/
theorem holomorphicFormsPresheafD_app (p : ℕ) (U : Opens M) :
    (holomorphicFormsPresheafSectionsIso (E := E) p U).inv ≫
      (holomorphicFormsPresheafD (E := E) (M := M) p).app (op U) ≫
        (holomorphicFormsPresheafSectionsIso (E := E) (p + 1) U).hom =
      ModuleCat.ofHom (holomorphicFormD (E := E) (M := U) p) := by
  simp only [holomorphicFormsPresheafSectionsIso, Iso.refl_inv, Iso.refl_hom]
  rfl

end TauCeti

namespace TauCeti

open TopologicalSpace CategoryTheory Opposite
open SmoothAlmostComplexStructure Dolbeault

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem exists_closedForms_glue {ι : Type*} {p : ℕ} (U : ι → Opens M)
    (sf : ∀ i, closedForms E (U i) ℂ p 0)
    (hv : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
      (sf i).val.val.val ⟨x, hi⟩ = (sf j).val.val.val ⟨x, hj⟩) :
    ∃ δ : closedForms E (↥(iSup U)) ℂ p 0, ∀ i,
      closedForms.mpullback (contMDiff_inclusion (le_iSup U i))
        (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)) p 0 δ = sf i := by
  classical
  have hcov (x : ↥(iSup U)) : ∃ i, (x : M) ∈ U i := Opens.mem_iSup.mp x.property
  obtain ⟨β, hβ⟩ := SmoothForm.exists_glue_of_apply_eq (fun i ↦ le_iSup U i) hcov
    (fun i ↦ (sf i).val.val) hv
  have hbval (i : ι) (x : U i) :
      β.val (Opens.inclusion (le_iSup U i) x) = (sf i).val.val.val x := by
    have h := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) (U i) ℂ p ↦ φ.val x) (hβ i)
    simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at h
    exact h
  have ht : β.IsOfType (ofComplexManifold E (↥(iSup U))) p 0 := by
    refine SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov x
    have h := (((ofComplexManifold E (U i)).mem_typeForms p 0 _).1
      (sf i).val.property).apply (⟨x, hi⟩ : U i)
    rw [toEndomorphism_ofComplexManifold] at h ⊢
    rw [← hbval i ⟨x, hi⟩] at h
    exact h
  have hb : (ofComplexManifold E (↥(iSup U))).delBar β = 0 := by
    have hr (i : ι) :
        SmoothForm.mpullback (Opens.inclusion (le_iSup U i))
          (contMDiff_inclusion (le_iSup U i)) ((ofComplexManifold E (↥(iSup U))).delBar β) = 0 := by
      rw [SmoothAlmostComplexStructure.mpullback_delBar _ _
        (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)), hβ i]
      exact (mem_closedForms p 0 (sf i).val).1 (sf i).property
    apply (SmoothForm.injective_pi_mpullback_inclusion_iSup (I := 𝓘(ℝ, E)) (U := U))
    funext i
    simpa only [LinearMap.pi_apply, map_zero] using hr i
  let δ : closedForms E (↥(iSup U)) ℂ p 0 :=
    ⟨⟨β, ((ofComplexManifold E (↥(iSup U))).mem_typeForms p 0 β).2 ht⟩,
      (mem_closedForms _ _ _).2 hb⟩
  refine ⟨δ, fun i ↦ ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  simp only [closedForms.coe_mpullback]
  exact hβ i

/-- Holomorphic forms satisfy the sheaf condition for open covers. -/
theorem holomorphicFormsPresheaf_isSheaf (p : ℕ) :
    (holomorphicFormsPresheaf (E := E) (M := M) p).IsSheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hs
  change (∀ i : ι, ↥(closedForms E (U i) ℂ p 0)) at sf
  have hv (i j : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      (sf i).val.val.val ⟨x, hi⟩ = (sf j).val.val.val ⟨x, hj⟩ := by
    have h := hs i j
    change
      closedForms.mpullback (contMDiff_inclusion (inf_le_left : U i ⊓ U j ≤ U i))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_left) p 0 (sf i) =
      closedForms.mpullback (contMDiff_inclusion (inf_le_right : U i ⊓ U j ≤ U j))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_right) p 0 (sf j) at h
    have h' := congrArg (fun φ : closedForms E (↥(U i ⊓ U j)) ℂ p 0 ↦ φ.val.val) h
    change (closedForms.mpullback (contMDiff_inclusion (inf_le_left : U i ⊓ U j ≤ U i))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_left) p 0 (sf i)).val.val =
      (closedForms.mpullback (contMDiff_inclusion (inf_le_right : U i ⊓ U j ≤ U j))
        (isPseudoholomorphic_ofComplexManifold_inclusion inf_le_right) p 0 (sf j)).val.val at h'
    rw [closedForms.coe_mpullback, closedForms.coe_mpullback] at h'
    have h'' := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) (↥(U i ⊓ U j)) ℂ p ↦
      φ.val (⟨x, hi, hj⟩ : ↥(U i ⊓ U j))) h'
    simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at h''
    exact h''
  obtain ⟨δ, hd⟩ := exists_closedForms_glue U sf hv
  change ∃! δ : closedForms E (↥(iSup U)) ℂ p 0, ∀ i : ι,
    closedForms.mpullback (contMDiff_inclusion (le_iSup U i))
      (isPseudoholomorphic_ofComplexManifold_inclusion (le_iSup U i)) p 0 δ = sf i
  refine ⟨δ, hd, fun δ' hd' ↦ ?_⟩
  change ↥(closedForms E (↥(iSup U)) ℂ p 0) at δ'
  apply Subtype.ext
  apply Subtype.ext
  apply (SmoothForm.injective_pi_mpullback_inclusion_iSup (I := 𝓘(ℝ, E)) (U := U))
  funext i
  have h := congrArg (fun φ : closedForms E (U i) ℂ p 0 ↦ φ.val.val)
    ((hd' i).trans (hd i).symm)
  simpa only [LinearMap.pi_apply, closedForms.coe_mpullback] using h

/-- The sheaf of holomorphic forms of degree `p`. -/
@[expose] def holomorphicFormsSheaf (p : ℕ) : TopCat.Sheaf (ModuleCat.{max u v} ℂ) (TopCat.of M) :=
  ⟨holomorphicFormsPresheaf (E := E) (M := M) p, holomorphicFormsPresheaf_isSheaf p⟩

/-- Exterior differentiation as a morphism of sheaves of holomorphic forms. -/
@[expose] def holomorphicFormsSheafD (p : ℕ) :
    holomorphicFormsSheaf (E := E) (M := M) p ⟶
      holomorphicFormsSheaf (E := E) (M := M) (p + 1) :=
  ⟨holomorphicFormsPresheafD (E := E) (M := M) p⟩

/-- The underlying presheaf is the presheaf of holomorphic forms. -/
@[simp]
theorem holomorphicFormsSheaf_presheaf (p : ℕ) :
    (holomorphicFormsSheaf (E := E) (M := M) p).presheaf =
      holomorphicFormsPresheaf (E := E) (M := M) p := rfl

/-- The underlying natural transformation is exterior differentiation on presheaves. -/
@[simp]
theorem holomorphicFormsSheafD_hom (p : ℕ) :
    (holomorphicFormsSheafD (E := E) (M := M) p).hom =
      holomorphicFormsPresheafD (E := E) (M := M) p := rfl

/-- Successive exterior derivatives of sheaves compose to zero. -/
@[simp]
theorem holomorphicFormsSheafD_comp_holomorphicFormsSheafD (p : ℕ) :
    (holomorphicFormsSheafD (E := E) (M := M) p) ≫
      (holomorphicFormsSheafD (E := E) (M := M) (p + 1)) = 0 := by
  apply Sheaf.hom_ext
  exact holomorphicFormsPresheafD_comp_holomorphicFormsPresheafD (E := E) (M := M) p

/-- The holomorphic de Rham complex of sheaves, with differential exterior differentiation. -/
@[expose] def holomorphicDeRhamSheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{max u v} ℂ) (TopCat.of M)) ℕ :=
  CochainComplex.of (holomorphicFormsSheaf (E := E) (M := M))
    (holomorphicFormsSheafD (E := E) (M := M))
    (holomorphicFormsSheafD_comp_holomorphicFormsSheafD (E := E) (M := M))

/-- The terms of the holomorphic de Rham sheaf complex are the sheaves of holomorphic forms. -/
@[expose] def holomorphicDeRhamSheafComplexXIso (p : ℕ) :
    (holomorphicDeRhamSheafComplex (E := E) (M := M)).X p ≅
      holomorphicFormsSheaf (E := E) (M := M) p := Iso.refl _

/-- The differential of the holomorphic de Rham sheaf complex is exterior differentiation. -/
theorem holomorphicDeRhamSheafComplex_d (p : ℕ) :
    (holomorphicDeRhamSheafComplex (E := E) (M := M)).d p (p + 1) =
      (holomorphicDeRhamSheafComplexXIso (E := E) (M := M) p).hom ≫
        holomorphicFormsSheafD (E := E) (M := M) p ≫
          (holomorphicDeRhamSheafComplexXIso (E := E) (M := M) (p + 1)).inv := by
  simp [holomorphicDeRhamSheafComplex, holomorphicDeRhamSheafComplexXIso, CochainComplex.of_d]

end TauCeti

namespace TauCeti

open CategoryTheory Opposite TopologicalSpace
open SmoothAlmostComplexStructure Dolbeault

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable [FiniteDimensional ℂ E]

/-- Complex-smooth functions on an open set are sections of the structure sheaf. -/
private def holomorphicSmoothSectionsEquiv (U : Opens M) :
    C^∞⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯ ≃ₗ[ℂ]
      (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U) where
  toFun g := holomorphicStructureSheafModules.ofContMDiff (fun x ↦ g x)
    (g.contMDiff.mdifferentiable (by simp)).contMDiff
  invFun f := ⟨fun x ↦ f x, (holomorphicStructureSheafModules.contMDiff f).of_le le_top⟩
  map_add' f g := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp
  map_smul' c f := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp
  left_inv g := by
    apply ContMDiffMap.ext
    intro x
    exact holomorphicStructureSheafModules.ofContMDiff_apply _ _ x
  right_inv f := by
    apply holomorphicStructureSheafModules.ext
    intro x
    exact holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

/-- The comparison with holomorphic sections preserves pointwise evaluation. -/
@[simp]
private theorem holomorphicSmoothSectionsEquiv_apply (U : Opens M)
    (g : C^∞⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯) (x : U) :
    holomorphicSmoothSectionsEquiv (E := E) U g x = g x :=
  holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

/-- Holomorphic functions on an open set are the holomorphic forms of degree zero. -/
def holomorphicFormsZeroSectionsEquiv (U : Opens M) :
    closedForms E U ℂ 0 0 ≃ₗ[ℂ] (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U) :=
  dolbeaultCohomology.closedFormsZeroZeroEquiv E U ℂ ≪≫ₗ kerDelBarZeroEquiv E U ℂ ≪≫ₗ
    holomorphicSmoothSectionsEquiv (E := E) U

/-- The section comparison evaluates a holomorphic zero-form on the empty tuple. -/
@[simp]
theorem holomorphicFormsZeroSectionsEquiv_apply (U : Opens M)
    (φ : closedForms E U ℂ 0 0) (x : U) :
    holomorphicFormsZeroSectionsEquiv (E := E) U φ x = φ.val.val.val x 0 := by
  change (holomorphicSmoothSectionsEquiv (E := E) U)
    (kerDelBarZeroEquiv E U ℂ (dolbeaultCohomology.closedFormsZeroZeroEquiv E U ℂ φ)) x = _
  rw [holomorphicSmoothSectionsEquiv_apply, kerDelBarZeroEquiv_apply,
    dolbeaultCohomology.closedFormsZeroZeroEquiv_apply]

/-- The zero-form associated to a section is its underlying smooth function. -/
@[simp]
theorem coe_holomorphicFormsZeroSectionsEquiv_symm_apply (U : Opens M)
    (f : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op U)) :
    ((holomorphicFormsZeroSectionsEquiv (E := E) U).symm f).val.val =
      RoughForm.ofFunction 𝓘(ℝ, E) (fun x ↦ f x) := by
  simp only [holomorphicFormsZeroSectionsEquiv, LinearEquiv.symm_trans_apply,
    dolbeaultCohomology.closedFormsZeroZeroEquiv_symm_apply, coe_kerDelBarZeroEquiv_symm_apply]
  rfl

end TauCeti

namespace TauCeti

open CategoryTheory Opposite TopologicalSpace
open SmoothAlmostComplexStructure Dolbeault

variable {E : Type u} {M : Type (max u v)} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The degree-zero sheaf is the structure sheaf of complex-valued holomorphic functions. -/
@[expose] def holomorphicFormsZeroSheafIso :
    holomorphicFormsSheaf (E := E) (M := M) 0 ≅ holomorphicStructureSheafModules 𝓘(ℂ, E) M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U ↦ (holomorphicFormsZeroSectionsEquiv (E := E) U.unop).toModuleIso) (by
      intro U V h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      change ↥(closedForms E (U.unop : Opens M) ℂ 0 0) at φ
      apply holomorphicStructureSheafModules.ext
      intro x
      change holomorphicFormsZeroSectionsEquiv (E := E) V.unop
        (closedForms.mpullback (contMDiff_inclusion (leOfHom h.unop))
          (isPseudoholomorphic_ofComplexManifold_inclusion (E := E) (leOfHom h.unop))
          0 0 φ) x = (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.map h
            (holomorphicFormsZeroSectionsEquiv (E := E) U.unop φ) x
      rw [holomorphicStructureSheafModules.map_apply]
      rw [holomorphicFormsZeroSectionsEquiv_apply]
      rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      exact (holomorphicFormsZeroSectionsEquiv_apply (E := E) U.unop φ
        (Opens.inclusion (leOfHom h.unop) x)).symm))

/-- The degree-zero sheaf isomorphism sends sections to their holomorphic functions. -/
@[simp]
theorem holomorphicFormsZeroSheafIso_hom_app (U : Opens M) :
    ((holomorphicFormsZeroSheafIso (E := E) (M := M)).hom.hom.app (op U)) =
      (holomorphicFormsZeroSectionsEquiv (E := E) U).toModuleIso.hom := rfl

/-- The inverse degree-zero sheaf isomorphism sends functions to holomorphic zero-forms. -/
@[simp]
theorem holomorphicFormsZeroSheafIso_inv_app (U : Opens M) :
    ((holomorphicFormsZeroSheafIso (E := E) (M := M)).inv.hom.app (op U)) =
      (holomorphicFormsZeroSectionsEquiv (E := E) U).toModuleIso.inv := rfl

end TauCeti


namespace TauCeti

open CategoryTheory Opposite TopologicalSpace
open SmoothAlmostComplexStructure Dolbeault

variable {E₁ E₂ : Type u} {M₁ M₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂]
  {f : M₁ → M₂} (hf : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ∞ f)

omit [IsManifold 𝓘(ℂ, E₁) ∞ M₁] [IsManifold 𝓘(ℂ, E₂) ∞ M₂] in
/-- The induced map on open subsets is smooth on the underlying real manifolds. -/
theorem contMDiff_real_restrictPreimage (U : Opens M₂) :
    ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞
      (show ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) → U from
        (U : Set M₂).restrictPreimage f) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (hf.restrict_of_val_eq (U := (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)
      (V := U) (g := (U : Set M₂).restrictPreimage f) (fun _ ↦ rfl)).restrictScalars ℝ

/-- The induced map on open subsets is pseudoholomorphic. -/
theorem isPseudoholomorphic_ofComplexManifold_restrictPreimage (U : Opens M₂) :
    IsPseudoholomorphic (ofComplexManifold E₁ ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U))
      (ofComplexManifold E₂ U)
      (show ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) → U from
        (U : Set M₂).restrictPreimage f) :=
  isPseudoholomorphic_ofComplexManifold_iff.2
    ((hf.restrict_of_val_eq (U := (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)
      (V := U) (g := (U : Set M₂).restrictPreimage f) (fun _ ↦ rfl)).mdifferentiable (by simp))

/-- For a holomorphic map, pull back holomorphic forms to the pushforward of the source sheaf. -/
def holomorphicFormsSheaf.pullback (p : ℕ) :
    holomorphicFormsSheaf (E := E₂) (M := M₂) p ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (holomorphicFormsSheaf (E := E₁) (M := M₁) p) := by
  refine ⟨{ app := fun U ↦ ModuleCat.ofHom <| closedForms.mpullback
                (contMDiff_real_restrictPreimage hf U.unop)
                (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf U.unop) p 0
            naturality := ?_ }⟩
  intro U V h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  -- The pushforward and sheaf wrappers present these sections as module objects.
  change ↥(closedForms E₂ (U.unop : Opens M₂) ℂ p 0) at φ
  change closedForms.mpullback (contMDiff_real_restrictPreimage hf V.unop)
      (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf V.unop) p 0
      (closedForms.mpullback (contMDiff_inclusion (leOfHom h.unop))
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E₂) (leOfHom h.unop)) p 0 φ) =
    closedForms.mpullback
      (contMDiff_inclusion ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).monotone
        (leOfHom h.unop)))
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E₁)
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).monotone (leOfHom h.unop))) p 0
      (closedForms.mpullback (contMDiff_real_restrictPreimage hf U.unop)
        (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf U.unop) p 0 φ)
  exact (LinearMap.congr_fun
      (closedForms.mpullback_comp
        (contMDiff_real_restrictPreimage hf V.unop)
        (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf V.unop)
        (contMDiff_inclusion (leOfHom h.unop))
        (isPseudoholomorphic_ofComplexManifold_inclusion (E := E₂) (leOfHom h.unop))
        p 0) φ).symm.trans
    (LinearMap.congr_fun
    (closedForms.mpullback_comp
      (contMDiff_inclusion ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).monotone
        (leOfHom h.unop)))
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := E₁)
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).monotone (leOfHom h.unop)))
      (contMDiff_real_restrictPreimage hf U.unop)
      (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf U.unop) p 0) φ)

/-- The pullback on sections is pullback along the induced map of open subsets. -/
theorem holomorphicFormsSheaf.pullback_app (p : ℕ) (U : Opens M₂) :
    (holomorphicFormsPresheafSectionsIso (E := E₂) p U).inv ≫
      (holomorphicFormsSheaf.pullback hf p).hom.app (op U) ≫
        (holomorphicFormsPresheafSectionsIso (E := E₁) p
          ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)).hom =
      ModuleCat.ofHom (closedForms.mpullback (contMDiff_real_restrictPreimage hf U)
        (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf U) p 0) := by
  simp only [holomorphicFormsPresheafSectionsIso, Iso.refl_inv, Iso.refl_hom]
  rfl

/-- Exterior differentiation commutes with pullback along a holomorphic map. -/
theorem holomorphicFormsSheafD_pullback (p : ℕ) :
    holomorphicFormsSheafD (E := E₂) (M := M₂) p ≫ holomorphicFormsSheaf.pullback hf (p + 1) =
      holomorphicFormsSheaf.pullback hf p ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (holomorphicFormsSheafD (E := E₁) (M := M₁) p) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  -- Unwrap the sheaf and pushforward maps to compare their underlying linear maps.
  change closedForms.mpullback (contMDiff_real_restrictPreimage hf U.unop)
      (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf U.unop) (p + 1) 0
      (holomorphicFormD (E := E₂) (M := U.unop) (F := ℂ) p φ) =
    holomorphicFormD (E := E₁) (M := ((Opens.map
      (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U.unop)) (F := ℂ) p
      (closedForms.mpullback (contMDiff_real_restrictPreimage hf U.unop)
        (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf U.unop) p 0 φ)
  exact (holomorphicFormD_mpullback (contMDiff_real_restrictPreimage hf U.unop)
    (isPseudoholomorphic_ofComplexManifold_restrictPreimage hf U.unop) p φ).symm

-- Pushforward evaluates the original sheaf morphism on inverse images, so the
-- zero morphism is still zero at each open.
theorem pushforwardPreservesZero {X Y : TopCat.{v}} (g : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) g).PreservesZeroMorphisms := by
  constructor
  intro A B
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  rfl

/-- For a holomorphic map, pull back the target's complex to the pushforward of the source's. -/
@[expose] def holomorphicDeRhamSheafComplex.pullback :
    holomorphicDeRhamSheafComplex (E := E₂) (M := M₂) ⟶
      (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _
        (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩))
        (pushforwardPreservesZero (TopCat.ofHom ⟨f, hf.continuous⟩)) (ComplexShape.up ℕ)).obj
          (holomorphicDeRhamSheafComplex (E := E₁) (M := M₁)) := by
  refine CochainComplex.ofHom (fun p ↦ holomorphicFormsSheaf.pullback hf p) ?_
  intro p
  change (holomorphicDeRhamSheafComplex (E := E₂) (M := M₂)).d p (p + 1) ≫
      holomorphicFormsSheaf.pullback hf (p + 1) =
    holomorphicFormsSheaf.pullback hf p ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        ((holomorphicDeRhamSheafComplex (E := E₁) (M := M₁)).d p (p + 1))
  simpa only [holomorphicDeRhamSheafComplex, CochainComplex.of_d] using
    (holomorphicFormsSheafD_pullback hf p)

/-- The degree-`p` component of pullback is pullback of holomorphic `p`-forms. -/
@[reassoc]
theorem holomorphicDeRhamSheafComplex.pullback_f (p : ℕ) :
    (holomorphicDeRhamSheafComplex.pullback hf).f p =
      (holomorphicDeRhamSheafComplexXIso (E := E₂) (M := M₂) p).hom ≫
        holomorphicFormsSheaf.pullback hf p ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
            (holomorphicDeRhamSheafComplexXIso (E := E₁) (M := M₁) p).inv := by
  -- Both component isomorphisms are identities on the corresponding sheaves.
  change holomorphicFormsSheaf.pullback hf p =
    𝟙 _ ≫ holomorphicFormsSheaf.pullback hf p ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        (𝟙 (holomorphicFormsSheaf (E := E₁) (M := M₁) p))
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end TauCeti

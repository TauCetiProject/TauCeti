/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Basic
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Constant.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Topology.LocallyConstant.Fiber
import TauCeti.Topology.Sheaves.Exact

/-!
# The de Rham resolution of the constant sheaf

Let `M` be a smooth manifold modelled on a normed space, possibly with boundary or corners, and let
`F` be a real Banach space, for instance `ℝ` or `ℂ`. The sheaves of smooth `F`-valued forms resolve
the constant sheaf with value `F`:

`0 ⟶ F ⟶ Ω⁰(-; F) ⟶ Ω¹(-; F) ⟶ Ω²(-; F) ⟶ ⋯`

is an exact sequence of sheaves of abelian groups. The first map
(`TauCeti.smoothFormSheaf.ofConstantSheaf`) sends a constant to the constant `0`-form. It is a
monomorphism with image the kernel of `d`, because a function with zero differential is locally
constant (`TauCeti.smoothFormSheaf.exact_ofConstantSheaf_d`). In positive degrees exactness is the
Poincaré lemma: a closed form is exact near every point (`TauCeti.smoothFormSheaf.exact_d_d`).

The statements for the complex have the form in which
`TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution` takes a resolution, to compute the
sheaf cohomology of the constant sheaf when the terms are acyclic.

Exactness at `Ω⁰(-; F)` does not need a complete coefficient space; the Poincaré lemma does.
In positive degrees the model space, the manifold and `F` may lie in different universes. The
constant sheaf is embedded through Mathlib's sheaf of smooth functions, which is defined for a
manifold and coefficients in the same universe.

## Main definitions

* `TauCeti.smoothFormSheaf.ofConstantSheaf`: the inclusion of the constant sheaf `F` into the sheaf
  of smooth `F`-valued `0`-forms.
* `TauCeti.smoothDeRhamSheafComplex.augmentation`: the same morphism, to the degree-zero term of the
  de Rham complex of sheaves.

## Main results

* `TauCeti.smoothFormSheaf.mono_ofConstantSheaf`,
  `TauCeti.smoothFormSheaf.exact_ofConstantSheaf_d`,
  `TauCeti.smoothDeRhamSheafComplex.exact_augmentation_d`: the constant sheaf is the kernel of
  `d : Ω⁰(-; F) ⟶ Ω¹(-; F)`.
* `TauCeti.smoothFormSheaf.exact_d_d`, `TauCeti.exactAt_smoothDeRhamSheafComplex_succ`: the de Rham
  complex of sheaves is exact in positive degrees.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Sections 4 and 8.
* Frank W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer, 1983, Chapter 5, §5.28.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

/-! ### Exactness in positive degrees -/

section Positive

variable {E : Type v} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The Poincaré lemma for sheaves of forms**: the sequence
`Ω^k(-; F) ⟶ Ω^(k+1)(-; F) ⟶ Ω^(k+2)(-; F)` of sheaves of smooth forms is exact. -/
theorem smoothFormSheaf.exact_d_d (k : ℕ) :
    (ShortComplex.mk (d I M F k) (d I M F (k + 1)) (d_comp_d I M F k)).Exact := by
  -- Sheafification in the universe of the sections, which may be larger than that of `M`.
  let : SmallCategory (SmallModel.{max u v w} (Opens (TopCat.of M))) :=
    smallCategorySmallModel.{max u v w} _
  have : HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{max u v w} :=
    hasSheafifyEssentiallySmallSite.{u, _, u, _, max u v w} _ _
  refine TopCat.Sheaf.exact_iff_locally_exact.2 fun U x hx φ hφ ↦ ?_
  obtain ⟨V, hVU, ψ, hxV, hψ⟩ := SmoothForm.exists_mextDerivₗ_eq_mpullback_inclusion
    ((d_hom_app_apply I M F (k + 1) (op U) φ).symm.trans hφ) hx
  exact ⟨V, homOfLE hVU, ψ, hxV, (d_hom_app_apply I M F k (op V) ψ).trans
    (hψ.trans (smoothFormPresheaf_map_apply (homOfLE hVU).op φ).symm)⟩

/-- The de Rham complex of sheaves is exact in positive degrees. -/
theorem exactAt_smoothDeRhamSheafComplex_succ (k : ℕ) :
    (smoothDeRhamSheafComplex I M F).ExactAt (k + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ k (k + 1) (k + 2) (by simp) (by simp)]
  have h := smoothFormSheaf.exact_d_d I M F k
  simp only [← smoothDeRhamSheafComplex_d] at h
  -- The terms of the complex are the sheaves of forms by definition (`smoothDeRhamSheafComplex_X`),
  -- and rewriting them would change the types of the differentials.
  exact h

end Positive

/-! ### The constant sheaf

The constant sheaf is embedded through the sheaf of smooth functions, by
`TauCeti.smoothSheafAddCommGroup.ofConstantSheaf`. -/

namespace smoothFormSheaf

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M F : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Inclusion

variable [IsManifold I 1 M]

/-- **The inclusion of the constant sheaf `F` into the smooth `0`-forms** `Ω⁰(-; F)`, sending a
constant to the constant `0`-form
(`TauCeti.smoothFormSheaf.ofConstantSheaf_hom_app_toSheafify_app`). -/
def ofConstantSheaf :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of F) ⟶ smoothFormSheaf I M F 0 :=
  smoothSheafAddCommGroup.ofConstantSheaf I 𝓘(ℝ, F) M F ≫ (smoothFormSheafZeroIso I M F).inv

/-- Read as functions, the inclusion of the constant sheaf into the smooth `0`-forms is its
inclusion into the smooth functions. -/
@[reassoc (attr := simp)]
theorem ofConstantSheaf_comp_smoothFormSheafZeroIso_hom :
    ofConstantSheaf I M F ≫ (smoothFormSheafZeroIso I M F).hom =
      smoothSheafAddCommGroup.ofConstantSheaf I 𝓘(ℝ, F) M F := by
  simp [ofConstantSheaf]

/-- The inclusion of the constant sheaf sends the class of `c` over `U` to the constant `0`-form
`c` on `U`. Not `@[simp]`: `simp` rewrites the value of the constant presheaf in the type of the
left-hand side, so the lemma would not apply to its own simplified form. -/
theorem ofConstantSheaf_hom_app_toSheafify_app (U : (Opens (TopCat.of M))ᵒᵖ) (c : F) :
    (ofConstantSheaf I M F).hom.app U ((toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((Functor.const _).obj (AddCommGrpCat.of F))).app U c) =
      SmoothForm.ofFunction (ContMDiffMap.const c : C^∞⟮I, (U.unop : Opens M); 𝓘(ℝ, F), F⟯) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (smoothSheafAddCommGroup.toSheafify_comp_ofConstantSheaf_hom I 𝓘(ℝ, F) M F) U) c
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [ofConstantSheaf, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, h]
  refine (smoothFormSheafZeroIso_inv_app_apply I M F U _).trans (congrArg _ ?_)
  exact ContMDiffMap.ext fun x ↦ smoothSheafAddCommGroup.constToSmooth_app_apply U c x

/-- The inclusion of the constant sheaf into the smooth `0`-forms is a monomorphism. -/
instance mono_ofConstantSheaf : Mono (ofConstantSheaf I M F) :=
  mono_comp _ _

end Inclusion

variable [IsManifold I 2 M]

/-- Constant `0`-forms are closed. -/
@[reassoc (attr := simp)]
theorem ofConstantSheaf_comp_d : ofConstantSheaf I M F ≫ d I M F 0 = 0 := by
  refine constantSheaf_hom_ext _ (NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun (c : F) ↦ ?_))
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply, ofConstantSheaf_hom_app_toSheafify_app]
  exact (d_hom_app_apply I M F 0 U _).trans (mextDerivₗ_ofFunction_const I c)

/-- **The constant sheaf is the kernel of the exterior derivative on functions**: the sequence
`F ⟶ Ω⁰(-; F) ⟶ Ω¹(-; F)` is exact. -/
theorem exact_ofConstantSheaf_d :
    (ShortComplex.mk (ofConstantSheaf I M F) (d I M F 0) (ofConstantSheaf_comp_d I M F)).Exact :=
  TopCat.Sheaf.exact_iff_locally_exact.{u, u}.2 fun U x hx
      (φ : SmoothForm I (U : Opens M) F 0) hφ ↦ by
    let f : LocallyConstant U F := ⟨fun y ↦ φ.val y 0,
      (mextDerivₗ_zero_eq_zero_iff I φ).1 ((d_hom_app_apply I M F 0 (op U) φ).symm.trans hφ)⟩
    -- On the fibre `V` of `f` through `x`, an open subset of `U`, `φ` is the constant `f ⟨x, hx⟩`.
    let V : Opens M := f.fiberOpen (f ⟨x, hx⟩)
    have hVU : V ≤ U := f.fiberOpen_le _
    have hconst (y : V) : f ⟨x, hx⟩ = φ.val (Opens.inclusion hVU y) 0 :=
      (f.apply_eq_of_mem_fiberOpen y.property (hVU y.property)).symm
    refine ⟨V, homOfLE hVU, (toSheafify _ ((Functor.const _).obj (AddCommGrpCat.of F))).app _
      (f ⟨x, hx⟩), f.mem_fiberOpen hx, (ofConstantSheaf_hom_app_toSheafify_app I M F _ _).trans ?_⟩
    refine SmoothForm.ofFunctionEquiv.symm.injective (ContMDiffMap.ext fun y ↦ ?_)
    rw [SmoothForm.ofFunctionEquiv_symm_ofFunction, ContMDiffMap.const_apply, hconst]
    exact ((SmoothForm.ofFunctionEquiv_symm_apply _ y).trans (congrArg (fun α ↦ α 0)
      (smoothFormPresheaf_map_val_apply (homOfLE hVU).op φ y))).symm

end smoothFormSheaf

/-! ### The augmentation of the de Rham complex -/

namespace smoothDeRhamSheafComplex

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M F : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 2 M]

/-- **The augmentation of the de Rham complex of sheaves** by the constant sheaf `F`. It is
`TauCeti.smoothFormSheaf.ofConstantSheaf`, as a morphism to the degree-zero term of the complex. -/
def augmentation :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of F) ⟶ (smoothDeRhamSheafComplex I M F).X 0 :=
  smoothFormSheaf.ofConstantSheaf I M F

/-- The degree-zero term of the de Rham complex of sheaves is the sheaf of `0`-forms, and the
augmentation is the inclusion of the constant sheaf into it. -/
@[simp]
theorem augmentation_eq : augmentation I M F = smoothFormSheaf.ofConstantSheaf I M F :=
  (rfl)

/-- The augmentation of the de Rham complex of sheaves is a monomorphism. -/
instance mono_augmentation : Mono (augmentation I M F) :=
  smoothFormSheaf.mono_ofConstantSheaf I M F

/-- Constant `0`-forms are closed, for the differential of the de Rham complex of sheaves. Not
`@[simp]`: `TauCeti.smoothDeRhamSheafComplex_d` rewrites the differential first. -/
@[reassoc]
theorem augmentation_comp_d : augmentation I M F ≫ (smoothDeRhamSheafComplex I M F).d 0 1 = 0 := by
  rw [smoothDeRhamSheafComplex_d]
  -- As in `exactAt_smoothDeRhamSheafComplex_succ`, the terms agree by definition
  -- (`smoothDeRhamSheafComplex_X`).
  exact smoothFormSheaf.ofConstantSheaf_comp_d I M F

/-- The constant sheaf is the kernel of the first differential of the de Rham complex of sheaves:
together with `TauCeti.exactAt_smoothDeRhamSheafComplex_succ`, this makes the complex a resolution
of the constant sheaf. -/
theorem exact_augmentation_d :
    (ShortComplex.mk (augmentation I M F) ((smoothDeRhamSheafComplex I M F).d 0 1)
      (augmentation_comp_d I M F)).Exact := by
  have h := smoothFormSheaf.exact_ofConstantSheaf_d I M F
  simp only [← smoothDeRhamSheafComplex_d] at h
  -- As in `exactAt_smoothDeRhamSheafComplex_succ`, the terms agree by definition
  -- (`smoothDeRhamSheafComplex_X`).
  exact h

end smoothDeRhamSheafComplex

end TauCeti

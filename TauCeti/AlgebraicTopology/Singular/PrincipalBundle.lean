/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.AlgebraicTopology.Singular.FiberBundle
public import TauCeti.Topology.FiberBundle.Principal.Basic
import Mathlib.CategoryTheory.Functor.RegularEpi
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Singular orbits of a principal bundle

For a right principal bundle, the singular group acts on the left by inverse translation.
In each degree any two lifts of a simplex differ by a unique singular group element, by
continuity of principal division. Every simplex lifts because the pullback bundle over its
domain admits a section. Thus the action and projection form a kernel pair and the singular
complex of the base is the coequalizer of this pair.
-/

public section

noncomputable section

open CategoryTheory Limits Bundle MulOpposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.TopCat

universe u

namespace TauCeti.PrincipalBundle

variable {B : Type u} [TopologicalSpace B] (G : Type u) [Group G] [TopologicalSpace G]
  (P : B → Type u) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsTopologicalGroup G]

/-- The left action on the singular complex of a right principal bundle, by inverse
translation in the fibres. -/
def singularAction :
    TopCat.toSSet.obj (TopCat.of G) ⊗ TopCat.toSSet.obj (TopCat.of (TotalSpace G P)) ⟶
      TopCat.toSSet.obj (TopCat.of (TotalSpace G P)) :=
  Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫
    TopCat.toSSet.map (TopCat.ofHom ⟨fun x ↦ op (x.1 : G)⁻¹ • x.2,
      (continuous_op.comp continuous_fst.inv).smul continuous_snd⟩)

variable {n : SimplexCategoryᵒᵖ}

/-- At each point the action translates the frame on the right by the inverse group element. -/
theorem simplexMap_singularAction_apply
    (g : (TopCat.toSSet.obj (TopCat.of G)).obj n)
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap ((singularAction G P).app n (g, x)) t =
      op (simplexMap g t : G)⁻¹ • simplexMap x t := by
  exact congrArg (fun z : G × TotalSpace G P ↦ op z.1⁻¹ • z.2)
    (simplexMap_μ_apply g x t)

/-- The constant unit simplex fixes each singular frame. -/
@[simp]
theorem one_singularAction
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n) :
    (singularAction G P).app n
      (ULift.up (TopCat.ofHom (1 : C(SimplexCategory.toTop.{u}.obj n.unop, G))), x) = x := by
  apply simplexMap_injective
  ext t : 1
  refine (simplexMap_singularAction_apply G P _ x t).trans ?_
  -- Evaluating the bundled constant-one map gives the unit of the group.
  change op (1 : G)⁻¹ • simplexMap x t = _
  simp

/-- Pointwise multiplication of group simplices acts by composition. -/
@[simp]
theorem mul_singularAction (g h : (TopCat.toSSet.obj (TopCat.of G)).obj n)
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n) :
    (singularAction G P).app n (ULift.up (TopCat.ofHom (simplexMap g * simplexMap h)), x) =
      (singularAction G P).app n (g, (singularAction G P).app n (h, x)) := by
  apply simplexMap_injective
  ext t : 1
  refine (simplexMap_singularAction_apply G P _ x t).trans ?_
  rw [simplexMap_singularAction_apply, simplexMap_singularAction_apply]
  -- The product of continuous maps evaluates to the pointwise product.
  change op ((simplexMap g t : G) * simplexMap h t)⁻¹ • simplexMap x t = _
  rw [mul_inv_rev, op_mul, mul_smul]

/-- Every pair of lifts of the same singular simplex differs by a singular group element. -/
theorem exists_singularAction_eq_of_proj_eq
    (x y : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (h : ∀ t, (simplexMap x t).proj = (simplexMap y t).proj) :
    ∃ g, (singularAction G P).app n (g, x) = y := by
  let f := fun t ↦ (simplexMap x t).proj
  obtain ⟨q, hq⟩ := TotalSpace.exists_section_eq_of_proj_eq f (simplexMap y) h
  let g : C(SimplexCategory.toTop.{u}.obj n.unop, G) :=
    ⟨fun t ↦ (division G (simplexMap x t).snd (q t))⁻¹, by
      exact (Continuous.division (p := fun t ↦ (simplexMap x t).snd) (q := q)
        (simplexMap x).continuous (hq.symm ▸ (simplexMap y).continuous)).inv⟩
  obtain ⟨σ, hσ⟩ := simplexMap_surjective (X := TopCat.of G) (n := n) g
  refine ⟨σ, simplexMap_injective (ContinuousMap.ext fun t ↦ ?_)⟩
  rw [simplexMap_singularAction_apply, hσ]
  simp only [g, ContinuousMap.coe_mk, inv_inv]
  exact (smul_division_mk (simplexMap x t).snd (q t)).trans (congrFun hq t)

/-- The singular action is free in every degree. -/
theorem singularAction_injective
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n) :
    Function.Injective fun g ↦ (singularAction G P).app n (g, x) := by
  intro g h e
  apply simplexMap_injective
  ext t
  have he := DFunLike.congr_fun (congrArg simplexMap e) t
  rw [simplexMap_singularAction_apply, simplexMap_singularAction_apply] at he
  exact inv_injective (smul_eq_smul_iff.mp
    (TotalSpace.mk_injective (F := G) (E := P) (simplexMap x t).proj he))

/-- The singular action and projection are the kernel pair of the map to the base. -/
theorem isKernelPair_toSSet_map_proj :
    IsKernelPair (TopCat.toSSet.map
      (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj G P⟩ :
      TopCat.of (TotalSpace G P) ⟶ TopCat.of B)) (snd _ _) (singularAction G P) := by
  refine IsPullback.of_forall_isPullback_app fun m ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨?_, ?_, ?_⟩
  · ext z
    obtain ⟨g, x⟩ := z
    apply simplexMap_injective
    ext t
    have he := congrArg (π G P) (simplexMap_singularAction_apply G P g x t).symm
    exact he
  · rintro ⟨g, x⟩ ⟨h, y⟩ ⟨hxy, he⟩
    simp only [Functor.Monoidal.snd_app_apply] at hxy
    subst y
    exact Prod.ext (singularAction_injective G P x he) rfl
  · intro x y he
    obtain ⟨g, hg⟩ := exists_singularAction_eq_of_proj_eq G P x y
      (fun t ↦ DFunLike.congr_fun (congrArg simplexMap he) t)
    exact ⟨(g, x), rfl, hg⟩

/-- The singular complex of the base is the orbit simplicial set of the total space under
the full singular group. -/
def singularOrbitIso :
    coequalizer (snd _ _) (singularAction G P) ≅ TopCat.toSSet.obj (TopCat.of B) := by
  have := FiberBundle.epi_toSSet_map_proj G P
  exact (coequalizerIsCoequalizer _ _).coconePointUniqueUpToIso
    ((isKernelPair_toSSet_map_proj G P).toCoequalizer (regularEpiOfEpi _))

/-- The singular orbit comparison carries the quotient map to the original projection. -/
@[reassoc (attr := simp)]
theorem π_singularOrbitIso_hom :
    coequalizer.π _ _ ≫ (singularOrbitIso G P).hom =
      TopCat.toSSet.map (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj G P⟩ :
        TopCat.of (TotalSpace G P) ⟶ TopCat.of B) := by
  have := FiberBundle.epi_toSSet_map_proj G P
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (coequalizerIsCoequalizer _ _)
    ((isKernelPair_toSSet_map_proj G P).toCoequalizer (regularEpiOfEpi _)) WalkingParallelPair.one

end TauCeti.PrincipalBundle

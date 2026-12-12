/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Topology.FiberBundle.Principal.Basic
import Mathlib.CategoryTheory.Functor.RegularEpi
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial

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

namespace FiberBundle

variable {B : Type u} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
  (E : B → Type u) [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

/-- Every singular simplex lifts to a fibre bundle with nonempty model fibre.
Pull the bundle back to the simplex and lift a contraction there. -/
theorem epi_toSSet_map_proj [Nonempty F] :
    Epi (TopCat.toSSet.map (TopCat.ofHom ⟨TotalSpace.proj, continuous_proj F E⟩ :
      TopCat.of (TotalSpace F E) ⟶ TopCat.of B)) := by
  refine (NatTrans.epi_iff_epi_app _).2 fun n ↦ (epi_iff_surjective _).2 fun σ ↦ ?_
  let f : C(SimplexCategory.toTop.{u}.obj n.unop, B) := simplexMap σ
  have := TauCeti.nonempty_fiber_of_nonempty F E
  obtain ⟨b, hb⟩ := id_nullhomotopic (SimplexCategory.toTop.{u}.obj n.unop)
  obtain ⟨H⟩ := hb.symm
  obtain ⟨e, he⟩ := surjective_proj F ((⇑f) *ᵖ E) b
  obtain ⟨L, hL, -⟩ := hasHomotopyLiftingProperty_proj F ((⇑f) *ᵖ E) _
    (.const _ e) H.toContinuousMap
    (fun x ↦ (H.apply_zero x).trans he.symm)
  let s : C(SimplexCategory.toTop.{u}.obj n.unop, TotalSpace F E) :=
    ⟨fun x ↦ Pullback.lift (⇑f) (L (1, x)), (Pullback.continuous_lift F E _).comp
      (L.continuous.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨ULift.up (TopCat.ofHom s), simplexMap_injective ?_⟩
  ext x
  exact congrArg f ((congrFun hL (1, x)).trans (H.apply_one x))

end FiberBundle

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

/-- The acting group element can vary over the simplex. -/
theorem simplexMap_singularAction_apply
    (g : (TopCat.toSSet.obj (TopCat.of G)).obj n)
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap ((singularAction G P).app n (g, x)) t =
      op (simplexMap g t : G)⁻¹ • simplexMap x t := by
  exact congrArg (fun z : G × TotalSpace G P ↦ op z.1⁻¹ • z.2)
    (simplexMap_μ_apply g x t)

/-- Every pair of lifts of the same singular simplex differs by a singular group element. -/
theorem exists_singularAction_eq_of_proj_eq
    (x y : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (h : ∀ t, (simplexMap x t).proj = (simplexMap y t).proj) :
    ∃ g, (singularAction G P).app n (g, x) = y := by
  let f := fun t ↦ (simplexMap x t).proj
  obtain ⟨q, hq⟩ : ∃ q : ∀ t, P (f t),
      (fun t ↦ TotalSpace.mk' G (f t) (q t)) = simplexMap y := by
    have hf : f = fun t ↦ (simplexMap y t).proj := funext h
    rw [hf]
    exact ⟨fun t ↦ (simplexMap y t).snd, rfl⟩
  let g : C(SimplexCategory.toTop.{u}.obj n.unop, G) :=
    ⟨fun t ↦ (division G (simplexMap x t).snd (q t))⁻¹, by
      exact (Continuous.division (p := fun t ↦ (simplexMap x t).snd) (q := q)
        (simplexMap x).continuous (hq.symm ▸ (simplexMap y).continuous)).inv⟩
  refine ⟨ULift.up (TopCat.ofHom g), simplexMap_injective (ContinuousMap.ext fun t ↦ ?_)⟩
  refine (simplexMap_singularAction_apply G P _ x t).trans ?_
  change op (division G (simplexMap x t).snd (q t))⁻¹⁻¹ • simplexMap x t = _
  rw [inv_inv]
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
    change x = y at hxy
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

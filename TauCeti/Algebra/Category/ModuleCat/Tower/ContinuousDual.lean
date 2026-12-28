/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Lcomp
public import TauCeti.Algebra.Category.ModuleCat.Tower.Topology
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The continuous dual of an inverse limit of vector spaces

For a tower of vector spaces over a discrete field, a continuous functional on the limit
is the pullback of a functional at a finite stage. If the tower is Mittag-Leffler, a stage
functional vanishing on the limit already vanishes after pullback to some later stage.
Consequently the filtered colimit of the stage duals is the continuous dual of the limit.
This applies in particular to towers of finite-dimensional vector spaces.

For a Greenlees tower over a prime field, this is the limit-colimit comparison used to
identify continuous cohomology with the continuous dual of continuous homology.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*,
  Documenta Mathematica 17 (2012), 861–909, §4.4.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Topology

namespace TauCeti.ModuleTower

universe u v

noncomputable section

variable {K : Type u} [Field K] (F : ModuleTower.{v} K)

/-- The direct system of algebraic duals to the stages of a tower. -/
abbrev dualDiagram : ℕ ⥤ ModuleCat.{max u v} K :=
  F.rightOp ⋙ ModuleCat.lcompFunctor K K K

/-- A functional that vanishes on the limit of a Mittag-Leffler tower vanishes after some
composite transition into its stage. -/
theorem exists_dual_comp_transitionOfLE_eq_zero (hF : F.IsMittagLeffler) {n : ℕ}
    (g : Module.Dual K (F.obj (op n))) (hg : g ∘ₗ F.limπ n = 0) :
    ∃ (m : ℕ) (hnm : n ≤ m), g ∘ₗ F.transitionOfLE hnm = 0 := by
  obtain ⟨m, hnm, hm⟩ := (F.isMittagLeffler_iff_ranges.1 hF) n
  refine ⟨m, hnm, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := F.exists_limπ_eq_of_forall_mem_range hF (F.transitionOfLE hnm x)
    fun k hnk ↦ by
      -- The stable image is contained in the image at every earlier index.
      exact F.range_transitionOfLE_le hnk (le_max_right m k)
        (by rw [hm (max m k) (le_max_left m k)]; exact ⟨x, rfl⟩)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, hy] using LinearMap.congr_fun hg y

variable [TopologicalSpace K] [DiscreteTopology K]

/-- Every continuous functional on the limit of a tower of discrete vector spaces is the
pullback of a functional on a stage. -/
theorem exists_dual_comp_limπ (f : F.lim →L[K] K) :
    ∃ (n : ℕ) (g : Module.Dual K (F.obj (op n))), g ∘ₗ F.limπ n = f.toLinearMap := by
  have hzero : ({0} : Set K) ∈ 𝓝 (f 0) := by
    simp [nhds_discrete]
  have hker : (LinearMap.ker f.toLinearMap : Set F.lim) ∈ 𝓝 0 :=
    f.continuous.continuousAt.preimage_mem_nhds hzero
  obtain ⟨n, -, hn⟩ := F.hasBasis_nhds_zero.mem_iff.1 hker
  let π := F.limπ n
  have hπ : LinearMap.ker π ≤ LinearMap.ker f.toLinearMap := hn
  let g := (LinearMap.ker π).liftQ f.toLinearMap hπ ∘ₗ π.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨n, g', LinearMap.ext fun x ↦ ?_⟩
  let y : LinearMap.range π := ⟨π x, ⟨x, rfl⟩⟩
  calc
    g' (F.limπ n x) = g y := LinearMap.congr_fun hg' y
    _ = f x := by
      have hy : π.quotKerEquivRange.symm y = Submodule.Quotient.mk x :=
        π.quotKerEquivRange_symm_apply_image x y.property
      dsimp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [hy, Submodule.liftQ_apply, ContinuousLinearMap.coe_coe]

/-- Pullback along projections gives a cocone of stage duals over the continuous dual. -/
private def continuousDualCocone : Cocone F.dualDiagram where
  pt := ModuleCat.of K (F.lim →L[K] K)
  ι :=
    { app n := ModuleCat.ofHom
        { toFun g :=
            { toLinearMap := ModuleCat.lcompObjEquiv K K K (F.obj (op n)) g ∘ₗ F.limπ n
              cont := ((F.isLocallyConstant_limπ n).comp
                (ModuleCat.lcompObjEquiv K K K (F.obj (op n)) g)).continuous }
          map_add' g h := ContinuousLinearMap.ext fun x ↦ by
            simp
          map_smul' c g := ContinuousLinearMap.ext fun x ↦ by
            simp }
      naturality i j f := by
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        apply ContinuousLinearMap.ext
        intro x
        refine (ModuleCat.lcompObjEquiv_map_apply K K K (F.map f.op) g (F.limπ j x)).trans ?_
        have hπ := LinearMap.congr_fun (F.transitionOfLE_comp_limπ (leOfHom f)) x
        have hf : f.op = (homOfLE (leOfHom f)).op := Subsingleton.elim _ _
        exact congrArg (ModuleCat.lcompObjEquiv K K K (F.obj (op i)) g)
          (by simpa only [hf, F.transitionOfLE_def, LinearMap.comp_apply] using hπ) }

private def isColimitContinuousDualCocone (hF : F.IsMittagLeffler) :
    IsColimit F.continuousDualCocone := by
  refine TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ ?_ ?_
  · intro f
    obtain ⟨n, g, hg⟩ := F.exists_dual_comp_limπ f
    refine ⟨n, (ModuleCat.lcompObjEquiv K K K (F.obj (op n))).symm g, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    exact (congrArg (fun h : Module.Dual K (F.obj (op n)) ↦ h (F.limπ n x))
      (LinearEquiv.apply_symm_apply _ _)).trans (LinearMap.congr_fun hg x)
  · intro n g hg
    have hz : ModuleCat.lcompObjEquiv K K K (F.obj (op n)) g ∘ₗ F.limπ n = 0 :=
      LinearMap.ext fun x ↦ congrArg (fun h : F.lim →L[K] K ↦ h x) hg
    obtain ⟨m, hnm, hm⟩ := F.exists_dual_comp_transitionOfLE_eq_zero hF _ hz
    refine ⟨m, hnm, (ModuleCat.lcompObjEquiv K K K (F.obj (op m))).injective ?_⟩
    ext x
    rw [map_zero, LinearMap.zero_apply]
    refine (ModuleCat.lcompObjEquiv_map_apply K K K
      (F.map (homOfLE hnm).op) g x).trans ?_
    simpa only [F.transitionOfLE_def, LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hm x

/-- The colimit of the stage duals is canonically the continuous dual of the inverse limit
of a Mittag-Leffler tower. In particular one can use this for towers of finite-dimensional
spaces, via `isMittagLeffler_of_isArtinian`. -/
def continuousDualEquiv (hF : F.IsMittagLeffler) :
    ↥(colimit F.dualDiagram) ≃ₗ[K] (F.lim →L[K] K) :=
  ((colimit.isColimit _).coconePointUniqueUpToIso
    (F.isColimitContinuousDualCocone hF)).toLinearEquiv

/-- The canonical comparison sends a stage functional to its pullback along the corresponding
projection. -/
@[simp]
theorem continuousDualEquiv_ι_apply (hF : F.IsMittagLeffler) (n : ℕ)
    (g : ModuleCat.lcompObj K K K (F.obj (op n))) (x : F.lim) :
    F.continuousDualEquiv hF
        (ConcreteCategory.hom (X := ModuleCat.lcompObj K K K (F.obj (op n)))
          (colimit.ι F.dualDiagram n) g) x =
      ModuleCat.lcompObjEquiv K K K (F.obj (op n)) g (F.limπ n x) := by
  have h := (colimit.isColimit F.dualDiagram).comp_coconePointUniqueUpToIso_hom
    (F.isColimitContinuousDualCocone hF) n
  exact congrArg (fun f : F.lim →L[K] K ↦ f x) (ConcreteCategory.congr_hom h g)

/-- The comparison is natural in morphisms of towers. Pulling back a class along the
stagewise dual maps agrees with pulling back its continuous functional along the map of limits. -/
theorem continuousDualEquiv_naturality {G : ModuleTower.{v} K} (α : F ⟶ G)
    (hF : F.IsMittagLeffler) (hG : G.IsMittagLeffler) (g : ↥(colimit G.dualDiagram)) (x : F.lim) :
    F.continuousDualEquiv hF
      (colimMap (Functor.whiskerRight α.rightOp (ModuleCat.lcompFunctor K K K)) g) x =
      G.continuousDualEquiv hG g (limMap α x) := by
  obtain ⟨n, φ, rfl⟩ := TauCeti.ModuleCat.colimit_exists_rep g
  have hn := ConcreteCategory.congr_hom
    (ι_colimMap (Functor.whiskerRight α.rightOp (ModuleCat.lcompFunctor K K K)) n) φ
  simp only [ConcreteCategory.comp_apply] at hn
  rw [hn, F.continuousDualEquiv_ι_apply, G.continuousDualEquiv_ι_apply]
  refine (ModuleCat.lcompObjEquiv_map_apply K K K (α.app (op n)) φ _).trans ?_
  exact congrArg (ModuleCat.lcompObjEquiv K K K (G.obj (op n)) φ)
    (LinearMap.congr_fun (limπ_comp_limMap α n) x).symm

end

end TauCeti.ModuleTower

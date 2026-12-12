/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SingularSet
public import TauCeti.Topology.Homotopy.SerreFibration.Simplex
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import TauCeti.Geometry.Convex.ConvexSpace.HornCylinder
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The singular complex detects Serre fibrations

Two singular simplices agree on a simplicial horn exactly when their continuous maps
agree on the corresponding topological horn. First extend the given horn in the total
space, using that its singular complex is Kan. Restrict this extension to the topological
horn and lift the prescribed base simplex relative to that horn.

Conversely, using the retraction of a simplex and horn onto a cube and its bottom
face, one Kan lifting problem solves a homotopy lifting problem over a cube. Thus
a map is a Serre fibration precisely when its singular map is a Kan fibration.
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra SSet.modelCategoryQuillen Bundle
open scoped Simplicial

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {n : ℕ}

/-- Two singular simplices agree on a simplicial horn exactly when the corresponding
continuous maps agree on the topological horn. -/
theorem horn_ι_comp_eq_iff (i : Fin (n + 2))
    (f g : Δ[n + 1] ⟶ _root_.TopCat.toSSet.obj E) :
    Λ[n + 1, i].ι ≫ f = Λ[n + 1, i].ι ≫ g ↔
      ∀ x : StdSimplex.horn i, E.toSSetObjEquiv _ (SSet.yonedaEquiv f) x =
        E.toSSetObjEquiv _ (SSet.yonedaEquiv g) x := by
  constructor
  · rintro h ⟨x, hx⟩
    obtain ⟨j, hj, hx⟩ := StdSimplex.mem_horn_iff.mp hx
    obtain ⟨y, rfl⟩ := (StdSimplex.mem_range_map_succAbove_iff j x).mpr hx
    have he := congrArg (SSet.horn.ι i j hj ≫ ·) h
    rw [SSet.horn.ι_ι_assoc, SSet.horn.ι_ι_assoc] at he
    exact (toSSetObjEquiv_yonedaEquiv_δ_comp_apply f j y).symm.trans
      ((congrArg (fun z ↦ E.toSSetObjEquiv _ (SSet.yonedaEquiv z) y) he).trans
        (toSSetObjEquiv_yonedaEquiv_δ_comp_apply g j y))
  · intro h
    apply SSet.horn.hom_ext'
    intro j hj
    rw [SSet.horn.ι_ι_assoc, SSet.horn.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    apply (E.toSSetObjEquiv _).injective
    ext y
    rw [toSSetObjEquiv_yonedaEquiv_δ_comp_apply, toSSetObjEquiv_yonedaEquiv_δ_comp_apply]
    exact h ⟨y.map j.succAbove, StdSimplex.mem_horn_iff.mpr
      ⟨j, hj, StdSimplex.weights_map_succAbove_self _ _⟩⟩

/-- A Serre fibration gives a Kan fibration of singular simplicial sets. -/
theorem fibration_toSSet_map_of_mem_serreFibrations (hp : serreFibrations p) :
    Fibration (_root_.TopCat.toSSet.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B' j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling a
  have he := sq.w
  rw [hσ, Category.assoc, horn_ι_comp_eq_iff] at he
  let f := E.toSSetObjEquiv _ (SSet.yonedaEquiv σ)
  let g := B.toSSetObjEquiv _ (SSet.yonedaEquiv b)
  obtain ⟨F, hF, hF'⟩ := exists_lift_horn_of_mem_serreFibrations hp i
    (f.restrict (StdSimplex.horn i)) g (by
      intro x
      specialize he x
      rw [SSet.yonedaEquiv_comp, toSSetObjEquiv_toSSet_map_app] at he
      exact he)
  let l : Δ[n + 1] ⟶ _root_.TopCat.toSSet.obj E :=
    SSet.yonedaEquiv.symm ((E.toSSetObjEquiv _).symm F)
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [hσ, horn_ι_comp_eq_iff]
    intro x
    simpa [l] using hF' x
  · apply SSet.yonedaEquiv.injective
    apply (B.toSSetObjEquiv _).injective
    rw [SSet.yonedaEquiv_comp, toSSetObjEquiv_toSSet_map_app]
    ext x
    simpa [l, g] using hF x

open Convexity.StdSimplex in
/-- If the singular map is a Kan fibration then the original map is a Serre fibration.
The horn at zero in dimension `n + 1` suffices to lift homotopies on the `n`-cube. -/
theorem mem_serreFibrations_of_fibration_toSSet_map
    (hp : Fibration (_root_.TopCat.toSSet.map p)) : serreFibrations p := by
  rw [mem_serreFibrations_iff_cube]
  intro n f H h
  let r := cylinderRetraction n
  let a : Δ[n + 1] ⟶ _root_.TopCat.toSSet.obj E :=
    SSet.yonedaEquiv.symm ((E.toSSetObjEquiv _).symm
      ⟨fun x ↦ f (r x).2, by fun_prop⟩)
  let b : Δ[n + 1] ⟶ _root_.TopCat.toSSet.obj B :=
    SSet.yonedaEquiv.symm ((B.toSSetObjEquiv _).symm (H.comp r))
  have sq : CommSq (Λ[n + 1, 0].ι ≫ a) Λ[n + 1, 0].ι (_root_.TopCat.toSSet.map p) b := by
    constructor
    rw [Category.assoc, horn_ι_comp_eq_iff]
    intro x
    rw [SSet.yonedaEquiv_comp, toSSetObjEquiv_toSSet_map_app]
    simp only [a, b, Equiv.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [← h, ← cylinderRetraction_fst_of_mem_horn x.property]
  have := (SSet.modelCategoryQuillen.fibration_iff _).mp hp _
    (horn_ι_mem_J (n + 1) 0)
  let F := E.toSSetObjEquiv _ (SSet.yonedaEquiv sq.lift)
  refine ⟨F.comp (cylinderInclusion n), ?_, ?_⟩
  · funext z
    have he := congrArg (fun σ ↦ B.toSSetObjEquiv _ (SSet.yonedaEquiv σ)
      (cylinderInclusion n z)) sq.fac_right
    rw [SSet.yonedaEquiv_comp, toSSetObjEquiv_toSSet_map_app] at he
    simpa [F, b, r] using he
  · intro x
    have he := (horn_ι_comp_eq_iff _ _ _).mp sq.fac_left
      ⟨_, cylinderInclusion_zero_mem_horn x⟩
    simpa [F, a, r] using he

/-- Serre fibrations are exactly the maps detected as Kan fibrations by singular complexes. -/
theorem mem_serreFibrations_iff_fibration_toSSet_map :
    serreFibrations p ↔ Fibration (_root_.TopCat.toSSet.map p) :=
  ⟨fibration_toSSet_map_of_mem_serreFibrations, mem_serreFibrations_of_fibration_toSSet_map⟩

/-- The singular map of a locally trivial map is a Kan fibration. -/
theorem fibration_toSSet_map_of_exists_trivialization {F : Type*} [TopologicalSpace F]
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) :
    Fibration (_root_.TopCat.toSSet.map p) :=
  fibration_toSSet_map_of_mem_serreFibrations (mem_serreFibrations_of_exists_trivialization h)

end TauCeti.TopCat

namespace FiberBundle

variable {B : Type u} [TopologicalSpace B] (F : Type*) [TopologicalSpace F] (E : B → Type u)
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The projection of a fibre bundle induces a Kan fibration of singular complexes. -/
theorem fibration_toSSet_map_proj :
    Fibration (TopCat.toSSet.map
      (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩ :
        TopCat.of (TotalSpace F E) ⟶ TopCat.of B)) :=
  TauCeti.TopCat.fibration_toSSet_map_of_mem_serreFibrations
    (TauCeti.TopCat.mem_serreFibrations_proj F E)

end FiberBundle

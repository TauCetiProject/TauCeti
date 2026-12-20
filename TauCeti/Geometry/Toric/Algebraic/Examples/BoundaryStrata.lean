/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Boundary.Strata
public import TauCeti.Geometry.Toric.Algebraic.Fan.Hirzebruch
public import TauCeti.Geometry.Toric.Algebraic.Fan.Point
public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic

/-!
# Boundary strata of the point, square and projective plane fans
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra Scheme
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

universe u

/-! ### Examples: rank-zero torus, `ℙ¹ × ℙ¹`, and `ℙ²` -/

section Examples

/-- The toric boundary of the rank-zero torus `pointFan` is empty (`⊤`). -/
@[simp] theorem boundaryIdealSheaf_pointFan (R : Type) [CommRing R] :
    pointFan.boundaryIdealSheaf R = ⊤ :=
  by simp [Fan.boundaryIdealSheaf_def]

/-- For the rank-zero torus, `branchTuple (Fin 0)` is nonempty over any nontrivial ring. -/
theorem nonempty_branchTuple_zero_pointFan (R : Type) [CommRing R] [Nontrivial R] :
    Nonempty ((pointFan.boundarySNCData R).branchTuple (Fin 0)) :=
  (isRegular_pointFan.isSimplicial.nonempty_branchTuple_iff R (Fin 0)).mpr
    ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, by simp [mem_pointFan_cones]⟩

/-- For the rank-zero torus, `branchTuple J` is empty for every nonempty finite type `J`. -/
theorem isEmpty_branchTuple_pointFan (R : Type) [CommRing R] (J : Type) [Finite J] [Nonempty J] :
    IsEmpty ((pointFan.boundarySNCData R).branchTuple J) :=
  have : IsEmpty (pointFan.boundarySNCData R).ι := pointFan.rayCardEquiv.isEmpty
  (pointFan.boundarySNCData R).isEmpty_branchTuple_of_card_lt J
    (by simpa only [Nat.card_of_isEmpty] using (Nat.card_pos : 0 < Nat.card J))

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)

private def rayOfHullSingleton {Φ : Fan i} {σ : PointedCone ℝ V} {v : V}
    (hσ : σ ∈ Φ.cones) (hv : v ≠ 0) (h : σ = PointedCone.hull ℝ {v}) : Φ.Ray :=
  ⟨⟨σ, hσ⟩, (congrArg (fun C : PointedCone ℝ V ↦ Module.finrank ℝ (Submodule.span ℝ (C : Set V)))
    h).trans (PointedCone.finrank_span_coe_hull_singleton hv)⟩

/-- The ray of the square fan `Fan.hirzebruch b 0 hi` corresponding to index `j : Fin 4`. -/
noncomputable def hirzebruchZeroRay (b : Module.Basis (Fin 2) ℤ N) (j : Fin 4) :
    (Fan.hirzebruch b 0 hi).Ray :=
  have hmem : hirzebruchCone b 0 i {j} ∈ (Fan.hirzebruch b 0 hi).cones :=
    (Fan.mem_hirzebruch_cones b 0 hi).mpr
      ⟨{j}, by fin_cases j <;> simp [hirzebruchAdmissible_iff], rfl⟩
  rayOfHullSingleton (Φ := Fan.hirzebruch b 0 hi) hmem
    (v := i (hirzebruchGenerator b 0 j)) (by
      have hli := hi.linearIndependent_basis b
      fin_cases j <;> simpa [hirzebruchGenerator_zero, hirzebruchGenerator_one,
        hirzebruchGenerator_two, hirzebruchGenerator_three] using hli.ne_zero _)
    (by simp [hirzebruchCone_def])

@[simp] theorem hirzebruchZeroRay_toCone_val (b : Module.Basis (Fin 2) ℤ N) (j : Fin 4) :
    (hirzebruchZeroRay hi b j).toCone.val = hirzebruchCone b 0 i {j} := (rfl)

/-- On the square fan `ℙ¹ × ℙ¹` over any nontrivial ring (in particular `ZMod 2`), opposite
boundary rays (`0` and `3`) do not intersect. -/
theorem hirzebruch_zero_opposite_boundaryStratum_eq_top [Nontrivial R]
    (b : Module.Basis (Fin 2) ℤ N) :
    (Fan.hirzebruch b 0 hi).boundaryStratum R
        {hirzebruchZeroRay hi b 0, hirzebruchZeroRay hi b 3} = ⊤ := by
  rw [(Fan.hirzebruch b 0 hi).boundaryStratum_eq_top_iff R]; intro σ
  obtain ⟨S, hS, hσeq⟩ := (Fan.mem_hirzebruch_cones b 0 hi).mp σ.property
  have hli := hi.linearIndependent_basis b
  by_cases h0 : (0 : Fin 4) ∈ S
  · exact ⟨hirzebruchZeroRay hi b 3, by simp, fun hle ↦
      ((hirzebruchAdmissible_iff.mp hS).2).elim (fun h ↦ h h0) (fun h ↦ h
        (((hirzebruchCone_le_iff b 0 hli (S := {3}) hS).mp
          (hσeq.symm ▸ Subtype.coe_le_coe.mpr hle)) (by simp)))⟩
  · exact ⟨hirzebruchZeroRay hi b 0, by simp, fun hle ↦ h0
      (((hirzebruchCone_le_iff b 0 hli (S := {0}) hS).mp
        (hσeq.symm ▸ Subtype.coe_le_coe.mpr hle)) (by simp))⟩

/-- On the square fan `ℙ¹ × ℙ¹` over any domain (in particular `ZMod 2`), adjacent boundary rays
(`0` and `1`) intersect in a nonempty integral closed subscheme smooth of relative dimension `0`. -/
theorem hirzebruch_zero_adjacent_nonempty_integral_smooth [IsDomain R]
    (b : Module.Basis (Fin 2) ℤ N) :
    let Φ := Fan.hirzebruch b 0 hi
    let J : Finset Φ.Ray := {hirzebruchZeroRay hi b 0, hirzebruchZeroRay hi b 1}
    Nonempty (Φ.boundaryStratum R J).subscheme ∧ IsIntegral (Φ.boundaryStratum R J).subscheme ∧
      SmoothOfRelativeDimension 0
        ((Φ.boundaryStratum R J).subschemeι ≫ Φ.finiteFanSchemeToSpec R) := by
  intro Φ J
  have hsup : (⨆ ρ ∈ J, ρ.toCone.val) = hirzebruchCone b 0 i {0, 1} := by
    rw [← Finset.sup_eq_iSup, Finset.sup_insert, Finset.sup_singleton]
    simp only [hirzebruchZeroRay_toCone_val, hirzebruchCone_def, Set.image_pair,
      Set.image_singleton]
    exact (Submodule.span_union _ _).symm
  have hmem : (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones :=
    hsup ▸ (Fan.mem_hirzebruch_cones b 0 hi).mpr ⟨{0, 1}, by simp [hirzebruchAdmissible_iff], rfl⟩
  have hcard : J.card = 2 := Finset.card_pair fun heq ↦ by
    have hsub := (hirzebruchCone_le_iff b 0 (hi.linearIndependent_basis b) (S := {0}) (T := {1})
      (by simp [hirzebruchAdmissible_iff])).mp (congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) heq).le
    exact absurd (hsub (Set.mem_singleton 0)) (by decide)
  have hreg := Fan.isRegular_hirzebruch b 0 hi
  have hsm := hreg.smoothOfRelativeDimension_boundaryStratum R J
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, hcard, Nat.sub_self] at hsm
  exact ⟨(hreg.isSimplicial.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones R J).mpr hmem,
    Φ.isIntegral_boundaryStratum_subscheme R
      ((hreg.isSimplicial.exists_cone_forall_le_iff_iSup_mem_cones _).mpr hmem), hsm⟩

/-- The projective plane boundary has no ordered triples of distinct intersecting branches. -/
theorem isEmpty_branchTuple_three_projectiveSpace (b : Module.Basis (Fin 2) ℤ N) :
    IsEmpty (((Fan.projectiveSpace b hi).boundarySNCData R).branchTuple (Fin 3)) :=
  (Fan.isRegular_projectiveSpace b hi).isSimplicial.isEmpty_branchTuple_of_finrank_lt R (Fin 3)
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Nat.card_fin]; decide)

/-- Two coordinate lines in the projective plane give an ordered pair of branches. -/
theorem nonempty_branchTuple_two_projectiveSpace [Nontrivial R] (b : Module.Basis (Fin 2) ℤ N) :
    Nonempty (((Fan.projectiveSpace b hi).boundarySNCData R).branchTuple (Fin 2)) := by
  let Φ := Fan.projectiveSpace b hi; have hreg := Fan.isRegular_projectiveSpace b hi
  have hne (j : Fin 2) : ({some j} : Set (Option (Fin 2))) ≠ Set.univ := fun he ↦ by
    simpa using Set.eq_univ_iff_forall.mp he none
  let hray (j : Fin 2) : Φ.Ray := rayOfHullSingleton (Φ := Φ)
    (σ := projectiveSpaceCone b i {some j})
    ((Fan.mem_projectiveSpace_cones b hi).mpr ⟨{some j}, hne j, rfl⟩)
    (v := i (projectiveSpaceGenerator b (some j))) (by
      rw [projectiveSpaceGenerator_some]; exact (hi.linearIndependent_basis b).ne_zero j)
    (by simp [projectiveSpaceCone_def])
  apply (hreg.isSimplicial.nonempty_branchTuple_iff R (Fin 2)).mpr
  let c : Fin 2 ↪ Φ.Ray := ⟨hray, fun j₁ j₂ h ↦ Option.some.inj <| Set.mem_singleton_iff.mp <|
    (projectiveSpaceCone_le_iff b (hi.linearIndependent_basis b) (hne j₁)).mp
      (show (hray j₁).toCone.val ≤ (hray j₂).toCone.val from
        (congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) h).le) (Set.mem_singleton _)⟩
  refine ⟨c, ?_⟩
  have hsup : (⨆ j : Fin 2, (c j).toCone.val) = projectiveSpaceCone b i {none}ᶜ := by
    have hset : ({none}ᶜ : Set (Option (Fin 2))) = {some 0, some 1} := by
      ext x; cases x with | none => simp | some j => fin_cases j <;> simp
    have htwo : (⨆ j : Fin 2, (c j).toCone.val) = (c 0).toCone.val ⊔ (c 1).toCone.val :=
      le_antisymm (iSup_le fun j ↦ by fin_cases j <;> simp)
        (sup_le (le_iSup (fun j : Fin 2 ↦ (c j).toCone.val) 0)
          (le_iSup (fun j : Fin 2 ↦ (c j).toCone.val) 1))
    rw [hset, htwo]
    simp only [c, hray, rayOfHullSingleton, projectiveSpaceCone_def, Set.image_pair,
      Set.image_singleton]
    exact (Submodule.span_union _ _).symm
  exact hsup ▸ (Fan.mem_projectiveSpace_cones b hi).mpr
    ⟨{none}ᶜ, fun h ↦ by simpa using Set.eq_univ_iff_forall.mp h none, rfl⟩

end Examples

end TauCeti.Toric

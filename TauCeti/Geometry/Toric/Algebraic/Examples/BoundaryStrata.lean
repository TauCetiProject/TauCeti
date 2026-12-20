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

/-- On the square fan `ℙ¹ × ℙ¹` over any ring (in particular `ZMod 2`), opposite
boundary rays (`0` and `3`) do not intersect. -/
theorem hirzebruch_zero_opposite_boundaryStratum_eq_top
    (b : Module.Basis (Fin 2) ℤ N) :
    (Fan.hirzebruch b 0 hi).boundaryStratum R
        {hirzebruchZeroRay hi b 0, hirzebruchZeroRay hi b 3} = ⊤ := by
  by_contra h
  obtain ⟨σ, hσ⟩ := (Fan.hirzebruch b 0 hi).exists_cone_of_boundaryStratum_ne_top R h
  suffices ∃ ρ ∈ ({hirzebruchZeroRay hi b 0, hirzebruchZeroRay hi b 3} :
      Finset (Fan.hirzebruch b 0 hi).Ray), ¬ ρ.toCone ≤ σ from
    this.elim fun ρ hρ ↦ hρ.2 (hσ ρ hρ.1)
  obtain ⟨S, hS, hσeq⟩ := (Fan.mem_hirzebruch_cones b 0 hi).mp σ.property
  have hli := hi.linearIndependent_basis b
  by_cases h0 : (0 : Fin 4) ∈ S
  · exact ⟨hirzebruchZeroRay hi b 3, by simp, fun hle ↦
      ((hirzebruchAdmissible_iff.mp hS).2).elim (fun h ↦ h h0) (fun h ↦ h
        (((hirzebruchCone_le_iff b 0 hli (S := {3}) hS).mp
          (by rw [hσeq, ← hirzebruchZeroRay_toCone_val hi]; exact hle)) (by simp)))⟩
  · exact ⟨hirzebruchZeroRay hi b 0, by simp, fun hle ↦ h0
      (((hirzebruchCone_le_iff b 0 hli (S := {0}) hS).mp
        (by rw [hσeq, ← hirzebruchZeroRay_toCone_val hi]; exact hle)) (by simp))⟩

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
      (by simp [hirzebruchAdmissible_iff])).mp (by
        have h := congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) heq
        rw [hirzebruchZeroRay_toCone_val, hirzebruchZeroRay_toCone_val] at h
        exact h.le)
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
  let hray (j : Fin 2) : Φ.Ray := Fan.Ray.ofHullSingleton (Φ := Φ)
    (σ := projectiveSpaceCone b i {some j})
    ((Fan.mem_projectiveSpace_cones b hi).mpr ⟨{some j}, hne j, rfl⟩)
    (v := i (projectiveSpaceGenerator b (some j))) (by
      rw [projectiveSpaceGenerator_some]; exact (hi.linearIndependent_basis b).ne_zero j)
    (by simp [projectiveSpaceCone_def])
  have hray_eq (j : Fin 2) : (hray j).toCone.val = projectiveSpaceCone b i {some j} :=
    Fan.Ray.toCone_ofHullSingleton _ _ _
  apply (hreg.isSimplicial.nonempty_branchTuple_iff R (Fin 2)).mpr
  let c : Fin 2 ↪ Φ.Ray := ⟨hray, fun j₁ j₂ h ↦ Option.some.inj <| Set.mem_singleton_iff.mp <|
    (projectiveSpaceCone_le_iff b (hi.linearIndependent_basis b) (hne j₁)).mp
      (((hray_eq j₁).symm.trans ((congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) h).trans
        (hray_eq j₂))).le) (Set.mem_singleton _)⟩
  refine ⟨c, ?_⟩
  have hsup : (⨆ j : Fin 2, (c j).toCone.val) = projectiveSpaceCone b i {none}ᶜ := by
    rw [projectiveSpaceCone_compl_none, PointedCone.hull, Submodule.span_range_eq_iSup]
    apply iSup_congr
    intro j
    change (hray j).toCone.val = _
    rw [hray_eq, projectiveSpaceCone_def, Set.image_singleton, projectiveSpaceGenerator_some]
    rw [Set.image_singleton]
  exact hsup ▸ (Fan.mem_projectiveSpace_cones b hi).mpr
    ⟨{none}ᶜ, fun h ↦ by simpa using Set.eq_univ_iff_forall.mp h none, rfl⟩

end Examples

end TauCeti.Toric

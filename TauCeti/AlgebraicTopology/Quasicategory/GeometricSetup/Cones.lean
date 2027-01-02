/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg

/-!
# Cones in the wide subcategory of a geometric setup

Over a nonempty diagram the inclusion on cones is full. Indeed a morphism between
admissible cones is itself admissible by right cancellation against any one leg.
Consequently the wide inclusion reflects all limits of nonempty diagrams.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {C X K : SSet.{u}} {E : Set (C _⦋1⦌)}

namespace IsGeometricSetup

variable [Quasicategory C] (hE : IsGeometricSetup C E)
  {p : K ⟶ (wideSubcategory C E : SSet)}

include hE

open join in
private lemma coneRange [K.Nonempty] (f : X ⟶ slice (p ≫ (wideSubcategory C E).ι))
    (h : ∀ (x : X _⦋0⦌) (k : K _⦋0⦌), (slice.leg (f.app _ x) k).edge ∈ E) :
    Subcomplex.range (slice.homEquiv f).val ≤ wideSubcategory C E := by
  apply (range_le_wideSubcategory_iff _).2
  intro y
  obtain ⟨y, rfl⟩ := yonedaEquiv.surjective y
  rw [← yonedaEquiv_comp]
  have hm : yonedaEquiv (y ≫ π X K) 0 ≤ yonedaEquiv (y ≫ π X K) 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le _)
  have hconst (i : Fin 2) (h₀ : yonedaEquiv (y ≫ π X K) 0 = i)
      (h₁ : yonedaEquiv (y ≫ π X K) 1 = i) : y ≫ π X K = const (stdSimplex.const 1 i _) :=
    stdSimplex.eq_const_of_forall_yonedaEquiv_apply (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  by_cases h₁ : yonedaEquiv (y ≫ π X K) 1 = 0
  · obtain ⟨a, rfl⟩ := exists_comp_inl_eq_iff.2 (hconst 0 (Fin.le_zero_iff.1 (hm.trans h₁.le)) h₁)
    rw [Category.assoc, ← slice.comp_π, ← Category.assoc, yonedaEquiv_comp]
    obtain ⟨k⟩ := (inferInstance : K.Nonempty)
    let e := (Edge.mk' (yonedaEquiv a)).map f
    have t := slice.legCompStruct e k
    exact hE.mem_of_postcomp t (h _ _) (h _ _)
  replace h₁ := Fin.eq_one_of_ne_zero _ h₁
  by_cases h₀ : yonedaEquiv (y ≫ π X K) 0 = 0
  · obtain ⟨x, k, rfl⟩ := exists_eq_map_const y h₀ h₁
    have hx := h x k
    rw [slice.leg_edge, slice.objEquiv_app_coe, ← join.map_comp_assoc, Category.id_comp,
      Category.comp_id, yonedaEquiv_symm_zero, yonedaEquiv_symm_zero] at hx
    rwa [Category.assoc]
  · obtain ⟨a, rfl⟩ := exists_comp_inr_eq_iff.2 (hconst 1 (Fin.eq_one_of_ne_zero _ h₀) h₁)
    rw [Category.assoc, (slice.homEquiv f).property, ← Category.assoc, yonedaEquiv_comp]
    exact (hE.mem_wideSubcategory_one_iff _).mp (yonedaEquiv (a ≫ p)).property

/-- A family of ambient cones over a nonempty admissible diagram lifts to the wide
subcategory as soon as all its vertices have admissible legs. -/
lemma exists_lift_cones [K.Nonempty] (f : X ⟶ slice (p ≫ (wideSubcategory C E).ι))
    (h : ∀ (x : X _⦋0⦌) (k : K _⦋0⦌), (slice.leg (f.app _ x) k).edge ∈ E) :
    ∃ g : X ⟶ slice p, g ≫ slice.map (𝟙 K) (wideSubcategory C E).ι (Category.id_comp _) = f := by
  let F := Subcomplex.lift (slice.homEquiv f).val (hE.coneRange f h)
  have hb : join.inr X K ≫ F = p := by
    apply (cancel_mono (wideSubcategory C E).ι).mp
    rw [Category.assoc, Subcomplex.lift_ι, (slice.homEquiv f).property]
  refine ⟨slice.homEquiv.symm ⟨F, hb⟩, slice.homEquiv.injective (Subtype.ext ?_)⟩
  rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply]
  simp [F]

omit hE [Quasicategory C] in
private lemma leg_map_mem (x : (slice p) _⦋0⦌) (k : K _⦋0⦌) :
    (slice.leg ((slice.map (𝟙 K) (wideSubcategory C E).ι (Category.id_comp _)).app _ x)
      k).edge ∈ E := by
  rw [slice.leg_edge, slice.objEquiv_map_app_coe, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, yonedaEquiv_comp]
  apply (le_wideSubcategory_iff _).mp le_rfl
  exact Subtype.property _

/-- An ambient limit over a nonempty shape which lies in the wide subcategory
is a limit there. -/
theorem isLimit_of_map [K.Nonempty] (c : (slice p) _⦋0⦌)
    (hc : slice.IsLimit (p ≫ (wideSubcategory C E).ι)
      ((slice.map (𝟙 K) (wideSubcategory C E).ι (Category.id_comp _)).app _ c)) :
    slice.IsLimit p c := by
  let i := slice.map (p := p) (𝟙 K) (wideSubcategory C E).ι (Category.id_comp _)
  rw [slice.isLimit_iff, isTerminalVertex_iff_last_vertex] at hc ⊢
  intro n σ₀ hσ₀
  obtain ⟨σ, hσ⟩ := hc (σ₀ ≫ i) (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hσ₀])
  have h (x : Δ[n + 1] _⦋0⦌) (k : K _⦋0⦌) : (slice.leg (σ.app _ x) k).edge ∈ E := by
    have hx : x ∈ ∂Δ[n + 1].obj (op ⦋0⦌) := boundary_obj_eq_univ 0 (n + 1) ▸ Set.mem_univ x
    have he : i.app _ (σ₀.app _ ⟨x, hx⟩) = σ.app _ x :=
      ConcreteCategory.congr_hom (congr_app hσ _) ⟨x, hx⟩
    rw [← he]
    exact leg_map_mem _ _
  obtain ⟨g, hg⟩ := hE.exists_lift_cones σ h
  exact ⟨g, (cancel_mono i).mp (by rw [Category.assoc, hg, hσ])⟩

end IsGeometricSetup

end SSet

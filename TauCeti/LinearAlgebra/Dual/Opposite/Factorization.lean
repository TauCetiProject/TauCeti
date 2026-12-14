/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Order.Preorder.Finite

/-!
# Detecting factorizations with the opposite dual

For maps from a finite module to projective modules, inclusion of the ranges of the dual
maps detects factorization. Only finitely many coordinates in a free module are needed,
even for infinitely generated projective targets. If the dual of the source is uniserial,
one member of a nonempty finite family of maps suffices to generate all the others.
-/

public section

namespace LinearMap

/-- A map from a finite module to a projective module factors through another map if and
only if every scalar component does. To see sufficiency, embed the projective as a summand
of a free module and retain the coordinates used by the images of a finite generating set. -/
theorem range_lcomp_le_range_lcomp_iff
    {R T P Q : Type*} [Semiring R] [AddCommMonoid T] [Module R T] [Module.Finite R T]
    [AddCommMonoid P] [Module R P] [Module.Projective R P] [AddCommMonoid Q] [Module R Q]
    (f : T →ₗ[R] P) (g : T →ₗ[R] Q) :
    range (f.lcomp Rᵐᵒᵖ R) ≤ range (g.lcomp Rᵐᵒᵖ R) ↔
      ∃ a : Q →ₗ[R] P, a ∘ₗ g = f := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨n, t, ht⟩ := Module.Finite.exists_fin (R := R) (M := T)
    obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R P)
    have lift (y : P) : ∃ ψ : Module.Dual R Q, ψ ∘ₗ g = (Finsupp.lapply y ∘ₗ s) ∘ₗ f :=
      h ⟨Finsupp.lapply y ∘ₗ s, lcomp_apply' ..⟩
    choose ψ hψ using lift
    let S := Finset.univ.biUnion fun k ↦ (s (f (t k))).support
    have reconstruct (x : P) (hx : (s x).support ⊆ S) : ∑ y ∈ S, s x y • y = x := by
      calc
        ∑ y ∈ S, s x y • y = Finsupp.linearCombination R (_root_.id : P → P) (s x) := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hx _ (by simp)]
          simp
        _ = x := by simpa using LinearMap.congr_fun hs x
    refine ⟨∑ y ∈ S, (ψ y).smulRight y, LinearMap.ext_on_range ht fun k ↦ ?_⟩
    have hsub : (s (f (t k))).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun l ↦ (s (f (t l))).support) (Finset.mem_univ k)
    rw [LinearMap.comp_apply, LinearMap.sum_apply]
    calc
      ∑ y ∈ S, (ψ y).smulRight y (g (t k)) = ∑ y ∈ S, s (f (t k)) y • y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcoord : ψ y (g (t k)) = s (f (t k)) y := by
          simpa using LinearMap.congr_fun (hψ y) (t k)
        rw [LinearMap.smulRight_apply, hcoord]
      _ = f (t k) := reconstruct _ hsub
  · rintro ⟨a, rfl⟩ _ ⟨φ, rfl⟩
    exact ⟨φ ∘ₗ a, by simp only [lcomp_apply', LinearMap.comp_assoc]⟩

/-- If a component of a map to a product generates all components by postcomposition,
its projection admits a section carrying that component back to the given map. -/
theorem exists_proj_comp_eq_id_of_forall_factor {A : Type*} [Semiring A]
    {ι : Type*} {P : ι → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module A (P i)]
    {T : Type*} [AddCommMonoid T] [Module A T] (f : T →ₗ[A] ∀ i, P i) (j : ι)
    (h : ∀ i, ∃ a : P j →ₗ[A] P i, a ∘ₗ (proj j ∘ₗ f) = proj i ∘ₗ f) :
    ∃ s : P j →ₗ[A] ∀ i, P i, proj j ∘ₗ s = LinearMap.id ∧ s ∘ₗ (proj j ∘ₗ f) = f := by
  classical
  choose a ha using h
  refine ⟨LinearMap.pi (Function.update a j LinearMap.id), ?_, ?_⟩
  · rw [proj_pi, Function.update_self]
  · ext x i
    simp only [comp_apply, pi_apply, proj_apply]
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self, id_apply]
    · rw [Function.update_of_ne hij]
      simpa only [comp_apply, proj_apply] using LinearMap.congr_fun (ha i) x

end LinearMap

namespace TauCeti

/-- If the opposite dual of a finite module is uniserial, every nonempty finite family of
maps from that module to projectives has a member through which all the maps factor. -/
theorem exists_factor_through_of_total_opDual {R T : Type*} [Semiring R] [AddCommMonoid T]
    [Module R T] [Module.Finite R T]
    [h : Std.Total (α := Submodule Rᵐᵒᵖ (Module.Dual R T)) (· ≤ ·)]
    {ι : Type*} [Finite ι] [Nonempty ι] {P : ι → Type*} [∀ i, AddCommMonoid (P i)]
    [∀ i, Module R (P i)] [∀ i, Module.Projective R (P i)] (f : ∀ i, T →ₗ[R] P i) :
    ∃ j, ∀ i, ∃ a : P j →ₗ[R] P i, a ∘ₗ f j = f i := by
  let dualMap (i : ι) := (f i).lcomp Rᵐᵒᵖ R
  obtain ⟨j, hj⟩ := Set.Finite.exists_maximalFor (fun i ↦ LinearMap.range (dualMap i))
    Set.univ Set.finite_univ Set.univ_nonempty
  refine ⟨j, fun i ↦ ?_⟩
  have hi : LinearMap.range (dualMap i) ≤ LinearMap.range (dualMap j) :=
    (h.total _ _).elim _root_.id (hj.2 (Set.mem_univ i))
  exact ((f i).range_lcomp_le_range_lcomp_iff (f j)).mp hi

end TauCeti

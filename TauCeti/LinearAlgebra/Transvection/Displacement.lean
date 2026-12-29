/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Displacements of facet monodromies

For a primitive integral conormal, the tangent lattice of the facet is its kernel.
A chart change fixing this lattice pointwise and preserving the conormal is determined
by the displacement of any lift of one. For transports indexed by ordered pairs of
vertices the loop composition law becomes an additive cocycle law in the tangent lattice.

The argument works for a split linear form over any ring.
-/

public section

namespace LinearMap

open Module

/-- A lift of one recovers the displacement, even when it is not tangent. -/
theorem transvection_injective {R V : Type*} [Semiring R] [AddCancelCommMonoid V]
    [Module R V] {f : Dual R V} (hf : Function.Surjective f) :
    Function.Injective (transvection f) := by
  obtain ⟨u, hu⟩ := hf 1
  intro a b h
  simpa [transvection.apply, hu] using DFunLike.congr_fun h u

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
  {f : Dual R V}

/-- Fixing the tangent lattice pointwise and preserving the conormal characterize
transvections with a unique tangent displacement. -/
theorem existsUnique_transvection_iff (hf : Function.Surjective f) (T : V →ₗ[R] V) :
    (∃! a : ker f, T = transvection f a.val) ↔
      (∀ x, f x = 0 → T x = x) ∧ f.comp T = f := by
  constructor
  · rintro ⟨a, rfl, -⟩
    have ha : f a.val = 0 := a.property
    constructor
    · intro x hx
      simp [transvection.apply, hx]
    · ext x
      simp [transvection.apply, ha]
  · rintro ⟨hfix, hpres⟩
    obtain ⟨u, hu⟩ := hf 1
    have ht : T u - u ∈ ker f := by
      rw [mem_ker, map_sub, ← comp_apply, hpres, sub_self]
    have he : T = transvection f (T u - u) := by
      ext x
      have h := hfix (x - f x • u) (by simp [hu])
      rw [map_sub, map_smul, sub_eq_iff_eq_add] at h
      rw [h, transvection.apply, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
    exact ⟨⟨_, ht⟩, he, fun _ hb => Subtype.ext (transvection_injective hf (hb.symm.trans he))⟩

/-- A family of facet transports is a system of transvections satisfying path composition
exactly when it comes from a unique additive family of tangent displacements. -/
theorem existsUnique_transvection_cocycle_iff {ι : Type*} (hf : Function.Surjective f)
    (T : ι → ι → V →ₗ[R] V) :
    (∃! a : ι → ι → ker f, (∀ i j, T i j = transvection f (a i j).val) ∧
      ∀ i j k, a i k = a i j + a j k) ↔
    (∀ i j, (∀ x, f x = 0 → T i j x = x) ∧ f.comp (T i j) = f) ∧
      ∀ i j k, T i k = (T j k).comp (T i j) := by
  constructor
  · rintro ⟨a, ⟨ha, hadd⟩, -⟩
    constructor
    · intro i j
      exact (existsUnique_transvection_iff hf _).mp
        ⟨a i j, ha i j, fun _ hb =>
          Subtype.ext (transvection_injective hf (hb.symm.trans (ha i j)))⟩
    · intro i j k
      rw [ha, ha, ha, transvection.comp_of_left_eq (a i j).property, hadd, add_comm]
      rfl
  · rintro ⟨ht, hcomp⟩
    choose a ha using fun i j => ((existsUnique_transvection_iff hf _).mpr (ht i j)).exists
    refine ⟨a, ⟨ha, ?_⟩, ?_⟩
    · intro i j k
      apply Subtype.ext
      apply transvection_injective hf
      rw [← ha, hcomp i j k, ha, ha, transvection.comp_of_left_eq (a i j).property, add_comm]
      rfl
    · rintro b ⟨hb, -⟩
      funext i j
      exact Subtype.ext (transvection_injective hf ((hb i j).symm.trans (ha i j)))

end LinearMap

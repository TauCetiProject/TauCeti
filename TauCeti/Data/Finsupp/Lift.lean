/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.MapRange
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Lifting a finitely supported family with prescribed sum

Suppose each coefficient lies in a given additive submonoid. If one contains the kernel,
a lift of the family can be corrected at that index to have any compatible sum.
For rational lifts of local invariants modulo integers, this permits a correction at a finite
place without changing the slopes at infinity.
-/

public section

namespace Finsupp

variable {ι A B : Type*}

/-- If one allowed submonoid contains the kernel, the only extra condition for a prescribed
sum is that it maps to the sum of the given coefficients. -/
theorem exists_mapRange_eq_and_sum_eq_iff [AddCommGroup A] [AddCommMonoid B]
    {C : Type*} [SetLike C A] [AddSubmonoidClass C A]
    (y : ι →₀ B) (f : A →+ B) (S : ι → C)
    (j : ι) (hj : (f.ker : Set A) ⊆ (S j : Set A)) (a : A) :
    (∃ x : ι →₀ A, (∀ i, x i ∈ S i) ∧ mapRange f f.map_zero x = y ∧
      x.sum (fun _ b ↦ b) = a) ↔
      (∀ i, y i ∈ f '' (S i : Set A)) ∧ y.sum (fun _ b ↦ b) = f a := by
  have total (x : ι →₀ A) :
      (mapRange f f.map_zero x).sum (fun _ b ↦ b) = f (x.sum fun _ b ↦ b) := by
    rw [sum_mapRange_index (fun _ ↦ rfl), map_finsuppSum]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨fun i ↦ ⟨x i, hx i, rfl⟩, total x⟩
  · rintro ⟨hy, ha⟩
    obtain ⟨x, hx, rfl⟩ :=
      (y.exists_mapRange_eq_iff f f.map_zero (fun i ↦ S i) (fun i ↦ zero_mem (S i))).mpr hy
    let d := a - x.sum (fun _ b ↦ b)
    have hd : d ∈ f.ker := (f.sub_mem_ker_iff).mpr (ha.symm.trans (total x))
    refine ⟨x + single j d, fun i ↦ add_mem (hx i) ?_, ?_, ?_⟩
    · classical
      let T : ι → AddSubmonoid A := fun k ↦ AddSubmonoid.ofClass (S k)
      -- Bundling a constraint as a submonoid leaves its carrier unchanged.
      have mem_T (k : ι) (b : A) : b ∈ T k ↔ b ∈ S k := Iff.rfl
      have hpi := (AddSubmonoid.single_mem_pi (I := Set.univ) (S := T) j d).mpr
        (fun _ ↦ (mem_T j d).mpr (hj hd))
      rw [Finsupp.coe_single]
      exact (mem_T i _).mp ((AddSubmonoid.mem_pi Set.univ).mp hpi i (Set.mem_univ i))
    · rw [mapRange_add f.map_add, mapRange_single, AddMonoidHom.mem_ker.mp hd,
        single_zero, add_zero]
    · rw [sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), sum_single_index rfl]
      exact add_sub_cancel _ _

end Finsupp

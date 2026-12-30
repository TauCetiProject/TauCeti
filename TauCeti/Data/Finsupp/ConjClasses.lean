/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.Algebra.Group.Conj

/-!
# Pushing a finitely supported function forward to the conjugacy classes of a group

For a finitely supported function `f` on a group `G`, the value of the push-forward of `f` along
`G → ConjClasses G` at the class of `g` is the sum of `f` over that class. When the centralizer of
`g` has finite index, `Finsupp.sum_out_conj_eq_mapDomain_mk` writes this as a sum over the cosets
of the centralizer.
-/

public section

namespace Finsupp

/-- The sum of `f` over the conjugacy class of `g` is the sum of its values at the conjugates of `g`
by representatives of the cosets of the centralizer of `g`. -/
theorem sum_out_conj_eq_mapDomain_mk {G M : Type*} [Group G] [AddCommMonoid M] {g : G}
    {H : Subgroup G} [Fintype (G ⧸ H)] (hH : H = Subgroup.centralizer {g}) (f : G →₀ M) :
    ∑ q : G ⧸ H, f (q.out * g * q.out⁻¹) =
      mapDomain ConjClasses.mk f (ConjClasses.mk g) := by
  classical
  have hbij := ConjClasses.bijOn_out_conj hH
  induction f using induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [Finset.sum_add_distrib, mapDomain_add, h₁, h₂]
  | single x a =>
    rw [mapDomain_single]
    by_cases hx : ConjClasses.mk x = ConjClasses.mk g
    · obtain ⟨q, -, rfl⟩ := hbij.surjOn (ConjClasses.mem_carrier_iff_mk_eq.2 hx)
      rw [hx, single_eq_same, Finset.sum_eq_single q
        (fun q' _ hq ↦ single_eq_of_ne fun h ↦
          hq (hbij.injOn (Set.mem_univ _) (Set.mem_univ _) h)) (by simp)]
      exact single_eq_same
    · rw [single_eq_of_ne (Ne.symm hx)]
      refine Finset.sum_eq_zero fun q _ ↦ single_eq_of_ne ?_
      rintro rfl
      exact hx (ConjClasses.mem_carrier_iff_mk_eq.1 (hbij.mapsTo (Set.mem_univ q)))

end Finsupp

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Order.WellFounded

/-!
# Triangular endomorphisms of a product of groups

Let `J` be a set with a ranking `ρ : J → W` in a well-founded relation, and let `F` be an additive
endomorphism of the product `∀ j, A j` of a family of groups, the functions with no condition on
the support. Suppose that
`F` is triangular with invertible diagonal: if `c` vanishes at all indices of rank smaller than that
of `j`, then `F c j = u j (c j)` for an automorphism `u j` of `A j`. Then `F` is bijective. The
equation `F c = b` is solved by recursion on the rank.

For functions of finite support the corresponding statement is
`Finsupp.bijective_of_isUnit_of_apply_lt_of_wellFoundedLT`. There each basis vector maps to a unit
multiple of the corresponding basis vector plus a combination of basis vectors of smaller rank.
Here each coordinate `F c j` is the image of `c j` under the automorphism `u j`, plus a function of
the coordinates of `c` of smaller rank.

## Main results

* `AddMonoidHom.bijective_of_forall_lt_eq_zero`: a triangular endomorphism of a product with
  invertible diagonal is bijective.
-/

public section

namespace AddMonoidHom

variable {J W : Type*} {A : J → Type*} [∀ j, AddGroup (A j)] [LT W] [WellFoundedLT W]

/-- **A triangular endomorphism of a product with invertible diagonal is bijective.** Let `ρ` be a
ranking of the indices in a well-founded relation `<`. If `F c j = u j (c j)` for an automorphism
`u j` whenever `c` vanishes at all indices of rank smaller than that of `j`, then `F` is
bijective. -/
theorem bijective_of_forall_lt_eq_zero (F : (∀ j, A j) →+ ∀ j, A j) (ρ : J → W)
    (u : ∀ j, A j ≃+ A j)
    (hF : ∀ c j, (∀ i, ρ i < ρ j → c i = 0) → F c j = u j (c j)) : Function.Bijective F := by
  classical
  have hwf : WellFounded fun i j : J ↦ ρ i < ρ j := InvImage.wf ρ wellFounded_lt
  refine ⟨(injective_iff_map_eq_zero F).2 fun c hc ↦ funext fun j ↦ ?_, fun b ↦ ?_⟩
  · induction j using hwf.induction with
    | _ j ih =>
      have := hF c j ih
      rw [hc, Pi.zero_apply] at this
      exact (map_eq_zero_iff _ (u j).injective).1 this.symm
  · -- The value at `j` is determined by the truncation of the solution to the smaller ranks.
    let c : ∀ j, A j := hwf.fix fun j c ↦
      (u j).symm (b j - F (fun i ↦ if h : ρ i < ρ j then c i h else 0) j)
    have hc (j : J) : u j (c j) = b j - F (fun i ↦ if ρ i < ρ j then c i else 0) j := by
      simp only [c]
      rw [hwf.fix_eq, AddEquiv.apply_symm_apply]
      simp only [dite_eq_ite]
    refine ⟨c, funext fun j ↦ ?_⟩
    have h := hF (c - fun i ↦ if ρ i < ρ j then c i else 0) j fun i hi ↦ by simp [hi]
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, ite_eq_right (hwf.irrefl.irrefl j), sub_zero, hc] at h
    exact sub_left_injective h

end AddMonoidHom

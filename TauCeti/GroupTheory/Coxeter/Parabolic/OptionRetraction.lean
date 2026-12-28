/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Killing an adjoined node with even edges

Let `cs : CoxeterSystem N W` be a Coxeter system on `Option B`, obtained by adjoining a node `none`
to a Coxeter matrix `M` on `B`: `N (some i) (some j) = M i j`. Suppose that every edge from the new
node is even or infinite, `Even (N none (some j))` (the exponent `0` encodes an infinite edge). Then
sending the generator at `none` to `1` and the generator at `some i` to the simple reflection `sᵢ`
of a Coxeter system `cs' : CoxeterSystem M W'` respects the relations of `N`, so it defines a
homomorphism `CoxeterSystem.optionRetraction : W →* W'`. It is a left inverse of the inclusion
`cs'.parabolicHom cs` of `W'` onto the standard parabolic subgroup of the nodes `some i`, and its
kernel is the normal closure of the generator at `none`. So `W` is the semidirect product of that
normal closure by `W'`.

## Main definitions

* `CoxeterSystem.optionRetraction`: the retraction killing the generator at `none`.

## Main results

* `CoxeterSystem.optionRetraction_parabolicHom`: it is a left inverse of the inclusion.
* `CoxeterSystem.ker_optionRetraction`: its kernel is the normal closure of the generator at
  `none`.
-/

public section

namespace CoxeterSystem

variable {B W W' : Type*} [Group W] [Group W'] {M : CoxeterMatrix B} {N : CoxeterMatrix (Option B)}
  (cs : CoxeterSystem N W) (cs' : CoxeterSystem M W') (hN : ∀ i j, M i j = N (some i) (some j))
  (heven : ∀ j, Even (N none (some j)))

include hN heven in
/-- Sending the generator at `none` to `1` and the generator at `some i` to `sᵢ` respects the
Coxeter relations of `N`, when every edge from `none` is even or infinite. -/
theorem isLiftable_optionElim : N.IsLiftable (fun i : Option B ↦ i.elim 1 cs'.simple) := by
  have hpow (j : B) : cs'.simple j ^ N none (some j) = 1 := by
    obtain ⟨k, hk⟩ := heven j
    rw [hk, ← two_mul, pow_mul, cs'.simple_sq, one_pow]
  rintro (_ | i) (_ | j)
  · simp
  · simpa using hpow j
  · simpa [N.symmetric] using hpow i
  · simp [← hN]

/-- **The retraction killing the adjoined node**: the homomorphism `W →* W'` sending the generator
at `none` to `1` and the generator at `some i` to `sᵢ`. It is a left inverse of the inclusion
`cs'.parabolicHom cs hN` (`CoxeterSystem.optionRetraction_parabolicHom`), and its kernel is the
normal closure of the generator at `none` (`CoxeterSystem.ker_optionRetraction`). -/
noncomputable def optionRetraction : W →* W' :=
  cs.lift ⟨_, isLiftable_optionElim cs' hN heven⟩

/-- The retraction sends the generator at `some i` to `sᵢ`. -/
@[simp]
theorem optionRetraction_simple_some (i : B) :
    cs.optionRetraction cs' hN heven (cs.simple (some i)) = cs'.simple i :=
  cs.lift_apply_simple (isLiftable_optionElim cs' hN heven) (some i)

/-- The retraction kills the generator at `none`. -/
@[simp]
theorem optionRetraction_simple_none : cs.optionRetraction cs' hN heven (cs.simple none) = 1 :=
  cs.lift_apply_simple (isLiftable_optionElim cs' hN heven) none

/-- **The retraction is a left inverse of the inclusion** of `W'` onto the standard parabolic
subgroup of the nodes `some i`. -/
@[simp]
theorem optionRetraction_parabolicHom (w : W') :
    cs.optionRetraction cs' hN heven (cs'.parabolicHom cs hN w) = w := by
  have h : (cs.optionRetraction cs' hN heven).comp (cs'.parabolicHom cs hN) = MonoidHom.id _ :=
    cs'.ext_simple fun i ↦ by simp [parabolicHom_simple]
  exact DFunLike.congr_fun h w

/-- **The kernel of the retraction is the normal closure of the generator at `none`.** Together
with `CoxeterSystem.optionRetraction_parabolicHom`, this exhibits `W` as the semidirect product of
that normal closure by `W'`. -/
theorem ker_optionRetraction :
    (cs.optionRetraction cs' hN heven).ker = Subgroup.normalClosure {cs.simple none} := by
  set K := Subgroup.normalClosure {cs.simple none}
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.normalClosure_le_normal (by simp))
  -- the quotient map by `K` factors through the retraction
  have h : ((QuotientGroup.mk' K).comp (cs'.parabolicHom cs hN)).comp
      (cs.optionRetraction cs' hN heven) = QuotientGroup.mk' K := by
    refine cs.ext_simple fun i ↦ ?_
    rcases i with _ | i
    · simp only [MonoidHom.comp_apply, optionRetraction_simple_none, map_one]
      exact ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)).symm
    · simp [parabolicHom_simple]
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← h]
  simp [MonoidHom.mem_ker.1 hg]

end CoxeterSystem

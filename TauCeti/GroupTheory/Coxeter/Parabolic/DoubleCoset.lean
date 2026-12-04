/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic

/-!
# Length-additive parabolic double-coset factorization

Every element of a Coxeter group factors as `x * d * y`, where `x` and `y` belong to prescribed
standard parabolic subgroups and `d` has no left descent in the first parabolic and no right
descent in the second. The three lengths add. Thus a reduced word for the original element can
be chosen as the concatenation of reduced words for these three factors. This permits parabolic
Hecke eigenvectors to absorb the outside factors without correction terms.

The proof uses the ordinary parabolic factorizations: first remove the right factor, then the
left factor. The remaining suffix retains right minimality because the lengths add.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every element has a length-additive parabolic double-coset factorization `w = x * d * y`.
The middle factor is minimal on the right for `K` and on the left for `J`, expressed by
minimality of `d⁻¹` on the right for `J`. Neither the Coxeter group nor its parabolics need be
finite. -/
theorem exists_length_additive_parabolic_double_factorization (J K : Set B) (w : W) :
    ∃ x d y : W, x ∈ cs.parabolic J ∧ y ∈ cs.parabolic K ∧
      cs.IsMinimalCosetRep J d⁻¹ ∧ cs.IsMinimalCosetRep K d ∧
      w = x * d * y ∧ cs.length w = cs.length x + cs.length d + cs.length y := by
  obtain ⟨⟨u, y⟩, ⟨hu, hy, hw⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul K w
  obtain ⟨⟨x, d⟩, ⟨hx, hd, hxd⟩, -⟩ := cs.existsUnique_mem_parabolic_mul J u
  dsimp only at hu hy hw hx hd hxd
  have hlen := cs.length_mul_of_forall_not_isLeftDescent hx hd
  have hmin : cs.IsMinimalCosetRep K d := by
    refine cs.isMinimalCosetRep_iff.mpr fun i hi hdesc => ?_
    have hshort := cs.isRightDescent_iff.mp hdesc
    have hlong := cs.not_isRightDescent_iff.mp (cs.isMinimalCosetRep_iff.mp hu i hi)
    have hle := cs.length_mul_le x (d * cs.simple i)
    rw [hxd, mul_assoc] at hlong
    omega
  refine ⟨x, d, y, hx, hy, ?_, hmin, by rw [hw, hxd], ?_⟩
  · exact cs.isMinimalCosetRep_iff.mpr fun i hi hdesc =>
      hd i hi (cs.isRightDescent_inv_iff.mp hdesc)
  · rw [hw, cs.length_mul_of_isMinimalCosetRep hu hy, hxd, hlen]

end CoxeterSystem

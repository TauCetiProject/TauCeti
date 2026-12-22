/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.Powerset
import TauCeti.Algebra.BigOperators.Finset.Involution
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod

/-!
# Complementary subset convolution in characteristic two

On a nonempty finite type, summing `f s * f tᶜ` over strict inclusions `s ⊂ t` cancels
every term except `f ∅ * f ∅`: the involution sends `(s, t)` to `(tᶜ, sᶜ)`. This is the subset
cancellation used in the determinant proof of the parity of spanning paths in a tournament.
The proof uses `Finset.sum_eq_sum_of_involution` to separate the unique contributing fixed point.

## References

* J. W. Moon, *Topics on Tournaments*, 1968, proof of Theorem 14, pp. 28–31.
-/

public section

namespace Finset

/-- Over a commutative semiring of characteristic two, the sum over strict inclusions of
`f s * f tᶜ` is `f ∅ * f ∅`, provided the ambient finite type is nonempty. -/
theorem sum_sum_ssubset_mul_compl {V R : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [CommSemiring R] [CharP R 2] (f : Finset V → R) :
    (∑ s : Finset V, ∑ t : Finset V with s ⊂ t, f s * f tᶜ) = f ∅ * f ∅ := by
  let F : Finset V × Finset V → R := fun p => if p.1 ⊂ p.2 then f p.1 * f p.2ᶜ else 0
  let G : Finset V × Finset V → R := fun p =>
    if p = (∅, univ) then f ∅ * f ∅ else 0
  have h := sum_eq_sum_of_involution (univ : Finset (Finset V × Finset V))
    (f := F) (g := G) (fun p => (p.2ᶜ, p.1ᶜ)) (by simp) (by simp) ?_ ?_
  · simpa [F, G, ← univ_product_univ, sum_product, sum_filter, Prod.ext_iff, ite_and] using h
  · intro p _ hp
    have hfst := congrArg Prod.fst hp
    by_cases hlt : p.1 ⊂ p.2
    · have htop : p.2 = univ := compl_le_self.mp (by simpa only [← hfst] using hlt.subset)
      have hbot : p.1 = ∅ := by simpa [htop] using hfst.symm
      have hp : p = (∅, univ) := Prod.ext hbot htop
      simp [F, G, hp]
    · have hne : p ≠ (∅, univ) := by
        rintro rfl
        exact hlt (by simp)
      simp [F, G, hlt, hne]
  · intro p _ _
    have hG : G (p.2ᶜ, p.1ᶜ) = G p := by
      simp only [G, Prod.mk.injEq, compl_eq_empty_iff, compl_eq_univ_iff]
      congr 1
      simp [Prod.ext_iff, and_comm]
    have hF : F (p.2ᶜ, p.1ᶜ) = F p := by
      simp only [F, compl_ssubset_compl, compl_compl]
      rw [mul_comm]
    rw [hF, hG]
    simp [CharTwo.add_self_eq_zero]

end Finset

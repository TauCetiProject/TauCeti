/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.FreeProduct.Reduced
public import TauCeti.Probability.FreeProbability.Topology

/-!
# Traciality of the reduced free product state

A normalised functional that makes a family of subalgebras free and restricts to a trace on each
of them is tracial on the closure of the algebra they generate
(`TauCeti.IsFreelyIndependent.apply_mul_comm_of_topologicalClosure_iSup_eq_top`). This file
applies this to the vacuum state of the reduced C⋆-free product. The intrinsic C⋆-algebraic form
is `PositiveLinearMap.apply_mul_comm_of_isFreelyIndependent`.

* `TauCeti.ReducedFreeProduct.state_mul_comm`: the vacuum state of the reduced C⋆-free product of
  tracial states is tracial.
* `TauCeti.ReducedFreeProduct.eq_zero_of_state_star_mul_self_eq_zero`: the vacuum state of the
  reduced C⋆-free product of tracial states is faithful, even when the factor states are not,
  because a tracial vector state is faithful on an operator algebra for which its vector is
  cyclic.

Faithfulness of the vacuum state for faithful, not necessarily tracial, factor states is Dykema's
theorem, which needs the reduced-word structure of the free product Hilbert space and is not
proved here.

## References

* K. J. Dykema, *Faithfulness of free product states*, J. Funct. Anal. 154 (1998), 323–329.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, Chapter 1.
* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 6.
-/

public section

namespace TauCeti
namespace ReducedFreeProduct

variable {I : Type*} [DecidableEq I] {A : I → Type*} [∀ i, CStarAlgebra (A i)]
  (φ : ∀ i, StarPositiveFunctional (A i)) (hφ : ∀ i, φ i 1 = 1)

/-- The vacuum state of the reduced C⋆-free product of tracial states is tracial. -/
theorem state_mul_comm (htr : ∀ i (a b : A i), φ i (a * b) = φ i (b * a)) (S T : algebra φ hφ) :
    state φ hφ (S * T) = state φ hφ (T * S) := by
  refine (isFreelyIndependent_factor φ hφ).apply_mul_comm_of_topologicalClosure_iSup_eq_top
    (state_one φ hφ) (continuous_state φ hφ) ?_
    (eq_top_iff.2 fun T _ => dense_iSup_range_factor φ hφ T) S T
  rintro i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_mul, ← map_mul]
  exact (state_factor φ hφ i (a * b)).trans ((htr i a b).trans (state_factor φ hφ i (b * a)).symm)

/-- The vacuum state of the reduced C⋆-free product of tracial states is faithful. The factor
states need not be faithful: the reduced product is built from their GNS representations. -/
theorem eq_zero_of_state_star_mul_self_eq_zero (htr : ∀ i (a b : A i), φ i (a * b) = φ i (b * a))
    {T : algebra φ hφ} (hT : state φ hφ (star T * T) = 0) : T = 0 := by
  have hvac (S : algebra φ hφ) : (S : HilbertSpace φ hφ →L[ℂ] HilbertSpace φ hφ) (vacuum φ hφ) = 0 ↔
      state φ hφ (star S * S) = 0 := by
    rw [state_star_mul_self]
    norm_cast
    simp
  -- `star T` annihilates the vacuum, since `state (T * star T) = state (star T * T) = 0`.
  have hstar : ((star T : algebra φ hφ) : HilbertSpace φ hφ →L[ℂ] HilbertSpace φ hφ)
      (vacuum φ hφ) = 0 := by
    rw [hvac, star_star, state_mul_comm φ hφ htr, hT]
  -- Hence `T` annihilates the dense orbit of the vacuum.
  have horbit (S : algebra φ hφ) : (T : HilbertSpace φ hφ →L[ℂ] HilbertSpace φ hφ)
      ((S : HilbertSpace φ hφ →L[ℂ] HilbertSpace φ hφ) (vacuum φ hφ)) = 0 := by
    have hTS : state φ hφ (star (T * S) * (T * S)) = 0 := by
      rw [state_mul_comm φ hφ htr, star_mul, ← mul_assoc, state_mul, hstar]
      simp
    simpa using (hvac (T * S)).2 hTS
  have hzero := (denseRange_algebra_vacuum φ hφ).equalizer
    (T : HilbertSpace φ hφ →L[ℂ] HilbertSpace φ hφ).continuous continuous_const (funext horbit)
  exact Subtype.ext (DFunLike.coe_injective hzero)

end ReducedFreeProduct
end TauCeti

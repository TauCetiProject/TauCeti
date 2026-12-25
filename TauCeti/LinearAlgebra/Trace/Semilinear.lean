/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Traces under semilinear equivalences

A linear equivalence preserves traces (`LinearMap.trace_conj'`). A semilinear equivalence
`j : M ≃ₛₗ[σ] M'` twists them by `σ`: if endomorphisms `T` of `M` and `T'` of `M'` are related by
`T' j = j T`, then `tr T' = σ (tr T)`. For a conjugate-linear equivalence of complex vector
spaces, such as charge conjugation of spinors, the traces are complex conjugate.

## Main results

* `LinearEquiv.trace_eq_map_trace`: `tr T' = σ (tr T)` when `T' j = j T`.
* `LinearMap.trace_comp_comp_of_involutive`: `tr (K ∘ f ∘ K) = σ (tr f)` for a `σ`-semilinear
  involution `K`.
-/

public section

namespace LinearEquiv

open Module

variable {R S M M' : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module S M'] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]

/-- Endomorphisms related by a semilinear equivalence `j`, `T' (j x) = j (T x)`, have traces
related by its twist: `tr T' = σ (tr T)`. Without a finite basis both traces vanish. -/
theorem trace_eq_map_trace (j : M ≃ₛₗ[σ] M') {T : M →ₗ[R] M} {T' : M' →ₗ[S] M'}
    (h : ∀ x, T' (j x) = j (T x)) :
    LinearMap.trace S M' T' = σ (LinearMap.trace R M T) := by
  classical
  by_cases hb : ∃ s : Finset M, Nonempty (Basis s R M)
  · obtain ⟨s, ⟨b⟩⟩ := hb
    rw [LinearMap.trace_eq_matrix_trace S (b.mapₛₗ j) T', LinearMap.trace_eq_matrix_trace R b T,
      Matrix.trace, Matrix.trace, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [LinearMap.toMatrix_apply, h]
  · have hb' : ¬ ∃ s : Finset M', Nonempty (Basis s S M') := fun ⟨_, ⟨b'⟩⟩ ↦
      hb ⟨_, ⟨(b'.mapₛₗ j.symm).reindexFinsetRange⟩⟩
    simp [TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis hb,
      TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis hb']

end LinearEquiv

namespace LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}
  [RingHomInvPair σ σ] [RingHomCompTriple σ σ (RingHom.id R)]

/-- Conjugating an endomorphism by a `σ`-semilinear involution `K` twists its trace by `σ`:
`tr (K ∘ f ∘ K) = σ (tr f)`. For a conjugate-linear involution of a complex vector space the
traces are complex conjugate. Without a finite basis both traces vanish. -/
theorem trace_comp_comp_of_involutive {K : M →ₛₗ[σ] M} (hK : Function.Involutive K)
    (f : M →ₗ[R] M) : trace R M ((K.comp f).comp K) = σ (trace R M f) :=
  (LinearEquiv.ofInvolutive K hK).trace_eq_map_trace fun x ↦ by
    simp [LinearEquiv.coe_ofInvolutive, hK x]

end LinearMap


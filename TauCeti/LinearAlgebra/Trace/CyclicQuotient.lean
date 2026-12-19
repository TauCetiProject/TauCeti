/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Algebra.CyclicQuotient
import TauCeti.LinearAlgebra.Matrix.Trace.CyclicQuotient
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Commutators and traces of endomorphisms

The matrix trace criterion transports to endomorphisms of a finite free module.
It determines all tracial linear functionals.
-/

public section

open TauCeti

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- Commutators of endomorphisms of a finite free module span the kernel of the trace. -/
theorem TauCeti.commutatorSubmodule_end_eq_ker_trace :
    commutatorSubmodule R (Module.End R V) = LinearMap.ker (LinearMap.trace R V) := by
  classical
  let b := Module.Free.chooseBasis R V
  ext f
  rw [← algEquiv_apply_mem_commutatorSubmodule_iff (LinearMap.toMatrixAlgEquiv b),
    mem_commutatorSubmodule_matrix_iff, LinearMap.mem_ker, LinearMap.trace_eq_matrix_trace R b,
    LinearMap.toMatrixAlgEquiv, AlgEquiv.ofLinearEquiv_apply]

variable {R V}

/-- An endomorphism of a finite free module is a sum of commutators exactly when
its trace vanishes. -/
theorem Module.End.mem_commutatorSubmodule_iff_trace_eq_zero (f : Module.End R V) :
    f ∈ commutatorSubmodule R (Module.End R V) ↔ LinearMap.trace R V f = 0 := by
  rw [commutatorSubmodule_end_eq_ker_trace, LinearMap.mem_ker]

/-- Tracial linear functionals on the endomorphisms of a finite free module
are precisely the scalar multiples of the trace. -/
theorem LinearMap.forall_map_mul_comm_iff_exists_eq_mul_trace_end
    (τ : Module.End R V →ₗ[R] R) :
    (∀ x y, τ (x * y) = τ (y * x)) ↔ ∃ c : R, ∀ x, τ x = c * LinearMap.trace R V x := by
  rw [← commutatorSubmodule_le_ker_iff, commutatorSubmodule_end_eq_ker_trace]
  constructor
  · intro h
    cases subsingleton_or_nontrivial V
    · exact ⟨0, fun x ↦ by rw [Subsingleton.elim x 0, map_zero, zero_mul]⟩
    obtain ⟨e, he⟩ := LinearMap.trace_surjective (R := R) (M := V) 1
    refine ⟨τ e, fun x ↦ ?_⟩
    have hx : x - LinearMap.trace R V x • e ∈ LinearMap.ker (LinearMap.trace R V) := by
      simp [he]
    simpa [sub_eq_zero, mul_comm] using LinearMap.mem_ker.mp (h hx)
  · rintro ⟨c, hc⟩ x hx
    rw [LinearMap.mem_ker, hc, LinearMap.mem_ker.mp hx, mul_zero]

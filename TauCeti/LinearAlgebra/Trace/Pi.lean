/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Traces on finite products and direct sums

The trace of an endomorphism `T` of a finite dependent product of finite free modules is the
sum of the traces of its diagonal blocks `proj i ∘ₗ T ∘ₗ single k M i`. In particular, the
trace of a coordinatewise endomorphism is the sum of the component traces, both on the
product and on the direct sum.

The results are linear-algebra inputs for character formulas of induced representations and
finite direct sums of representations.

## Main results

* `LinearMap.trace_pi`: the trace of an arbitrary endomorphism of a finite dependent product of
  finite free modules is the sum of the traces of its diagonal blocks.
* `LinearMap.trace_piMap`: the trace of a coordinatewise endomorphism `LinearMap.piMap f` of a
  finite dependent product is the sum of the traces of its components.
* `LinearMap.trace_directSum_lmap`: the analogous formula for `DirectSum.lmap f`.
* `LinearEquiv.trace_lsmul_eq_nsmul_of_pi`: on a module `A`-linearly isomorphic to a finite power
  `ι → S`, the trace of the action of `a : A` is `card ι` times its trace on `S`, with no
  finiteness assumption.
-/

public section

namespace LinearMap

universe u v w

variable {k : Type u} {ι : Type v} [CommSemiring k] [Fintype ι] {M : ι → Type w}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] [∀ i, Module.Free k (M i)]
  [∀ i, Module.Finite k (M i)]

/-- The trace of an endomorphism of a finite dependent product of finite free modules is the sum
of the traces of its diagonal blocks. -/
theorem trace_pi [DecidableEq ι] (T : ((i : ι) → M i) →ₗ[k] (i : ι) → M i) :
    trace k ((i : ι) → M i) T =
      ∑ i, trace k (M i) (proj i ∘ₗ T ∘ₗ single k M i) := by
  classical
  let b (i : ι) := Module.Free.chooseBasis k (M i)
  rw [trace_eq_matrix_trace k (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_eq_matrix_trace k (b i), Matrix.trace]
  simp [toMatrix_apply]

/-- The trace of the coordinatewise endomorphism `LinearMap.piMap f` of a finite dependent product
of finite free modules is the sum of the traces of the `f i`. -/
@[simp]
theorem trace_piMap (f : ∀ i, M i →ₗ[k] M i) :
    trace k ((i : ι) → M i) (piMap f) = ∑ i, trace k (M i) (f i) := by
  classical
  rw [trace_pi]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext m
  simp

open scoped DirectSum in
/-- The trace of `DirectSum.lmap f` on a finite direct sum of finite free modules over a
commutative semiring is the sum of the traces of the `f i`. -/
@[simp]
theorem trace_directSum_lmap (f : ∀ i, M i →ₗ[k] M i) :
    trace k (⨁ i, M i) (DirectSum.lmap f) = ∑ i, trace k (M i) (f i) := by
  rw [← trace_linearEquiv_conj (DirectSum.linearEquivFunOnFintype k ι M)]
  -- Both directions preserve coordinates, so the conjugate is definitionally `piMap f`.
  exact trace_piMap f

end LinearMap

namespace LinearEquiv

/-- **The trace of scalars on a finite power.** If `e : M ≃ₗ[A] (ι → S)` identifies an `A`-module
`M` with a finite power of `S`, then over a field `k` the trace of the action of `a : A` on `M` is
`Fintype.card ι` times its trace on `S`. No finiteness is needed: if `S` is not finite-dimensional,
then either `ι` is empty and `M` is trivial, or `M` is not finite-dimensional either, and both
sides vanish. -/
theorem trace_lsmul_eq_nsmul_of_pi {k A M S ι : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [AddCommGroup S]
    [Module k S] [Module A S] [IsScalarTower k A S] [Fintype ι] (e : M ≃ₗ[A] (ι → S)) (a : A) :
    LinearMap.trace k M (Algebra.lsmul k k M a) =
      Fintype.card ι • LinearMap.trace k S (Algebra.lsmul k k S a) := by
  classical
  by_cases hS : Module.Finite k S
  · rw [← LinearMap.trace_conj' _ (e.restrictScalars k), e.conj_lsmul_eq_piMap,
      LinearMap.trace_piMap, Finset.sum_const, Finset.card_univ]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · -- `M ≃ (ι → S)` with `ι` empty is trivial, so its trace vanishes.
    have : Subsingleton M := e.toEquiv.subsingleton
    rw [LinearMap.trace_eq_zero_of_subsingleton, Fintype.card_eq_zero, zero_smul]
  · -- `S` embeds in `M` as the `i`-th coordinate, so `M` is not finite-dimensional either.
    have hM : ¬Module.Finite k M := fun _ ↦ hS <| .of_injective
      ((e.symm.toLinearMap ∘ₗ LinearMap.single A (fun _ ↦ S) i).restrictScalars k)
      (e.symm.injective.comp fun _ _ h ↦ Pi.single_injective _ h)
    rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hM,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hS]
    simp

end LinearEquiv

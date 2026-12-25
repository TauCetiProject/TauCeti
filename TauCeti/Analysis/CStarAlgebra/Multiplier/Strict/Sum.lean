/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Topology

/-!
# Series that sum strictly to one in the multiplier algebra

A family `b` of self-adjoint elements of a (possibly nonunital) C⋆-algebra `A` sums to `1` in the
strict topology of the multiplier algebra `𝓜(ℂ, A)` if and only if `∑ i, b i * a = a` in norm for
every `a : A` (`TauCeti.DoubleCentralizerStrict.hasSum_coe_one_iff`). The partial sums of `b` itself
converge in the norm of `A` only if `A` is unital.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.7.3.
-/

public section

open Filter Topology
open scoped MultiplierAlgebra

namespace TauCeti.DoubleCentralizerStrict

variable {A : Type*} [NonUnitalCStarAlgebra A] {ι : Type*} {b : ι → A}

/-- A family `b` in `A` sums strictly to `1` in the multiplier algebra if and only if
`∑ i, b i * a = a` and `∑ i, a * b i = a` for every `a : A`. -/
theorem hasSum_coe_one_iff_forall :
    HasSum (fun i ↦ (b i : 𝓜ₛ(ℂ, A))) 1 ↔
      (∀ a : A, HasSum (fun i ↦ b i * a) a) ∧ ∀ a : A, HasSum (fun i ↦ a * b i) a := by
  have hsum (s : Finset ι) : ∑ i ∈ s, (b i : 𝓜ₛ(ℂ, A)) = ((∑ i ∈ s, b i : A) : 𝓜ₛ(ℂ, A)) := by
    simp only [← coeHom_apply, map_sum]
  simp only [HasSum, tendsto_iff_forall_tendsto, hsum, toDoubleCentralizer_coe,
    toDoubleCentralizer_one, DoubleCentralizer.coe_fst, DoubleCentralizer.coe_snd,
    DoubleCentralizer.one_fst, DoubleCentralizer.one_snd, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, one_apply_eq_self, Finset.sum_mul, Finset.mul_sum]

/-- A family `b` of self-adjoint elements of `A` sums strictly to `1` in the multiplier algebra if
and only if `∑ i, b i * a = a` for every `a : A`. -/
theorem hasSum_coe_one_iff (hb : ∀ i, IsSelfAdjoint (b i)) :
    HasSum (fun i ↦ (b i : 𝓜ₛ(ℂ, A))) 1 ↔ ∀ a : A, HasSum (fun i ↦ b i * a) a := by
  rw [hasSum_coe_one_iff_forall, and_iff_left_iff_imp]
  intro h a
  simpa [(hb _).star_eq] using (h (star a)).star

end TauCeti.DoubleCentralizerStrict

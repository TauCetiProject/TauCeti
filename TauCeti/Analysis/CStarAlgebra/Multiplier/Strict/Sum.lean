/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Topology

/-!
# Series in the strict topology of the multiplier algebra

A family `b` in a (possibly nonunital) normed algebra `A` sums strictly to a multiplier `m` if and
only if `∑ i, b i * a = m a` and `∑ i, a * b i = a m` in norm for every `a : A`
(`TauCeti.DoubleCentralizerStrict.hasSum_coe_iff`). For self-adjoint `b i` and `m` the first
condition suffices (`TauCeti.DoubleCentralizerStrict.hasSum_coe_iff_of_isSelfAdjoint`). In
particular a family `b` of self-adjoint elements sums strictly to `1` if and only if
`∑ i, b i * a = a` for every `a : A`
(`TauCeti.DoubleCentralizerStrict.hasSum_coe_one_iff_of_isSelfAdjoint`). The partial sums of `b`
itself converge to `1` in the norm of `A` only if `A` is unital.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.7.3.
-/

public section

open Filter MulOpposite Topology
open scoped MultiplierAlgebra

namespace TauCeti.DoubleCentralizerStrict

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] {ι : Type*} {b : ι → A} {m : 𝓜ₛ(𝕜, A)}

/-- A family `b` in `A` sums strictly to a multiplier `m` if and only if `∑ i, b i * a = m a` and
`∑ i, a * b i = a m` for every `a : A`. -/
theorem hasSum_coe_iff :
    HasSum (fun i ↦ (b i : 𝓜ₛ(𝕜, A))) m ↔
      (∀ a : A, HasSum (fun i ↦ b i * a) (m.toDoubleCentralizer.fst a)) ∧
        ∀ a : A, HasSum (fun i ↦ a * b i) (m.toDoubleCentralizer.snd a) := by
  simp only [HasSum, tendsto_iff_forall_tendsto, ← coe_sum, toDoubleCentralizer_coe,
    DoubleCentralizer.coe_fst, DoubleCentralizer.coe_snd, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, Finset.sum_mul, Finset.mul_sum]

/-- A family in `Aᵐᵒᵖ` sums strictly to `1` in the multiplier algebra of `A` if and only if it does
so in the multiplier algebra of `Aᵐᵒᵖ`. -/
theorem hasSum_coe_unop_one_iff {b : ι → Aᵐᵒᵖ} :
    HasSum (fun i ↦ ((unop (b i) : A) : 𝓜ₛ(𝕜, A))) 1 ↔
      HasSum (fun i ↦ (b i : 𝓜ₛ(𝕜, Aᵐᵒᵖ))) 1 := by
  rw [hasSum_coe_iff, hasSum_coe_iff, and_comm]
  refine and_congr (opEquiv.forall_congr fun a ↦ ?_) (opEquiv.forall_congr fun a ↦ ?_) <;>
    rw [← hasSum_op] <;> simp

section Star

variable [StarRing 𝕜] [StarRing A] [StarModule 𝕜 A] [NormedStarGroup A]

/-- A family `b` of self-adjoint elements of `A` sums strictly to a self-adjoint multiplier `m` if
and only if `∑ i, b i * a = m a` for every `a : A`. -/
theorem hasSum_coe_iff_of_isSelfAdjoint (hb : ∀ i, IsSelfAdjoint (b i)) (hm : IsSelfAdjoint m) :
    HasSum (fun i ↦ (b i : 𝓜ₛ(𝕜, A))) m ↔
      ∀ a : A, HasSum (fun i ↦ b i * a) (m.toDoubleCentralizer.fst a) := by
  rw [hasSum_coe_iff, and_iff_left_iff_imp]
  intro h a
  rw [← hm.star_eq, toDoubleCentralizer_star, DoubleCentralizer.star_snd]
  simpa [(hb _).star_eq] using (h (star a)).star

/-- A family `b` of self-adjoint elements of `A` sums strictly to `1` in the multiplier algebra if
and only if `∑ i, b i * a = a` for every `a : A`. -/
theorem hasSum_coe_one_iff_of_isSelfAdjoint (hb : ∀ i, IsSelfAdjoint (b i)) :
    HasSum (fun i ↦ (b i : 𝓜ₛ(𝕜, A))) 1 ↔ ∀ a : A, HasSum (fun i ↦ b i * a) a := by
  simp [hasSum_coe_iff_of_isSelfAdjoint hb (IsSelfAdjoint.one 𝓜ₛ(𝕜, A))]

end Star

end TauCeti.DoubleCentralizerStrict

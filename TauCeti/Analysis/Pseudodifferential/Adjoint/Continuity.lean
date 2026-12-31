/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Classical
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Continuity

/-!
# Continuity of the adjoint symbol and of the remainders of its expansion

Let `a` be a symbol of order `m` that vanishes at positions outside a fixed compact set `K`, with
values in operators between complex Hilbert spaces. This file proves that the adjoint symbol `a*`
(`TauCeti.Symbol.adjoint`), whose quantization is the formal adjoint of the quantization of `a`,
depends continuously on `a` in the seminorm topologies of the symbol classes
(`TauCeti.Symbol.instTopologicalSpace`), and so do the remainders
`R_N(a) = a* - ∑_{k < N} adjointTerm a k` of its asymptotic expansion
(`TauCeti.Symbol.adjointRemainder`), in the class of order `m - N`:

* `Continuous.symbol_adjoint`: a continuous family `t ↦ a t` of symbols, all vanishing outside one
  compact set, has a continuous family `t ↦ (a t)*` of adjoint symbols;
* `Continuous.symbol_adjointRemainder`: for every `N`, the remainders `t ↦ R_N(a t)` form a
  continuous family of symbols of order `m - N`.

Continuity of the remainders in the class of order `m - N` does not follow from that of `a*` and of
the finitely many terms, which only gives continuity in the class of order `m`. It rests on the
seminorm estimate `p_{L,α,β}(R_N(a)) ≤ C ∑ᵢ p_{K,αᵢ,βᵢ}(a)` of
`TauCeti.Symbol.exists_seminorm_adjointRemainder_le`, whose case `N = 0` is the estimate
`TauCeti.Symbol.exists_seminorm_adjoint_le` for `a*`, together with the additivity of the adjoint
symbol and of the remainders (`TauCeti.Symbol.adjoint_sub`, `TauCeti.Symbol.adjointRemainder_sub`).

For classical symbols, with the topology of the homogeneous terms and of the remainders after any
number of terms (`TauCeti.ClassicalSymbol.instTopologicalSpace`), the same holds:

* `Continuous.classicalSymbol_adjointTerm`: each term of the adjoint expansion of a continuous
  family of classical symbols is a continuous family of classical symbols;
* `Continuous.classicalSymbol_adjoint`: if they all vanish outside one compact set, their adjoint
  symbols form a continuous family of classical symbols. This combines the continuity of the terms
  with that of the remainders `R_N`
  (`TauCeti.ClassicalSymbol.continuous_of_continuous_sub_sum`).

Continuous families of symbols arise as homotopies of symbols and as parameter-dependent symbols;
these statements let them pass to the formal adjoints of the corresponding pseudodifferential
operators, with every truncation of the adjoint expansion.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3).
-/

public section

noncomputable section

open TopologicalSpace (Compacts)

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Continuity of the adjoint symbol.** If `t ↦ a t` is a continuous family of symbols of order
`m`, all vanishing at positions outside one compact set `K`, then `t ↦ (a t)*` is a continuous
family of symbols of order `m`. -/
theorem _root_.Continuous.symbol_adjoint {X : Type*} [TopologicalSpace X]
    {a : X → Symbol n V W m} (ha : Continuous a) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0) :
    Continuous fun t ↦ adjoint (a t) (hasCompactSpatialSupport_iff.2 ⟨K, hK, haK t⟩) := by
  refine continuous_of_seminorm_sub_le ha ⟨K, hK⟩ fun L α β ↦ ?_
  obtain ⟨s, C, -, hC⟩ := exists_seminorm_adjoint_le (V := V) (W := W) (m := m) ⟨K, hK⟩ L α β
  refine ⟨s, C, fun t t₀ ↦ ?_⟩
  rw [← adjoint_sub]
  exact hC _ _ fun x hx ξ ↦ by simp [haK t x hx ξ, haK t₀ x hx ξ]

/-- **Continuity of the remainders of the adjoint expansion.** If `t ↦ a t` is a continuous family
of symbols of order `m`, all vanishing at positions outside one compact set `K`, then for every `N`
the remainders `t ↦ (a t)* - ∑_{k < N} adjointTerm (a t) k` form a continuous family of symbols of
order `m - N`. -/
theorem _root_.Continuous.symbol_adjointRemainder {X : Type*} [TopologicalSpace X]
    {a : X → Symbol n V W m} (ha : Continuous a) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0) (N : ℕ) :
    Continuous fun t ↦
      (a t).adjointRemainder (hasCompactSpatialSupport_iff.2 ⟨K, hK, haK t⟩) N := by
  refine continuous_of_seminorm_sub_le ha ⟨K, hK⟩ fun L α β ↦ ?_
  obtain ⟨s, C, -, hC⟩ :=
    exists_seminorm_adjointRemainder_le (V := V) (W := W) (m := m) ⟨K, hK⟩ L N α β
  refine ⟨s, C, fun t t₀ ↦ ?_⟩
  rw [← adjointRemainder_sub]
  exact hC _ _ fun x hx ξ ↦ by simp [haK t x hx ξ, haK t₀ x hx ξ]

end Symbol

/-! ### Classical symbols -/

namespace ClassicalSymbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {X : Type*} [TopologicalSpace X]

/-- **Continuity of the terms of the adjoint expansion of classical symbols.** If `t ↦ a t` is a
continuous family of classical symbols of order `m`, then so is each term
`((-i)^k / k!) ∑_{|w| = k} (∂_x^w ∂_ξ^w (a t))†` of their adjoint expansion, a classical symbol of
order `m - k`. -/
@[continuity, fun_prop]
theorem _root_.Continuous.classicalSymbol_adjointTerm {a : X → ClassicalSymbol n V W m}
    (ha : Continuous a) (k : ℕ) : Continuous fun t ↦ (a t).adjointTerm k := by
  induction k generalizing m a with
  | zero =>
    simp only [adjointTerm_zero]
    exact (continuous_inclusion _ _).comp' (continuous_pointwiseAdjoint.comp' ha)
  | succ k ih =>
    simp only [adjointTerm_succ]
    have h : Continuous fun t ↦
        ∑ j, (spatialDeriv j (frequencyDeriv j (a t))).adjointTerm k :=
      continuous_finsetSum _ fun j _ ↦
        ih ((continuous_spatialDeriv j).comp' ((continuous_frequencyDeriv j).comp' ha))
    have h' : Continuous fun t ↦ (-Complex.I / (k + 1)) •
        ∑ j, (spatialDeriv j (frequencyDeriv j (a t))).adjointTerm k :=
      (continuous_const_smul _).comp' h
    exact (continuous_inclusion _ _).comp' h'

/-- **Continuity of the adjoint of classical symbols.** If `t ↦ a t` is a continuous family of
classical symbols of order `m`, all vanishing at positions outside one compact set `K`, then
`t ↦ (a t)*` is a continuous family of classical symbols of order `m`: its homogeneous terms and its
remainders after any number of terms depend continuously on `t`. -/
theorem _root_.Continuous.classicalSymbol_adjoint {a : X → ClassicalSymbol n V W m}
    (ha : Continuous a) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).toSymbol.coefficient (x, ξ) = 0) :
    Continuous fun t ↦ (a t).adjoint (Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, haK t⟩) :=
  continuous_of_continuous_sub_sum (c := fun t k ↦ (a t).adjointTerm k)
    (fun k ↦ ha.classicalSymbol_adjointTerm k)
    (fun t j p ↦ by simp [coefficient_adjointTerms])
    (r := fun N t ↦ (a t).toSymbol.adjointRemainder
      (Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, haK t⟩) N)
    (fun N ↦ (continuous_toSymbol.comp' ha).symbol_adjointRemainder hK haK N)
    fun N t p ↦ by simp [Symbol.coefficient_adjointRemainder]

end ClassicalSymbol

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
import TauCeti.Data.Int.Cast.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.ExponentClass
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual

/-!
# Exponent classes of pseudodifferential operators

Let `M` be a manifold modelled on `ℝⁿ` and write `Ψ^m` for the classical pseudodifferential
operators of order `m` on `M` and `Ψ^{-∞}` for the operators of order `-∞`. The class of the order
`m` in `ℝ / ℤ`, the *exponent class*, is an invariant of a classical operator that does not have
order `-∞`: operators whose orders are pairwise incongruent modulo `ℤ` are linearly independent
modulo `Ψ^{-∞}`. This is the corresponding statement for classical symbols
(`TauCeti.ClassicalSymbol.isSmoothing_toSymbol_of_sum`) read in charts.

So `Ψ^m ∩ Ψ^{m'} = Ψ^{-∞}` when `m - m'` is not an integer, and `Ψ^{m'} ⊆ Ψ^m` holds, over a
nonempty manifold of positive dimension, exactly when `m' = m - k` for a natural number `k`. The
filtration of the classical calculus is therefore a separate `ℤ`-indexed filtration for each class
of orders in `ℝ / ℤ`.

## Main results

* `TauCeti.mem_smoothingPseudodifferentialOperators_of_sum_mem`: classical operators of pairwise
  incongruent orders are independent modulo operators of order `-∞`.
* `TauCeti.classicalPseudodifferentialOperators_inf_eq_smoothingPseudodifferentialOperators`:
  `Ψ^m ⊓ Ψ^{m'} = Ψ^{-∞}` when `m - m'` is not an integer.
* `TauCeti.exists_nat_eq_sub_of_classicalPrincipalSymbol_ne_zero`: an operator of order `m'` with
  a nonzero principal symbol has order `m` only if `m' = m - k`, `k ∈ ℕ`.
* `TauCeti.classicalPseudodifferentialOperators_le_iff`: `Ψ^{m'} ≤ Ψ^m` exactly when `m' = m - k`,
  `k ∈ ℕ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
-/

public section

open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m m' : ℝ}

/-- **Classical operators of incongruent orders are independent modulo order `-∞`.** Let `P i`,
`i ∈ s`, be finitely many classical pseudodifferential operators whose orders `m i` are pairwise
incongruent modulo `ℤ`. If their sum has order `-∞`, then so does every `P i`. -/
theorem mem_smoothingPseudodifferentialOperators_of_sum_mem {ι : Type*} {s : Finset ι} {m : ι → ℝ}
    (hm : (s : Set ι).Pairwise fun i j ↦ ∀ k : ℤ, m i - m j ≠ k)
    {P : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : ∀ i ∈ s, P i ∈ classicalPseudodifferentialOperators (m i))
    (h : ∑ i ∈ s, P i ∈ smoothingPseudodifferentialOperators) {i : ι} (hi : i ∈ s) :
    P i ∈ smoothingPseudodifferentialOperators := by
  refine (mem_smoothingPseudodifferentialOperators_iff_isSmoothing (m i)).2
    ⟨(mem_classicalPseudodifferentialOperators_iff.1 (hP i hi)).1, fun e he φ ψ ↦ ?_⟩
  -- The chart symbols of the `P i`, and their sum in a common order `R`.
  have hex (i : ι) : ∃ a : ClassicalSymbol n ℂ ℂ (m i), i ∈ s → ∀ (u : 𝓢(CoordinateSpace n, ℂ)) x,
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he φ ψ (P i) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
    by_cases his : i ∈ s
    · exact ((mem_classicalPseudodifferentialOperators_iff.1 (hP i his)).2 e he φ ψ).imp
        fun _ ha _ ↦ ha
    · exact ⟨0, fun h ↦ absurd h his⟩
  choose a ha using hex
  obtain ⟨R, hR⟩ := (s.image m).exists_le
  have hmR (i : s) : m i ≤ R := hR _ (Finset.mem_image_of_mem m i.property)
  refine ⟨(a i).toSymbol, ClassicalSymbol.isSmoothing_toSymbol_of_sum hm
    (b := ∑ i : s, Symbol.inclusion (hmR i) (a i).toSymbol)
    (isSmoothing_of_eq_complexChartCompression h he (φ := φ) (ψ := ψ) fun u x ↦ ?_) ?_ hi,
    ha i hi⟩
  · rw [Symbol.quantizeSchwartzValue_sum_left]
    simp only [Symbol.coefficient_inclusion, ha _ (Subtype.prop _)]
    rw [Finset.sum_coe_sort s fun i ↦
      e.complexChartCompression he φ ψ (P i) (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x]
    simp
  · simp only [Symbol.coefficient_sum, Symbol.coefficient_inclusion]
    exact Finset.sum_coe_sort s fun i ↦ (a i).toSymbol.coefficient

/-- **Incongruent orders only share the operators of order `-∞`.** If `m - m'` is not an integer,
then the operators which are classical pseudodifferential operators both of order `m` and of order
`m'` are the operators of order `-∞`. -/
theorem classicalPseudodifferentialOperators_inf_eq_smoothingPseudodifferentialOperators
    (hm : ∀ k : ℤ, m - m' ≠ k) :
    classicalPseudodifferentialOperators (n := n) (M := M) m ⊓
      classicalPseudodifferentialOperators m' = smoothingPseudodifferentialOperators := by
  refine le_antisymm (fun P ⟨hP, hP'⟩ ↦ ?_) (le_inf
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m)
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m'))
  have hm' (k : ℤ) : m' - m ≠ k := fun hk ↦ hm (-k) (by push_cast; linarith)
  refine mem_smoothingPseudodifferentialOperators_of_sum_mem (s := Finset.univ)
    (m := fun i : Bool ↦ bif i then m else m') (P := fun i ↦ bif i then P else -P) (i := true)
    ?_ ?_ ?_ (Finset.mem_univ _)
  · rintro (_ | _) - (_ | _) - hij <;> simp_all
  · rintro (_ | _) - <;> simpa
  · simp

variable {l r : ℝ}
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- If the exponent class of `P` differs from those of both `Q` and `P + Q`, then `P`
is smoothing. -/
theorem mem_smoothingPseudodifferentialOperators_of_add_mem_of_fract_ne
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : Q ∈ classicalPseudodifferentialOperators l)
    (h : P + Q ∈ classicalPseudodifferentialOperators r)
    (hl : Int.fract m ≠ Int.fract l) (hr : Int.fract m ≠ Int.fract r) :
    P ∈ smoothingPseudodifferentialOperators := by
  obtain ⟨hprop, hP⟩ := mem_classicalPseudodifferentialOperators_iff.mp hP
  refine (mem_smoothingPseudodifferentialOperators_iff_isSmoothing m).mpr
    ⟨hprop, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hP e he φ ψ
  obtain ⟨b, hb⟩ := (mem_classicalPseudodifferentialOperators_iff.mp hQ).2 e he φ ψ
  obtain ⟨c, hc⟩ := (mem_classicalPseudodifferentialOperators_iff.mp h).2 e he φ ψ
  refine ⟨a.toSymbol, ClassicalSymbol.isSmoothing_of_add_eq_of_fract_ne
    (b := b) (c := c) ?_ hl hr, ha⟩
  -- Put the full symbols in a common real order for Fourier injectivity.
  let s := Symbol.inclusion (le_max_left m l) a.toSymbol +
    Symbol.inclusion (le_max_right m l) b.toSymbol
  have hs : s.coefficient = a.toSymbol.coefficient + b.toSymbol.coefficient := by simp [s]
  rw [← hs]
  refine Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ ?_
  rw [hs, Symbol.quantizeSchwartzValue_coefficient_add, ha, hb, hc]
  simp

/-- For distinct exponent classes, membership of a sum at any prescribed classical order
is equivalent to membership of the two summands separately. -/
theorem add_mem_classicalPseudodifferentialOperators_iff_of_fract_ne
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : Q ∈ classicalPseudodifferentialOperators l) (hl : Int.fract m ≠ Int.fract l) :
    P + Q ∈ classicalPseudodifferentialOperators r ↔
      P ∈ classicalPseudodifferentialOperators r ∧ Q ∈ classicalPseudodifferentialOperators r := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ add_mem hp hq⟩
  by_cases hr : Int.fract m = Int.fract r
  · have hq := smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators r
      (mem_smoothingPseudodifferentialOperators_of_add_mem_of_fract_ne hQ hP
        (by rwa [add_comm]) hl.symm (by grind))
    exact ⟨by simpa using sub_mem h hq, hq⟩
  · have hp := smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators r
      (mem_smoothingPseudodifferentialOperators_of_add_mem_of_fract_ne hP hQ h hl hr)
    exact ⟨hp, by simpa using sub_mem h hp⟩

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **An operator with a nonzero principal symbol only has the orders above its own.** If a
classical pseudodifferential operator of order `m'` has a nonzero principal symbol at some covector
and also has order `m`, then `m' = m - k` for a natural number `k`. -/
theorem exists_nat_eq_sub_of_classicalPrincipalSymbol_ne_zero
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : classicalPrincipalSymbol m' P x ξ ≠ 0) : ∃ k : ℕ, m' = m - k := by
  have hP' : P ∈ classicalPseudodifferentialOperators m' := by
    by_contra h
    exact hξ (by rw [classicalPrincipalSymbol_of_notMem h])
  by_contra! hk
  rcases forall_sub_ne_intCast_or_exists_nat_eq_sub_one_sub hk with hm | ⟨l, hl⟩
  · refine hξ (classicalPrincipalSymbol_eq_zero_of_mem_smoothingPseudodifferentialOperators ?_ ..)
    rw [← classicalPseudodifferentialOperators_inf_eq_smoothingPseudodifferentialOperators hm]
    exact ⟨hP', hP⟩
  · -- The difference `m' - m` is a positive integer, so `P` has order `m' - 1`.
    exact hξ (classicalPrincipalSymbol_eq_zero_of_mem_sub_one
      (classicalPseudodifferentialOperators_le l hl hP) x ξ)

/-- **Comparison of orders.** On a nonempty manifold of positive dimension, every classical
pseudodifferential operator of order `m'` has order `m` exactly when `m' = m - k` for a natural
number `k`. In dimension zero all orders have the same operators
(`TauCeti.mem_classicalPseudodifferentialOperators_of_dim_eq_zero`). -/
theorem classicalPseudodifferentialOperators_le_iff [NeZero n] [Nonempty M] :
    classicalPseudodifferentialOperators (n := n) (M := M) m' ≤
      classicalPseudodifferentialOperators m ↔ ∃ k : ℕ, m' = m - k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ classicalPseudodifferentialOperators_le k hk⟩
  have : Nontrivial (CoordinateSpace n) := inferInstance
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨P, hP, hPx⟩ :=
    exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_ne_zero (n := n) m' x
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
  exact exists_nat_eq_sub_of_classicalPrincipalSymbol_ne_zero (h hP) (hPx ξ hξ)

end TauCeti

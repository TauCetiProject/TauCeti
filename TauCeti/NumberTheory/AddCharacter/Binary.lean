/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RingTheory.Finite.ArtinSchreier

/-!
# Artin–Schreier fibers and the binary additive character

Over a finite field `F` of characteristic two, the fibers of the map `t ↦ t² + t` have size two or
zero according to the absolute trace. A trace character `s ↦ ψ₀(Tr s)`, for a nontrivial
character `ψ₀` of `ZMod 2` with values in a domain, records these sizes as `1 + ψ₀(Tr s)`; so does
the canonical additive character. Summing over the fibers, a sum of `f(t² + t)` over `t ∈ F` is
the sum of `(1 + ψ₀(Tr s)) f(s)` over `s ∈ F`.

## Main results

* `TauCeti.FiniteField.natCard_sq_add_self_eq_one_add_apply_trace`: the fiber of `t ↦ t² + t`
  over `s` has `1 + ψ₀(Tr s)` elements.
* `TauCeti.FiniteField.sum_comp_sq_add_self`:
  `∑_{t ∈ F} f(t² + t) = ∑_{s ∈ F} (1 + ψ₀(Tr s)) f(s)`.
* `TauCeti.FiniteField.natCard_sq_add_self_eq_one_add_stdAddChar`: the same count for the
  canonical additive character.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [Field F] [Finite F]

section TraceCharacter

variable [Algebra (ZMod 2) F] {K : Type*} [CommRing K] [IsDomain K]
  {ψ₀ : AddChar (ZMod 2) K}

/-- **Artin–Schreier fibers.** Over a finite field `F` of characteristic two, for a nontrivial
character `ψ₀` of `ZMod 2` with values in a domain, the equation `t ^ 2 + t = s` has
`1 + ψ₀(Tr s)` solutions in `F`, where `Tr` is the trace to `ZMod 2`: two if `Tr s = 0`, none
otherwise. -/
theorem natCard_sq_add_self_eq_one_add_apply_trace (hψ₀ : ψ₀ ≠ 1) (s : F) :
    (Nat.card {t : F // t ^ 2 + t = s} : K) = 1 + ψ₀ (Algebra.trace (ZMod 2) F s) := by
  classical
  have := charP_two_of_algebra_zmod_two F
  let T : F →+ F := (frobenius F 2).toAddMonoidHom + AddMonoidHom.id F
  have hT (t : F) : T t = t ^ 2 + t := by simp [T, frobenius_def]
  have hk : Nat.card T.ker = 2 := by
    rw [← AddSubgroup.index_range]
    exact index_range_frobenius_two_add_id F
  have hm : s ∈ Set.range T ↔ Algebra.trace (ZMod 2) F s = 0 := by
    simp only [Set.mem_range, hT]
    exact exists_sq_add_self_eq_iff_trace_eq_zero
  simp_rw [← hT]
  rw [T.natCard_fiber_eq_ite, hk]
  by_cases h : s ∈ Set.range T
  · norm_num [h, hm.mp h]
  · -- the trace of `s` is the nonzero element `1` of `ZMod 2`, where `ψ₀` takes the value `-1`
    have htr : Algebra.trace (ZMod 2) F s = 1 := by
      generalize Algebra.trace (ZMod 2) F s = x at hm
      fin_cases x
      · exact absurd (hm.mpr rfl) h
      · rfl
    have hsq : ψ₀ 1 ^ 2 = 1 := AddChar.pow_char_eq_one 2 ψ₀ 1
    simp [h, htr,
      (sq_eq_one_iff.mp hsq).resolve_left ((AddChar.zmod_char_ne_one_iff 2 ψ₀).mp hψ₀)]

/-- **Summation over Artin–Schreier fibers.** Over a finite field `F` of characteristic two, for a
nontrivial character `ψ₀` of `ZMod 2` with values in a domain and any `f : F → K`,
`∑_{t ∈ F} f(t ^ 2 + t) = ∑_{s ∈ F} (1 + ψ₀(Tr s)) f(s)`. -/
theorem sum_comp_sq_add_self [Fintype F] (hψ₀ : ψ₀ ≠ 1) (f : F → K) :
    ∑ t : F, f (t ^ 2 + t) = ∑ s : F, (1 + ψ₀ (Algebra.trace (ZMod 2) F s)) * f s := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun t : F ↦ t ^ 2 + t)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ congrArg f (Finset.mem_filter.1 ht).2, Finset.sum_const,
    nsmul_eq_mul, ← natCard_sq_add_self_eq_one_add_apply_trace hψ₀, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end TraceCharacter

/-- An Artin–Schreier fiber over a binary field has size one plus the canonical character. -/
theorem natCard_sq_add_self_eq_one_add_stdAddChar [CharP F 2] (s : F) :
    (Nat.card {t : F // t ^ 2 + t = s} : ℂ) = 1 + stdAddChar F s := by
  let := ZMod.algebra F 2
  rw [natCard_sq_add_self_eq_one_add_apply_trace (stdAddChar_zmod 2 ▸ stdAddChar_ne_one _),
    stdAddChar_apply (p := 2)]

end TauCeti.FiniteField

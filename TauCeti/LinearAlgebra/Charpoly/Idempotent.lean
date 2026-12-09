/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Characteristic polynomials on images of idempotents

An operator `f` preserving the image of an idempotent `e` has trace there equal to the ambient
trace of `e * f` (`TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range`). In characteristic
zero the traces of all powers, the zeroth power giving the dimension, determine the characteristic
polynomial (`LinearMap.charpoly_eq_of_trace_pow_eq`). So characteristic polynomials on images of
idempotents can be compared through ambient traces, which are linear in the idempotent: for a sum
of idempotents it suffices to compare the traces summand by summand.

## Main results

* `LinearMap.charpoly_restrict_range_eq_iff_trace_mul_pow_eq`: two operators have the same
  characteristic polynomial on invariant images of idempotents `e` and `d` exactly when
  `trace (e * f ^ n) = trace (d * g ^ n)` for all `n`.
* `MonoidHom.charpoly_restrict_range_eq_iff_trace_mul_eq`: for two representations of a monoid,
  the same comparison for every element, through the traces of `e * ρ a` and `d * σ a`.
* `MonoidHom.charpoly_restrict_range_sum_eq_of_forall_trace_mul_eq`: on the images of two sums of
  maps that are idempotent, the characteristic polynomials agree when the traces agree for each
  pair of summands.

## Provenance

This is the linear algebra of the comparison of Hecke operators on good forms,
`New.Data.charpoly_heckeOnGood_eq` in `grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The code is ported from the closed TauCetiProject/TauCeti#48259 by sqrt-of-2.
-/

public section

open Module

namespace LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Two operators have the same characteristic polynomial on invariant images of idempotents `e`
and `d` exactly when the ambient traces `trace (e * f ^ n)` and `trace (d * g ^ n)` agree for all
`n`. The zeroth power compares the dimensions of the images. -/
theorem charpoly_restrict_range_eq_iff_trace_mul_pow_eq [CharZero K] {e f : End K V}
    {d g : End K W} (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (hf : ∀ x ∈ range e, f x ∈ range e) (hg : ∀ x ∈ range d, g x ∈ range d) :
    (f.restrict hf).charpoly = (g.restrict hg).charpoly ↔
      ∀ n : ℕ, trace K V (e * f ^ n) = trace K W (d * g ^ n) := by
  -- on the image of an idempotent, the trace of a restricted power is an ambient trace
  have htrace (n : ℕ) : trace K V (e * f ^ n) = trace K (range e) ((f.restrict hf) ^ n) := by
    rw [End.pow_restrict n hf, ← one_mul (trace K (range e) _)]
    exact TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range (by rw [one_smul]; exact he) _
  have htrace' (n : ℕ) : trace K W (d * g ^ n) = trace K (range d) ((g.restrict hg) ^ n) := by
    rw [End.pow_restrict n hg, ← one_mul (trace K (range d) _)]
    exact TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range (by rw [one_smul]; exact hd) _
  simp only [htrace, htrace']
  refine ⟨fun h n ↦ trace_pow_eq_of_charpoly_eq h n, fun h ↦ ?_⟩
  refine charpoly_eq_of_trace_pow_eq ?_ fun n _ _ ↦ h n
  simpa only [pow_zero, trace_one, Nat.cast_inj] using h 0

end LinearMap

namespace MonoidHom

variable {K A V W : Type*} [Field K] [Monoid A] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

open LinearMap (trace charpoly_restrict_range_eq_iff_trace_mul_pow_eq)

/-- Two representations of a monoid have the same characteristic polynomials on invariant images
of idempotents `e` and `d`, element by element, exactly when the ambient traces of `e * ρ a` and
`d * σ a` agree for every `a`. -/
theorem charpoly_restrict_range_eq_iff_trace_mul_eq [CharZero K] (ρ : A →* End K V)
    (σ : A →* End K W) {e : End K V} {d : End K W} (he : IsIdempotentElem e)
    (hd : IsIdempotentElem d) (hρ : ∀ a, ∀ x ∈ LinearMap.range e, ρ a x ∈ LinearMap.range e)
    (hσ : ∀ a, ∀ x ∈ LinearMap.range d, σ a x ∈ LinearMap.range d) :
    (∀ a, ((ρ a).restrict (hρ a)).charpoly = ((σ a).restrict (hσ a)).charpoly) ↔
      ∀ a, trace K V (e * ρ a) = trace K W (d * σ a) := by
  simp only [charpoly_restrict_range_eq_iff_trace_mul_pow_eq he hd]
  refine ⟨fun h a ↦ by simpa only [pow_one] using h a 1, fun h a n ↦ ?_⟩
  simpa only [map_pow] using h (a ^ n)

/-- On the images of two sums of maps that are idempotent, two representations of a monoid have
the same characteristic polynomials when the ambient traces agree for each pair of summands. The
summands need not be idempotent or preserve the images. -/
theorem charpoly_restrict_range_sum_eq_of_forall_trace_mul_eq [CharZero K] (ρ : A →* End K V)
    (σ : A →* End K W) {ι : Type*} {s : Finset ι} {e : ι → End K V} {d : ι → End K W}
    (he : IsIdempotentElem (∑ i ∈ s, e i)) (hd : IsIdempotentElem (∑ i ∈ s, d i))
    (hρ : ∀ a, ∀ x ∈ LinearMap.range (∑ i ∈ s, e i), ρ a x ∈ LinearMap.range (∑ i ∈ s, e i))
    (hσ : ∀ a, ∀ x ∈ LinearMap.range (∑ i ∈ s, d i), σ a x ∈ LinearMap.range (∑ i ∈ s, d i))
    (h : ∀ a, ∀ i ∈ s, trace K V (e i * ρ a) = trace K W (d i * σ a)) (a : A) :
    ((ρ a).restrict (hρ a)).charpoly = ((σ a).restrict (hσ a)).charpoly := by
  refine (ρ.charpoly_restrict_range_eq_iff_trace_mul_eq σ he hd hρ hσ).mpr (fun b ↦ ?_) a
  simp only [Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h b i hi

end MonoidHom

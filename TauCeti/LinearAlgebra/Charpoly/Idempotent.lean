/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Characteristic polynomials on images of idempotents

An operator `f` preserving the image of an idempotent `e` has trace there equal to the ambient
trace of `e * f` (`TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range`). In characteristic
zero the traces of all powers, the zeroth power giving the rank, determine the characteristic
polynomial (`LinearMap.charpoly_eq_of_trace_pow_eq`). So characteristic polynomials on images of
idempotents can be compared through ambient traces, which are linear in the idempotent: when the
idempotent is a sum `∑ i ∈ s, e i` (the summands need not be idempotent), it suffices to compare
the traces summand by summand.

## Main results

* `LinearMap.charpoly_restrict_range_eq_iff_trace_mul_pow_eq`: two operators have the same
  characteristic polynomial on invariant images of idempotents `e` and `d` exactly when
  `trace (e * f ^ n) = trace (d * g ^ n)` for all `n`.
* `MonoidHom.charpoly_restrict_range_eq_iff_trace_mul_eq`: for two representations of a monoid,
  the same comparison for every element, through the traces of `e * ρ a` and `d * σ a`.
* `MonoidHom.charpoly_restrict_range_sum_eq_of_forall_trace_mul_eq`: on the images of two
  idempotent sums, the characteristic polynomials agree when the traces agree for each pair of
  summands.

## Provenance

This is the linear algebra of the comparison of Hecke operators on good forms,
`New.Data.charpoly_heckeOnGood_eq` in `grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The code is ported from the closed TauCetiProject/TauCeti#48259 by sqrt-of-2.
-/

public section

open Module

namespace LinearMap

variable {R V W : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup V]
  [Module R V] [Module.Free R V] [Module.Finite R V] [AddCommGroup W] [Module R W]
  [Module.Free R W] [Module.Finite R W]

/-- Two operators have the same characteristic polynomial on invariant images of idempotents `e`
and `d` exactly when the ambient traces `trace (e * f ^ n)` and `trace (d * g ^ n)` agree for all
`n`. The zeroth power compares the ranks of the images. -/
theorem charpoly_restrict_range_eq_iff_trace_mul_pow_eq [CharZero R] {e f : End R V}
    {d g : End R W} (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (hf : ∀ x ∈ range e, f x ∈ range e) (hg : ∀ x ∈ range d, g x ∈ range d) :
    (f.restrict hf).charpoly = (g.restrict hg).charpoly ↔
      ∀ n : ℕ, trace R V (e * f ^ n) = trace R W (d * g ^ n) := by
  -- on the image of an idempotent, the trace of a restricted power is an ambient trace
  have htrace (n : ℕ) : trace R V (e * f ^ n) = trace R (range e) ((f.restrict hf) ^ n) := by
    rw [End.pow_restrict n hf, ← one_mul (trace R (range e) _)]
    exact TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range (by rw [one_smul]; exact he.eq) _
  have htrace' (n : ℕ) : trace R W (d * g ^ n) = trace R (range d) ((g.restrict hg) ^ n) := by
    rw [End.pow_restrict n hg, ← one_mul (trace R (range d) _)]
    exact TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range (by rw [one_smul]; exact hd.eq) _
  simp only [htrace, htrace']
  refine ⟨fun h n ↦ trace_pow_eq_of_charpoly_eq h n, fun h ↦ ?_⟩
  refine charpoly_eq_of_trace_pow_eq ?_ fun n _ _ ↦ h n
  simpa only [pow_zero, trace_one, Nat.cast_inj] using h 0

end LinearMap

namespace MonoidHom

variable {R A V W : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Monoid A]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V] [AddCommGroup W]
  [Module R W] [Module.Free R W] [Module.Finite R W]

open LinearMap (trace charpoly_restrict_range_eq_iff_trace_mul_pow_eq)

/-- Two representations of a monoid have the same characteristic polynomials on invariant images
of idempotents `e` and `d`, element by element, exactly when the ambient traces of `e * ρ a` and
`d * σ a` agree for every `a`. -/
theorem charpoly_restrict_range_eq_iff_trace_mul_eq [CharZero R] (ρ : A →* End R V)
    (σ : A →* End R W) {e : End R V} {d : End R W} (he : IsIdempotentElem e)
    (hd : IsIdempotentElem d) (hρ : ∀ a, ∀ x ∈ LinearMap.range e, ρ a x ∈ LinearMap.range e)
    (hσ : ∀ a, ∀ x ∈ LinearMap.range d, σ a x ∈ LinearMap.range d) :
    (∀ a, ((ρ a).restrict (hρ a)).charpoly = ((σ a).restrict (hσ a)).charpoly) ↔
      ∀ a, trace R V (e * ρ a) = trace R W (d * σ a) := by
  simp only [charpoly_restrict_range_eq_iff_trace_mul_pow_eq he hd]
  refine ⟨fun h a ↦ by simpa only [pow_one] using h a 1, fun h a n ↦ ?_⟩
  simpa only [map_pow] using h (a ^ n)

/-- On the images of two idempotent sums `∑ i ∈ s, e i` and `∑ i ∈ s, d i`, two representations
of a monoid have the same characteristic polynomials when the ambient traces agree for each pair
of summands. The summands need not be idempotent or preserve the images. -/
theorem charpoly_restrict_range_sum_eq_of_forall_trace_mul_eq [CharZero R] (ρ : A →* End R V)
    (σ : A →* End R W) {ι : Type*} {s : Finset ι} {e : ι → End R V} {d : ι → End R W}
    (he : IsIdempotentElem (∑ i ∈ s, e i)) (hd : IsIdempotentElem (∑ i ∈ s, d i))
    (hρ : ∀ a, ∀ x ∈ LinearMap.range (∑ i ∈ s, e i), ρ a x ∈ LinearMap.range (∑ i ∈ s, e i))
    (hσ : ∀ a, ∀ x ∈ LinearMap.range (∑ i ∈ s, d i), σ a x ∈ LinearMap.range (∑ i ∈ s, d i))
    (h : ∀ a, ∀ i ∈ s, trace R V (e i * ρ a) = trace R W (d i * σ a)) (a : A) :
    ((ρ a).restrict (hρ a)).charpoly = ((σ a).restrict (hσ a)).charpoly := by
  refine (ρ.charpoly_restrict_range_eq_iff_trace_mul_eq σ he hd hρ hσ).mpr (fun b ↦ ?_) a
  simp only [Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h b i hi

end MonoidHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import TauCeti.Analysis.AbsoluteValue.Inertia

import Mathlib.Algebra.Polynomial.Lifts
import TauCeti.Analysis.AbsoluteValue.ValuationSubring
import TauCeti.RingTheory.Jacobson.Polynomial

/-!
# Inertia fixes simple roots modulo the maximal ideal

Let `w` be a nonarchimedean absolute value on a field `L`, on which a group `G` acts by ring
automorphisms, and let `σ` be in the inertia group `AbsoluteValue.inertia G w`, so that
`w (σ • x - x) < 1` whenever `w x ≤ 1`. If `f` is a polynomial fixed by `σ` whose coefficients
satisfy `w ≤ 1`, and `x` is a root of `f` with `w x ≤ 1` at which `w (f' x) = 1`, then `σ` fixes
`x` (`AbsoluteValue.smul_eq_self_of_mem_inertia`).

Both `x` and `σ • x` are roots of `f` in the valuation subring `A = {y | w y ≤ 1}`, congruent
modulo its maximal ideal, and `f'(x)` is a unit of `A`; a simple root modulo the Jacobson radical
is the only root in its residue class (`Polynomial.eval_sub_eval_mem_iff_sub_mem`). This is how
inertia fixes the generators of unramified extensions.

## Main results

* `AbsoluteValue.smul_eq_self_of_mem_inertia`: inertia fixes the simple roots, modulo the maximal
  ideal, of integral polynomials it fixes.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §7.
-/

public section

open Polynomial

namespace AbsoluteValue

variable {G L S : Type*} [Group G] [Field L] [MulSemiringAction G L] [Field S] [LinearOrder S]
  [IsStrictOrderedRing S] {w : AbsoluteValue L S}

/-- **Inertia fixes simple roots modulo the maximal ideal.** Let `σ` be in the inertia group of a
nonarchimedean absolute value `w`, and let `f` be a polynomial fixed by `σ` whose coefficients
satisfy `w ≤ 1`. If `x` is a root of `f` with `w x ≤ 1` at which `w` of the derivative of `f` is
`1`, then `σ` fixes `x`. -/
theorem smul_eq_self_of_mem_inertia (hw : IsNonarchimedean w) {σ : G} (hσ : σ ∈ w.inertia G)
    {f : L[X]} (hfσ : σ • f = f) (hf : ∀ n, w (f.coeff n) ≤ 1) {x : L} (hx : w x ≤ 1)
    (hfx : f.eval x = 0) (hdf : w (f.derivative.eval x) = 1) : σ • x = x := by
  let A := w.valuationSubring hw
  obtain ⟨fA, rfl⟩ := (mem_lifts f).mp <| (lifts_iff_coeff_lifts (f := A.subtype) f).mpr
    fun n ↦ ⟨⟨f.coeff n, (mem_valuationSubring_iff hw).mpr (hf n)⟩, rfl⟩
  -- evaluation commutes with the inclusion of the valuation subring
  have heval (q : A[X]) (c : A) : ((q.eval c : A) : L) = (q.map A.subtype).eval (c : L) :=
    (eval_map_apply (p := q) (f := A.subtype) c).symm
  have hσx : w (σ • x - x) < 1 := ((mem_inertia_iff_of_isNonarchimedean hw).mp hσ).2 x hx
  let a : A := ⟨x, (mem_valuationSubring_iff hw).mpr hx⟩
  let b : A := ⟨σ • x, by
    simpa [A] using (hw (σ • x - x) x).trans (max_le hσx.le hx)⟩
  have hba : b - a ∈ Ring.jacobson A := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, mem_maximalIdeal_valuationSubring_iff]
    simpa [a, b] using hσx
  have hu : IsUnit (fA.derivative.eval a) := by
    rw [isUnit_valuationSubring_iff]
    simpa [heval, derivative_map, a] using hdf
  have hfb : (fA.map A.subtype).eval (σ • x) = 0 := by
    rw [← hfσ, smul_eval_smul, hfx, smul_zero]
  have hb := (fA.eval_sub_eval_mem_iff_sub_mem (K := ⊥) hba hu).mp <| by
    rw [Ideal.mem_bot, sub_eq_zero]
    exact Subtype.ext <| by simp only [heval, a, b, hfb, hfx]
  simpa [a, b, sub_eq_zero] using congrArg Subtype.val (Ideal.mem_bot.mp hb)

end AbsoluteValue

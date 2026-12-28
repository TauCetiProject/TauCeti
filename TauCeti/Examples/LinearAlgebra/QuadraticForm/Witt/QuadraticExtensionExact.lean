/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Witt.Exact
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# The exact sequence of a quadratic extension over `ℚ(√2)` and over `ℂ`

For a quadratic extension `L = K(√a)` and a nonzero functional `s : L → K`, the sequence
`W(K) → W(L) → W(K)` of scalar extension and Scharlau transfer is exact at `W(L)` exactly when
`s` transfers `⟨1⟩` to zero (`TauCeti.WittRing.exact_baseChange_scharlauTransfer_iff`); for the
trace this happens exactly when `-a` is a square
(`TauCeti.WittRing.exact_baseChange_traceTransfer_iff`). This file checks both directions on
the two standard examples.

* Over `ℚ(√2)`, `-2` is not a rational square, so the trace form `⟨2, 4⟩` is not hyperbolic and
  trace transfer does not make the sequence exact. So the trace does not satisfy the hypothesis
  `s_*⟨1⟩ = 0`, and some other functional (for instance one vanishing on `1`) is needed there.
* Over `ℂ = ℝ(i)`, `-(-1) = 1` is a square, so the trace form `⟨2, -2⟩` is hyperbolic and trace
  transfer does make the sequence exact.
* Over `ℂ`, the kernel of scalar extension `W(ℝ) → W(ℂ)` is `2 · W(ℝ)`, and every transfer
  `W(ℂ) → W(ℝ)` along a nonzero functional is zero, because its image is annihilated by `⟨1, 1⟩`,
  which is `2` in `W(ℝ) ≅ ℤ`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter VII, Theorem 3.5.
-/

namespace TauCeti

open _root_.QuadraticAlgebra

/-! ### `ℚ(√2)` -/

/-- **The hypothesis on `s` cannot be dropped.** Over `ℚ(√2)`, presented as `ℚ[ω]` with
`ω * ω = 2`, the trace (with `Tr 1 = 2 ≠ 0`) has `Tr_*⟨1⟩ ≠ 0`, since the trace form is `⟨2, 4⟩`,
and the kernel of trace transfer `W(ℚ(√2)) → W(ℚ)` is not the image of scalar extension. -/
example :
    letI : Fact (¬IsSquare (2 : ℚ)) := ⟨by norm_num⟩
    letI : Invertible (2 : QuadraticAlgebra ℚ 2 0) := invertibleTwoOfBaseField ℚ _
    WittRing.traceTransfer (K := ℚ) (L := QuadraticAlgebra ℚ 2 0) 1 ≠ 0 ∧
      ¬Function.Exact (WittRing.baseChange (K := ℚ) (L := QuadraticAlgebra ℚ 2 0))
        (WittRing.traceTransfer (K := ℚ)) := by
  let : Fact (¬IsSquare (2 : ℚ)) := ⟨by norm_num⟩
  have hω : (ω : QuadraticAlgebra ℚ 2 0) ∉ Set.range (algebraMap ℚ _) :=
    omega_notMem_range_algebraMap _ _
  have hω₂ : (ω : QuadraticAlgebra ℚ 2 0) * ω = algebraMap ℚ _ 2 := by
    simp [omega_mul_omega_eq_algebraMap]
  rw [Ne, WittRing.traceTransfer_one_eq_zero_iff hω hω₂,
    WittRing.exact_baseChange_traceTransfer_iff hω hω₂]
  norm_num

/-! ### `ℂ / ℝ` -/

/-- Over `ℂ = ℝ(i)`, trace transfer makes the sequence `W(ℝ) → W(ℂ) → W(ℝ)` exact, although the
trace does not vanish on `1`: the trace form `⟨2, -2⟩` is hyperbolic. -/
example :
    letI : Invertible (2 : ℂ) := invertibleTwoOfBaseField ℝ ℂ
    Function.Exact (WittRing.baseChange (K := ℝ) (L := ℂ)) (WittRing.traceTransfer (K := ℝ)) := by
  refine (WittRing.exact_baseChange_traceTransfer_iff (a := -1) (θ := Complex.I) ?_ (by simp)).mpr
    ⟨1, by norm_num⟩
  rintro ⟨r, hr⟩
  simpa using congrArg Complex.im hr

/-- **The exact sequence for `ℂ / ℝ`.** The kernel of scalar extension `W(ℝ) → W(ℂ)` is
`⟨1, 1⟩ · W(ℝ) = 2 · W(ℝ)`, which is `2ℤ` under `W(ℝ) ≅ ℤ`. Scharlau transfer `W(ℂ) → W(ℝ)` along
any nonzero functional is zero: its image is annihilated by `⟨1, 1⟩ = 2`, and `W(ℝ) ≅ ℤ` has no
`2`-torsion. For `s (x + i y) = y` this matches the hyperbolic form `(x, y) ↦ 2 x y` to which `s`
transfers `⟨1⟩`. -/
example (s : ℂ →ₗ[ℝ] ℝ) (hs : s ≠ 0) :
    letI : Invertible (2 : ℂ) := invertibleTwoOfBaseField ℝ ℂ
    RingHom.ker (WittRing.baseChange (K := ℝ) (L := ℂ)) = Ideal.span {2} ∧
      WittRing.scharlauTransfer s hs = 0 := by
  let : Invertible (2 : ℂ) := invertibleTwoOfBaseField ℝ ℂ
  have hI : Complex.I ∉ Set.range (algebraMap ℝ ℂ) := by
    rintro ⟨r, hr⟩
    simpa using congrArg Complex.im hr
  have hP : oneFoldPfisterClass (-1 : ℝˣ) = 2 := by
    rw [oneFoldPfisterClass_eq, neg_neg, RegularFormClass.mk_rankOne_one, map_one,
      one_add_one_eq_two]
  refine ⟨by rw [WittRing.ker_baseChange_quadraticExtension (a := -1) hI (by simp), hP], ?_⟩
  ext x
  have h := (WittRing.exact_scharlauTransfer_mul_oneFoldPfisterClass (a := -1) hI (by simp) s hs
    (WittRing.scharlauTransfer s hs x)).mpr ⟨x, rfl⟩
  have hsig := congrArg WittRing.signature h
  simp only [hP, map_mul, map_ofNat, map_zero] at hsig
  rw [zero_apply, ← WittRing.intCast_signature (WittRing.scharlauTransfer s hs x),
    (mul_eq_zero.mp hsig).resolve_left two_ne_zero, Int.cast_zero]

end TauCeti

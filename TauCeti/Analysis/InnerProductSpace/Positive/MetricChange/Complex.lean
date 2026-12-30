/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Naturality
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Canonical metric transports between `i`-invariant metrics

Let `W` be a complex vector space with a real inner product for which it is complete. A Hermitian
form on `W` is determined by its real part, a real bilinear form invariant under multiplication by
`i`. If `h` and `k` are two such forms with strictly positive Riesz operators, the canonical
transport from `h` to `k` (`ContinuousLinearMap.metricChangeBetween`) commutes with multiplication
by `i` (`ContinuousLinearMap.metricChangeBetween_I_smul`): multiplication by `i` is a real linear
change of coordinates preserving both forms, and the transport is natural
(`ContinuousLinearMap.metricChangeBetween_bilinearComp`). So the transport is complex linear.

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007, Chapter 1
  (positive square roots and congruences of inner products).
-/

public section

open InnerProductSpace

/-- The Riesz operator of a real bilinear form, written as Mathlib's `InnerProductSpace.Dual`
writes it. -/
local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

/-- **The canonical transport between `i`-invariant metrics is complex linear.** Let `W` be a
complex vector space with a real inner product for which it is complete. If the bilinear forms `h`
and `k` have strictly positive Riesz operators and are invariant under multiplication by `i`, the
canonical transport from `h` to `k` commutes with multiplication by `i`. -/
theorem ContinuousLinearMap.metricChangeBetween_I_smul {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    [ContinuousConstSMul ℂ W] {h k : W →L[ℝ] W →L[ℝ] ℝ}
    (hh : IsStrictlyPositive h♯) (hk : IsStrictlyPositive k♯)
    (hhI : ∀ v w, h (Complex.I • v) (Complex.I • w) = h v w)
    (hkI : ∀ v w, k (Complex.I • v) (Complex.I • w) = k v w) (v : W) :
    h.metricChangeBetween k (Complex.I • v) = Complex.I • h.metricChangeBetween k v := by
  -- Both forms are their own pullbacks along multiplication by `i`.
  let J := Complex.smulIEquiv W
  have hh' : h.bilinearComp (J : W →L[ℝ] W) (J : W →L[ℝ] W) = h := by
    ext v w
    simp [J, hhI]
  have hk' : k.bilinearComp (J : W →L[ℝ] W) (J : W →L[ℝ] W) = k := by
    ext v w
    simp [J, hkI]
  have := metricChangeBetween_bilinearComp h k J hh hk v
  rw [hh', hk', ContinuousLinearEquiv.eq_symm_apply] at this
  simpa [J] using this.symm

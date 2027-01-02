/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Naturality
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Canonical metric transports between `i`-invariant metrics

Let `W` be a complex vector space with a real inner product for which it is complete. A Hermitian
form on `W` is determined by its real part, a real bilinear form invariant under multiplication by
`i`. If `h` and `k` are two such forms with strictly positive Riesz operators, the canonical
transport from `h` to `k` (`ContinuousLinearMap.metricChangeBetween`) commutes with multiplication
by `i` (`ContinuousLinearMap.metricChangeBetween_I_smul`): multiplication by `i` is a real linear
change of coordinates preserving both forms, and the transport is natural
(`ContinuousLinearMap.metricChangeBetween_bilinearComp`). So the transport is a complex-linear
automorphism of `W` (`ContinuousLinearMap.complexMetricChangeBetweenEquiv`).

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007, Chapter 1
  (positive square roots and congruences of inner products).
-/

public section

open InnerProductSpace

/-- The Riesz operator of a real bilinear form, written as Mathlib's `InnerProductSpace.Dual`
writes it. -/
local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

namespace ContinuousLinearMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Module ℂ W]
  [IsScalarTower ℝ ℂ W] [ContinuousConstSMul ℂ W] {h k : W →L[ℝ] W →L[ℝ] ℝ}
  (hh : IsStrictlyPositive h♯) (hk : IsStrictlyPositive k♯)
  (hhI : ∀ v w, h (Complex.I • v) (Complex.I • w) = h v w)
  (hkI : ∀ v w, k (Complex.I • v) (Complex.I • w) = k v w)

include hh hk hhI hkI in
/-- **The canonical transport between `i`-invariant metrics is complex linear.** Let `W` be a
complex vector space with a real inner product for which it is complete. If the bilinear forms `h`
and `k` have strictly positive Riesz operators and are invariant under multiplication by `i`, the
canonical transport from `h` to `k` commutes with multiplication by `i`. -/
theorem metricChangeBetween_I_smul (v : W) :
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

variable (h k)

/-- The canonical transport from `h` to `k`, for bilinear forms on a complex vector space that are
invariant under multiplication by `i`, as a complex-linear automorphism. As a real-linear map it is
`ContinuousLinearMap.metricChangeBetween`. -/
noncomputable def complexMetricChangeBetweenEquiv : W ≃L[ℂ] W :=
  { h.metricChangeBetweenEquiv k hh hk with
    map_smul' := (h.metricChangeBetweenEquiv k hh hk : W →ₗ[ℝ] W).map_smul_of_map_I_smul fun v ↦ by
      simpa using metricChangeBetween_I_smul hh hk hhI hkI v }

/-- The complex-linear transport acts as the canonical transport. -/
@[simp]
theorem complexMetricChangeBetweenEquiv_apply (v : W) :
    h.complexMetricChangeBetweenEquiv k hh hk hhI hkI v = h.metricChangeBetween k v :=
  metricChangeBetweenEquiv_apply h k hh hk v

/-- The inverse of the transport from `h` to `k` is the transport from `k` to `h`. -/
@[simp]
theorem complexMetricChangeBetweenEquiv_symm :
    (h.complexMetricChangeBetweenEquiv k hh hk hhI hkI).symm =
      k.complexMetricChangeBetweenEquiv h hk hh hkI hhI := by
  ext v
  rw [ContinuousLinearEquiv.symm_apply_eq, complexMetricChangeBetweenEquiv_apply,
    complexMetricChangeBetweenEquiv_apply, metricChangeBetween_apply_metricChangeBetween k h hk hh]

/-- The transport from `h` to itself is the identity. -/
@[simp]
theorem complexMetricChangeBetweenEquiv_self :
    h.complexMetricChangeBetweenEquiv h hh hh hhI hhI = ContinuousLinearEquiv.refl ℂ W := by
  ext v
  simp [hh]

end ContinuousLinearMap

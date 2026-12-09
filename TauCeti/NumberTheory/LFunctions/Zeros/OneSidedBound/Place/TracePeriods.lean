/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Hermitian

/-!
# Periods of cyclotomic frame forms

On rational vectors the frame forms in complex place coordinates are scaled relative traces.
Suppose `I` times its conjugate contains the relative different. A frame form of scale `b`
with frame vector in `I⁻¹` then sends rational vectors whose selected coordinate is in `I⁻¹`,
diagonally embedded and scaled by `c`, into any module `Λ` over the quadratic integers
containing `b * c`. The Weil ideal is the motivating case. Without any ideal membership
conditions, the form still sends all scaled rational vectors to torsion points modulo `Λ`
when `b * c ∈ Λ`.

The period calculation is the trace step in
`New.Parameters.exists_isResolutionProduct_of_isTightFrame`, in
`New/Derivatives/Vacuum/TightFrames.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`.
-/

public noncomputable section

open Algebra NumberField NumberField.IsCMField
open scoped BigOperators ComplexConjugate nonZeroDivisors

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- In complex place coordinates, the linear form associated to a frame vector `w` in
coordinate `i` is the row with coefficients `b * conj (τ w)`. -/
def frameLinearForm {ι : Type*} (b : ℂ) (w : P.hostField s) (i : ι) :
    ((ZMod (P.q₁ s))ˣ × ι → ℂ) →L[ℂ] ℂ :=
  ∑ τ, (b * conj (P.hostEmbedding s τ w)) • ContinuousLinearMap.proj (R := ℂ) (τ, i)

/-- Evaluate the frame form by summing the contributions of the place coordinates. -/
@[simp] theorem frameLinearForm_apply {ι : Type*} (b : ℂ) (w : P.hostField s) (i : ι)
    (z : (ZMod (P.q₁ s))ˣ × ι → ℂ) :
    P.frameLinearForm s b w i z = ∑ τ, (b * conj (P.hostEmbedding s τ w)) * z (τ, i) := by
  simp [frameLinearForm]

/-- On the diagonal image of a rational vector scaled by `c`, the frame form is the relative
Hermitian trace in the selected coordinate, scaled by `b * c`. -/
theorem frameLinearForm_hostEmbedding {ι : Type*} (b c : ℂ) (w : P.hostField s) (i : ι)
    (x : ι → P.hostField s) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) =
      (b * c) * algebraMap P.baseField ℂ
        (trace P.baseField (P.hostField s) (x i * complexConj (P.hostField s) w)) := by
  rw [frameLinearForm_apply, ← sum_hostEmbedding_eq_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [map_mul]
  have hc : P.hostEmbedding s τ (complexConj (P.hostField s) w) =
      conj (P.hostEmbedding s τ w) :=
    complexEmbedding_complexConj (P.hostField s) (P.hostEmbedding s τ).toRingHom w
  rw [hc]
  ring

/-- A frame vector in the inverse fractional ideal of `I` takes the scaled period lattice
built from that ideal into `Λ` if `I` times its conjugate contains the relative different.
The scales of the form and the diagonal embedding combine to the one-variable period
`b * c ∈ Λ`. No tightness assumption is needed. -/
theorem frameLinearForm_hostEmbedding_mem {ι : Type*} {b c : ℂ} {Λ : Submodule (𝓞 P.baseField) ℂ}
    (hbc : b * c ∈ Λ) (I : Ideal (𝓞 (P.hostField s)))
    (hI : differentIdeal (𝓞 P.baseField) (𝓞 (P.hostField s)) ≤
      I * I.map (ringOfIntegersComplexConj (P.hostField s)).toRingHom)
    {w : P.hostField s} (hw : w ∈ (I : FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s))⁻¹)
    (i : ι) (x : ι → P.hostField s)
    (hx : x i ∈ (I : FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s))⁻¹) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) ∈ Λ := by
  obtain ⟨r, hr⟩ := I.trace_mul_complexConj_mem_of_differentIdeal_le hI hx hw
  rw [frameLinearForm_hostEmbedding, ← hr, mul_comm (b * c)]
  simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField ℂ]
    using Λ.smul_mem r hbc

/-- Even away from the period lattice, the frame form sends rational translates to torsion
points of the one-variable lattice. This uses only that the combined scale `b * c` is a period. -/
theorem frameLinearForm_hostEmbedding_mem_torsionPoints {ι : Type*} {b c : ℂ}
    {Λ : Submodule (𝓞 P.baseField) ℂ} (hbc : b * c ∈ Λ) (w : P.hostField s) (i : ι)
    (x : ι → P.hostField s) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) ∈
      (Λ.restrictScalars ℤ).torsionPoints := by
  let t := trace P.baseField (P.hostField s) (x i * complexConj (P.hostField s) w)
  obtain ⟨n, hn, hnint⟩ := exists_integral_multiples ℤ ℚ ({t} : Finset P.baseField)
  let r : 𝓞 P.baseField := ⟨n • t, hnint t (Finset.mem_singleton_self t)⟩
  refine Submodule.mem_torsionPoints_iff.mpr ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, ?_⟩
  have hmem : n • ((b * c) * algebraMap P.baseField ℂ t) ∈ Λ := by
    convert Λ.smul_mem r hbc using 1
    rw [Algebra.smul_def (R := 𝓞 P.baseField),
      IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField ℂ]
    simp [r, zsmul_eq_mul, mul_left_comm, mul_comm, mul_assoc]
  rw [frameLinearForm_hostEmbedding, Submodule.restrictScalars_mem]
  -- In the quotient, multiplication by `n` and `n.natAbs` have the same kernel.
  simpa only [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natAbs_nsmul_eq_zero,
    t] using hmem

end TauCeti.OneSidedBound.Parameters

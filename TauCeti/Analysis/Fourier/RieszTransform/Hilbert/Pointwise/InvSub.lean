/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Moment

/-!
# The Hilbert transform of a function divided by a linear factor

If the principal value `H f (x) = L` exists, `z ∈ ℂ` is not equal to `x` and `g(t) = f(t) / (t - z)`
is integrable, then the principal value of `g` at `x` exists and

`H g (x) = (x - z)⁻¹ (L + π⁻¹ ∫ g)`.

This inverts the moment formula `H(t g)(x) = x H g (x) - π⁻¹ ∫ g`: the existence of `H g (x)` is
part of the conclusion. It rests on the partial fraction
`1 / ((x - t) (t - z)) = (x - z)⁻¹ (1 / (x - t) + 1 / (t - z))`.

## Main results

* `MeasureTheory.IntegrableOn.hilbertTruncated_inv_sub_smul`: the identity of truncations.
* `TauCeti.HasHilbertTransformAt.inv_sub_smul`: the rule for the principal value.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (4.111), p. 160,
  for the moment formula.
* The division proofs use the truncation and limit arguments of `Moment.lean`
  (`IntegrableOn.hilbertTruncated_id_smul` and `HasHilbertTransformAt.pow_smul`), adapted there
  from B. Braams, [lean-SFIT](https://github.com/bjbraams/lean-SFIT),
  `SFIT/Hilbert/Basic/PrincipalValue.lean`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {L : E} {x : ℝ} {z : ℂ}

/-- The truncations of `g(t) = f(t) / (t - z)`: for `x ≠ z`, `ε > 0` and `g` integrable on
`{y | ε < |x - y|}`, `H^{(ε)} g (x) = (x - z)⁻¹ (H^{(ε)} f (x) + π⁻¹ ∫_{|x - t| > ε} g)`. -/
theorem _root_.MeasureTheory.IntegrableOn.hilbertTruncated_inv_sub_smul {ε : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t) {y : ℝ | ε < |x - y|})
    (hz : (x : ℂ) ≠ z) (hε : 0 < ε) :
    hilbertTruncated (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t) ε x = ((x : ℂ) - z)⁻¹ •
      (hilbertTruncated f ε x +
        π⁻¹ • ∫ y : ℝ in {y : ℝ | ε < |x - y|}, ((y : ℂ) - z)⁻¹ • f y) := by
  let g (t : ℝ) := ((t : ℂ) - z)⁻¹ • f t
  have hg : IntegrableOn g {y : ℝ | ε < |x - y|} := hf
  have hk := hg.inv_sub_smul_of_pos hε
  have ht := integrableOn_inv_sub_smul_smul_of_sub_eq (p := fun y ↦ y) (q := fun _ ↦ 1)
    hε.le (fun y ↦ (mul_one _).symm) hk (by simpa using hg)
  have hz' : IntegrableOn (fun y ↦ (x - y)⁻¹ • (z • g) y) {y : ℝ | ε < |x - y|} :=
    IntegrableOn.inv_sub_smul_of_pos (hg.smul z) hε
  -- Cancel the linear factor off the possible real pole.
  have heq : f =ᵐ[volume] (fun y ↦ y • g y) - z • g := by
    filter_upwards [(countable_singleton z.re).ae_notMem volume] with y hy
    have hy' : (y : ℂ) - z ≠ 0 := fun h ↦ hy (by simp [← sub_eq_zero.1 h])
    simp only [Pi.sub_apply, Pi.smul_apply, ← Complex.coe_smul, ← sub_smul]
    exact (smul_inv_smul₀ hy' (f y)).symm
  rw [hilbertTruncated_congr_ae heq, hilbertTruncated_sub ht hz',
    hg.hilbertTruncated_id_smul hε, hilbertTruncated_const_smul]
  rw [sub_right_comm, sub_add_cancel, ← Complex.coe_smul, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 hz)]

/-- **The Hilbert transform of a function divided by a linear factor.** If `H f (x) = L`, `x ≠ z`
and `g(t) = f(t) / (t - z)` is integrable, then `H g (x) = (x - z)⁻¹ (L + π⁻¹ ∫ g)`. -/
theorem HasHilbertTransformAt.inv_sub_smul (h : HasHilbertTransformAt f L x) (hz : (x : ℂ) ≠ z)
    (hf : Integrable fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t) :
    HasHilbertTransformAt (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ • f t)
      (((x : ℂ) - z)⁻¹ • (L + π⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • f t)) x := by
  rw [hasHilbertTransformAt_iff_tendsto] at h ⊢
  have hlim := hf.tendsto_integral_hilbertTruncation x
  refine ((h.add (hlim.const_smul π⁻¹)).const_smul ((x : ℂ) - z)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hf.integrableOn.hilbertTruncated_inv_sub_smul hz hε).symm

end TauCeti

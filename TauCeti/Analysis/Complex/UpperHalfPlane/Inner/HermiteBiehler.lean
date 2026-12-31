/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HermiteBiehler
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Meromorphic
import TauCeti.Analysis.Complex.IsolatedZero
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Meromorphic inner functions and Hermite–Biehler functions

For a Hermite–Biehler function `H` with reflection `H#(z) = conj (H (conj z))`, the quotient
`H# / H` is meromorphic inner (`TauCeti.IsHermiteBiehler.isMeromorphicInner`). Its zeros in the
upper half-plane are the conjugates of the zeros of `H` in the lower half-plane, with the same
multiplicities (`TauCeti.IsHermiteBiehler.meromorphicOrderAt_conj_div`,
`TauCeti.IsHermiteBiehler.analyticOrderAt_conj_div`). No hypothesis on the real
zeros of `H` is needed, since they are isolated.

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti

variable {H : ℂ → ℂ}

namespace IsHermiteBiehler

/-- **The quotient `H# / H` of a Hermite–Biehler function is meromorphic inner.** -/
theorem isMeromorphicInner (hH : IsHermiteBiehler H) :
    IsMeromorphicInner fun z ↦ conj (H (conj z)) / H z := by
  have hd := hH.differentiable
  have hd' : Differentiable ℂ fun z ↦ conj (H (conj z)) := fun z ↦
    differentiableAt_conj_conj_iff.2 (hd (conj z))
  refine IsUpperHalfPlaneInner.isMeromorphicInner ?_ fun z ↦
    (hd'.analyticAt z).meromorphicAt.div (hd.analyticAt z).meromorphicAt
  refine (hd'.differentiableOn.div hd.differentiableOn fun z hz ↦
    hH.ne_zero hz).isUpperHalfPlaneInner_of_ae_continuousWithinAt (S := 1)
    (fun z hz ↦ (hH.norm_div_lt_one hz).le) ?_
  filter_upwards [hd.ae_ofReal_ne_zero hH.ne_zero_fun] with x hx
  exact ⟨(hd'.continuous.continuousAt.div hd.continuous.continuousAt hx).continuousWithinAt,
    by simp [hx]⟩

/-- The order of `H# / H` at a point `z` of the upper half-plane is the order of `H` at `conj z`:
the zeros of `H# / H` there are the conjugates of the zeros of `H` in the lower half-plane, with the
same multiplicities. -/
theorem meromorphicOrderAt_conj_div (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) :
    meromorphicOrderAt (fun w ↦ conj (H (conj w)) / H w) z = meromorphicOrderAt H (conj z) := by
  have ha := hH.differentiable.analyticAt z
  have h := meromorphicOrderAt_mul_of_ne_zero (f := conj ∘ H ∘ conj) (ha.inv (hH.ne_zero hz))
    (inv_ne_zero (hH.ne_zero hz))
  rw [meromorphicOrderAt_conj_conj] at h
  rw [← h]
  congr 1
  ext w
  simp [div_eq_inv_mul]

/-- The analytic order of `H# / H` at a point `z` of the upper half-plane is that of `H` at
`conj z`. This is `TauCeti.IsHermiteBiehler.meromorphicOrderAt_conj_div` for analytic orders. -/
theorem analyticOrderAt_conj_div (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) :
    analyticOrderAt (fun w ↦ conj (H (conj w)) / H w) z = analyticOrderAt H (conj z) := by
  have h := hH.meromorphicOrderAt_conj_div hz
  rw [(hH.isMeromorphicInner.isUpperHalfPlaneInner.analyticAt hz).meromorphicOrderAt_eq,
    (hH.differentiable.analyticAt _).meromorphicOrderAt_eq] at h
  exact ENat.map_natCast_injective h

end IsHermiteBiehler

/-- For `λ` in the closed upper half-plane the Blaschke factor `(z - λ) / (z - conj λ)` is
meromorphic inner. For real `λ` it is the constant `1` on the upper half-plane. -/
theorem isMeromorphicInner_sub_div_sub_conj {l : ℂ} (hl : 0 ≤ l.im) :
    IsMeromorphicInner fun z ↦ (z - l) / (z - conj l) := by
  rcases hl.eq_or_lt with hl | hl
  · refine (Set.EqOn.isMeromorphicInner_iff (φ := 1) fun z hz ↦ ?_).2 isMeromorphicInner_one
    rw [conj_eq_iff_im.2 hl.symm]
    exact div_self (sub_ne_zero.2 fun h ↦ (ne_of_gt hz) (h ▸ hl.symm))
  · simpa using (isHermiteBiehler_sub_conj_iff.2 hl).isMeromorphicInner

end TauCeti

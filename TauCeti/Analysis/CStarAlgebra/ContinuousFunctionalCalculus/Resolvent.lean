/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Algebra.Algebra.Spectrum

/-!
# The resolvent in the continuous functional calculus

For an element `a` satisfying the predicate of a continuous functional calculus and a point `z` of
its resolvent set, the function `w ↦ (z - w)⁻¹` is continuous on the spectrum of `a`, and its
functional calculus is the resolvent `(z - a)⁻¹`. Likewise, for a scalar `k` with `1 + k a`
invertible, `a (1 + k a)⁻¹` is the image of `a` under the fractional linear function
`x ↦ x / (1 + k x)`.

## Main results

* `TauCeti.continuousOn_inv_sub_of_mem_resolventSet`: `w ↦ (z - w)⁻¹` is continuous on the
  spectrum of `a` for `z` in the resolvent set of `a`.
* `TauCeti.cfc_inv_sub_eq_resolvent`: `cfc (fun w ↦ (z - w)⁻¹) a = resolvent a z` for `z` in the
  resolvent set of `a`.
* `TauCeti.cfc_div_one_add_mul`: `cfc (fun x ↦ x / (1 + k x)) a = a (1 + k a)⁻¹` when
  `1 + k a` is invertible.
* `TauCeti.algebraMap_add_mul_cfc_div`: an invertible shift `z + a` cancels the denominator
  of `t ↦ k * f t / (z + t)` even when `f` is discontinuous. The scalars may form a semifield.
-/

public section

namespace TauCeti

/-- For `z` in the resolvent set of `a`, the function `w ↦ (z - w)⁻¹` is continuous on the
spectrum of `a`, since `z - w` does not vanish there. -/
theorem continuousOn_inv_sub_of_mem_resolventSet {R A : Type*} [Field R] [TopologicalSpace R]
    [IsTopologicalRing R] [ContinuousInv₀ R] [Ring A] [Algebra R A] {a : A} {z : R}
    (hz : z ∈ resolventSet R a) : ContinuousOn (fun w ↦ (z - w)⁻¹) (spectrum R a) :=
  (continuousOn_const.sub continuousOn_id).inv₀ fun w hw h0 =>
    hw ((sub_eq_zero.mp h0 : z = w) ▸ hz)

section

variable {R A : Type*} {p : A → Prop} [Field R] [StarRing R] [MetricSpace R]
  [IsTopologicalRing R] [ContinuousStar R] [ContinuousInv₀ R] [TopologicalSpace A] [Ring A]
  [StarRing A] [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- **The resolvent through the functional calculus.** For `z` in the resolvent set of
`a`, the functional calculus of `w ↦ (z - w)⁻¹` at `a` is the resolvent `(z - a)⁻¹`. -/
theorem cfc_inv_sub_eq_resolvent {a : A} {z : R} (hz : z ∈ resolventSet R a)
    (ha : p a := by cfc_tac) : cfc (fun w ↦ (z - w)⁻¹) a = resolvent a z := by
  have hne : ∀ w ∈ spectrum R a, z - w ≠ 0 := fun w hw h0 =>
    hw ((sub_eq_zero.mp h0 : z = w) ▸ hz)
  rw [cfc_inv (fun w ↦ z - w) a hne, cfc_sub (fun _ ↦ z) (fun w ↦ w) a, cfc_const z a,
    cfc_id' R a, resolvent]

/-- **The fractional linear function through the functional calculus.** For `a` with `1 + k a`
invertible, `a (1 + k a)⁻¹` is the image of `a` under the fractional linear function
`x ↦ x / (1 + k x)`. -/
theorem cfc_div_one_add_mul {a : A} {k : R} (hk : IsUnit (1 + k • a)) (ha : p a := by cfc_tac) :
    cfc (fun x : R ↦ x / (1 + k * x)) a = a * Ring.inverse (1 + k • a) := by
  have hne := spectrum.isUnit_one_add_smul_iff.1 hk
  simp_rw [div_eq_mul_inv]
  rw [cfc_mul (fun x : R ↦ x) (fun x ↦ (1 + k * x)⁻¹) a,
    cfc_inv (fun x : R ↦ 1 + k * x) a hne]
  simp [cfc_id' R a, cfc_const_add 1 (fun x : R ↦ k * x) a, cfc_const_mul_id k a]

end

variable {R A : Type*} {p : A → Prop} [Semifield R] [StarRing R] [MetricSpace R]
  [IsTopologicalSemiring R] [ContinuousStar R] [ContinuousInv₀ R] [TopologicalSpace A] [Ring A]
  [StarRing A] [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- Multiplying by an invertible shift cancels the denominator in the functional calculus.
The scalar factor `k` is independent of the shift. No continuity assumption on `f` is
needed: for nonzero `k`, the quotient is continuous on the spectrum exactly when `f` is. -/
theorem algebraMap_add_mul_cfc_div {a : A} {z : R} (hz : IsUnit (algebraMap R A z + a))
    (k : R) (f : R → R) :
    (algebraMap R A z + a) * cfc (fun t ↦ k * f t / (z + t)) a = k • cfc f a := by
  by_cases ha : p a
  swap
  · rw [cfc_apply_of_not_predicate _ ha, cfc_apply_of_not_predicate _ ha, mul_zero, smul_zero]
  have hs : ContinuousOn (fun t ↦ z + t) (spectrum R a) := continuousOn_const.add continuousOn_id
  have hshift : cfc (fun t : R ↦ z + t) a = algebraMap R A z + a := by
    simpa only [id_eq, cfc_id' R a ha] using cfc_const_add z (id : R → R) a continuousOn_id ha
  have hd := (isUnit_cfc_iff (fun t : R ↦ z + t) a hs ha).mp (by rwa [hshift])
  by_cases hf : ContinuousOn f (spectrum R a)
  swap
  · by_cases hk : k = 0
    · simp [hk]
    have hb : ¬ContinuousOn (fun t ↦ k * f t / (z + t)) (spectrum R a) := by
      intro h
      apply hf
      refine ((h.mul hs).div_const k).congr ?_
      intro t ht
      simp only [Pi.mul_apply]
      rw [div_mul_cancel₀ _ (hd t ht), mul_div_cancel_left₀ _ hk]
    rw [cfc_apply_of_not_continuousOn _ hb, cfc_apply_of_not_continuousOn _ hf, mul_zero,
      smul_zero]
  have hb : ContinuousOn (fun t ↦ k * f t / (z + t)) (spectrum R a) :=
    (continuousOn_const.mul hf).div hs hd
  rw [← hshift, ← cfc_const_mul k f a hf, ← cfc_mul (fun t : R ↦ z + t) _ a hs hb]
  exact cfc_congr fun t ht ↦ mul_div_cancel₀ _ (hd t ht)

end TauCeti

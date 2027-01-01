/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Field
public import TauCeti.Algebra.Order.Group.Lattice
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Module.Basic

/-!
# Absolute values and scalar multiplication in vector lattices

Absolute value commutes with scalar multiplication over an ordered field.
This shows that principal order ideals are closed under scalar multiplication.
Over an ordered ring, a finite combination `∑ i, b i • x i` is at most `∑ i, |b i| • |x i|`
(`Finset.sum_smul_le_sum_abs_smul_abs`). Hence it moves by at most `δ • ∑ i, |x i|` when each
coefficient moves by at most `δ` (`Finset.sum_smul_le_sum_smul_add_smul_sum_abs`), which
lets finitely many coefficient vectors approximate the suprema of combinations over a bounded
coefficient set. A linear map between vector lattices that commutes with absolute values commutes
with binary suprema (`LinearMap.map_sup_of_map_abs`), since `x ⊔ y = 2⁻¹ • (x + y + |y - x|)`.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Lattice E] [Module 𝕜 E] [PosSMulMono 𝕜 E]

/-- Absolute value of a scalar multiple in a lattice-ordered module. -/
@[simp]
protected theorem abs_smul (c : 𝕜) (x : E) : |c • x| = |c| • |x| := by
  have hnonneg (r : 𝕜) (hr : 0 ≤ r) : |r • x| = r • |x| := by
    rcases hr.eq_or_lt with rfl | hr
    · simp only [zero_smul, abs, neg_zero, sup_idem]
    have hs := (OrderIso.smulRight (β := E) hr).map_sup x (-x)
    simp only [OrderIso.smulRight_apply] at hs
    rw [abs, abs, hs, smul_neg]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact hnonneg c hc
  · rw [abs_of_nonpos hc, ← hnonneg (-c) (neg_nonneg.2 hc), neg_smul, abs_neg]

end TauCeti

/-- A finite combination of vectors is at most the combination of their absolute values with the
absolute values of the coefficients. -/
theorem Finset.sum_smul_le_sum_abs_smul_abs {𝕜 E ι : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module 𝕜 E]
    [PosSMulMono 𝕜 E] (s : Finset ι) (b : ι → 𝕜) (x : ι → E) :
    ∑ i ∈ s, b i • x i ≤ ∑ i ∈ s, |b i| • |x i| := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases le_total 0 (b i) with hb | hb
  · rw [abs_of_nonneg hb]
    exact smul_le_smul_of_nonneg_left (le_abs_self _) hb
  · rw [abs_of_nonpos hb, ← neg_smul_neg]
    exact smul_le_smul_of_nonneg_left (neg_le_abs _) (neg_nonneg.2 hb)

/-- Perturbing the coefficients of a finite combination by at most `δ` each raises it by at most
`δ` times the sum of the absolute values of the vectors. -/
theorem Finset.sum_smul_le_sum_smul_add_smul_sum_abs {𝕜 E ι : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module 𝕜 E]
    [PosSMulMono 𝕜 E] (s : Finset ι) {b c : ι → 𝕜} {δ : 𝕜} (hbc : ∀ i ∈ s, |b i - c i| ≤ δ)
    (x : ι → E) : ∑ i ∈ s, b i • x i ≤ ∑ i ∈ s, c i • x i + δ • ∑ i ∈ s, |x i| := by
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib, Finset.smul_sum]
  simp only [← sub_smul]
  refine (s.sum_smul_le_sum_abs_smul_abs _ x).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.2 (hbc i hi)) (abs_nonneg _)

/-- A linear map between vector lattices that commutes with absolute values commutes with binary
suprema. -/
theorem LinearMap.map_sup_of_map_abs {𝕜 E F : Type*} [DivisionSemiring 𝕜] [NeZero (2 : 𝕜)]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module 𝕜 E] [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [Module 𝕜 F] (J : E →ₗ[𝕜] F) (hJ : ∀ f, J |f| = |J f|) (f g : E) :
    J (f ⊔ g) = J f ⊔ J g := by
  rw [sup_eq_half_smul_add_add_abs_sub' 𝕜 f g, sup_eq_half_smul_add_add_abs_sub' 𝕜 (J f) (J g),
    map_smul, map_add, map_add, hJ, map_sub]

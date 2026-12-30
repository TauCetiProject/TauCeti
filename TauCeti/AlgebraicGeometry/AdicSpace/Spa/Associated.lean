/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
public import TauCeti.RingTheory.Huber.Pair
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-!
# Associates in a ring of integral elements

For a henselian Huber ring `A` with ring of integral elements `A⁺`, the values on
`Spa(A, A⁺)` determine the association class in `A⁺` of any element invertible in `A`.
-/

public section

open TauCeti.ValuationSpectrum

namespace TauCeti.Huber.IsRingOfIntegralElements

/-- If `t` is a unit in the henselian Huber ring `A`, then `t` and `s` are associated
in `A⁺` exactly when they have equal values at every point of `Spa(A, A⁺)`. -/
theorem associated_iff_forall_mem_spa {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] [IsHenselian A] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) {t s : Aplus} (ht : IsUnit (t : A)) :
    Associated t s ↔ ∀ v ∈ spa Aplus, v.valuation t = v.valuation s := by
  -- Both quotients use the same ambient units, so we construct them and check their inverses here.
  constructor
  · intro hassoc v hv
    have hle (a b : Aplus) (hab : a ∣ b) : v.valuation b ≤ v.valuation a := by
      obtain ⟨c, rfl⟩ := hab
      rw [Subring.coe_mul, valuation_le_iff]
      have hc := ((mem_spa_iff Aplus v).mp hv).2 c c.property
      simpa only [mul_one] using v.toValuativeRel.mul_vle_mul_right hc (a : A)
    exact le_antisymm (hle s t hassoc.dvd_dvd.2) (hle t s hassoc.dvd_dvd.1)
  · intro heq
    have hs : IsUnit (s : A) := by
      rw [isUnit_iff_forall_mem_spa_notMem_supp Aplus h.le_powerBoundedSubring (t : A)] at ht
      rw [isUnit_iff_forall_mem_spa_notMem_supp Aplus h.le_powerBoundedSubring (s : A)]
      intro v hv
      simpa only [mem_supp_iff, ← valuation_le_iff, heq v hv] using ht v hv
    obtain ⟨u, hu⟩ := ht
    obtain ⟨w, hw⟩ := hs
    have hts : (↑u⁻¹ : A) * s ∈ Aplus := h.mem_of_forall_vle_one fun v hv ↦ by
      apply (@Units.inv_mul_vle_one_iff A _ v.toValuativeRel u _).mpr
      rw [hu, ← valuation_le_iff]
      exact (heq v hv).ge
    have hst : (↑w⁻¹ : A) * t ∈ Aplus := h.mem_of_forall_vle_one fun v hv ↦ by
      apply (@Units.inv_mul_vle_one_iff A _ v.toValuativeRel w _).mpr
      rw [hw, ← valuation_le_iff]
      exact (heq v hv).le
    refine ⟨⟨⟨_, hts⟩, ⟨_, hst⟩, ?_, ?_⟩, ?_⟩
    · apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_one, ← hu, ← hw]
      rw [mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul]
    · apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_one, ← hu, ← hw]
      rw [mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul]
    · apply Subtype.ext
      rw [Subring.coe_mul, Units.val_mk, Subtype.coe_mk, ← hu, Units.mul_inv_cancel_left]

end TauCeti.Huber.IsRingOfIntegralElements

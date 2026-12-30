/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
public import TauCeti.RingTheory.Huber.Pair
import TauCeti.Algebra.Regular.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-!
# Divisibility and associates in a ring of integral elements

Let `A⁺` be a ring of integral elements of a Huber ring `A` and let `t ∈ A⁺` be a unit in `A`.

* `TauCeti.Huber.IsRingOfIntegralElements.dvd_iff_forall_mem_spa` detects divisibility by `t`
  in `A⁺` by comparing values on `Spa(A, A⁺)`.
* If `A` is henselian, `TauCeti.Huber.IsRingOfIntegralElements.associated_iff_forall_mem_spa`
  detects association with `t` in `A⁺` by equality of these values.

## References

* Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, §3.2, Lemma 3.20, for the
  application to pseudo-uniformizers.
-/

public section

open TauCeti.ValuationSpectrum

namespace TauCeti.Huber.IsRingOfIntegralElements

/-- If `t` is a unit in the Huber ring `A`, then `t` divides `s` in the ring of integral elements
`A⁺` exactly when the value of `s` is at most that of `t` at every point of `Spa(A, A⁺)`. -/
theorem dvd_iff_forall_mem_spa {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) {t s : Aplus} (ht : IsUnit (t : A)) :
    t ∣ s ↔ ∀ v ∈ spa Aplus, v.valuation s ≤ v.valuation t := by
  constructor
  · rintro ⟨c, rfl⟩ v hv
    rw [Subring.coe_mul, map_mul]
    exact mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_spa hv c.property)
  · intro hle
    obtain ⟨u, hu⟩ := ht
    have hmem : (↑u⁻¹ : A) * s ∈ Aplus := h.mem_of_forall_vle_one fun v hv ↦ by
      apply (@Units.inv_mul_vle_one_iff A _ v.toValuativeRel u _).mpr
      rw [hu, ← valuation_le_iff]
      exact hle v hv
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, ← hu, Units.mul_inv_cancel_left]

/-- If `t` is a unit in the henselian Huber ring `A`, then `t` and `s` are associated
in `A⁺` exactly when they have equal values at every point of `Spa(A, A⁺)`. -/
theorem associated_iff_forall_mem_spa {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] [IsHenselian A] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) {t s : Aplus} (ht : IsUnit (t : A)) :
    Associated t s ↔ ∀ v ∈ spa Aplus, v.valuation t = v.valuation s := by
  constructor
  · rintro ⟨u, rfl⟩ v hv
    have hu : v.valuation (u.val : A) = 1 :=
      valuation_units_eq_one_of_mem_spa hv (Units.map (Aplus.subtype : Aplus →* A) u)
        u.val.property (u⁻¹).val.property
    rw [Subring.coe_mul, map_mul, hu, mul_one]
  · intro heq
    have hs : IsUnit (s : A) := by
      rw [isUnit_iff_forall_mem_spa_notMem_supp Aplus h.le_powerBoundedSubring (t : A)] at ht
      rw [isUnit_iff_forall_mem_spa_notMem_supp Aplus h.le_powerBoundedSubring (s : A)]
      intro v hv
      simpa only [mem_supp_iff, ← valuation_le_iff, heq v hv] using ht v hv
    have hreg : IsLeftRegular t := by
      intro a b hab
      exact Subtype.ext (ht.isRegular.left (congrArg Subtype.val hab))
    exact hreg.associated_of_dvd_dvd
      ((h.dvd_iff_forall_mem_spa ht).mpr fun v hv ↦ (heq v hv).ge)
      ((h.dvd_iff_forall_mem_spa hs).mpr fun v hv ↦ (heq v hv).le)

end TauCeti.Huber.IsRingOfIntegralElements

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.Order.GaloisConnection.Closeds

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Submodules of a localized module are the saturated submodules

Let `f : M → N` be a localization of an `R`-module `M` at a submonoid `p`, and `S` the localization
of `R` at `p`. Localization of submodules is a retraction of the submodules of `M` onto the
submodules of `N` (`Submodule.localized'gi`). This file identifies the composite in the other
order: the preimage of the localization of `M'` is the `p`-saturation of `M'`. So the `S`-submodules
of `N` correspond to the `p`-saturated submodules of `M`.

For a domain `R` with fraction field `K` this is the bijection between the subspaces `V` of the
generic fibre `K ⊗ M` and the submodules of `M` with torsion-free quotient, `V ↦ V ∩ M`. It
preserves the rank.

## Main definitions

* `Submodule.saturatedOrderIso`: the order isomorphism `V ↦ f⁻¹(V)` from the `S`-submodules of `N`
  to the `p`-saturated submodules of `M`, with inverse `M' ↦ M'.localized' S p f`.

## Main results

* `Submodule.comap_localized'`: the preimage of the localization of `M'` is its saturation.
* `Submodule.localized'_saturation`: a submodule and its saturation have the same localization.
* `Submodule.comap_sup_of_isLocalizedModule`: the preimage of `V ⊔ W` is the saturation of the sum
  of the preimages.
* `Submodule.isClosed_saturation_nonZeroDivisors_iff`: `M'` is saturated for the nonzerodivisors of
  `R` if and only if `M ⧸ M'` is torsion-free.
* `Submodule.finrank_comap_of_isLocalizedModule`: `V` and its preimage have the same rank.
-/

public section

open Module
open scoped nonZeroDivisors

namespace Submodule

section CommSemiring

variable {R M N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N]
  (p : Submonoid R) [IsLocalization p S] (f : M →ₗ[R] N) [IsLocalizedModule p f]

/-- The elements of `M` that become elements of the localization of `M'` are the elements of the
saturation of `M'`. -/
theorem comap_localized' (M' : Submodule R M) :
    ((M'.localized' S p f).restrictScalars R).comap f = saturation p M' := by
  ext x
  simp only [mem_comap, restrictScalars_mem, mem_localized', mem_saturation_iff,
    IsLocalizedModule.mk'_eq_iff]
  constructor
  · rintro ⟨m, hm, s, hs⟩
    rw [Submonoid.smul_def, ← map_smul] at hs
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists p f).1 hs
    refine ⟨c * s, p.mul_mem c.2 s.2, ?_⟩
    rw [mul_smul, ← Submonoid.smul_def c, ← hc]
    exact M'.smul_mem _ hm
  · rintro ⟨r, hr, hrx⟩
    exact ⟨r • x, hrx, ⟨r, hr⟩, map_smul f r x⟩

/-- The preimage in `M` of an `S`-submodule of the localization `N` is saturated. -/
theorem isClosed_saturation_comap (V : Submodule S N) :
    (saturation p).IsClosed ((V.restrictScalars R).comap f) := by
  have h := (saturation p).isClosed_closure ((V.restrictScalars R).comap f)
  rwa [← comap_localized' S p f, (localized'gi S p f).l_u_eq] at h

/-- A submodule and its saturation have the same localization. -/
@[simp]
theorem localized'_saturation (M' : Submodule R M) :
    (saturation p M').localized' S p f = M'.localized' S p f := by
  rw [← comap_localized' S p f, (localized'gi S p f).l_u_eq]

/-- The preimage of the sum of two `S`-submodules of the localization `N` is the saturation of the
sum of the preimages. The sum of the preimages itself can be smaller. -/
theorem comap_sup_of_isLocalizedModule (V W : Submodule S N) :
    ((V ⊔ W).restrictScalars R).comap f =
      saturation p ((V.restrictScalars R).comap f ⊔ (W.restrictScalars R).comap f) := by
  rw [← comap_localized' S p f, (localized'gi S p f).gc.l_sup, (localized'gi S p f).l_u_eq,
    (localized'gi S p f).l_u_eq]

/-- The `S`-submodules of a localization `N` of `M` at `p` correspond to the `p`-saturated
submodules of `M`: a submodule `V` of `N` goes to its preimage in `M`, and a saturated submodule of
`M` goes to its localization. -/
def saturatedOrderIso : Submodule S N ≃o (saturation p : ClosureOperator (Submodule R M)).Closeds :=
  (localized'gi S p f).orderIsoCloseds (saturation p) fun M' ↦ (comap_localized' S p f M').symm

/-- The saturated submodule that corresponds to `V` is the preimage of `V`. -/
@[simp]
theorem coe_saturatedOrderIso_apply (V : Submodule S N) :
    (saturatedOrderIso S p f V : Submodule R M) = (V.restrictScalars R).comap f := by
  simp [saturatedOrderIso]

/-- The submodule of `N` that corresponds to a saturated submodule is its localization. -/
@[simp]
theorem saturatedOrderIso_symm_apply
    (M' : (saturation p : ClosureOperator (Submodule R M)).Closeds) :
    (saturatedOrderIso S p f).symm M' = (M' : Submodule R M).localized' S p f := by
  simp [saturatedOrderIso]

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A submodule is saturated for the nonzerodivisors of `R` if and only if its quotient module is
torsion-free. -/
theorem isClosed_saturation_nonZeroDivisors_iff {M' : Submodule R M} :
    (saturation R⁰).IsClosed M' ↔ IsTorsionFree R (M ⧸ M') :=
  ⟨fun h ↦ ⟨fun r hr ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem M' r).2
    (isClosed_saturation_iff.1 h r (isRegular_iff_mem_nonZeroDivisors.1 hr))⟩,
  fun h ↦ isClosed_saturation_iff.2 fun r hr ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem M' r).1
    (h.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.2 hr))⟩

/-- An `S`-submodule of a localization of `M` at nonzerodivisors and its preimage in `M` have the
same rank. -/
theorem finrank_comap_of_isLocalizedModule {S N : Type*} [CommRing S] [AddCommGroup N] [Module R N]
    [Algebra R S] [Module S N] [IsScalarTower R S N] {p : Submonoid R} [IsLocalization p S]
    (hp : p ≤ R⁰) (f : M →ₗ[R] N) [IsLocalizedModule p f] (V : Submodule S N) :
    finrank R ((V.restrictScalars R).comap f) = finrank S V := by
  rw [← IsLocalizedModule.finrank_eq p (((V.restrictScalars R).comap f).toLocalized' S p f) hp,
    ← IsLocalization.finrank_eq S p hp, (localized'gi S p f).l_u_eq]

end CommRing

end Submodule

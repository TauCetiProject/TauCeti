/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Order.GaloisConnection.Closeds

import Mathlib.LinearAlgebra.Dimension.Localization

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
* `Submodule.localized'_map_of_commutes`: localization of submodules commutes with images.
* `Submodule.comap_sup_eq_saturation_sup_comap`: the preimage of `V ⊔ W` is the saturation of the
  sum of the preimages.
* `Submodule.lift_rank_localized'` and `Submodule.finrank_localized'`: for a localization at
  nonzerodivisors, `M'` and its localization have the same rank.
* `Submodule.lift_rank_comap_of_isLocalizedModule` and
  `Submodule.finrank_comap_of_isLocalizedModule`: `V` and its preimage have the same rank.
* `Submodule.baseChange_eq_localized'`: for the localization `M → S ⊗ M`, the localization of `M'`
  is the submodule `M'.baseChange S` spanned by `M'`.
* `Submodule.baseChange_comap_mk`: an `S`-submodule of `S ⊗ M` is spanned by its preimage in `M`.
* `Submodule.comap_mk_baseChange`: the vectors of `M` in the submodule of `S ⊗ M` spanned by `M'`
  form the saturation of `M'`.
* `Submodule.finrank_baseChange_of_isLocalization`: `M'` and the submodule of `S ⊗ M` that it spans
  have the same rank.
-/

public section

open Module
open scoped nonZeroDivisors TensorProduct

namespace Submodule

section CommSemiring

variable {R M N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N]
  (p : Submonoid R) [IsLocalization p S] (f : M →ₗ[R] N) [IsLocalizedModule p f]

/-- The elements of `M` that become elements of the localization of `M'` are the elements of the
saturation of `M'`. -/
@[simp]
theorem comap_localized' (M' : Submodule R M) :
    ((M'.localized' S p f).restrictScalars R).comap f = saturation p M' := by
  ext x
  simp only [mem_comap, restrictScalars_mem, map_mem_localized'_iff, mem_saturation_iff,
    Subtype.exists, exists_prop]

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
theorem comap_sup_eq_saturation_sup_comap (V W : Submodule S N) :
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

/-- The image of a submodule under a linear map commutes with localization, for any commuting square
whose vertical arrows are localization maps. This is `Submodule.localized'_comap_of_commutes` for
images instead of preimages. -/
theorem localized'_map_of_commutes {M₂ N₂ : Type*} [AddCommMonoid M₂] [AddCommMonoid N₂]
    [Module R M₂] [Module R N₂] [Module S N₂] [IsScalarTower R S N₂] (f₂ : M₂ →ₗ[R] N₂)
    [IsLocalizedModule p f₂] (u : M →ₗ[R] M₂) (v : N →ₗ[S] N₂) (h : ∀ x, v (f x) = f₂ (u x))
    (M' : Submodule R M) :
    (M'.map u).localized' S p f₂ = (M'.localized' S p f).map v := by
  simp only [localized'_eq_span, map_span, map_coe, Set.image_image, h]

end CommSemiring

section BaseChange

variable {R M : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [Module R M]
  [Algebra R S] (p : Submonoid R) [IsLocalization p S]

/-- The `S`-submodule of `S ⊗ M` spanned by `M'` is the localization of `M'` for the localization
`M → S ⊗ M`. -/
theorem baseChange_eq_localized' (M' : Submodule R M) :
    M'.baseChange S = M'.localized' S p (TensorProduct.mk R S M 1) := by
  rw [localized'_eq_span, baseChange_eq_span, map_coe]

variable {S}

include p in
/-- For a localization `S` of `R`, every `S`-submodule `V` of `S ⊗ M` is spanned by the vectors of
`M` that lie in `V`. For a domain `R` with fraction field `S` this is the statement that `M ∩ V`
spans `V`. -/
theorem baseChange_comap_mk (V : Submodule S (S ⊗[R] M)) :
    ((V.restrictScalars R).comap (TensorProduct.mk R S M 1)).baseChange S = V := by
  rw [baseChange_eq_localized' S p]
  exact (localized'gi S p (TensorProduct.mk R S M 1)).l_u_eq V

variable (S)

/-- For a localization `S` of `R` at `p`, the vectors of `M` that lie in the `S`-submodule of
`S ⊗ M` spanned by `M'` form the `p`-saturation of `M'`. -/
theorem comap_mk_baseChange (M' : Submodule R M) :
    ((M'.baseChange S).restrictScalars R).comap (TensorProduct.mk R S M 1) = saturation p M' := by
  rw [baseChange_eq_localized' S p, comap_localized']

end BaseChange

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A submodule `M'` of `M` and its localization at nonzerodivisors have the same rank, as
cardinals. -/
theorem lift_rank_localized'.{uM, uN} {M : Type uM} [AddCommGroup M] [Module R M] (S : Type*)
    {N : Type uN} [CommRing S] [AddCommGroup N] [Module R N] [Algebra R S] [Module S N]
    [IsScalarTower R S N] {p : Submonoid R} [IsLocalization p S] (hp : p ≤ R⁰) (f : M →ₗ[R] N)
    [IsLocalizedModule p f] (M' : Submodule R M) :
    Cardinal.lift.{uM} (Module.rank S (M'.localized' S p f)) =
      Cardinal.lift.{uN} (Module.rank R M') := by
  rw [← IsLocalizedModule.lift_rank_eq p (M'.toLocalized' S p f) hp, IsLocalization.rank_eq S p hp]

/-- A submodule `M'` of `M` and its localization at nonzerodivisors have the same finite rank. -/
theorem finrank_localized' (S : Type*) {N : Type*} [CommRing S] [AddCommGroup N] [Module R N]
    [Algebra R S] [Module S N] [IsScalarTower R S N] {p : Submonoid R} [IsLocalization p S]
    (hp : p ≤ R⁰) (f : M →ₗ[R] N) [IsLocalizedModule p f] (M' : Submodule R M) :
    finrank S (M'.localized' S p f) = finrank R M' := by
  simpa [finrank] using congrArg Cardinal.toNat (lift_rank_localized' S hp f M')

/-- An `S`-submodule of a localization of `M` at nonzerodivisors and its preimage in `M` have the
same rank, as cardinals. -/
theorem lift_rank_comap_of_isLocalizedModule.{uM, uN} {M : Type uM} [AddCommGroup M] [Module R M]
    {S : Type*} {N : Type uN} [CommRing S] [AddCommGroup N] [Module R N] [Algebra R S] [Module S N]
    [IsScalarTower R S N] {p : Submonoid R} [IsLocalization p S] (hp : p ≤ R⁰) (f : M →ₗ[R] N)
    [IsLocalizedModule p f] (V : Submodule S N) :
    Cardinal.lift.{uN} (Module.rank R ((V.restrictScalars R).comap f)) =
      Cardinal.lift.{uM} (Module.rank S V) := by
  rw [← lift_rank_localized' S hp f, (localized'gi S p f).l_u_eq]

/-- An `S`-submodule of a localization of `M` at nonzerodivisors and its preimage in `M` have the
same finite rank. -/
theorem finrank_comap_of_isLocalizedModule {S N : Type*} [CommRing S] [AddCommGroup N] [Module R N]
    [Algebra R S] [Module S N] [IsScalarTower R S N] {p : Submonoid R} [IsLocalization p S]
    (hp : p ≤ R⁰) (f : M →ₗ[R] N) [IsLocalizedModule p f] (V : Submodule S N) :
    finrank R ((V.restrictScalars R).comap f) = finrank S V := by
  simpa [finrank] using congrArg Cardinal.toNat (lift_rank_comap_of_isLocalizedModule hp f V)

/-- For a localization `S` of `R` at nonzerodivisors, a submodule `M'` of `M` and the `S`-submodule
of `S ⊗ M` that it spans have the same finite rank. -/
theorem finrank_baseChange_of_isLocalization {S : Type*} [CommRing S] [Algebra R S]
    {p : Submonoid R} [IsLocalization p S] (hp : p ≤ R⁰) (M' : Submodule R M) :
    finrank S (M'.baseChange S) = finrank R M' := by
  rw [baseChange_eq_localized' S p, finrank_localized' S hp]

end CommRing

end Submodule

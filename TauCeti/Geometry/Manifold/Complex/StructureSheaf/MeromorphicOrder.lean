/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.MeromorphicGerm
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.DiscreteValuationRing
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Localizing the holomorphic stalk and comparing order filtrations

On the complex line, inverting a centered chart coordinate in the holomorphic stalk
at `a` gives the field of meromorphic germs. This combines the uniformizer theorem in
`StructureSheaf.DiscreteValuationRing` with the fraction field identification in
`StructureSheaf.MeromorphicGerm`.

* `mem_orderGE_iff_existsUnique_coordinate_zpow_mul` identifies the meromorphic germs of
  order at least `n` with the holomorphic stalk multiplied by `(z - a) ^ n`, for every
  integer `n`. A negative exponent gives the corresponding bound on poles.
* `mem_pow_ker_eval_iff_toMeromorphicGerms_mem_orderGE` identifies powers of the ideal of
  germs vanishing at `a` with the nonnegative steps of this filtration.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §1.
-/

public section

open scoped ContDiff Manifold
open TauCeti TauCeti.meromorphicGerms

namespace OpenPartialHomeomorph

variable {a : ℂ}

/-- The field of meromorphic germs is the localization of the holomorphic stalk
away from the centered coordinate of any holomorphic chart. -/
instance isLocalizationAway_holomorphicCoordinateGerm
    (e : OpenPartialHomeomorph ℂ ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ)
    (ha : a ∈ e.source) :
    IsLocalization.Away (e.holomorphicCoordinateGerm he a ha) (meromorphicGerms ℂ a) :=
  (e.irreducible_holomorphicCoordinateGerm he a ha).isLocalizationAway_fractionRing

end OpenPartialHomeomorph

namespace TauCeti.holomorphicStructureSheaf

variable {a : ℂ}

/-- A meromorphic germ has order at least `n` iff it is `(z - a) ^ n` times the
restriction of a unique holomorphic germ at `a`. -/
theorem mem_orderGE_iff_existsUnique_coordinate_zpow_mul (φ : meromorphicGerms ℂ a) (n : ℤ) :
    φ ∈ orderGE a n ↔ ∃! s, coordinate a ^ n * toMeromorphicGerms a s = φ := by
  have he : φ ∈ orderGE a n ↔ coordinate a ^ (-n) * φ ∈ (toMeromorphicGerms a).range := by
    rw [← coordinate_zpow_mul_mem_orderGE_iff φ (-n) n, neg_add_cancel, mem_orderGE,
      mem_range_toMeromorphicGerms_iff_order_nonneg, WithTop.coe_zero]
  have hu := zpow_ne_zero n (coordinate_ne_zero a)
  rw [he, zpow_neg, RingHom.mem_range]
  simp_rw [← eq_inv_mul_iff_mul_eq₀ hu]
  exact (toMeromorphicGerms_injective a).existsUnique_iff_exists.symm

/-- A holomorphic germ belongs to the `n`th power of the kernel of evaluation at `a`
exactly when its restriction has meromorphic order at least `n`. -/
theorem mem_pow_ker_eval_iff_toMeromorphicGerms_mem_orderGE
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk a) (n : ℕ) :
    s ∈ RingHom.ker (eval 𝓘(ℂ) ℂ a) ^ n ↔ toMeromorphicGerms a s ∈ orderGE a n := by
  let e := OpenPartialHomeomorph.refl ℂ
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ := StructureGroupoid.id_mem_maximalAtlas _
  have ha : a ∈ e.source := Set.mem_univ _
  rw [e.ker_eval_eq_span_holomorphicCoordinateGerm he a ha, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, mem_orderGE_iff_existsUnique_coordinate_zpow_mul, zpow_natCast]
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, toMeromorphicGerms_holomorphicCoordinateGerm_refl]
    exact ⟨y, rfl, fun z hz ↦ toMeromorphicGerms_injective a
      (mul_left_cancel₀ (pow_ne_zero _ (coordinate_ne_zero a)) hz)⟩
  · rintro ⟨y, hy, _⟩
    refine ⟨y, toMeromorphicGerms_injective a ?_⟩
    rw [map_mul, map_pow, toMeromorphicGerms_holomorphicCoordinateGerm_refl, hy]

end TauCeti.holomorphicStructureSheaf

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup

/-!
# Periodic mapping classes

The Nielsen–Thurston classification separates a mapping class into finite-order (periodic),
reducible and pseudo-Anosov classes. This file records the first basic interface for periodic
mapping classes on the smooth mapping class group `Mod(M)`:

* `Mod(M).IsPeriodic` is `IsOfFinOrder`: some positive power is the identity.
* A finite-order relative diffeomorphism represents a periodic mapping class, and its mapping
  class order divides the order of the representative.
* A finite-order orientation-preserving relative diffeomorphism represents a periodic element of
  the orientation-preserving subgroup `Mod⁺(M) = orientationPreserving o`.

The converse (a periodic mapping class has a finite-order representative) is the Nielsen
realization problem and is not asserted here.

## Main results

* `TauCeti.MappingClassGroup.IsPeriodic`: finite-order/periodic mapping classes.
* `TauCeti.MappingClassGroup.isPeriodic_mk_of_isOfFinOrder`: a finite-order representative gives a
  periodic class.
* `TauCeti.MappingClassGroup.orderOf_mk_dvd`: the class order divides the representative order.
* `TauCeti.MappingClassGroup.isOfFinOrder_mk_in_orientationPreserving`: a finite-order
  orientation-preserving representative gives a periodic element of `Mod⁺(M)`.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

namespace MappingClassGroup

/-- A mapping class is **periodic** (finite-order) when it has finite order. -/
def IsPeriodic (φ : MappingClassGroup I M) : Prop := IsOfFinOrder φ

/-- `IsPeriodic` is definitionally `IsOfFinOrder`. -/
@[simp]
theorem isPeriodic_iff_isOfFinOrder {φ : MappingClassGroup I M} :
    IsPeriodic φ ↔ IsOfFinOrder φ := Iff.rfl

/-- The identity mapping class is periodic. -/
@[simp]
theorem isPeriodic_one : IsPeriodic (1 : MappingClassGroup I M) := by
  rw [isPeriodic_iff_isOfFinOrder]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, zero_lt_one, pow_one 1⟩

/-- A mapping class is periodic exactly when its inverse is periodic. -/
@[simp]
theorem isPeriodic_inv_iff {φ : MappingClassGroup I M} : IsPeriodic φ⁻¹ ↔ IsPeriodic φ := by
  rw [isPeriodic_iff_isOfFinOrder, isPeriodic_iff_isOfFinOrder, isOfFinOrder_inv_iff]

/-- A power of a mapping class is periodic exactly when the class is periodic, except for the
zero power, which is always the identity. -/
@[simp]
theorem isPeriodic_pow_iff {φ : MappingClassGroup I M} {n : ℕ} :
    IsPeriodic (φ ^ n) ↔ IsPeriodic φ ∨ n = 0 := by
  rw [isPeriodic_iff_isOfFinOrder, isPeriodic_iff_isOfFinOrder]
  exact isOfFinOrder_pow

/-- A conjugate of a periodic mapping class is periodic. -/
theorem IsPeriodic.conj {φ : MappingClassGroup I M} (h : IsPeriodic φ)
    (g : MappingClassGroup I M) : IsPeriodic (g * φ * g⁻¹) := by
  rw [isPeriodic_iff_isOfFinOrder] at h ⊢
  exact IsConj.isOfFinOrder (isConj_iff.mpr ⟨g, rfl⟩) h

/-- A finite-order relative diffeomorphism represents a periodic mapping class. -/
theorem isPeriodic_mk_of_isOfFinOrder {f : RelativeDiff I M ∞ (I.boundary M)}
    (hf : IsOfFinOrder f) : IsPeriodic (mk I M f) := by
  obtain ⟨n, hn, hfn⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  rw [isPeriodic_iff_isOfFinOrder]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hfn, map_one]⟩

/-- The order of the mapping class of a relative diffeomorphism divides the order of the
diffeomorphism. -/
theorem orderOf_mk_dvd (f : RelativeDiff I M ∞ (I.boundary M)) :
    orderOf (mk I M f) ∣ orderOf f := by
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← map_pow, pow_orderOf_eq_one, map_one]

variable {ι : Type*} [Fintype ι]

/-- A finite-order orientation-preserving relative diffeomorphism represents a periodic element of
`Mod⁺(M)`. -/
theorem isOfFinOrder_mk_in_orientationPreserving {o : Manifold.Orientation I M ι}
    {f : RelativeDiff I M ∞ (I.boundary M)} (hf : IsOfFinOrder f)
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o (f : Diff I M ∞) x) :
    IsOfFinOrder (⟨mk I M f, mk_mem_orientationPreserving ho⟩ : orientationPreserving o) := by
  obtain ⟨n, hn, hfn⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  apply Subtype.ext
  simpa [Subgroup.coe_pow] using congrArg (mk I M) hfn

/-- The order of the class in `Mod⁺(M)` divides the order of an orientation-preserving
representative. -/
theorem orderOf_mk_in_orientationPreserving_dvd {o : Manifold.Orientation I M ι}
    {f : RelativeDiff I M ∞ (I.boundary M)}
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o (f : Diff I M ∞) x) :
    orderOf (⟨mk I M f, mk_mem_orientationPreserving ho⟩ : orientationPreserving o) ∣
      orderOf f := by
  rw [Subgroup.orderOf_mk]
  exact orderOf_mk_dvd f

end MappingClassGroup

end TauCeti

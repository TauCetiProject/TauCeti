/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Commutator
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.TensorIdeal

/-!
# Central series of closed subgroups of an affine group

Let `H` be a commutative Hopf algebra, the coordinate ring of an affine group `G`. A Hopf ideal
`I` cuts out the closed subgroup `V(I)`, and larger ideals cut out smaller subgroups. This file
defines, in Hopf-algebra coordinates, when a sequence `I 0, I 1, …` of Hopf ideals cuts out a
descending central series

`G = V(I 0) ⊇ V(I 1) ⊇ ⋯`, with `[G, V(I n)] ⊆ V(I (n + 1))`.

The condition is stated with the coordinate morphism of the commutator,
`HopfAlgebra.commutatorAlgHom : H → H ⊗ H`, whose two tensor factors are the two commutator
variables: the commutator morphism `G × V(I n) → G` factors through `V(I (n + 1))` exactly when
the commutator coordinate map carries `I (n + 1)` into `H ⊗ I n`, the ideal of `G × V(I n)`.
This is the analogue for Hopf ideals of Mathlib's `Subgroup.IsDescendingCentralSeries`, and it
is the scheme-theoretic condition: it is equivalent to the commutator inclusion on points
over every commutative value algebra, not only over fields.

## Main declarations

* `TauCeti.HopfIdeal.IsDescendingCentralSeries`: a sequence of Hopf ideals cutting out a
  descending central series of closed subgroups.
* `TauCeti.HopfIdeal.isDescendingCentralSeries_iff_forall_commutator_le`: the functor-of-points
  characterization.
* `TauCeti.HopfIdeal.IsDescendingCentralSeries.isDescendingCentralSeries_quotientPointsSubgroup`:
  on points over every commutative value algebra, the subgroups cut out form a descending
  central series in Mathlib's sense.
* `TauCeti.HopfIdeal.IsDescendingCentralSeries.isNormal`: the members of a central series are
  normal.
* `TauCeti.HopfIdeal.IsDescendingCentralSeries.isCentral`: the last member before the trivial
  subgroup is central.
* `TauCeti.HopfIdeal.IsDescendingCentralSeries.isNilpotent_points`: if a descending central
  series reaches the trivial subgroup, every group of points is nilpotent.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 6 (nilpotent algebraic groups and their
  central series) and Proposition 14.21.
-/

public section

open WithConv
open scoped commutatorElement

namespace TauCeti

universe u v w

namespace HopfIdeal

variable {R : Type u} {H : Type v}
variable [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]

/-- A sequence `I` of Hopf ideals cuts out a descending central series of closed subgroups of
the affine group represented by `H` when `I 0 = ⊥`, so that the series starts at the whole group,
and the coordinate morphism of the commutator carries `I (n + 1)` into `H ⊗ I n` for every `n`.

The first tensor factor of `HopfAlgebra.commutatorAlgHom` is the unrestricted commutator
variable, so the right tensor ideal is the ideal of `G × V(I n)` and the condition says
`[G, V(I n)] ⊆ V(I (n + 1))`. This mirrors Mathlib's `Subgroup.IsDescendingCentralSeries`; as
there, the terms are not assumed to be nested. -/
def IsDescendingCentralSeries (I : ℕ → HopfIdeal R H) : Prop :=
  I 0 = ⊥ ∧ ∀ n,
    Ideal.map (HopfAlgebra.commutatorAlgHom (R := R) (H := H)).toRingHom (I (n + 1)).toIdeal ≤
      Ideal.rightTensorIdeal (R := R) (A := H) (I n).toIdeal

/-- The central-series condition restated as the defining ideal inclusions. -/
theorem isDescendingCentralSeries_def (I : ℕ → HopfIdeal R H) :
    IsDescendingCentralSeries I ↔ I 0 = ⊥ ∧ ∀ n,
      Ideal.map (HopfAlgebra.commutatorAlgHom (R := R) (H := H)).toRingHom (I (n + 1)).toIdeal ≤
        Ideal.rightTensorIdeal (R := R) (A := H) (I n).toIdeal :=
  Iff.rfl

/-- A sequence of Hopf ideals is a descending central series exactly when it starts at the zero
ideal and the coordinate commutator of each element of `I (n + 1)` belongs to `H ⊗ I n`. -/
theorem isDescendingCentralSeries_iff_commutator_mem (I : ℕ → HopfIdeal R H) :
    IsDescendingCentralSeries I ↔ I 0 = ⊥ ∧ ∀ n, ∀ ⦃x : H⦄, x ∈ I (n + 1) →
      HopfAlgebra.commutatorAlgHom (R := R) (H := H) x ∈
        Ideal.rightTensorIdeal (R := R) (A := H) (I n).toIdeal := by
  simp only [isDescendingCentralSeries_def, Ideal.map_le_iff_le_comap]
  -- Membership in the comap ideal is, by definition, membership of the image.
  rfl

namespace IsDescendingCentralSeries

variable {I : ℕ → HopfIdeal R H}

/-- A descending central series starts at the whole group. -/
theorem zero_eq_bot (hI : IsDescendingCentralSeries I) : I 0 = ⊥ :=
  hI.1

/-- In a descending central series the coordinate commutator of an element of `I (n + 1)`
belongs to `H ⊗ I n`. -/
theorem commutator_mem (hI : IsDescendingCentralSeries I) (n : ℕ) {x : H}
    (hx : x ∈ I (n + 1)) :
    HopfAlgebra.commutatorAlgHom (R := R) (H := H) x ∈
      Ideal.rightTensorIdeal (R := R) (A := H) (I n).toIdeal :=
  ((isDescendingCentralSeries_iff_commutator_mem I).mp hI).2 n hx

end IsDescendingCentralSeries

end HopfIdeal

namespace HopfIdeal

open _root_.TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {I : ℕ → HopfIdeal R H}

/-- On points over every commutative value algebra, a descending central series of Hopf ideals
cuts out subgroups with `[G(A), V(I n)(A)] ≤ V(I (n + 1))(A)`. -/
theorem IsDescendingCentralSeries.commutator_quotientPointsSubgroup_le
    (hI : IsDescendingCentralSeries I) (n : ℕ) (A : CommAlgCat.{w} R) :
    ⁅(⊤ : Subgroup (HopfAlgebra.points (R := R) (H := H) A)), quotientPointsSubgroup H (I n) A⁆ ≤
      quotientPointsSubgroup H (I (n + 1)) A := by
  rw [Subgroup.commutator_le]
  intro g _ h hh
  rw [mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [← HopfAlgebra.productMap_comp_commutatorAlgHom (R := R) (H := H) g h]
  exact productMap_apply_eq_zero_of_mem_rightTensorIdeal H (I n) A g hh (hI.commutator_mem n hx)

variable (I) in
/-- A sequence of Hopf ideals is a descending central series exactly when it starts at the zero
ideal and, over every commutative value algebra, commutators of arbitrary points with points of
`V(I n)` lie in `V(I (n + 1))`. -/
theorem isDescendingCentralSeries_iff_forall_commutator_le :
    IsDescendingCentralSeries I ↔ I 0 = ⊥ ∧ ∀ (n : ℕ) (A : CommAlgCat.{v} R),
      ⁅(⊤ : Subgroup (HopfAlgebra.points (R := R) (H := H) A)),
          quotientPointsSubgroup H (I n) A⁆ ≤ quotientPointsSubgroup H (I (n + 1)) A := by
  refine ⟨fun hI ↦ ⟨hI.zero_eq_bot, fun n A ↦ hI.commutator_quotientPointsSubgroup_le n A⟩,
    fun hI ↦ (isDescendingCentralSeries_iff_commutator_mem I).mpr ⟨hI.1, fun n x hx ↦ ?_⟩⟩
  rw [mem_rightTensorIdeal_iff_forall_productMap_apply_eq_zero]
  intro A g h hh
  have hmem := hI.2 n A (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hh)
  rw [mem_quotientPointsSubgroup_iff] at hmem
  exact (AlgHom.congr_fun
    (HopfAlgebra.productMap_comp_commutatorAlgHom (R := R) (H := H) g h) x).trans (hmem x hx)

/-- A member of a descending central series that lies below its successor is a normal Hopf
ideal: the closed subgroups in a nested central series are normal. -/
theorem IsDescendingCentralSeries.isNormal (hI : IsDescendingCentralSeries I) {n : ℕ}
    (hn : I n ≤ I (n + 1)) : (I n).IsNormal := by
  rw [isNormal_iff_quotientPointsSubgroup_normal]
  refine fun A ↦ ⟨fun h hh g ↦ ?_⟩
  have hcomm : ⁅g, h⁆ ∈ quotientPointsSubgroup H (I n) A :=
    quotientPointsSubgroup_le_of_le H hn A (hI.commutator_quotientPointsSubgroup_le n A
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hh))
  have hconj : g * h * g⁻¹ = ⁅g, h⁆ * h := by
    rw [commutatorElement_def, inv_mul_cancel_right]
  rw [hconj]
  exact Subgroup.mul_mem _ hcomm hh

/-- On points over every commutative value algebra, a descending central series of Hopf ideals
cuts out a descending central series of subgroups, in the sense of Mathlib's
`Subgroup.IsDescendingCentralSeries`. -/
theorem IsDescendingCentralSeries.isDescendingCentralSeries_quotientPointsSubgroup
    (hI : IsDescendingCentralSeries I) (A : CommAlgCat.{w} R) :
    Subgroup.IsDescendingCentralSeries fun n ↦ quotientPointsSubgroup H (I n) A := by
  refine ⟨(quotientPointsSubgroup_eq_of_eq H hI.zero_eq_bot A).trans
    (quotientPointsSubgroup_bot H A), fun h n hh g ↦ ?_⟩
  rw [← commutatorElement_inv]
  exact inv_mem (hI.commutator_quotientPointsSubgroup_le n A
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hh))

/-- If the member after `I n` of a descending central series is the augmentation ideal, that is, the
trivial closed subgroup, then `I n` cuts out a central subgroup. -/
theorem IsDescendingCentralSeries.isCentral (hI : IsDescendingCentralSeries I) {n : ℕ}
    (hn : I (n + 1) = HopfIdeal.augmentation R H) : (I n).IsCentral := by
  refine (isCentral_iff_forall_isCentralPoint H _).mpr fun A h hh ↦
    (HopfAlgebra.isCentralPoint_def h).mpr fun B _ _ φ g ↦ ?_
  have hcomm := hI.commutator_quotientPointsSubgroup_le n (CommAlgCat.of R B)
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top g)
      (mapValue_mem_quotientPointsSubgroup H (I n) φ hh))
  rw [hn] at hcomm
  exact (commutatorElement_eq_one_iff_commute.mp
    (eq_one_of_mem_quotientPointsSubgroup_augmentation H _ hcomm)).symm

/-- If a descending central series of Hopf ideals reaches the augmentation ideal, that is, the
trivial closed subgroup, then the group of points over every commutative value algebra is
nilpotent. -/
theorem IsDescendingCentralSeries.isNilpotent_points (hI : IsDescendingCentralSeries I) {n : ℕ}
    (hn : I n = HopfIdeal.augmentation R H) (A : CommAlgCat.{w} R) :
    Group.IsNilpotent (HopfAlgebra.points (R := R) (H := H) A) := by
  rw [Subgroup.nilpotent_iff_finite_descending_central_series]
  exact ⟨n, _, hI.isDescendingCentralSeries_quotientPointsSubgroup A,
    (quotientPointsSubgroup_eq_of_eq H hn A).trans ((Subgroup.eq_bot_iff_forall _).mpr
      fun g hg ↦ eq_one_of_mem_quotientPointsSubgroup_augmentation H A hg)⟩

end HopfIdeal

end TauCeti

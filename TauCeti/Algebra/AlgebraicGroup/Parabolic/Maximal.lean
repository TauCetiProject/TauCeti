/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Connected

/-!
# Maximal parabolic subgroups

A *maximal parabolic subgroup* of an affine algebraic group `G` over a field is a maximal element
among the parabolic subgroups of `G` other than `G`. On defining Hopf ideals inclusions are reversed
and `G` is cut out by `⊥`, so this is minimality among the nonzero Hopf ideals that define parabolic
subgroups.

In a smooth connected affine group over any field, for instance a reductive group, every proper
parabolic subgroup `P` is contained in a maximal one. The reason is that parabolic subgroups are
smooth and connected (`TauCeti.HopfIdeal.IsParabolic.geometricallyConnected`), and a smooth
connected closed subgroup has larger dimension than every smooth closed subgroup properly contained
in it.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalParabolic`: the predicate of being a maximal parabolic subgroup.
* `TauCeti.HopfIdeal.isMaximalParabolic_conjugate_iff`: it is invariant under conjugation by a
  rational point.
* `TauCeti.HopfIdeal.IsParabolic.exists_isMaximalParabolic_le`: every proper parabolic subgroup is
  contained in a maximal parabolic subgroup.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.16.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49.
-/

public section

namespace TauCeti.HopfIdeal

universe u v

/-- A Hopf ideal defines a **maximal parabolic subgroup** when it is minimal among the nonzero Hopf
ideals that define parabolic subgroups. Inclusions of subgroups are reversed on defining ideals and
the whole group is cut out by `⊥`, so the subgroup is maximal among the proper parabolic
subgroups. -/
def IsMaximalParabolic (k : Type u) [Field k] (H : _root_.CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] (I : HopfIdeal k H) : Prop :=
  Minimal (fun J : HopfIdeal k H ↦ IsParabolic k H J ∧ J ≠ ⊥) I

/-- A closed subgroup is a maximal parabolic subgroup exactly when it is parabolic and proper, and
no proper parabolic subgroup is strictly larger. -/
theorem isMaximalParabolic_iff (k : Type u) [Field k] (H : _root_.CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] (I : HopfIdeal k H) :
    IsMaximalParabolic k H I ↔ IsParabolic k H I ∧ I ≠ ⊥ ∧
      ∀ J : HopfIdeal k H, IsParabolic k H J → J ≠ ⊥ → J ≤ I → I ≤ J :=
  ⟨fun h ↦ ⟨h.prop.1, h.prop.2, fun _ hJ hJ' ↦ h.le_of_le ⟨hJ, hJ'⟩⟩,
    fun ⟨hI, hI', h⟩ ↦ ⟨⟨hI, hI'⟩, fun J hJ ↦ h J hJ.1 hJ.2⟩⟩

namespace IsMaximalParabolic

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k H]
  {I : HopfIdeal k H}

/-- A maximal parabolic subgroup is parabolic. -/
theorem isParabolic (hI : IsMaximalParabolic k H I) : IsParabolic k H I :=
  ((isMaximalParabolic_iff k H I).mp hI).1

/-- A maximal parabolic subgroup is a proper subgroup. -/
theorem ne_bot (hI : IsMaximalParabolic k H I) : I ≠ ⊥ :=
  ((isMaximalParabolic_iff k H I).mp hI).2.1

/-- A proper parabolic subgroup containing a maximal parabolic subgroup is equal to it. -/
theorem eq_of_le (hI : IsMaximalParabolic k H I) {J : HopfIdeal k H} (hJ : IsParabolic k H J)
    (hJ' : J ≠ ⊥) (hJI : J ≤ I) : J = I :=
  hJI.antisymm (((isMaximalParabolic_iff k H I).mp hI).2.2 J hJ hJ' hJI)

end IsMaximalParabolic

section Conjugation

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The conjugate of a maximal parabolic subgroup by a rational point is a maximal parabolic
subgroup. -/
theorem IsMaximalParabolic.conjugate {I : HopfIdeal k H}
    (hI : IsMaximalParabolic k (_root_.CommHopfAlgCat.of k H) I) (g : WithConv (H →ₐ[k] k)) :
    IsMaximalParabolic k (_root_.CommHopfAlgCat.of k H) (I.conjugate g) := by
  refine (isMaximalParabolic_iff _ _ _).mpr ⟨hI.isParabolic.conjugate g,
    mt conjugate_eq_bot_iff.mp hI.ne_bot, fun J hJ hJ' hJI ↦ ?_⟩
  have h := hI.eq_of_le (hJ.conjugate g⁻¹) (mt conjugate_eq_bot_iff.mp hJ')
    ((conjugate_le_iff_le_conjugate_inv J I g⁻¹).mpr (by rwa [inv_inv]))
  rw [← h, conjugate_conjugate_inv]

/-- Being a maximal parabolic subgroup is invariant under conjugation by a rational point. -/
@[simp]
theorem isMaximalParabolic_conjugate_iff (I : HopfIdeal k H) (g : WithConv (H →ₐ[k] k)) :
    IsMaximalParabolic k (_root_.CommHopfAlgCat.of k H) (I.conjugate g) ↔
      IsMaximalParabolic k (_root_.CommHopfAlgCat.of k H) I :=
  ⟨fun hI ↦ by simpa using hI.conjugate g⁻¹, fun hI ↦ hI.conjugate g⟩

end Conjugation

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k G]
  {P : HopfIdeal k G}

/-- **Every proper parabolic subgroup is contained in a maximal one**, for a smooth
geometrically connected affine group over any field, for instance a reductive group. On defining
Hopf ideals, inclusions are reversed and the whole group is `⊥`. -/
theorem IsParabolic.exists_isMaximalParabolic_le (hP : IsParabolic k G.obj P) (hP' : P ≠ ⊥)
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj) :
    ∃ Q ≤ P, IsMaximalParabolic k G.obj Q := by
  obtain ⟨Q, ⟨⟨hQ, hQP⟩, hmin⟩⟩ := exists_minimal_of_smooth_of_connected
    (fun Q : HopfIdeal k G ↦ (IsParabolic k G.obj Q ∧ Q ≠ ⊥) ∧ Q ≤ P)
    (fun hQ ↦ hQ.1.1.smooth)
    (fun hQ ↦ geometricallyConnectedCommHopfAlgProperty.connectedSpace
      (hQ.1.1.geometricallyConnected hG))
    ⟨P, ⟨hP, hP'⟩, le_rfl⟩
  exact ⟨Q, hQP, hQ, fun R hR hRQ ↦ hmin ⟨hR, hRQ.trans hQP⟩ hRQ⟩

end TauCeti.HopfIdeal

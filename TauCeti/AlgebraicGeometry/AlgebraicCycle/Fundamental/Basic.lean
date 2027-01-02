/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.Topology.Sober

/-!
# Fundamental cycles of locally Noetherian schemes

The fundamental cycle has one term for each irreducible component, with coefficient the
length of the local ring at its generic point. These terms are locally finite even when the
scheme has infinitely many components. The support consists of all generic points.

Adapted from the GromovWitten contributors' [CycleGluing.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/CycleGluing.lean#L185-L250)
under Apache 2.0.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

open Classical in
/-- The fundamental cycle of a locally Noetherian scheme, with the scheme-theoretic
multiplicities at its generic points. -/
noncomputable def fundamentalCycle (X : Scheme.{u}) [IsLocallyNoetherian X] :
    AlgebraicCycle X ℤ where
  toFun x := if x ∈ genericPoints X then
    ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat : ℤ) else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    obtain ⟨t, ht, hfin⟩ := locallyFinite_closure_genericPoints (X := X) x
    refine ⟨t, ht, (hfin.image Subtype.val).subset ?_⟩
    rintro y ⟨hy, hne⟩
    have hg : y ∈ genericPoints X := by
      by_contra h
      exact hne (ite_eq_right h)
    exact ⟨⟨y, hg⟩, ⟨y, subset_closure (Set.mem_singleton y), hy⟩, rfl⟩

open Classical in
/-- The coefficient at a generic point is the length of the local ring, and all other
coefficients vanish. -/
theorem fundamentalCycle_apply (x : X) :
    fundamentalCycle X x = if x ∈ genericPoints X then
      ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat : ℤ) else 0 :=
  (rfl)

/-- The fundamental cycle has positive coefficient exactly at the generic points. -/
theorem fundamentalCycle_pos_iff (x : X) : 0 < fundamentalCycle X x ↔ x ∈ genericPoints X := by
  rw [fundamentalCycle_apply]
  split_ifs with hx
  · have : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
      krullDimLE_of_coheight_le (Order.coheight_eq_zero.mpr
        (TauCeti.isMax_iff_mem_genericPoints.mpr hx)).le
    have : IsArtinianRing (X.presheaf.stalk x) :=
      IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have hlen : IsFiniteLength (X.presheaf.stalk x) (X.presheaf.stalk x) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    exact iff_of_true (by
      exact_mod_cast ENat.toNat_pos (Module.length_pos_iff.mpr inferInstance).ne'
        (Module.length_ne_top_iff.mpr hlen)) hx
  · simp [hx]

/-- The support of the fundamental cycle consists of the generic points of the components. -/
theorem support_fundamentalCycle (X : Scheme.{u}) [IsLocallyNoetherian X] :
    X.fundamentalCycle.support = genericPoints X := by
  ext x
  refine ⟨fun h ↦ ?_, fun h ↦ ((fundamentalCycle_pos_iff x).mpr h).ne'⟩
  by_contra hx
  exact h (by rw [fundamentalCycle_apply, ite_eq_right hx])

/-- For an integral scheme, the fundamental cycle is the generic point with multiplicity one. -/
theorem fundamentalCycle_eq_single_genericPoint [IsIntegral X] [DecidableEq X] :
    fundamentalCycle X = Function.locallyFinsuppWithin.single (genericPoint X) 1 := by
  ext x
  rw [fundamentalCycle_apply, genericPoints_eq_singleton, Set.mem_singleton_iff,
    Function.locallyFinsuppWithin.single_apply]
  split_ifs with h
  · subst x
    have : IsField (X.presheaf.stalk (genericPoint X)) := Field.toIsField X.functionField
    let := this.toField
    rw [Module.length_eq_one, ENat.toNat_one, Nat.cast_one]
  · rfl

end AlgebraicGeometry.Scheme

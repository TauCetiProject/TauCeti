/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter

/-!
# Real roots and inversion sets of a Cartan datum

Let `D` be a Cartan datum with simple roots `αᵢ ∈ X` and Weyl group `W`. The real roots of `D` are
the translates `w αᵢ ∈ X`. Each of them is positive or negative, that is, it or its negative is a
sum of simple roots. The inversion set of `w ∈ W` is the set of the positive real roots that `w`
sends to negative ones.

Nothing is assumed of the type of the Cartan matrix or of the index type. Real roots and inversion
sets of a realization over a field are in
`TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealRoot`; here they live in the weight
lattice `X` of the datum.

## Main definitions

* `TauCeti.CartanDatum.realRoots`: the Weyl group translates of the simple roots.
* `TauCeti.CartanDatum.inversionSet`: the positive real roots made negative by `w`.

## Main results

* `TauCeti.CartanDatum.mem_closure_or_neg_mem_closure_of_mem_realRoots`: a real root is positive or
  negative.
* `TauCeti.CartanDatum.root_mem_inversionSet_iff`: `αᵢ` is an inversion of `w` exactly when `i` is a
  right descent of `w`.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  §1.7 and §5.6.
-/

public section

open Set

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)
  [DecidableEq ι]

/-- The real roots of a Cartan datum: the Weyl group translates `w αᵢ` of the simple roots. -/
def realRoots : Set X := {β | ∃ (w : D.weylGroup) (i : ι), D.weightAction w (D.root i) = β}

/-- The inversion set of `w`: the positive real roots `β` such that `w β` is negative. -/
def inversionSet (w : D.weylGroup) : Set X :=
  {β | β ∈ D.realRoots ∧ β ∈ AddSubmonoid.closure (range D.root) ∧
    -D.weightAction w β ∈ AddSubmonoid.closure (range D.root)}

theorem realRoots_def :
    D.realRoots = {β | ∃ (w : D.weylGroup) (i : ι), D.weightAction w (D.root i) = β} := (rfl)

theorem inversionSet_def (w : D.weylGroup) :
    D.inversionSet w = {β | β ∈ D.realRoots ∧ β ∈ AddSubmonoid.closure (range D.root) ∧
      -D.weightAction w β ∈ AddSubmonoid.closure (range D.root)} := (rfl)

variable {D}

theorem mem_realRoots_iff {β : X} :
    β ∈ D.realRoots ↔ ∃ (w : D.weylGroup) (i : ι), D.weightAction w (D.root i) = β := Iff.rfl

theorem mem_inversionSet_iff {w : D.weylGroup} {β : X} :
    β ∈ D.inversionSet w ↔ β ∈ D.realRoots ∧ β ∈ AddSubmonoid.closure (range D.root) ∧
      -D.weightAction w β ∈ AddSubmonoid.closure (range D.root) := Iff.rfl

variable (D)

@[simp]
theorem root_mem_realRoots (i : ι) : D.root i ∈ D.realRoots := ⟨1, i, by simp⟩

/-- The real roots are stable under the Weyl group. -/
@[simp]
theorem weightAction_mem_realRoots_iff (w : D.weylGroup) {β : X} :
    D.weightAction w β ∈ D.realRoots ↔ β ∈ D.realRoots := by
  exact ⟨fun ⟨v, i, h⟩ ↦ ⟨w⁻¹ * v, i, by simp [h]⟩, fun ⟨v, i, h⟩ ↦ ⟨w * v, i, by simp [h]⟩⟩

/-- The real roots are stable under the simple reflections. -/
@[simp]
theorem reflection_mem_realRoots_iff (i : ι) {β : X} :
    D.reflection i β ∈ D.realRoots ↔ β ∈ D.realRoots := by
  rw [← D.weightAction_weylCoxeterSystem_simple, weightAction_mem_realRoots_iff]

/-- The negative of a real root is a real root. -/
@[simp]
theorem neg_mem_realRoots_iff {β : X} : -β ∈ D.realRoots ↔ β ∈ D.realRoots := by
  have h {β : X} (hβ : β ∈ D.realRoots) : -β ∈ D.realRoots := by
    obtain ⟨w, i, rfl⟩ := hβ
    exact ⟨_, i, D.weightAction_mul_simple_root w i⟩
  exact ⟨fun hβ ↦ neg_neg β ▸ h hβ, h⟩

/-- A real root is nonzero. -/
theorem ne_zero_of_mem_realRoots {β : X} (hβ : β ∈ D.realRoots) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact (LinearEquiv.map_ne_zero_iff _).mpr (D.linearIndependent_root.ne_zero i)

/-- **Sign dichotomy of real roots**: a real root is positive or negative. -/
theorem mem_closure_or_neg_mem_closure_of_mem_realRoots {β : X} (hβ : β ∈ D.realRoots) :
    β ∈ AddSubmonoid.closure (range D.root) ∨ -β ∈ AddSubmonoid.closure (range D.root) := by
  obtain ⟨w, i, rfl⟩ := hβ
  rw [weightAction_root_mem_closure_iff, neg_weightAction_root_mem_closure_iff]
  exact (em _).symm

/-- A simple root `αᵢ` is an inversion of `w` exactly when `i` is a right descent of `w`. -/
@[simp]
theorem root_mem_inversionSet_iff {w : D.weylGroup} {i : ι} :
    D.root i ∈ D.inversionSet w ↔ D.weylCoxeterSystem.IsRightDescent w i := by
  rw [mem_inversionSet_iff, D.neg_weightAction_root_mem_closure_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨D.root_mem_realRoots i,
    AddSubmonoid.subset_closure (mem_range_self i), h⟩⟩

/-- The identity has no inversions. -/
@[simp]
theorem inversionSet_one : D.inversionSet 1 = ∅ :=
  eq_empty_of_forall_notMem fun _ hβ ↦ D.ne_zero_of_mem_realRoots hβ.1
    (D.eq_zero_of_mem_closure_of_neg_mem hβ.2.1 (by simpa using hβ.2.2))

end TauCeti.CartanDatum

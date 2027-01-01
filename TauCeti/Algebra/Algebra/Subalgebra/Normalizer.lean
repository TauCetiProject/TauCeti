/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer

/-!
# Units of a subalgebra normalizing it

Let `C` be a subalgebra of a `k`-algebra `A`. A unit `x` of `A` may *normalize* `C`, in the sense
that `x c x⁻¹ ∈ C` for every `c ∈ C`, or it may normalize the group `C.toSubmonoid.units` of the
units of `A` which lie in `C` together with their inverses. This file compares the two notions.

When `C` is finite-dimensional over a field `k`, conjugation by `x` maps `C` into itself exactly
when it stabilizes `C` (`Submodule.mem_stabilizer_iff_forall_smul_mem`, for the conjugation action
of `ConjAct Aˣ`), so conjugation by `x⁻¹` then maps `C` into itself as well, and `x`
normalizes the group of units of `C`. When moreover `C` is a
field, its nonzero elements are its units, and `x` normalizes `C` exactly when it normalizes the
group of units of `C` (`Subalgebra.mem_normalizer_units_iff`). This is the comparison between a
nonsplit Cartan subalgebra of `End_k V` and the corresponding nonsplit Cartan subgroup of
`GL_k(V)`, as in Serre's study of the Galois images of elliptic curves. It does not apply to split
Cartan subalgebras, which are not fields.

## Main results

* `Subalgebra.mem_normalizer_units_of_forall_conj_mem`: a unit that conjugates a finite-dimensional
  subalgebra into itself normalizes its units.
* `Subalgebra.mem_normalizer_units_iff`: a unit normalizes a finite-dimensional field subalgebra
  exactly when it normalizes its units.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. **15** (1972), §2.
-/

public section

open Pointwise

namespace Subalgebra

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- If conjugation by a unit `x` of `A` maps a finite-dimensional subalgebra `C` into itself, then
`x` normalizes the group of units of `C`. -/
theorem mem_normalizer_units_of_forall_conj_mem {C : Subalgebra k A} [FiniteDimensional k C]
    {x : Aˣ} (h : ∀ c ∈ C, (x : A) * c * ↑x⁻¹ ∈ C) :
    x ∈ Subgroup.normalizer (C.toSubmonoid.units : Set Aˣ) := by
  -- conjugation by `x` maps the finite-dimensional `C` into, hence onto, itself; so it stabilizes
  -- `C`, and conjugation by `x⁻¹` maps `C` into itself too
  have hx : ConjAct.toConjAct x ∈ MulAction.stabilizer (ConjAct Aˣ) (toSubmodule C) :=
    Submodule.mem_stabilizer_iff_forall_smul_mem.mpr fun c hc ↦ by
      simpa [ConjAct.units_smul_def] using h c hc
  have hinv (c : A) (hc : c ∈ C) : ↑x⁻¹ * c * x ∈ C := by
    simpa [ConjAct.units_smul_def] using
      Submodule.mem_stabilizer_iff_forall_smul_mem.mp (inv_mem hx) c hc
  refine Subgroup.mem_normalizer_iff.mpr fun u ↦ ?_
  simp only [Submonoid.mem_units_iff, Units.val_mul, mul_inv_rev, inv_inv]
  refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun hu ↦ ⟨?_, ?_⟩⟩
  · simpa [mul_assoc] using h _ hu.1
  · simpa [mul_assoc] using h _ hu.2
  · simpa [mul_assoc] using hinv _ hu.1
  · simpa [mul_assoc] using hinv _ hu.2

/-- **Normalizing a field subalgebra is normalizing its units.** A unit `x` of `A` normalizes the
group of units of a finite-dimensional subalgebra `C` which is a field exactly when conjugation by
`x` maps `C` into itself. -/
theorem mem_normalizer_units_iff {C : Subalgebra k A} (hC : IsField C) [FiniteDimensional k C]
    {x : Aˣ} :
    x ∈ Subgroup.normalizer (C.toSubmonoid.units : Set Aˣ) ↔ ∀ c ∈ C, (x : A) * c * ↑x⁻¹ ∈ C := by
  constructor
  · intro hx c hc
    obtain rfl | hc0 := eq_or_ne c 0
    · simp
    -- a nonzero element of the field `C` is a unit of `A` lying in `C` with its inverse
    obtain ⟨d, hd⟩ := hC.mul_inv_cancel (a := ⟨c, hc⟩) fun h ↦ hc0 (congrArg Subtype.val h)
    have hcd : c * d = 1 := congrArg Subtype.val hd
    have hdc : (d : A) * c = 1 := by
      simpa [hcd] using congrArg Subtype.val (hC.mul_comm d ⟨c, hc⟩)
    let u : Aˣ := ⟨c, d, hcd, hdc⟩
    exact ((Subgroup.mem_normalizer_iff.mp hx u).mp ⟨hc, d.property⟩).1
  · exact mem_normalizer_units_of_forall_conj_mem

end Subalgebra

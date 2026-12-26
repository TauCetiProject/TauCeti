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
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Units of a subalgebra normalizing it

Let `C` be a subalgebra of a `k`-algebra `A`. A unit `x` of `A` may *normalize* `C`, in the sense
that `x c x⁻¹ ∈ C` for every `c ∈ C`, or it may normalize the group `C.toSubmonoid.units` of the
units of `A` which lie in `C` together with their inverses. This file compares the two notions.

When `C` is finite-dimensional over a field `k`, conjugation by `x` is an injective `k`-linear
endomorphism of `C`, hence onto, so conjugation by `x⁻¹` maps `C` into itself as well
(`Subalgebra.inv_mul_mul_mem_of_forall_mul_mul_inv_mem`). When moreover `C` is a field, its
nonzero elements are its units, and `x` normalizes `C` exactly when it normalizes the group of
units of `C` (`Subalgebra.mem_normalizer_units_iff`). This is the comparison between a nonsplit
Cartan subalgebra of `End_k V` and the corresponding nonsplit Cartan subgroup of `GL_k(V)`, as in
Serre's study of the Galois images of elliptic curves. It does not apply to split Cartan
subalgebras, which are not fields.

## Main results

* `Subalgebra.inv_mul_mul_mem_of_forall_mul_mul_inv_mem`: a unit normalizing a finite-dimensional
  subalgebra has an inverse normalizing it.
* `Subalgebra.mem_normalizer_units_iff`: a unit normalizes a finite-dimensional field subalgebra
  exactly when it normalizes its units.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. **15** (1972), §2.
-/

public section

namespace Subalgebra

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- **Conjugation preserving a finite-dimensional subalgebra is onto it.** If conjugation by a unit
`x` maps a finite-dimensional subalgebra `C` into itself, then so does conjugation by `x⁻¹`. -/
theorem inv_mul_mul_mem_of_forall_mul_mul_inv_mem {C : Subalgebra k A} [FiniteDimensional k C]
    {x : Aˣ} (h : ∀ c ∈ C, (x : A) * c * ↑x⁻¹ ∈ C) {c : A} (hc : c ∈ C) :
    ↑x⁻¹ * c * x ∈ C := by
  -- conjugation by `x` is an injective `k`-linear endomorphism of `C`, hence onto
  let φ : C →ₗ[k] C :=
    { toFun c := ⟨x * c * ↑x⁻¹, h c c.property⟩
      map_add' a b := Subtype.ext (by simp [mul_add, add_mul])
      map_smul' r a := Subtype.ext (by simp) }
  have hφ : Function.Injective φ := fun a b hab ↦ Subtype.ext (by
    simpa [φ] using congrArg Subtype.val hab)
  obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.mp hφ ⟨c, hc⟩
  have hd' : (x : A) * d * ↑x⁻¹ = c := congrArg Subtype.val hd
  rw [← hd']
  simp [mul_assoc]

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
  · intro h
    refine Subgroup.mem_normalizer_iff.mpr fun u ↦ ?_
    simp only [Submonoid.mem_units_iff, Units.val_mul, mul_inv_rev, inv_inv]
    refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun hu ↦ ⟨?_, ?_⟩⟩
    · simpa [mul_assoc] using h _ hu.1
    · simpa [mul_assoc] using h _ hu.2
    · simpa [mul_assoc] using inv_mul_mul_mem_of_forall_mul_mul_inv_mem h hu.1
    · simpa [mul_assoc] using inv_mul_mul_mem_of_forall_mul_mul_inv_mem h hu.2

end Subalgebra

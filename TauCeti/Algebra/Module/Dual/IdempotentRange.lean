/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Maps fixed by precomposition with an idempotent

Let `A` be a commutative semiring, `M` and `D` be `A`-modules, and `e` be an idempotent
endomorphism of `M`. Precomposition with `e` sends a linear map `f : M →ₗ[A] D` to `f ∘ₗ e`.
The submodule `fixedByPrecomp e` consists of the maps `f` with `f ∘ₗ e = f`. Restriction to
`range e` identifies this submodule with the linear maps `range e →ₗ[A] D`. The inverse sends
a map `l` to `l ∘ₗ e.rangeRestrict`.

## Main definitions

* `Module.End.fixedByPrecomp`: the maps `f` with `f ∘ₗ e = f`, as a submodule.
* `TauCeti.fixedByPrecompEquivRange`: the linear equivalence from `Module.End.fixedByPrecomp e`
  to the linear maps `range e →ₗ[A] D`.

## Main results

* `TauCeti.mem_fixedByPrecomp`: membership in `Module.End.fixedByPrecomp e` is the equation
  `f ∘ₗ e = f`.
* `TauCeti.fixedByPrecompEquivRange_apply`: the forward map restricts a map to `range e`.
* `TauCeti.fixedByPrecompEquivRange_symm_apply`: the inverse map composes with `e.rangeRestrict`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*,
  Grundlehren der mathematischen Wissenschaften 335, Springer, 2006,
  Section 2.8, Proposition, p. 23.
-/

public section

namespace TauCeti

section Precomp

variable {A : Type*} [CommSemiring A] {M D : Type*} [AddCommMonoid M] [Module A M]
  [AddCommMonoid D] [Module A D]

/-- The `A`-submodule of the linear maps `f : M →ₗ[A] D` with `f ∘ₗ e = f`. Precomposition
with `e` leaves these maps unchanged. -/
def _root_.Module.End.fixedByPrecomp (e : Module.End A M) : Submodule A (M →ₗ[A] D) where
  carrier := {f | f.comp e = f}
  add_mem' {f g} (hf : f.comp e = f) (hg : g.comp e = g) := by
    change (f + g).comp e = f + g
    rw [LinearMap.add_comp, hf, hg]
  zero_mem' := LinearMap.zero_comp e
  smul_mem' c {f} (hf : f.comp e = f) := by
    change (c • f).comp e = c • f
    rw [LinearMap.smul_comp, hf]

/-- A map lies in `fixedByPrecomp e` exactly when precomposition with `e` fixes it. -/
@[simp]
theorem mem_fixedByPrecomp {e : Module.End A M} {f : M →ₗ[A] D} :
    f ∈ Module.End.fixedByPrecomp (D := D) e ↔ f.comp e = f :=
  -- Holds by definition: the carrier of `fixedByPrecomp e` is this set.
  Iff.rfl

/-- For an idempotent `e`, restriction to `range e` is an `A`-linear equivalence from
`fixedByPrecomp e` to the linear maps `range e →ₗ[A] D`. -/
def fixedByPrecompEquivRange {e : Module.End A M} (he : e.comp e = e) :
    Module.End.fixedByPrecomp (D := D) e ≃ₗ[A] (LinearMap.range e →ₗ[A] D) where
  toFun f := (f : M →ₗ[A] D).comp (LinearMap.range e).subtype
  invFun l :=
    ⟨l.comp e.rangeRestrict, by
      have hre : e.rangeRestrict.comp e = e.rangeRestrict :=
        LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun he x)
      change (l.comp e.rangeRestrict).comp e = l.comp e.rangeRestrict
      rw [LinearMap.comp_assoc, hre]⟩
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp
  left_inv f := by
    apply Subtype.ext
    change ((f : M →ₗ[A] D).comp (LinearMap.range e).subtype).comp e.rangeRestrict = f
    rw [LinearMap.comp_assoc, LinearMap.subtype_comp_rangeRestrict]
    exact mem_fixedByPrecomp.mp f.property
  right_inv l := by
    have hid : e.rangeRestrict.comp (LinearMap.range e).subtype = LinearMap.id :=
      LinearMap.ext fun y => by
        obtain ⟨_, x, rfl⟩ := y
        exact Subtype.ext (LinearMap.congr_fun he x)
    change (l.comp e.rangeRestrict).comp (LinearMap.range e).subtype = l
    rw [LinearMap.comp_assoc, hid, LinearMap.comp_id]

/-- The forward map of `fixedByPrecompEquivRange` restricts a map to `range e`. -/
@[simp]
theorem fixedByPrecompEquivRange_apply {e : Module.End A M} (he : e.comp e = e)
    (f : Module.End.fixedByPrecomp (D := D) e) :
    fixedByPrecompEquivRange he f = (f : M →ₗ[A] D).comp (LinearMap.range e).subtype :=
  (rfl)

/-- The inverse map of `fixedByPrecompEquivRange` composes a map with `e.rangeRestrict`. -/
@[simp]
theorem fixedByPrecompEquivRange_symm_apply {e : Module.End A M} (he : e.comp e = e)
    (l : LinearMap.range e →ₗ[A] D) :
    ((fixedByPrecompEquivRange he).symm l : M →ₗ[A] D) = l.comp e.rangeRestrict :=
  (rfl)

end Precomp

end TauCeti

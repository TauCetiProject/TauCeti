/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Points of the fibres of a morphism of schemes

Let `f : X ⟶ Y` be a morphism of schemes and `y` a point of `Y`. The embedding of the
scheme-theoretic fibre `f⁻¹(y) ⟶ X` sends every point of the fibre to a point over `y`
(`AlgebraicGeometry.Scheme.Hom.apply_fiberι`). This is the pointwise form of Mathlib's
`AlgebraicGeometry.Scheme.Hom.range_fiberι`. Consequently, two morphisms out of `X` that agree
on the fibre over `y` agree at every point of `X` over `y`
(`AlgebraicGeometry.Scheme.Hom.apply_eq_apply_of_fiberι_comp_eq`).

Over the spectrum of a domain `R`, nonzero elements of `R` are invertible functions on every open
subset of the fibre over the generic point
(`AlgebraicGeometry.Scheme.Hom.isUnit_appLE_of_forall_eq_genericPoint`).
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The embedding of the fibre over `y` sends its points to points over `y`. -/
@[simp]
lemma apply_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) : f (f.fiberι y z) = y := by
  rw [← Set.mem_singleton_iff, ← Set.mem_preimage, ← f.range_fiberι]
  exact Set.mem_range_self z

/-- Two morphisms out of `X` that agree on the fibre of `f` over `y` agree at every point of `X`
lying over `y`. -/
lemma apply_eq_apply_of_fiberι_comp_eq (f : X ⟶ Y) {y : Y} {Z : Scheme.{u}} {g h : X ⟶ Z}
    (hgh : f.fiberι y ≫ g = f.fiberι y ≫ h) {x : X} (hx : f x = y) : g x = h x := by
  subst hx
  simpa only [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber] using
    congrArg (fun k : f.fiber (f x) ⟶ Z ↦ k (f.asFiber x)) hgh

/-- If `f : X ⟶ Spec R` maps every point of an open `V` to the generic point, a nonzero element of
the domain `R` pulls back to an invertible function on `V`. -/
lemma isUnit_appLE_of_forall_eq_genericPoint {R : Type u} [CommRing R] [IsDomain R]
    (f : X ⟶ Spec (.of R)) {V : X.Opens} (hf : ∀ x ∈ V, f x = genericPoint (Spec (.of R)))
    {r : R} (hr : r ≠ 0) : IsUnit (f.appLE ⊤ V le_top ((ΓSpecIso (.of R)).inv r)) := by
  refine (f.isUnit_appLE_iff_le_preimage_basicOpen _ _).2 fun x hx ↦ ?_
  rw [Hom.mem_preimage, hf x hx, basicOpen_eq_of_affine, genericPoint_eq_bot_of_affine]
  exact (PrimeSpectrum.mem_basicOpen r ⊥).2 (by simpa using hr)

end AlgebraicGeometry.Scheme.Hom

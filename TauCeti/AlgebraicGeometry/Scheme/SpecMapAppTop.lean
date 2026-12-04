/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Global functions along the spectrum of a ring map

For a ring map `f : R ⟶ S`, the map `Spec.map f` on global functions is `f`, up to the
isomorphisms `AlgebraicGeometry.Scheme.ΓSpecIso` between the global functions of `Spec R` and `R`.
This is Mathlib's naturality square `AlgebraicGeometry.Scheme.ΓSpecIso_naturality` solved for
`(Spec.map f).appTop`. It transfers properties of `f` to `(Spec.map f).appTop`.

## Main results

* `AlgebraicGeometry.Spec.map_appTop`: `(Spec.map f).appTop` is `f` conjugated by `ΓSpecIso`.
* `AlgebraicGeometry.Spec.map_appTop_surjective_iff`: `(Spec.map f).appTop` is surjective if and
  only if `f` is.
* `AlgebraicGeometry.Spec.ker_map_appTop`: the kernel of `(Spec.map f).appTop` is the image of the
  kernel of `f` under `ΓSpecIso`.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Spec

universe u

variable {R S : CommRingCat.{u}} (f : R ⟶ S)

/-- On global functions, `Spec.map f` is `f` conjugated by the isomorphisms `Scheme.ΓSpecIso`. -/
theorem map_appTop :
    (Spec.map f).appTop = (Scheme.ΓSpecIso R).hom ≫ f ≫ (Scheme.ΓSpecIso S).inv := by
  rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `Spec.map f` is surjective on global functions if and only if `f` is surjective. -/
theorem map_appTop_surjective_iff :
    Function.Surjective (Spec.map f).appTop ↔ Function.Surjective f := by
  rw [map_appTop]
  exact (EquivLike.comp_surjective _ (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.symm).trans
    (EquivLike.surjective_comp (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv _)

/-- The kernel of `Spec.map f` on global functions is the image of the kernel of `f` under the
isomorphism `Scheme.ΓSpecIso`. -/
theorem ker_map_appTop :
    RingHom.ker (Spec.map f).appTop.hom = (RingHom.ker f.hom).map (Scheme.ΓSpecIso R).inv.hom := by
  -- Up to the isomorphisms `ΓSpecIso`, this is the kernel of `f`.
  rw [map_appTop, CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_assoc,
    RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso _).1, ← RingHom.comap_ker]
  exact (Ideal.map_comap_of_equiv (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm).symm

end AlgebraicGeometry.Spec

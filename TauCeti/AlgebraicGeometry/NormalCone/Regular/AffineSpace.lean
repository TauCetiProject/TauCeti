/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace

/-!
# The normal cone of a regular immersion with a one-point source

Let `i : X ⟶ Y` be a regular immersion of codimension `d` whose source `X` has exactly one point,
for instance a `K`-point `Spec K ⟶ Y`. The conormal sheaf `I/I²` is free of rank `d` on an open
neighbourhood of the point, which is all of `X`, so it is free of rank `d`
(`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.nonempty_conormal_iso_free`). Hence the normal
cone `C_X Y`, which is the total space of `(I/I²)^∨`, is the affine space `𝔸^d_X` over `X`
(`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.nonempty_normalConeOver_iso_affineSpaceOver`).
For `d = 1` and `X = Spec K` this is the affine line over `K` (Fulton, *Intersection Theory*,
§4.1).

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §4.1 and Appendix B.7.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

open TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} {i : X ⟶ Y} [IsImmersion i] {d : ℕ}

/-- **The conormal sheaf of a regular immersion with a one-point source is free.** If `X` has
exactly one point and `i : X ⟶ Y` is a regular immersion of codimension `d`, then the conormal
sheaf `I/I²` is free of rank `d`. -/
theorem nonempty_conormal_iso_free [Nonempty X] [Subsingleton X] (h : i.IsRegularImmersion d) :
    Nonempty (i.conormal.obj ≅ SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin d))) := by
  obtain ⟨V, g, hg, hx, ⟨e⟩⟩ := h.exists_pullback_conormal_iso_free (Classical.arbitrary X)
  -- The open immersion `g` hits the only point of `X`, so it is an isomorphism.
  have : IsIso g := isIso_of_isOpenImmersion_of_opensRange_eq_top g <|
    top_unique fun x _ ↦ Subsingleton.elim (Classical.arbitrary X) x ▸ hx
  -- Pull the trivialization back along `g⁻¹`.
  exact ⟨(Scheme.Modules.pullbackId X).symm.app _ ≪≫
    (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id g).symm).app _ ≪≫
    (Scheme.Modules.pullbackComp (inv g) g).symm.app _ ≪≫
    (Scheme.Modules.pullback (inv g)).mapIso e ≪≫
    SheafOfModules.pullbackObjFreeIso (inv g).toRingCatSheafHom _⟩

/-- **The normal cone of a regular immersion with a one-point source is affine space.** If `X` has
exactly one point and `i : X ⟶ Y` is a regular immersion of codimension `d`, then the normal cone
`C_X Y` is isomorphic over `X` to the affine space `𝔸^d_X`. For a regular codimension-one
`K`-point this is the affine line over `K` (Fulton, *Intersection Theory*, §4.1). -/
theorem nonempty_normalConeOver_iso_affineSpaceOver [Nonempty X] [Subsingleton X]
    (h : i.IsRegularImmersion d) :
    Nonempty (i.normalConeOver ≅ affineSpaceOver X (ULift.{u} (Fin d))) := by
  obtain ⟨m⟩ := h.nonempty_conormal_iso_free
  -- The conormal sheaf, as a finite locally free sheaf, is the free sheaf.
  let c : h.conormal.obj ≅ FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin d)) :=
    ObjectProperty.isoMk _ (eqToIso h.conormal_obj_obj ≪≫ m ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj X _).symm)
  exact ⟨h.normalConeOverIsoTotalSpaceScheme ≪≫
    (totalSpaceScheme X).mapIso (FiniteLocallyFreeSheaf.dualIsoOfIso c.symm ≪≫
      (FiniteLocallyFreeSheaf.freeIsoDual X _).symm) ≪≫
    totalSpaceFreeIso X _⟩

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

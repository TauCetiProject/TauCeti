/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace

/-!
# The normal cone of a regular immersion with a semilocal affine source

Let `i : X ⟶ Y` be a regular immersion of codimension `d` whose source `X` is affine with
finitely many maximal ideals in `Γ(X, ⊤)`, for instance a `K`-point `Spec K ⟶ Y`. The conormal
sheaf `I/I²` is a vector bundle of rank `d` on `X`, hence free
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isAffine`), so
the normal cone `C_X Y`, which is the total space of `(I/I²)^∨`, is the affine space `𝔸^d_X` over
`X` (`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.nonempty_normalConeOver_iso_affineSpaceOver`).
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

/-- **The normal cone of a regular immersion with a semilocal affine source is affine space.** If
`X` is affine with finitely many maximal ideals in `Γ(X, ⊤)` and `i : X ⟶ Y` is a regular
immersion of codimension `d`, then the normal cone `C_X Y` is isomorphic over `X` to the affine
space `𝔸^d_X`. For a regular codimension-one `K`-point this is the affine line over `K` (Fulton,
*Intersection Theory*, §4.1). -/
theorem nonempty_normalConeOver_iso_affineSpaceOver [IsAffine X]
    [Finite (MaximalSpectrum Γ(X, ⊤))] (h : i.IsRegularImmersion d) :
    Nonempty (i.normalConeOver ≅ affineSpaceOver X (ULift.{u} (Fin d))) := by
  -- On a semilocal affine scheme the rank-`d` conormal bundle is free.
  obtain ⟨e⟩ := FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isAffine h.conormal
  let c : h.conormal.obj ≅ FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin d)) :=
    (FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree X d).mapIso e ≪≫
      eqToIso (FiniteLocallyFreeSheaf.FixedRank.free_obj X d)
  exact ⟨h.normalConeOverIsoTotalSpaceScheme ≪≫
    (totalSpaceScheme X).mapIso (eqToIso h.normalBundle_obj ≪≫
      FiniteLocallyFreeSheaf.dualIsoOfIso c.symm ≪≫
      (FiniteLocallyFreeSheaf.freeIsoDual X _).symm) ≪≫
    totalSpaceFreeIso X _⟩

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

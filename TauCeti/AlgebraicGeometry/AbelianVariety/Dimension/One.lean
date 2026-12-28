/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Genus
import TauCeti.AlgebraicGeometry.Curves.Genus.One.Weierstrass

/-!
# Abelian varieties of dimension one

An abelian variety `A` of dimension one over an arbitrary field has genus one by
`AbelianVariety.genus_eq_one_of_dim_eq_one`. Pointed by its zero section, it therefore admits a
pointed Weierstrass atlas (`AbelianVariety.nonempty_pointedWeierstrassAtlas_of_dim_eq_one`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.3.1 (a pointed curve of genus one has a Weierstrass equation).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- **An abelian variety of dimension one over a field is an elliptic curve**: pointed by its zero
section, it has a pointed Weierstrass atlas. -/
theorem nonempty_pointedWeierstrassAtlas_of_dim_eq_one (hA : A.dim = 1) :
    Nonempty (PointedWeierstrassAtlas A.toOver.hom A.zeroSection) := by
  let : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of K)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hA
  have : GeometricallyConnected (A.toScheme ↘ Spec (.of K)) := A.geometricallyConnected
  exact nonempty_pointedWeierstrassAtlas_of_genus_eq_one K A.toScheme
    (A.genus_eq_one_of_dim_eq_one hA) A.zeroSection A.zeroSection_comp_toOver_hom

end TauCeti.AlgebraicGeometry.AbelianVariety

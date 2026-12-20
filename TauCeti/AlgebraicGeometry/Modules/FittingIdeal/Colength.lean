/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import TauCeti.RingTheory.FittingIdeal.Length
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-!
# Stalk lengths from square locally free presentations

For a map between finite locally free sheaves of equal rank at a point, the cokernel stalk has
length equal to the colength of its zeroth Fitting ideal at that point, provided the local ring
is a Noetherian domain of dimension at most one and the Fitting ideal is nonzero. Injectivity on
the stalk ensures the latter condition. No regularity of the local ring is required.

## References

* W. Fulton, *Intersection Theory*, Appendix A.2 (cokernel length and determinant).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}

local notation "fit₀(" M ")" =>
  Scheme.Modules.fittingIdeal M
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0

/-- The zeroth cokernel Fitting ideal is nonzero at a point exactly when the stalk map between
finite locally free sheaves of equal rank there is injective, if the local ring is a domain. -/
theorem Hom.stalkIdeal_fittingIdeal_cokernel_ne_bot_iff (f : E.obj ⟶ F.obj) (x : X)
    [IsDomain (X.presheaf.stalk x)] (hr : E.rank x = F.rank x) :
    fit₀(cokernel f).stalkIdeal x ≠ ⊥ ↔ Function.Injective (f.stalkₗ x) := by
  let e := f.cokernelStalkLinearEquiv x
  rw [stalkIdeal_fittingIdeal, ← TauCeti.fittingIdeal_congr e 0]
  exact (f.stalkₗ x).fittingIdeal_coker_zero_ne_bot_iff
    (by simpa only [FiniteLocallyFreeSheaf.finrank_stalk] using hr)

/-- A square locally free presentation over a one-dimensional Noetherian local domain computes
the length of its cokernel stalk as the colength of its zeroth Fitting ideal, when this ideal
is nonzero. This applies also at singular points. -/
theorem Hom.length_stalk_cokernel_eq_length_quotient_fittingIdeal (f : E.obj ⟶ F.obj) (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsNoetherianRing (X.presheaf.stalk x)]
    [Ring.KrullDimLE 1 (X.presheaf.stalk x)] (hr : E.rank x = F.rank x)
    (hf : fit₀(cokernel f).stalkIdeal x ≠ ⊥) :
    Module.length (X.presheaf.stalk x) ((cokernel f).presheaf.stalk x) =
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
        fit₀(cokernel f).stalkIdeal x) := by
  let e := f.cokernelStalkLinearEquiv x
  have hfit := (TauCeti.fittingIdeal_congr e 0).trans
    (stalkIdeal_fittingIdeal (cokernel f) 0 x).symm
  rw [← e.length_eq, (f.stalkₗ x).length_quotient_range_eq_length_quotient_fittingIdeal_zero
    (by simpa only [FiniteLocallyFreeSheaf.finrank_stalk] using hr) (hfit ▸ hf), hfit]

end AlgebraicGeometry.Scheme.Modules

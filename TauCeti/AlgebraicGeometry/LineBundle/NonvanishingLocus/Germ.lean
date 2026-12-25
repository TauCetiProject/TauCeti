/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Germs of coefficients and the nonvanishing locus

Let `s` be a section of a line bundle that restricts to `f • e` in a local frame `e`. The germ of
the coefficient `f` at a point is a unit exactly when `s` generates the line bundle there: this is
the pointwise form of `AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isUnit_germ_iff_mem_nonvanishingLocus`
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- If `e` vanishes nowhere on `V ≤ U` and `s|_V = f • e`, then at a point `x ∈ V` the germ of
`f` is a unit exactly when `s` generates `M` at `x`. -/
theorem isUnit_germ_iff_mem_nonvanishingLocus {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U))
    {e : Γ(M, V)} (he : V ≤ M.nonvanishingLocus e) {f : Γ(X, V)}
    (hf : f • e = M.presheaf.map i.op s) {x : X} (hx : x ∈ V) :
    IsUnit (X.presheaf.germ V x hx f) ↔ x ∈ M.nonvanishingLocus s := by
  rw [← X.mem_basicOpen f x hx, basicOpen_eq_inf_nonvanishingLocus i s he hf]
  exact and_iff_right hx

end AlgebraicGeometry.Scheme.Modules

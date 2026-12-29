/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup
import TauCeti.AlgebraicGeometry.Sites.Big.Kummer

/-!
# The Kummer sequence of sheaves on the small étale site

For an invertible exponent the power map remains locally surjective on restriction
to the small site. Its kernel is the sheaf of roots of unity.
This gives the short exact sequence underlying the Kummer boundary on global units.

## References

* [Stacks Project, Lemma 59.28.1 (03PL)](https://stacks.math.columbia.edu/tag/03PL).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u}) {n : ℕ}

/-- The small étale Kummer sequence is short exact for an invertible exponent. -/
theorem shortExact_muToGmEtale_powHomEtale (hn : IsUnit (n : Γ(X, ⊤))) :
    (ShortComplex.mk (muToGmEtale X n) (powHomEtale X n)
      (muToGmEtale_comp_powHomEtale X n)).ShortExact := by
  have : Presheaf.IsLocallySurjective (etaleTopology.over X) (powHom X n).hom :=
    isLocallySurjective_powHom X le_rfl hn
  -- The underlying presheaf map of the restriction is precomposition with Etale.forget.
  have : Sheaf.IsLocallySurjective (powHomEtale X n) :=
    Presheaf.isLocallySurjective_whisker (smallEtaleTopology X) (etaleTopology.over X)
      (Etale.forget X) (powHom X n).hom
  exact ShortComplex.shortExact_of_isLocallySurjective (isLimitMuEtaleKernelFork X n)

end AlgebraicGeometry.Scheme

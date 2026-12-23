/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup
import TauCeti.AlgebraicGeometry.Sites.Big.Kummer

/-!
# The Kummer sequence of sheaves on the small étale site

For an invertible exponent the power map remains locally surjective on restriction
to the small site. Its kernel is the sheaf of roots of unity.
See Stacks Project, Lemma 59.28.1 (03PL).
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
  let g := (kummerSequence X etaleTopology n).g
  have : Sheaf.IsLocallySurjective g := isLocallySurjective_powHom X le_rfl hn
  -- Restriction to the big étale site precomposes with the identity on Over X.
  -- Further restriction along Etale.forget therefore gives the same power map.
  have hpow : powHomEtale X n =
      ((Etale.forget X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (smallEtaleTopology X) (etaleTopology.over X)).map g := rfl
  have : Sheaf.IsLocallySurjective (powHomEtale X n) := by
    rw [hpow]
    exact (Etale.forget X).isLocallySurjective_sheafPushforwardContinuous_map _ _ _ g
  exact ShortComplex.shortExact_of_isLocallySurjective (isLimitMuEtaleKernelFork X n)

end AlgebraicGeometry.Scheme

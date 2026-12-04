/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Theta

/-!
# Teichmüller values in the bounded Witt–theta construction

`theta_map_wittMap_teichmuller` computes the value of the composite of `WittVector.map` with
`TauCeti.Perfectoid.uniformTilt.theta`. For a bounded map from the fixed field’s ring of integers,
the coefficient map is viewed in the integral tilt via the marking of the untilt. The formula
only uses the underlying ring homomorphism.
-/

public section

namespace TauCeti.FarguesFontaine

open Huber Perfectoid.uniformTilt

/-- After identifying the marked integral ring with the integral tilt, `θ ∘ W(f)` sends
the Teichmüller representative `[x]` to the sharp of `f x`. No continuity or unit-image
condition on `f` is needed for this identity. See Fargues–Scholze, II.1.2. -/
theorem theta_map_wittMap_teichmuller {p : ℕ} [Fact p.Prime] {R B : Type*}
    [CommRing R] [CommRing B] [Nontrivial B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]
    {Bplus : Subring B} {h : IsRingOfIntegralElements Bplus}
    (f : R →+* plusSubring p h) (x : R) :
    ((theta p h).comp (WittVector.map f)) (WittVector.teichmuller p x) =
      plusSharp p h (f x) := by
  have hmap : WittVector.map f (WittVector.teichmuller p x) =
      WittVector.teichmuller p (f x) := WittVector.map_teichmuller p f x
  simp only [RingHom.comp_apply, hmap, theta_teichmuller]

end TauCeti.FarguesFontaine

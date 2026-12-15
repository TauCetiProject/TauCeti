/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Coherent.Bezout
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.RingTheory.WittVector.Truncated.Coherent

/-!
# Checks for coherence of truncated Witt vectors of tilts

For a `p`-adically complete valuation ring `V`, such as the ring of integers `O_C` of a complete
algebraically closed extension `C` of `ℚ_p`, the tilt `V♭` is a perfect valuation ring, so the
instances `IsBezout.isCoherentRing` and `TruncatedWittVector.isCoherentRing` make every `W_r(V♭)`
coherent. Concretely, a linear map between finite free `W_r(V♭)`-modules has finitely generated
kernel, also in rank zero. At length one this is the coherence of `V♭` itself.
-/

namespace TauCeti.WittVectorCoherentChecks

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]

/-- A valuation ring, such as `O_C`, is coherent although it need not be noetherian. -/
example : IsCoherentRing V := inferInstance

/-- The tilt `V♭` of a `p`-adically complete valuation ring is coherent. -/
example : IsCoherentRing (PreTilt V p) := inferInstance

/-- At every finite length `r`, the Witt vectors `W_r(V♭)` form a coherent ring. -/
example (r : ℕ) : IsCoherentRing (TruncatedWittVector p r (PreTilt V p)) := inferInstance

/-- Over `W_r(V♭)`, the kernel of a linear map between finite free modules is finitely
generated; `m` and `n` may be zero, and `f` may be the zero map. -/
example (r m n : ℕ)
    (f : (Fin m → TruncatedWittVector p r (PreTilt V p)) →ₗ[TruncatedWittVector p r (PreTilt V p)]
      (Fin n → TruncatedWittVector p r (PreTilt V p))) :
    (LinearMap.ker f).FG :=
  Module.Finite.iff_fg.mp inferInstance

end TauCeti.WittVectorCoherentChecks

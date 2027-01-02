/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Decomposition
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.SpecialLinear

/-!
# Example: level quotients of `SLₙ` are single arithmetic quotients

By strong approximation the class set of `SLₙ` at an open level `U` is a point, so the
decomposition of the level quotient has one summand:
`SLₙ(K)\SLₙ(𝔸_K)/K_∞U ≃ Γ\SLₙ(K_∞)/K_∞` with `Γ = SLₙ(K) ∩ U`.
-/

public section

open MulAction TauCeti TauCeti.AdelicPoints

namespace TauCeti.Examples.LevelQuotient

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (n : ℕ)
  {U : Subgroup (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))}

/-- **`SLₙ`**: for an open level `U`, every class in `SLₙ(K)\SLₙ(𝔸_K)/K_∞U` has a representative
with trivial finite component, and `[g] ↦ [(g, 1)]` is a homeomorphism from `Γ\SLₙ(K_∞)/K_∞`, where
`Γ = SLₙ(K) ∩ U`. -/
example (hU : IsOpen (U : Set (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))))
    (Kinf : Subgroup (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n))) :
    ∃ e : orbitRel.Quotient (levelArithmetic 1 U)
        (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n) ⧸ Kinf) ≃ₜ
          LevelQuotient U Kinf,
      ∀ g : InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n),
        e (Quotient.mk _ g) = .mk U Kinf (infiniteEmbed R K _ g) := by
  have : Subsingleton (ClassSet U) :=
    (hasStrongApproximation_specialLinear R K n ∅).subsingleton_doubleCosetQuotient hU
  exact ⟨LevelQuotient.fiberHomeomorph Kinf hU 1, fun g ↦ by simp⟩

end TauCeti.Examples.LevelQuotient

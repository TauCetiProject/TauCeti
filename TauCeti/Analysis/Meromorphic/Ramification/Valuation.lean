/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Ramification
public import TauCeti.RingTheory.LaurentSeries.Level.Valuation

/-!
# Order of ramified meromorphic germs

Pull back the order on the formal ramified field along Laurent expansion. This gives
the same normalization for the orders of analytic germs and formal series.
-/

public noncomputable section

namespace TauCeti.meromorphicGerms.Ramified

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (d : ℕ+)

/-- The additive valuation induced by Laurent expansion in the ramified coordinate. -/
def addVal : AddValuation (Ramified 𝕜 d) (WithTop ℤ) :=
  (LaurentSeries.Level.addVal d).comap (toLaurentLevel 𝕜 d)

/-- Laurent expansion preserves the normalized additive valuation. -/
theorem addVal_eq_addVal_toLaurentLevel (x : Ramified 𝕜 d) :
    addVal 𝕜 d x = LaurentSeries.Level.addVal d (toLaurentLevel 𝕜 d x) := (rfl)

/-- Reading a ramified germ in its own coordinate computes its valuation. -/
@[simp]
theorem addVal_apply (x : Ramified 𝕜 d) :
    addVal 𝕜 d x = order (ringEquivGerm 𝕜 d x) := by
  rw [addVal_eq_addVal_toLaurentLevel, LaurentSeries.Level.addVal_apply,
    ringEquivLaurentSeries_toLaurentLevel, orderTop_laurentSeries]

end TauCeti.meromorphicGerms.Ramified

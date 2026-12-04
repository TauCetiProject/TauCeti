/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Tower
public import TauCeti.Algebra.Category.ModuleCat.Tower.Padic

/-!
# The tower `×p` on `ℤ` is not Mittag–Leffler in the categorical sense

In the tower `ℤ ← ℤ ← ⋯` with transitions multiplication by a prime `p`, the images `p^(k - n) ℤ`
of the composite transitions into the `n`-th term decrease strictly with `k`. Through the
comparison `TauCeti.ModuleTower.isMittagLeffler_iff_isMittagLefflerTower`, the statement that it
is not Mittag–Leffler for modules (its `lim¹ ≅ ℤ_[p] ⧸ ℤ` does not vanish) gives the same for image
subobjects.
-/

public section

open CategoryTheory

namespace TauCeti

namespace MittagLefflerTowerModuleExamples

variable (p : ℕ) [Fact p.Prime]

/-- The tower `×p` on `ℤ` is not Mittag–Leffler in the sense of image subobjects. -/
example : ¬(ModuleTower.multiplicationTower (p : ℤ)).IsMittagLefflerTower :=
  fun h ↦ ModuleTower.not_isMittagLeffler_multiplicationTower p
    ((ModuleTower.isMittagLeffler_iff_isMittagLefflerTower _).2 h)

end MittagLefflerTowerModuleExamples

end TauCeti

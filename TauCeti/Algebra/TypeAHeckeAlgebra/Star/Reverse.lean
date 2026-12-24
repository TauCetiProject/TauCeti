/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Star
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse

/-!
# Word reversal and the real-parameter Hecke involution

For trivial coefficient star, the finite type-A Hecke involution agrees with word reversal.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] [StarRing R] {q : Rˣ} {n : ℕ}
variable [Fact (IsSelfAdjoint (q : R))]

/-- For trivial coefficient star, the involution is word reversal. -/
theorem star_eq_reverse [TrivialStar R] (x : TypeAHeckeAlgebra R q n) :
    star x = reverse q x := by
  classical
  rw [← (basisTw q (permCoxeterSystem n)).sum_repr x, star_sum, map_sum]
  simp only [star_smul, star_trivial, map_smul, coe_basisTw, star_Tw, reverse_Tw]

end TauCeti.TypeAHeckeAlgebra

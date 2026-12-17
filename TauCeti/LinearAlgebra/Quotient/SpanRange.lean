/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The codimension of the span of finitely many vectors

The span of `m` vectors in `K^σ` has dimension at most `m`, so its quotient has dimension at least
`card σ - m`.

## Main results

* `Submodule.card_sub_le_finrank_quotient_span_range`: for `v : Fin m → σ → K`,
  `card σ - m ≤ finrank K ((σ → K) ⧸ span K (range v))`.

## References

* Adapted from B. Braams, `lean-POLY`, file `POLY/FiniteField/ChevalleyWarning.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace Submodule

/-- The span of `m` vectors in `K^σ` has codimension at least `card σ - m`. -/
theorem card_sub_le_finrank_quotient_span_range {K σ : Type*} [DivisionRing K] [Fintype σ]
    {m : ℕ} (v : Fin m → σ → K) :
    Fintype.card σ - m ≤ Module.finrank K ((σ → K) ⧸ span K (Set.range v)) := by
  have h := finrank_quotient_add_finrank (span K (Set.range v))
  have hr : Module.finrank K (span K (Set.range v)) ≤ m :=
    (finrank_range_le_card v).trans_eq (Fintype.card_fin m)
  rw [Module.finrank_fintype_fun_eq_card] at h
  omega

end Submodule

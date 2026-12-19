/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.SymplecticGroup.Card

/-!
# The order of the finite symplectic similitude group

The similitude multiplier `TauCeti.GSp.multiplier : GSp l R →* Rˣ` is surjective with kernel the
symplectic group (`TauCeti.GSp.multiplier_surjective`, `TauCeti.GSp.ker_multiplier`), so
`|GSp(l ⊕ l, R)| = |Rˣ| · |Sp(l ⊕ l, R)|` for every commutative ring `R` and nonempty `l`. Over a
finite field with `q` elements, with `n = card l`, the order of the symplectic group
(`Matrix.card_symplecticGroup_field`) then gives

```text
|GSp_{2n}(𝔽_q)| = (q - 1) q ^ (n ^ 2) ∏_{i = 1}^{n} (q ^ (2 i) - 1),
```

and in genus two, over the prime field `𝔽_ℓ`, `|GSp₄(𝔽_ℓ)| = (ℓ - 1) ℓ⁴ (ℓ² - 1) (ℓ⁴ - 1)`. This is
the order of the group in which the mod-`ℓ` Galois representation of a principally polarised
abelian surface takes values, so `[GSp₄(𝔽_ℓ) : G]` is the index of a mod-`ℓ` image `G`.

## Main results

* `TauCeti.GSp.card_eq_card_units_mul_card_symplecticGroup`: `|GSp| = |Rˣ| · |Sp|`.
* `TauCeti.GSp.card_field`: the order of `GSp_{2n}(𝔽_q)`.
* `TauCeti.GSp.card_fin_two_zmod`: the order of `GSp₄(𝔽_ℓ)`.
-/

public section

namespace TauCeti

namespace GSp

variable (l : Type*) [DecidableEq l] [Fintype l] [Nonempty l]

/-- **The order of the similitude group** is the number of units times the order of the
symplectic group: the multiplier is surjective with kernel the symplectic group. -/
theorem card_eq_card_units_mul_card_symplecticGroup (R : Type*) [CommRing R] :
    Nat.card (GSp l R) = Nat.card Rˣ * Nat.card (Matrix.symplecticGroup l R) := by
  rw [← Subgroup.card_ker_mul_card_of_surjective (multiplier_surjective l R), mul_comm,
    ker_multiplier, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (GLSymplectic_le_GSp l R)).toEquiv,
    Nat.card_congr (GLSymplectic.mulEquivSymplecticGroup l R).toEquiv]

/-- **The order of the finite similitude group**: for a finite field `K` with `q` elements and
`n = card l`, `|GSp_{2n}(K)| = (q - 1) q ^ (n ^ 2) ∏_{i = 1}^{n} (q ^ (2 i) - 1)`. -/
theorem card_field (K : Type*) [Field K] [Finite K] :
    Nat.card (GSp l K) =
      (Nat.card K - 1) * Nat.card K ^ (Fintype.card l ^ 2) *
        ∏ i ∈ Finset.range (Fintype.card l), (Nat.card K ^ (2 * (i + 1)) - 1) := by
  rw [card_eq_card_units_mul_card_symplecticGroup, Matrix.card_symplecticGroup_field, ← mul_assoc,
    Nat.card_eq_card_units_add_one K, Nat.add_sub_cancel]

/-- **The order of `GSp₄(𝔽_ℓ)`**: `(ℓ - 1) ℓ⁴ (ℓ² - 1) (ℓ⁴ - 1)` for a prime `ℓ`. -/
theorem card_fin_two_zmod (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card (GSp (Fin 2) (ZMod ℓ)) = (ℓ - 1) * ℓ ^ 4 * (ℓ ^ 2 - 1) * (ℓ ^ 4 - 1) := by
  refine (card_field (Fin 2) (ZMod ℓ)).trans ?_
  simp [Finset.prod_range_succ, mul_assoc]

end GSp

end TauCeti

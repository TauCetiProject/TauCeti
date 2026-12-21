/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Mirror
public import TauCeti.KnotTheory.Grid.Homology.Series.FullyBlocked

/-!
# The mirror duality of simply blocked grid homology

For a knot grid `G` of size `n`, simply blocked grid homology `G-hat` of the reflected diagram
`G.mirror`, which presents the mirror image of the knot, satisfies the duality

`G-hat_m(G.mirror, a) ≅ G-hat_(-m)(G, -a)`.

At the level of `(O-Maslov, Alexander)` Poincaré series over `𝔽₂` this reads
`P(G-hat(G.mirror)) = invert (P(G-hat(G)))`, for the negation `(m, a) ↦ (-m, -a)` of bidegrees
(`TauCeti.Bigraded.invert`); over a field, a finite-dimensional bigraded vector space is
determined up to bigraded isomorphism by its Poincaré series.

The proof follows Ozsváth--Stipsicz--Szabó, Proposition 7.1.2. The fully blocked complex of the
mirror is the dual complex, so the Poincaré series of `GH~(G.mirror)` is the inverted series of
`GH~(G)` shifted by `(1 - n, 1 - n)`
(`TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mirror`). Both series
are those of `G-hat` times `W ^ (n - 1)`
(`TauCeti.GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`); the inverse
of `W` is `W` shifted by `(1, 1)` (`TauCeti.Bigraded.invert_W`), which absorbs the shift, and
`W ^ (n - 1)` cancels. Applying the Euler characteristic turns the duality into the symmetry
`χ(t) ↦ χ(t⁻¹)` relating the graded Euler characteristics of the knot and of its mirror image.

## Main results

* `TauCeti.GridDiagram.IsKnot.bigradedSimplyBlockedHomologyPoincareSeries_mirror`: the Poincaré
  series of `G-hat` of the mirror is the inverted series,
  `G-hat_m(G.mirror, a) ≅ G-hat_(-m)(G, -a)`.
* `TauCeti.GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_mirror`: the Euler
  characteristics are related by `T ↦ T⁻¹`.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 7.1 (Proposition 7.1.2).
-/

public section

namespace TauCeti.GridDiagram.IsKnot

open LaurentPolynomial

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

local notation "F" => ZMod 2
local notation "hGₘ" => G.isKnot_mirror.mpr hG

/-- **Mirror duality of `G-hat`.** For a knot grid `G` and any blocked column `i`, the
`(O-Maslov, Alexander)` Poincaré series of simply blocked grid homology of the reflected diagram
is the inverted series of that of `G`: `G-hat_m(G.mirror, a) ≅ G-hat_(-m)(G, -a)`. -/
theorem bigradedSimplyBlockedHomologyPoincareSeries_mirror (i : Fin n) :
    (hGₘ).bigradedSimplyBlockedHomologyPoincareSeries F i =
      Bigraded.invert (hG.bigradedSimplyBlockedHomologyPoincareSeries F i) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have hn : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by
    have := i.pos
    omega
  have hshift : (AddMonoidAlgebra.single (1 - (n : ℤ), 1 - (n : ℤ)) 1 : Bigraded.Series) *
      AddMonoidAlgebra.single (((n - 1 : ℕ) : ℤ), ((n - 1 : ℕ) : ℤ)) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, hn, AddMonoidAlgebra.one_def]
    congr 1
    ext <;> simp
  refine mul_left_injective₀ (pow_ne_zero (n - 1) Bigraded.W_ne_zero) ?_
  simp only
  rw [← (hGₘ).bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow i,
    ← hG.mirror_toOddComponentGridDiagram,
    OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mirror,
    hG.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow i, map_mul,
    Bigraded.invert_W_pow, mul_left_comm,
    ← mul_assoc (AddMonoidAlgebra.single (1 - (n : ℤ), 1 - (n : ℤ)) 1), hshift, one_mul]

/-- The Alexander-graded Euler characteristic of `G-hat` of the reflected diagram is that of `G`
with `T` replaced by `T⁻¹`. -/
theorem gradedSimplyBlockedHomologyEulerChar_mirror (i : Fin n) :
    (hGₘ).gradedSimplyBlockedHomologyEulerChar F i =
      invert (hG.gradedSimplyBlockedHomologyEulerChar F i) := by
  rw [gradedSimplyBlockedHomologyEulerChar_eq_euler, gradedSimplyBlockedHomologyEulerChar_eq_euler,
    hG.bigradedSimplyBlockedHomologyPoincareSeries_mirror, Bigraded.euler_invert]

end TauCeti.GridDiagram.IsKnot

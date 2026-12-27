/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Moments

/-!
# The quadratic moment coefficients in dimensions 104 and 105

It suffices to compute through degree ten, since two monomials of weighted
degree at most eleven involve at most ten copies of the quadratic power sum.
The convolution in `quadraticMomentCoeff_add` verifies each intermediate row
from two smaller rows.
-/

public section

namespace TauCeti.SieveMaynard

open Finset

private def Correct (k : ℕ) (r : List ℚ) : Prop :=
  ∀ n < 11, quadraticMomentCoeff k n = r.getD n 0

private theorem Correct.add {k l : ℕ} {r s : List ℚ}
    (hr : Correct k r) (hs : Correct l s) (t : List ℚ)
    (h : ∀ n < 11, (∑ i ∈ range (n + 1), r.getD i 0 * s.getD (n - i) 0) = t.getD n 0) :
    Correct (k + l) t := by
  intro n hn
  rw [quadraticMomentCoeff_add, ← h n hn]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [hr i (by omega), hs (n - i) (by omega)]

private def coeffs1 : List ℚ :=
  [1, 2, 12, 120, 1680, 30240, 665280, 17297280, 518918400, 17643225600, 670442572800]

private theorem correct1 : Correct 1 coeffs1 := by
  unfold Correct
  simp only [quadraticMomentCoeff_one]
  decide +kernel

private def coeffs2 : List ℚ :=
  [1, 4, 28, 288, 3984, 70080, 1506240, 38384640, 1133072640, 38038533120, 1431213235200]

private theorem correct2 : Correct 2 coeffs2 :=
  correct1.add correct1 _ (by decide +kernel)

private def coeffs4 : List ℚ :=
  [1, 8, 72, 800, 11056, 188160, 3879168, 95038464, 2713810176, 88717178880, 3269209282560]

private theorem correct4 : Correct 4 coeffs4 :=
  correct2.add correct2 _ (by decide +kernel)

private def coeffs8 : List ℚ :=
  [1, 16, 208, 2752, 40096, 668416, 13000960, 296928256, 7930127104, 244908122112, 8621923983360]

private theorem correct8 : Correct 8 coeffs8 :=
  correct4.add correct4 _ (by decide +kernel)

private def coeffs12 : List ℚ :=
  [1, 24, 408, 6368, 100944, 1718784, 32626176, 707807232, 17778765312, 517644824576,
   17329450119168]

private theorem correct12 : Correct 12 coeffs12 :=
  correct8.add correct4 _ (by decide +kernel)

private def coeffs13 : List ℚ :=
  [1, 26, 468, 7592, 123136, 2116608, 40115712, 862098432, 21359789568, 612942347264,
   20252713621504]

private theorem correct13 : Correct 13 coeffs13 :=
  correct12.add correct1 _ (by decide +kernel)

private def coeffs26 : List ℚ :=
  [1, 52, 1612, 39520, 860080, 17742400, 363188800, 7661056000, 172398054400, 4273896140800,
   119820700979200]

private theorem correct26 : Correct 26 coeffs26 :=
  correct13.add correct13 _ (by decide +kernel)

private def coeffs52 : List ℚ :=
  [1, 104, 5928, 246688, 8428784, 252345600, 6906315520, 178275968000, 4454563526400,
   110402644019200, 2785003398195200]

private theorem correct52 : Correct 52 coeffs52 :=
  correct26.add correct26 _ (by decide +kernel)

/-- Composition coefficients for dimension `104`, in degrees zero through ten. -/
@[expose] def quadraticMomentRow104 : List ℚ :=
  [1, 208, 22672, 1726400, 103309856, 5182611200, 227087148288, 8943434732544, 323417467666176,
   10922337815633920, 349406131256565760]

private theorem correct104 : Correct 104 quadraticMomentRow104 :=
  correct52.add correct52 _ (by decide +kernel)

/-- Composition coefficients for dimension `105`, in degrees zero through ten. -/
@[expose] def quadraticMomentRow105 : List ℚ :=
  [1, 210, 23100, 1774360, 107061360, 5413048032, 238944301120, 9475939175040, 344896263129600,
   11717241583989760, 376857954396198912]

private theorem correct105 : Correct 105 quadraticMomentRow105 :=
  correct104.add correct1 _ (by decide +kernel)

/-- The `104`-dimensional composition sum, evaluated through degree ten. -/
theorem quadraticMomentCoeff_104 {n : ℕ} (hn : n < 11) :
    quadraticMomentCoeff 104 n = quadraticMomentRow104.getD n 0 :=
  correct104 n hn

/-- The `105`-dimensional composition sum, evaluated through degree ten. -/
theorem quadraticMomentCoeff_105 {n : ℕ} (hn : n < 11) :
    quadraticMomentCoeff 105 n = quadraticMomentRow105.getD n 0 :=
  correct105 n hn

end TauCeti.SieveMaynard

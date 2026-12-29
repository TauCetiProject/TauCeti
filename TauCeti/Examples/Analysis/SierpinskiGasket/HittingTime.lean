/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.HittingTime

/-!
# Mean hitting times on the first level graphs of the Sierpiński gasket

The mean time that the simple random walk on the level-`n` graph takes from the corner `p₀` to the
corner `p₁` is `2, 10, 50, 250` for `n = 0, 1, 2, 3`. The mean time to reach `p₁` or `p₂` is half
of that; on the level-`1` graph it is `5`.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2.
-/

public section

open MeasureTheory TauCeti.SierpinskiGasket

namespace TauCeti.Examples.SierpinskiGasketHittingTime

example : (levelNetwork 0).walk.meanHittingTime (Measure.dirac (cornerVertex 0 0))
    {cornerVertex 0 1} = 2 := by
  norm_num [meanHittingTime_cornerVertex 0 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 1).walk.meanHittingTime (Measure.dirac (cornerVertex 1 0))
    {cornerVertex 1 1} = 10 := by
  norm_num [meanHittingTime_cornerVertex 1 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 2).walk.meanHittingTime (Measure.dirac (cornerVertex 2 0))
    {cornerVertex 2 1} = 50 := by
  norm_num [meanHittingTime_cornerVertex 2 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 3).walk.meanHittingTime (Measure.dirac (cornerVertex 3 0))
    {cornerVertex 3 1} = 250 := by
  norm_num [meanHittingTime_cornerVertex 3 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 1).walk.meanHittingTime (Measure.dirac (cornerVertex 1 0))
    {cornerVertex 1 1, cornerVertex 1 2} = 5 := by
  norm_num [meanHittingTime_cornerVertex_pair 1 (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) (by decide)]

end TauCeti.Examples.SierpinskiGasketHittingTime

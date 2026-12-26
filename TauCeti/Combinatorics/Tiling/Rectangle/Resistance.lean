/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import TauCeti.Combinatorics.Tiling.Rectangle.Connected
import TauCeti.Combinatorics.Tiling.Rectangle.Kirchhoff

/-!
# A tiled rectangle as a resistor

Between the top and the bottom edge, the Smith network of a finite tiling of a rectangle of width
`W` and height `H` behaves as a single resistor, whatever the tiling:

* `TauCeti.RectTiling.effResistance_smithNetwork`: its effective resistance is `H / W`;
* `TauCeti.RectTiling.level_eq_mul_voltage`: the level of every segment is `W` times its voltage
  for the unit current from the top edge to the bottom edge.

So the shape of the rectangle and the heights of all segments are determined by the network
alone, up to scale. Both follow from Kirchhoff's laws for the levels, since on a connected network
a potential harmonic away from two vertices is determined by its values there.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, (2.13), p. 316.
* B. Blander and D. Lo, *Tilings*, University of Washington REU notes (1997),
  `sites.math.washington.edu/~reu/papers/1997/lo/lo.pdf`, the proof of
  Theorem 2.2, p. 5, for the effective resistance, and the remark after the proof of Theorem 2.1,
  p. 5, for the levels as voltages.
-/

public section

noncomputable section

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι) [Fintype ι]

/-- The level is harmonic at every segment other than the top and the bottom edge. -/
theorem harmonicAt_level_of_notMem {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0)
    {p : D.SmithVertex} (hp : p ∉ ({D.topOf i₀, D.bottomOf j₀} : Set D.SmithVertex)) :
    D.smithNetwork.HarmonicAt D.level p := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, ← D.level_eq_H_iff hi₀,
    ← D.level_eq_zero_iff hj₀] at hp
  exact D.harmonicAt_level p ((D.level_nonneg p).lt_of_ne' hp.2) ((D.level_le_H p).lt_of_ne hp.1)

/-- **The aspect ratio is an effective resistance.** Between the top and the bottom edge, the
Smith network of a tiled rectangle of width `W` and height `H` has effective resistance
`H / W`. -/
theorem effResistance_smithNetwork {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0) :
    D.smithNetwork.effResistance (D.topOf i₀) (D.bottomOf j₀) = D.H / D.W := by
  rw [D.smithNetwork.effResistance_eq_div D.smithNetwork_connected.preconnected
    (fun _ => D.harmonicAt_level_of_notMem hi₀ hj₀)
    (by rw [level_topOf, level_bottomOf, hi₀, hj₀]; exact D.H_pos.ne'),
    D.sum_cond_mul_level_sub_eq_W hi₀, level_topOf, level_bottomOf, hi₀, hj₀, sub_zero]

/-- **Levels are voltages.** The level of every segment is `W` times its voltage for the unit
current from the top edge to the bottom edge, grounded at the bottom edge. -/
theorem level_eq_mul_voltage {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0)
    (p : D.SmithVertex) :
    D.level p = D.W * D.smithNetwork.voltage (D.topOf i₀) (D.bottomOf j₀) p := by
  rw [D.smithNetwork.apply_eq_add_div_effResistance_mul_voltage
    D.smithNetwork_connected.preconnected (fun _ => D.harmonicAt_level_of_notMem hi₀ hj₀) p,
    D.effResistance_smithNetwork hi₀ hj₀, level_topOf, level_bottomOf, hi₀, hj₀, sub_zero,
    zero_add, div_div_cancel₀ D.H_pos.ne']

end RectTiling

end TauCeti

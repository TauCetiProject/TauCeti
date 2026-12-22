/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.AddGroup
import Mathlib.Topology.Connected.Clopen

/-!
# Constant limits of positive-definite functions

On a connected group, pointwise convergence to a constant near the origin propagates to the
whole group. In particular, to prove that characteristic functions of increments tend to
`1`, it suffices to work near zero, where a limiting characteristic function cannot vanish.

The estimate behind the argument is
`TauCeti.IsPositiveDefiniteSub.norm_sub_sq_le_two_mul_map_zero_re_mul_re_sub`.
For its use with characteristic functions see K. Itô and M. Nisio, *On the convergence of
sums of independent Banach space valued random variables*, Osaka J. Math. 5 (1968), p. 37.
-/

public section

open Filter Topology

namespace TauCeti

/-- If positive-definite functions on a connected additive group converge pointwise to a
constant on a neighbourhood of zero, they converge to that constant everywhere. -/
theorem tendsto_of_eventually_tendsto_of_isPositiveDefiniteSub
    {G ι : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [PreconnectedSpace G] {l : Filter ι} {F : ι → G → ℂ} {c : ℂ}
    (hF : ∀ᶠ i in l, IsPositiveDefiniteSub (F i))
    (h : ∀ᶠ x in 𝓝 (0 : G), Tendsto (fun i ↦ F i x) l (𝓝 c)) (x : G) :
    Tendsto (fun i ↦ F i x) l (𝓝 c) := by
  have h₀ := h.self_of_nhds
  -- Near each point the convergence assertions are equivalent.
  let P (y : G) := Tendsto (fun i ↦ F i y) l (𝓝 c)
  suffices P 0 ↔ P x from this.mp h₀
  refine PreconnectedSpace.induction₂' (fun y z ↦ P y ↔ P z) (fun y ↦ ?_)
    ⟨fun _ _ _ ↦ Iff.trans⟩ 0 x
  have hy : Tendsto (fun z ↦ y - z) (𝓝 y) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := y)).sub (tendsto_id (x := 𝓝 y))
  filter_upwards [hy.eventually h] with z hz
  suffices P y ↔ P z from ⟨this, this.symm⟩
  apply tendsto_iff_of_dist
  have hlim := ((h₀.re.const_mul 2).mul (h₀.re.sub hz.re)).sqrt
  simp only [sub_self, mul_zero, Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [hF] with i hi
  rw [dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (hi.norm_sub_sq_le_two_mul_map_zero_re_mul_re_sub y z)

end TauCeti

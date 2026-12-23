/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange

/-!
# Base change for pushforward and pullback of cycles of fixed dimension

Consider a cartesian square of schemes locally of finite type over a field `k`, with
`g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and `g : Y' ⟶ Y`, where `g` is quasi-compact and
`f` has pure relative dimension `n`. For an `m`-cycle `β` on `Y'`, the `(m + n)`-cycles
`g'_* (f'^* β)` and `f^* (g_* β)` on `X` agree (`Chow.cyclesMap_cyclesPullback_of_isPullback`). For
`f` flat and `g` proper this is the base-change formula of
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG).
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Chow

/-- **Pushforward of `m`-cycles commutes with pullback.** For a cartesian square of schemes locally
of finite type over a field `k`, with `f' : X' ⟶ Y'` the base change of `f : X ⟶ Y` along a
quasi-compact `g : Y' ⟶ Y` and `f` of pure relative dimension `n`, `g'_* (f'^* β) = f^* (g_* β)`.
Quasi-compactness of `g'` and the relative dimension of `f'` follow from those of `g` and `f`; they
are assumed because the two operations are defined for morphisms with these properties. -/
theorem cyclesMap_cyclesPullback_of_isPullback (k : Type u) [Field k] {X Y X' Y' : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [X'.Over (Spec (.of k))]
    [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (X' ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))]
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [g'.IsOver (Spec (.of k))]
    [QuasiCompact g] [QuasiCompact g'] (H : IsPullback g' f' f g) (n : ℕ)
    [PureRelativeDimension n f] [PureRelativeDimension n f'] {m : ℤ}
    (β : cyclesOfDimension Y' m) :
    cyclesMap k g' (cyclesPullback k f' n β) = cyclesPullback k f n (cyclesMap k g β) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of k))
  refine Subtype.ext ?_
  rw [coe_cyclesMap, coe_cyclesPullback, coe_cyclesPullback, coe_cyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k H n _

end TauCeti.AlgebraicGeometry.Chow

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over

/-!
# Base change for pushforward and pullback of cycles of fixed dimension

Consider a cartesian square of schemes locally of finite type over a field `k`, with
`g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and `g : Y' ⟶ Y`, where `g` is quasi-compact and
`f` has pure relative dimension `n`. For an `m`-cycle `β` on `Y'`, the `(m + n)`-cycles
`g'_* (f'^* β)` and `f^* (g_* β)` on `X` agree (`Chow.cyclesMap_cyclesPullback_of_isPullback`). For
`f` flat and `g` proper this is the base-change formula of
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG).

Passing to classes, the flat pullback `Chow.ChowGroup.flatPullback` and the proper pushforward
`Chow.ChowGroup.properPushforward` form the **base-change square**
`f^* g_* = g'_* f'^* : CH_m(Y') → CH_{m+n}(X)` (`Chow.ChowGroup.flatPullback_properPushforward`;
Fulton, *Intersection Theory*, Proposition 1.7).

For a finite flat morphism of constant rank `d`, pushing forward a flat pullback multiplies
each class by `d`. In particular, `d` annihilates the kernel of pullback.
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
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have := g.locallyOfFiniteType_of_isOver (Spec (.of k))
  refine Subtype.ext ?_
  rw [coe_cyclesMap, coe_cyclesPullback, coe_cyclesPullback, coe_cyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k H _

namespace ChowGroup

/-- **The base-change square for flat pullback and proper pushforward** (Fulton, *Intersection
Theory*, Proposition 1.7; [Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG)). For a
cartesian square of schemes locally of finite type over a field `k`, with `f' : X' ⟶ Y'` the base
change of `f : X ⟶ Y` flat of pure relative dimension `n` along `g : Y' ⟶ Y` proper, and
`g' : X' ⟶ X`, the maps `f^* g_*` and `g'_* f'^*` from `CH_m(Y')` to `CH_{m+n}(X)` agree. The
flatness and relative dimension of `f'` and the properness of `g'` follow from those of `f` and
`g`; they are assumed because the two operations are defined for morphisms with these properties.
-/
theorem flatPullback_properPushforward (k : Type u) [Field k] {X Y X' Y' : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [X'.Over (Spec (.of k))]
    [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (X' ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [g'.IsOver (Spec (.of k))]
    [Flat f] [Flat f'] [IsProper g] [IsProper g'] (H : IsPullback g' f' f g) (n : ℕ)
    [PureRelativeDimension n f] [PureRelativeDimension n f'] {m : ℤ} :
    (flatPullback k f n).comp (properPushforward k g (n := m)) =
      (properPushforward k g').comp (flatPullback k f' n) := by
  ext β
  simp only [AddMonoidHom.comp_apply, properPushforward_cycleClass, flatPullback_cycleClass,
    cyclesMap_cyclesPullback_of_isPullback k H n]

/-- For a finite flat morphism of constant rank `d`, the composite `f_* f^*` on Chow groups
is multiplication by `d`. The dimension adjustment identifies `m + 0` with `m`.

This generalizes the isomorphism computation of the GromovWitten contributors in
[VistoliPushforward.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/VistoliPushforward.lean#L471-L486)
under Apache 2.0, using the multiplicity-weighted finite flat formula on cycles. -/
theorem properPushforward_flatPullback_of_finrank_eq (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ}
    (hd : ∀ y, f.finrank y = d) {m : ℤ} (a : ChowGroup Y m) :
    congr (by simp) (properPushforward k f (flatPullback k f 0 a)) = d • a := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  rw [flatPullback_cycleClass, properPushforward_cycleClass, ← map_nsmul]
  apply congr_cycleClass
  rw [coe_cyclesMap, coe_cyclesPullback]
  exact AlgebraicCycle.map_height_pullback_of_finrank_eq f hd (α : AlgebraicCycle Y ℤ)

/-- The rank of a finite flat morphism of constant rank annihilates every Chow class
whose pullback vanishes. -/
theorem nsmul_eq_zero_of_flatPullback_eq_zero (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ}
    (hd : ∀ y, f.finrank y = d) {m : ℤ} {a : ChowGroup Y m} (ha : flatPullback k f 0 a = 0) :
    d • a = 0 := by
  rw [← properPushforward_flatPullback_of_finrank_eq k f hd, ha, map_zero, map_zero]

end ChowGroup

end TauCeti.AlgebraicGeometry.Chow

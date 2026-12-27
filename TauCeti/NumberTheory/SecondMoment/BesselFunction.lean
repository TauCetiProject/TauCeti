/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.CoordProd
public import TauCeti.NumberTheory.SecondMoment.Filling

/-!
# The global Bessel function of filling data

Let `S` be filling data over a CM field `E` (`TauCeti.SecondMoment.Filling`), carrying a Bessel
system at each infinite place `v`, all on the same local group `G₁`, the unitary group of the
split form of `diag(1_κ, -1)` with `ϱ` hyperbolic planes. Each Bessel system has a finite index
set and a cut pair of continuous functions `W` (`full`) and `W♭` (`cut`) from `G₁` to the
coordinate space of that index set.

The **global Bessel function** of `S` collects these local functions into one function of a point
`y = (y_v)` of the product group `∏_v G₁` and a tuple `i = (i_v)` of local indices
(`TauCeti.SecondMoment.Filling.BesselCoord`): the full one `W_i(y) = ∏_v W_v(y_v)_{i_v}`
(`besselFn`) and its cut `W♭_i(y) = ∏_v W♭_v(y_v)_{i_v}` (`besselFnCut`). It is continuous in `y`,
its norm is the product of the norms of the local coordinates, and a single coordinate of a local
value is bounded by that value's norm, so the global norm is bounded by the product of the norms of
the local values. These norm bounds are what controls the convergence of the Poincaré series built
from `W`. Both functions are products of coordinates in the sense of `TauCeti.coordProd`, from which
these properties are specialised.

## Main definitions

* `TauCeti.SecondMoment.Filling.BesselCoord`: the index tuples `(i_v)_v` of the Bessel systems.
* `TauCeti.SecondMoment.Filling.besselFn`: the global full Bessel function `W_i(y)`.
* `TauCeti.SecondMoment.Filling.besselFnCut`: the global cut Bessel function `W♭_i(y)`.

## Main results

* `TauCeti.SecondMoment.Filling.continuous_besselFn`, `continuous_besselFnCut`: continuity in `y`.
* `TauCeti.SecondMoment.Filling.norm_besselFn`, `norm_besselFnCut`: the norm as a product of the
  norms of the local coordinates.
* `TauCeti.SecondMoment.Filling.nnNorm_besselFn_le`, `nnNorm_besselFnCut_le`: the bound of the norm
  by the product of the norms of the local values.

## References

* Adapted from `New.Filling.besselFn` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Unfolding/Setup.lean`.
  There the two functions of the cut pair are selected by a `New.FullOrCut` argument; here they are
  the two fields of `TauCeti.BesselSystem`, giving the two global functions.
-/

public section

open Matrix NumberField

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-- The index tuples of the Bessel systems of the filling data `S`: one local index at each
infinite place of `E`. It is a finite type. -/
abbrev BesselCoord : Type _ := ∀ v : InfinitePlace E, (S.besselSystem v).Index

variable {S}

/-- The **global full Bessel function** `W_i(y) = ∏_v W_v(y_v)_{i_v}`: the product over the
infinite places `v` of `E` of the `i_v`-th coordinate of the full Bessel function `W_v` of the
Bessel system at `v`, evaluated at `y_v`. -/
noncomputable def besselFn
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) : ℂ :=
  coordProd (fun v ↦ (S.besselSystem v).full (y v)) i

/-- The **global cut Bessel function** `W♭_i(y) = ∏_v W♭_v(y_v)_{i_v}`: the product over the
infinite places `v` of `E` of the `i_v`-th coordinate of the cut Bessel function `W♭_v` of the
Bessel system at `v`, evaluated at `y_v`. -/
noncomputable def besselFnCut
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) : ℂ :=
  coordProd (fun v ↦ (S.besselSystem v).cut (y v)) i

/-- The defining product of `TauCeti.SecondMoment.Filling.besselFn`. -/
theorem besselFn_apply
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) :
    besselFn y i = ∏ v, (S.besselSystem v).full (y v) (i v) :=
  coordProd_apply _ i

/-- The defining product of `TauCeti.SecondMoment.Filling.besselFnCut`. -/
theorem besselFnCut_apply
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) :
    besselFnCut y i = ∏ v, (S.besselSystem v).cut (y v) (i v) :=
  coordProd_apply _ i

/-- The global full Bessel function is continuous in the point `y`. -/
@[fun_prop]
theorem continuous_besselFn (i : S.BesselCoord) :
    Continuous fun y : InfinitePlace E →
        unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) ↦ besselFn y i :=
  (continuous_coordProd i).comp (by fun_prop)

/-- The global cut Bessel function is continuous in the point `y`. -/
@[fun_prop]
theorem continuous_besselFnCut (i : S.BesselCoord) :
    Continuous fun y : InfinitePlace E →
        unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) ↦ besselFnCut y i :=
  (continuous_coordProd i).comp (by fun_prop)

/-- The norm of the global full Bessel function is the product of the norms of the local
coordinates. -/
theorem norm_besselFn
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) :
    ‖besselFn y i‖ = ∏ v, ‖(S.besselSystem v).full (y v) (i v)‖ :=
  norm_coordProd _ i

/-- The norm of the global cut Bessel function is the product of the norms of the local
coordinates. -/
theorem norm_besselFnCut
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) :
    ‖besselFnCut y i‖ = ∏ v, ‖(S.besselSystem v).cut (y v) (i v)‖ :=
  norm_coordProd _ i

/-- The norm of the global full Bessel function is bounded by the product over the infinite places
of the norms of the local values `W_v(y_v)`, a single coordinate being bounded by the norm of its
vector. -/
theorem nnNorm_besselFn_le
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) :
    ‖besselFn y i‖₊ ≤ ∏ v, ‖(S.besselSystem v).full (y v)‖₊ :=
  nnNorm_coordProd_le _ i

/-- The norm of the global cut Bessel function is bounded by the product over the infinite places
of the norms of the local values `W♭_v(y_v)`, a single coordinate being bounded by the norm of its
vector. -/
theorem nnNorm_besselFnCut_le
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord) :
    ‖besselFnCut y i‖₊ ≤ ∏ v, ‖(S.besselSystem v).cut (y v)‖₊ :=
  nnNorm_coordProd_le _ i

end TauCeti.SecondMoment.Filling

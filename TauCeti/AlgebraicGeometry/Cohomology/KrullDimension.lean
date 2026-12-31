/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sheaves.Cohomology.KrullDimension

/-!
# Vanishing of cohomology above the dimension of a scheme

The underlying space of a quasi-compact quasi-separated scheme `X` is spectral, so by Scheiderer's
theorem (`TauCeti.Topology.subsingleton_H_of_topologicalKrullDim_le`) the cohomology of every sheaf
of `𝒪_X`-modules vanishes in the degrees above the Krull dimension of `X`. For a Noetherian scheme
this is Grothendieck's vanishing theorem. The modules need not be quasi-coherent.

## Main results

* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt`: if
  `dim X < q`, then `H^q(X, M) = 0` for every sheaf of modules `M`.

## References

* [The Stacks Project, Proposition 20.20.7 (02UZ)](https://stacks.math.columbia.edu/tag/02UZ),
  Grothendieck vanishing for Noetherian spaces, and
  [Proposition 20.22.4 (0A3G)](https://stacks.math.columbia.edu/tag/0A3G) for spectral spaces.
-/

public section

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **Grothendieck vanishing.** On a quasi-compact quasi-separated scheme of dimension below `q`,
for instance a Noetherian one, every sheaf of modules has vanishing cohomology in degree `q`. -/
@[stacks 02UZ "for sheaves of modules on quasi-compact quasi-separated schemes"]
theorem subsingleton_cohomology_of_topologicalKrullDim_lt {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) {q : ℕ} (hq : topologicalKrullDim X < q) :
    Subsingleton (Cohomology M q) := by
  cases q with
  | zero =>
    have : IsEmpty X := by
      rw [← TauCeti.topologicalKrullDim_eq_bot_iff]
      exact WithBot.lt_coe_bot.mp (by exact_mod_cast hq)
    exact subsingleton_cohomology_of_isEmpty M 0
  | succ d =>
    have : SpectralSpace X := {}
    exact TauCeti.Topology.subsingleton_H_of_topologicalKrullDim_le (d := d)
      (ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast hq)) _ d.lt_succ_self

end AlgebraicGeometry.Scheme.Modules

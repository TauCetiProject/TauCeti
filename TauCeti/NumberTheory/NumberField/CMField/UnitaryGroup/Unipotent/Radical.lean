/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.UnipotentRadical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic

/-!
# The adelic unipotent radical of a matrix

Let `E` be a CM field, `s` a sign vector and `G(s) = G_∞(s) × G_f` the adelic unitary group,
preserving the form `J` that is `diag(s)` at the infinite places and `1_n` at the finite places. For
an adelic matrix `a`, the subgroup `TauCeti.adelicUnipotentRadical s a` of `G(s)` consists of the
`g` that fix the columns of `a` and act trivially on the form restricted to their `J`-orthogonal:
componentwise, the subgroup `Matrix.unipotentRadical` of `diag(s)` and of the infinite components of
`a`, times that of `1_n` and of the finite components. Place by place, when the components of the
columns of `a` are totally isotropic with `a^⊥⊥ = a`, each component is the unipotent radical of the
stabiliser of their span over that completion; it is the group of adelic points of the unipotent
radical of a global parabolic only when the column span of `a` descends to a subspace defined over
`E`. It is closed (`TauCeti.isClosed_adelicUnipotentRadical`).

## Attribution

Adapted from `New.unipotentRadical` and `New.isClosed_unipotentRadical` in
`src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι m : Type*} [Fintype ι]
  [DecidableEq ι]

variable (s : ι → ℤˣ) (a : Matrix ι m 𝔸[E]) in
/-- The elements `g = (g_∞, g_f)` of `G(s)` such that `g_∞` lies in `Matrix.unipotentRadical` of
`diag(s)` and the infinite components of `a`, and `g_f` in that of `1_n` and the finite components
of `a`. Place by place, for totally isotropic columns with `a^⊥⊥ = a`, its components are the
unipotent radicals of the stabilisers of the column spans; see the module docstring for the
global interpretation. -/
noncomputable def adelicUnipotentRadical : Subgroup (adelicUnitaryGroup E s) :=
  ((unipotentRadical (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) (a.map Prod.fst)).prod
    (unipotentRadical 1 (a.map Prod.snd))).subgroupOf (adelicUnitaryGroup E s)

variable {s : ι → ℤˣ} {a : Matrix ι m 𝔸[E]}

/-- `adelicUnipotentRadical s a` is closed in `G(s)`. -/
theorem isClosed_adelicUnipotentRadical :
    IsClosed (adelicUnipotentRadical s a : Set (adelicUnitaryGroup E s)) := by
  rw [adelicUnipotentRadical, Subgroup.coe_subgroupOf, Subgroup.coe_prod]
  exact (isClosed_unipotentRadical.prod isClosed_unipotentRadical).preimage continuous_subtypeVal

end TauCeti

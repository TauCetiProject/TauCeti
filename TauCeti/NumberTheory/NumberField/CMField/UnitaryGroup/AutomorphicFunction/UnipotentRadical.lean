/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix

/-!
# The adelic unipotent radical of a matrix

Let `E` be a CM field, `s` a sign vector and `G(s) = G_∞(s) × G_f` the adelic unitary group,
preserving the form `J` that is `diag(s)` at the infinite places and `1_n` at the finite places.
For an adelic matrix `a`, the subgroup `TauCeti.adelicUnipotentRadical s a` of `G(s)` consists of
the `g` that fix the columns of `a` and act trivially on the form restricted to their
`J`-orthogonal: componentwise, the unipotent radical `Matrix.unipotentRadical` of
`diag(s)` and of the infinite components of `a`, times that of `1_n` and of the finite
components. It is closed (`TauCeti.isClosed_adelicUnipotentRadical`).

## Attribution

Adapted from `New.unipotentRadical`, `New.mem_unipotentRadical_iff` and
`New.isClosed_unipotentRadical` in `src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι m : Type*} [Fintype ι]
  [DecidableEq ι]

variable (s : ι → ℤˣ) (a : Matrix ι m 𝔸[E]) in
/-- The **adelic unipotent radical** of an adelic matrix `a`: the elements `g = (g_∞, g_f)` of
`G(s)` such that `g_∞` lies in the unipotent radical of the infinite components of `a` for
`diag(s)`, and `g_f` in that of the finite components of `a` for `1_n`. -/
noncomputable def adelicUnipotentRadical : Subgroup (adelicUnitaryGroup E s) :=
  ((unipotentRadical (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) (a.map Prod.fst)).prod
    (unipotentRadical 1 (a.map Prod.snd))).subgroupOf (adelicUnitaryGroup E s)

variable {s : ι → ℤˣ} {a : Matrix ι m 𝔸[E]}

/-- Membership in the adelic unipotent radical is membership of the two components in the
unipotent radicals of the components of `a`. -/
theorem mem_adelicUnipotentRadical_iff {g : adelicUnitaryGroup E s} :
    g ∈ adelicUnipotentRadical s a ↔
      (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 ∈
          unipotentRadical (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) (a.map Prod.fst) ∧
        (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 ∈ unipotentRadical 1 (a.map Prod.snd) :=
  Iff.rfl

/-- The adelic unipotent radical is closed in `G(s)`. -/
theorem isClosed_adelicUnipotentRadical :
    IsClosed (adelicUnipotentRadical s a : Set (adelicUnitaryGroup E s)) := by
  rw [adelicUnipotentRadical, Subgroup.coe_subgroupOf, Subgroup.coe_prod]
  exact (isClosed_unipotentRadical.prod isClosed_unipotentRadical).preimage continuous_subtypeVal

end TauCeti

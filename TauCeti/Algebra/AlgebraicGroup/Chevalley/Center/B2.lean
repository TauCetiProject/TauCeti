/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Center.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo.Transport

/-!
# The centre of the simply connected Chevalley group of type `B₂` in characteristic two

Over a field `K`, the centre of the elementary subgroup of the simply connected Chevalley group
`G_sc(B₂)` consists of the torus points on which every root is trivial
(`TauCeti.DynkinType.ChevalleyDatum.mem_center_elementarySubgroup_iff`). In type `B₂` the
fundamental weight `ϖ₁` and twice the fundamental weight `ϖ₂` are roots, so such a torus point
has coordinates `s₁ = 1` and `s₂ ^ 2 = 1`: the centre is `Hom(P / Q, Kˣ) = μ₂(K)`. In
characteristic two `1` is the only square root of `1`, so the centre is trivial, although the
group scheme `μ₂` is not. No assumption that `K` is perfect or algebraically closed is needed.

## Main results

* `TauCeti.DynkinType.center_elementarySubgroup_scChevalleyDatum_B_two_eq_bot`: the elementary
  subgroup of `G_sc(B₂)` has trivial centre in characteristic two.
-/

public section

namespace TauCeti.DynkinType

universe u

/-- **The elementary subgroup of `G_sc(B₂)` has trivial centre in characteristic two.** Its
centre consists of the torus points on which every root is trivial, the points of
`Hom(P / Q, Kˣ) = μ₂(K)`, and `1` is the only square root of `1` in a field of characteristic
two. -/
theorem center_elementarySubgroup_scChevalleyDatum_B_two_eq_bot (ht : (B 2).Valid) (K : Type u)
    [Field K] [CharP K 2] :
    Subgroup.center (((B 2).scChevalleyDatum ht).elementarySubgroup K) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨s, hgs, hroot⟩ :=
    (((B 2).scChevalleyDatum ht).mem_center_elementarySubgroup_iff K g).mp hg
  -- A torus parameter of rank two on which the tabulated roots `2` and `3`, that is `ϖ₁` and
  -- `2ϖ₂`, are trivial has coordinates `r 0 = 1` and `r 1 ^ 2 = 1`, so it is trivial.
  have key : ∀ r : Fin 2 → Kˣ, torusCharacter r (b2Root 2) = 1 →
      torusCharacter r (b2Root 3) = 1 → r = 1 := by
    intro r h₂ h₃
    rw [torusCharacter_def, Fin.prod_univ_two] at h₂ h₃
    have hr₀ : r 0 = 1 := by simpa [b2Root] using h₂
    have hr₁ : r 1 ^ 2 = 1 := by simpa [b2Root] using h₃
    have hsq : (r 1 : K) ^ 2 = 1 ^ 2 := by
      rw [one_pow, ← Units.val_pow_eq_pow_val, hr₁, Units.val_one]
    exact funext (Fin.forall_fin_two.mpr ⟨hr₀, Units.ext (CharTwo.sq_injective hsq)⟩)
  have h₂ := hroot (b2RootIndex 2)
  have h₃ := hroot (b2RootIndex 3)
  rw [scChevalleyDatum_coordinateRoot, root_b2RootIndex] at h₂ h₃
  -- `Fin (B 2).rank` is `Fin 2` by definition, so `key` applies to `s`.
  have hs : s = 1 := key s h₂ h₃
  exact Subgroup.mem_bot.mpr (Subtype.ext (by rw [hgs, hs, map_one, Subgroup.coe_one]))

end TauCeti.DynkinType

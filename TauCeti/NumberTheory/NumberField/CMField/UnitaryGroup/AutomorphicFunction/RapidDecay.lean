/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth

/-!
# Rapidly decreasing automorphic functions of a level

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f` and rational points `Γ_V`. For a subgroup `K` of `G_f`, this
file defines the space of continuous functions on `Γ_V \ G(s) / K` that decay rapidly for the
height of `V`. No type at the infinite places is asked, so the space is stable under products with
automorphic functions of moderate growth and level `K`, for instance theta kernels.

For `K = 1` the level condition is empty, and the space consists of all rapidly decreasing
automorphic functions (`mem_rapidDecayAutomorphicFunctionsOfLevel_bot_iff`).

## Main definitions

* `TauCeti.FramedHermitianSpace.rapidDecayAutomorphicFunctionsOfLevel V K`: the rapidly decreasing
  automorphic functions of level `K`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_rapidDecayAutomorphicFunctionsOfLevel_iff`: the characterisation
  of membership.
* `TauCeti.FramedHermitianSpace.mem_rapidDecayAutomorphicFunctionsOfLevel_bot_iff`: for the trivial
  level these are all rapidly decreasing automorphic functions.
* `TauCeti.FramedHermitianSpace.rapidDecayAutomorphicFunctionsOfLevel_antitone`: a smaller level
  allows more functions.
* `TauCeti.FramedHermitianSpace.star_mem_rapidDecayAutomorphicFunctionsOfLevel`: stability under
  complex conjugation.
* `TauCeti.FramedHermitianSpace.mul_mem_rapidDecayAutomorphicFunctionsOfLevel`: stability under
  products with automorphic functions of moderate growth and level `K`.

## Attribution

Adapted from `New.Space.rapidFunctions` and `New.Space.star_mem_rapidFunctions` in
`src/Lib/Adelic/AutomorphicForms/Basic.lean` and `New.Rows.rapidOfLevel`,
`New.Rows.mem_rapidOfLevel_iff` and `New.Rows.star_mem_rapidOfLevel` in
`src/Lib/Weil/DualPair/HolomorphicData.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at `bc0e48a9c6` (Apache 2.0), which descends from https://github.com/lsernau/grh-lean
(Copyright 2026 Anthropic, PBC). There the level is the principal level of an integer, and a
function without a level is still asked to be invariant under some open subgroup of `G_f`; here the
level is any subgroup.
-/

public section

noncomputable section

open NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The space of **rapidly decreasing automorphic functions of level `K`** on `G(s)`, for a subgroup
`K` of the finite adelic unitary group: the continuous functions that are left invariant under the
rational points `Γ_V`, decay rapidly for the height of `V`, and are right invariant under `K`. -/
def rapidDecayAutomorphicFunctionsOfLevel (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    Submodule ℂ (adelicUnitaryGroup E s → ℂ) where
  carrier := {F | V.IsAutomorphicFunction F ∧ V.HasRapidDecay F ∧
    ∀ k ∈ K, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g}
  zero_mem' := ⟨V.isAutomorphicFunction_const 0, hasRapidDecay_zero, fun _ _ _ ↦ rfl⟩
  add_mem' := fun ⟨hF, hF', hFK⟩ ⟨hG, hG', hGK⟩ ↦
    ⟨hF.map₂ hG continuous_add, hF'.add hG', fun k hk g ↦ by
      simp only [Pi.add_apply, hFK k hk g, hGK k hk g]⟩
  smul_mem' := fun c _ ⟨hF, hF', hFK⟩ ↦
    ⟨hF.map (continuous_const_smul c), hF'.const_smul c, fun k hk g ↦ by
      simp only [Pi.smul_apply, hFK k hk g]⟩

variable {V} {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {F F' : adelicUnitaryGroup E s → ℂ}

/-- `F` is a rapidly decreasing automorphic function of level `K` exactly when it is automorphic,
decays rapidly, and is right invariant under `K`. -/
@[simp]
theorem mem_rapidDecayAutomorphicFunctionsOfLevel_iff :
    F ∈ V.rapidDecayAutomorphicFunctionsOfLevel K ↔
      V.IsAutomorphicFunction F ∧ V.HasRapidDecay F ∧
        ∀ k ∈ K, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g :=
  Iff.rfl

/-- For the trivial level there is no invariance condition: the space consists of all rapidly
decreasing automorphic functions. -/
theorem mem_rapidDecayAutomorphicFunctionsOfLevel_bot_iff :
    F ∈ V.rapidDecayAutomorphicFunctionsOfLevel ⊥ ↔
      V.IsAutomorphicFunction F ∧ V.HasRapidDecay F := by
  simp

variable (V) in
/-- A smaller level allows more functions. -/
theorem rapidDecayAutomorphicFunctionsOfLevel_antitone :
    Antitone V.rapidDecayAutomorphicFunctionsOfLevel :=
  fun _ _ hK _ ⟨hF, hF', hFK⟩ ↦ ⟨hF, hF', fun k hk ↦ hFK k (hK hk)⟩

/-- The complex conjugate of a rapidly decreasing automorphic function of level `K` is one too. -/
theorem star_mem_rapidDecayAutomorphicFunctionsOfLevel
    (hF : F ∈ V.rapidDecayAutomorphicFunctionsOfLevel K) :
    star F ∈ V.rapidDecayAutomorphicFunctionsOfLevel K := by
  obtain ⟨hF, hF', hFK⟩ := hF
  exact ⟨hF.map continuous_star, hF'.of_norm_le fun g ↦ (norm_star (F g)).le, fun k hk g ↦ by
    simp only [Pi.star_apply, hFK k hk g]⟩

/-- **Level multipliers.** The product of a rapidly decreasing automorphic function of level `K`
with an automorphic function of moderate growth that is right invariant under `K` is a rapidly
decreasing automorphic function of level `K`. -/
theorem mul_mem_rapidDecayAutomorphicFunctionsOfLevel
    (hF : F ∈ V.rapidDecayAutomorphicFunctionsOfLevel K)
    (h_aut : V.IsAutomorphicFunction F') (h_mod : V.HasModerateGrowth F')
    (hK : ∀ k ∈ K, ∀ g, F' (g * adelicUnitaryGroup.ofFinite E s k) = F' g) :
    F * F' ∈ V.rapidDecayAutomorphicFunctionsOfLevel K := by
  obtain ⟨hF, hF', hFK⟩ := hF
  exact ⟨hF.map₂ h_aut continuous_mul, hF'.mul h_mod, fun k hk g ↦ by
    simp only [Pi.mul_apply, hFK k hk g, hK k hk g]⟩

end TauCeti.FramedHermitianSpace

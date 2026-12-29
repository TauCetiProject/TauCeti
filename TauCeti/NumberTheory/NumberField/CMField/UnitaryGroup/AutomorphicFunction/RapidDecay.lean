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
*
  `TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ`:
  every automorphic function decays rapidly when `Γ_V` is cocompact in `G(s)`.

## Attribution

Adapted from `New.Space.rapidFunctions`, `New.Space.star_mem_rapidFunctions`, and
`New.Space.isRapid_of_isCocompact` in `src/Lib/Adelic/AutomorphicForms/Basic.lean` and
`New.Rows.rapidOfLevel`, `New.Rows.mem_rapidOfLevel_iff` and `New.Rows.star_mem_rapidOfLevel` in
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
open scoped Pointwise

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

section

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

end

/-- **Automorphic functions decay rapidly when `Γ_V` is cocompact**: if `Γ_V * C = G(s)` for a
compact set `C`, every continuous left `Γ_V`-invariant function `F` on `G(s)` has rapid decay. -/
theorem IsAutomorphicFunction.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ
    {V : FramedHermitianSpace E s} {X : Type*} [SeminormedAddCommGroup X]
    {F : adelicUnitaryGroup E s → X} (hF : V.IsAutomorphicFunction F)
    {C : Set (adelicUnitaryGroup E s)} (hC : IsCompact C)
    (hΓC : (V.rationalPoints : Set (adelicUnitaryGroup E s)) * C = Set.univ) :
    V.HasRapidDecay F := by
  refine V.hasRapidDecay_iff.2 fun B ↦ ?_
  -- `F` and the height are left invariant under `Γ_V` and bounded on `C`.
  obtain ⟨H, hH⟩ := V.exists_height_le_of_isCompact hC
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨M * H ^ B, fun g ↦ ?_⟩
  obtain ⟨_, hγ, c, hc, rfl⟩ := hΓC.ge (Set.mem_univ g)
  beta_reduce
  rw [hF.rationalPoint_mul hγ]
  -- The height is invariant under the image of a rational matrix, so write `γ` as one.
  rw [SetLike.mem_coe, rationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  rw [height_rationalEmbedding_mul]
  have hc₀ := (V.height_pos c).le
  exact mul_le_mul (hM c hc) (pow_le_pow_left₀ hc₀ (hH c hc) B) (pow_nonneg hc₀ B)
    ((norm_nonneg _).trans (hM c hc))

end TauCeti.FramedHermitianSpace

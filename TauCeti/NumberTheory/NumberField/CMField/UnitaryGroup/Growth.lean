/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum

/-!
# Moderate growth and rapid decay on adelic unitary groups

Let `V = (J, x)` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with
first minimum `λ(V)` and height `ht_V(g) = 1/λ(V·g)` on the adelic unitary group `G(s)`
(`TauCeti.FramedHermitianSpace.height`). A function `F` on `G(s)` has **moderate growth** if
`‖F(g)‖ ≤ C·ht_V(g)^B` for some constants `C` and `B`, and **rapid decay** if
`‖F(g)‖·ht_V(g)^B` is bounded for every `B`. These are the growth conditions in which automorphic
forms on `G(s)` are measured.

The height satisfies `ht_V(gh) ≤ C·ht_V(g)` uniformly for `h` in a compact set
(`TauCeti.FramedHermitianSpace.exists_height_mul_le`) and is left invariant under the rational
points `Γ_V` (`TauCeti.FramedHermitianSpace.height_rationalEmbedding_mul`). So both growth
conditions are invariant under right translation by `G(s)` and left translation by `Γ_V`. Bounded
functions have moderate growth, and continuous functions with compact support decay rapidly.

## Main definitions

* `TauCeti.FramedHermitianSpace.HasModerateGrowth`: `‖F(g)‖ ≤ C·ht_V(g)^B` for some `C`, `B`.
* `TauCeti.FramedHermitianSpace.HasRapidDecay`: `‖F(g)‖·ht_V(g)^B` is bounded for every `B`.

## Main results

* `TauCeti.FramedHermitianSpace.HasModerateGrowth.comp_mul_right`,
  `TauCeti.FramedHermitianSpace.HasRapidDecay.comp_mul_right`: invariance under right
  translation.
* `TauCeti.FramedHermitianSpace.HasRapidDecay.of_norm_le_mul`: a function bounded by a rapidly
  decaying function times a function of moderate growth decays rapidly.
* `TauCeti.FramedHermitianSpace.HasRapidDecay.exists_norm_mul_height_comp_pow_le`: rapid decay
  absorbs the powers of the height of another space along a map that increases heights by at most
  a constant factor.
* `TauCeti.FramedHermitianSpace.hasRapidDecay_of_hasCompactSupport`: continuous functions with
  compact support decay rapidly.

The definitions follow `[ShortProof]`, `src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
(`New.Space.IsModerate`, `New.Space.IsRapid`) in grh-lean, https://github.com/lsernau/grh-lean,
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`. The closure properties are not taken from that
project, and no code from it is copied.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Set
open scoped NumberField.AdeleRing BoundedContinuousFunction

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-! ### Moderate growth and rapid decay -/

section Growth

variable (V : FramedHermitianSpace E s) {W W' W'' : Type*} [SeminormedAddCommGroup W]
  [SeminormedAddCommGroup W'] [SeminormedAddCommGroup W'']
  {T T' : Type*} [Norm T] [Norm T'] {U : Type*} [SeminormedAddGroup U]

/-- A function `F` on `G(s)` has **moderate growth** (for the height of `V`) if
`‖F(g)‖ ≤ C·ht_V(g)^B` for some constants `C` and `B`. Since `ht_V ≥ 1`, one may take
`B` to be a natural number, as in `hasModerateGrowth_iff`. -/
def HasModerateGrowth (F : adelicUnitaryGroup E s → T) : Prop :=
  TauCeti.HasModerateGrowth V.height F

/-- A function `F` on `G(s)` has **rapid decay** (for the height of `V`) if `‖F(g)‖·ht_V(g)^B` is
bounded for every `B`. -/
def HasRapidDecay (F : adelicUnitaryGroup E s → W) : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, ∀ g, ‖F g‖ * V.height g ^ B ≤ C

/-- Moderate growth for the unitary group is moderate growth for the height of the frame. -/
theorem hasModerateGrowth_def {F : adelicUnitaryGroup E s → T} :
    V.HasModerateGrowth F ↔ TauCeti.HasModerateGrowth V.height F :=
  Iff.rfl

/-- A function has moderate growth iff it has a bound by a constant times a natural power
of the height. Real exponents can be rounded up since the height is at least one. -/
theorem hasModerateGrowth_iff {F : adelicUnitaryGroup E s → T} :
    V.HasModerateGrowth F ↔ ∃ C : ℝ, ∃ B : ℕ, ∀ g, ‖F g‖ ≤ C * V.height g ^ B :=
  TauCeti.HasModerateGrowth.iff_nat V.one_le_height

/-- The defining property of rapid decay. -/
theorem hasRapidDecay_iff {F : adelicUnitaryGroup E s → W} :
    V.HasRapidDecay F ↔ ∀ B : ℕ, ∃ C : ℝ, ∀ g, ‖F g‖ * V.height g ^ B ≤ C :=
  Iff.rfl

variable {V}

/-- The constant of a moderate growth bound can be taken nonnegative. -/
theorem HasModerateGrowth.exists_nonneg {F : adelicUnitaryGroup E s → T}
    (hF : V.HasModerateGrowth F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ g, ‖F g‖ ≤ C * V.height g ^ B := by
  obtain ⟨C, B, hC⟩ := V.hasModerateGrowth_iff.mp hF
  refine ⟨max C 0, le_max_right _ _, B, fun g ↦ (hC g).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (V.height_pos g).le _)

/-- A function bounded in norm by a function of moderate growth has moderate growth. -/
theorem HasModerateGrowth.of_norm_le {F : adelicUnitaryGroup E s → T}
    {G : adelicUnitaryGroup E s → T'} (hG : V.HasModerateGrowth G) (h : ∀ g, ‖F g‖ ≤ ‖G g‖) :
    V.HasModerateGrowth F :=
  TauCeti.HasModerateGrowth.of_norm_le hG h

/-- A function bounded in norm by a function of rapid decay has rapid decay. -/
theorem HasRapidDecay.of_norm_le {F : adelicUnitaryGroup E s → W}
    {G : adelicUnitaryGroup E s → W'} (hG : V.HasRapidDecay G) (h : ∀ g, ‖F g‖ ≤ ‖G g‖) :
    V.HasRapidDecay F := fun B ↦ by
  obtain ⟨C, hC⟩ := hG B
  exact ⟨C, fun g ↦ (mul_le_mul_of_nonneg_right (h g) (pow_nonneg (V.height_pos g).le _)).trans
    (hC g)⟩

/-- Bounded functions have moderate growth. -/
theorem hasModerateGrowth_of_norm_le {F : adelicUnitaryGroup E s → T} (C : ℝ)
    (h : ∀ g, ‖F g‖ ≤ C) : V.HasModerateGrowth F :=
  TauCeti.HasModerateGrowth.of_bounded h

/-- Constant functions have moderate growth. -/
@[simp]
theorem hasModerateGrowth_const (w : T) : V.HasModerateGrowth fun _ ↦ w :=
  TauCeti.HasModerateGrowth.const w

/-- The zero function has moderate growth. -/
@[simp]
theorem hasModerateGrowth_zero [Zero T] : V.HasModerateGrowth (0 : adelicUnitaryGroup E s → T) :=
  TauCeti.HasModerateGrowth.zero

variable (V) in
/-- The height itself has moderate growth. -/
theorem hasModerateGrowth_height : V.HasModerateGrowth V.height :=
  TauCeti.HasModerateGrowth.height fun g ↦ (V.height_pos g).le

/-- Rapidly decaying functions have moderate growth: they are bounded. -/
theorem HasRapidDecay.hasModerateGrowth {F : adelicUnitaryGroup E s → W}
    (hF : V.HasRapidDecay F) : V.HasModerateGrowth F := by
  obtain ⟨C, hC⟩ := hF 0
  exact hasModerateGrowth_of_norm_le C fun g ↦ by simpa only [pow_zero, mul_one] using hC g

/-- The zero function has rapid decay. -/
@[simp]
theorem hasRapidDecay_zero : V.HasRapidDecay (0 : adelicUnitaryGroup E s → W) :=
  fun _ ↦ ⟨0, fun _ ↦ by rw [Pi.zero_apply, norm_zero, zero_mul]⟩

/-- **Products.** If `‖u(g)‖ ≤ ‖a(g)‖·‖b(g)‖` with `a` and `b` of moderate growth, then `u` has
moderate growth. -/
theorem HasModerateGrowth.of_norm_le_mul {a : adelicUnitaryGroup E s → T}
    {b : adelicUnitaryGroup E s → U} {u : adelicUnitaryGroup E s → T'}
    (ha : V.HasModerateGrowth a) (hb : V.HasModerateGrowth b)
    (h : ∀ g, ‖u g‖ ≤ ‖a g‖ * ‖b g‖) : V.HasModerateGrowth u :=
  TauCeti.HasModerateGrowth.of_norm_le_mul ha hb (fun g ↦ (V.height_pos g).le) h

/-- **Products.** If `‖u(g)‖ ≤ ‖a(g)‖·‖b(g)‖` with `a` of rapid decay and `b` of moderate growth,
then `u` has rapid decay. -/
theorem HasRapidDecay.of_norm_le_mul {a : adelicUnitaryGroup E s → W}
    {b : adelicUnitaryGroup E s → W'} {u : adelicUnitaryGroup E s → W''}
    (ha : V.HasRapidDecay a) (hb : V.HasModerateGrowth b)
    (h : ∀ g, ‖u g‖ ≤ ‖a g‖ * ‖b g‖) : V.HasRapidDecay u := fun B ↦ by
  obtain ⟨Cb, hCb, Bb, hb⟩ := hb.exists_nonneg
  obtain ⟨Ca, ha⟩ := ha (B + Bb)
  refine ⟨Cb * Ca, fun g ↦ ?_⟩
  have hpos := pow_nonneg (V.height_pos g).le
  calc ‖u g‖ * V.height g ^ B ≤ ‖a g‖ * (Cb * V.height g ^ Bb) * V.height g ^ B :=
        mul_le_mul_of_nonneg_right ((h g).trans
          (mul_le_mul_of_nonneg_left (hb g) (norm_nonneg _))) (hpos _)
    _ = Cb * (‖a g‖ * V.height g ^ (B + Bb)) := by rw [pow_add]; ring
    _ ≤ Cb * Ca := mul_le_mul_of_nonneg_left (ha g) hCb

/-- **Rapid decay absorbs the height of another space.** If `F` has rapid decay on `G(s)` and the
height of `c g`, for a hermitian space `U`, is at most a multiple of the height of `g`, then
`‖F(g)‖·ht_U(c g)^A` is bounded for every `A`. -/
theorem HasRapidDecay.exists_norm_mul_height_comp_pow_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u : κ → ℤˣ} {U : FramedHermitianSpace E u} {F : adelicUnitaryGroup E s → W}
    (hF : V.HasRapidDecay F) {c : adelicUnitaryGroup E s → adelicUnitaryGroup E u}
    (hc : ∃ B : ℝ, ∀ g, U.height (c g) ≤ B * V.height g) (A : ℕ) :
    ∃ D : ℝ, ∀ g, ‖F g‖ * U.height (c g) ^ A ≤ D := by
  obtain ⟨B, hB⟩ := hc
  obtain ⟨D, hD⟩ := V.hasRapidDecay_iff.1 hF A
  refine ⟨max B 0 ^ A * D, fun g ↦ ?_⟩
  have hle : U.height (c g) ≤ max B 0 * V.height g :=
    (hB g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (V.height_pos g).le)
  calc ‖F g‖ * U.height (c g) ^ A ≤ ‖F g‖ * (max B 0 * V.height g) ^ A :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (U.height_pos _).le hle A) (norm_nonneg _)
    _ = max B 0 ^ A * (‖F g‖ * V.height g ^ A) := by rw [mul_pow]; ring
    _ ≤ max B 0 ^ A * D := mul_le_mul_of_nonneg_left (hD g) (by positivity)

/-- Sums of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.add {F G : adelicUnitaryGroup E s → U} (hF : V.HasModerateGrowth F)
    (hG : V.HasModerateGrowth G) : V.HasModerateGrowth (F + G) :=
  TauCeti.HasModerateGrowth.add hF hG V.one_le_height

/-- Sums of rapidly decaying functions decay rapidly. -/
theorem HasRapidDecay.add {F G : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (hG : V.HasRapidDecay G) : V.HasRapidDecay (F + G) := fun B ↦ by
  obtain ⟨C₁, hC₁⟩ := hF B
  obtain ⟨C₂, hC₂⟩ := hG B
  refine ⟨C₁ + C₂, fun g ↦ ?_⟩
  calc ‖(F + G) g‖ * V.height g ^ B ≤ (‖F g‖ + ‖G g‖) * V.height g ^ B :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (V.height_pos g).le _)
    _ ≤ C₁ + C₂ := by rw [add_mul]; exact add_le_add (hC₁ g) (hC₂ g)

/-- Negation preserves moderate growth. -/
theorem HasModerateGrowth.neg {F : adelicUnitaryGroup E s → U} (hF : V.HasModerateGrowth F) :
    V.HasModerateGrowth (-F) :=
  TauCeti.HasModerateGrowth.neg hF

/-- Negation preserves rapid decay. -/
theorem HasRapidDecay.neg {F : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F) :
    V.HasRapidDecay (-F) :=
  hF.of_norm_le fun g ↦ (norm_neg (F g)).le

/-- Differences of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.sub {F G : adelicUnitaryGroup E s → U} (hF : V.HasModerateGrowth F)
    (hG : V.HasModerateGrowth G) : V.HasModerateGrowth (F - G) :=
  TauCeti.HasModerateGrowth.sub hF hG V.one_le_height

/-- Differences of rapidly decaying functions decay rapidly. -/
theorem HasRapidDecay.sub {F G : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (hG : V.HasRapidDecay G) : V.HasRapidDecay (F - G) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

section SMul

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 W] [IsBoundedSMul 𝕜 W]

/-- A scalar function of moderate growth times a function of moderate growth has moderate
growth. -/
theorem HasModerateGrowth.smul {R : Type*} [SeminormedAddGroup R]
    [SMulZeroClass R U] [IsBoundedSMul R U]
    {f : adelicUnitaryGroup E s → R} {F : adelicUnitaryGroup E s → U}
    (hf : V.HasModerateGrowth f) (hF : V.HasModerateGrowth F) : V.HasModerateGrowth (f • F) :=
  TauCeti.HasModerateGrowth.smul hf hF fun g ↦ (V.height_pos g).le

/-- A rapidly decaying scalar function times a function of moderate growth decays rapidly. -/
theorem HasRapidDecay.smul {f : adelicUnitaryGroup E s → 𝕜} {F : adelicUnitaryGroup E s → W}
    (hf : V.HasRapidDecay f) (hF : V.HasModerateGrowth F) : V.HasRapidDecay (f • F) :=
  hf.of_norm_le_mul hF fun g ↦ norm_smul_le (f g) (F g)

/-- A scalar function of moderate growth times a rapidly decaying function decays rapidly. -/
theorem HasModerateGrowth.smul_hasRapidDecay {f : adelicUnitaryGroup E s → 𝕜}
    {F : adelicUnitaryGroup E s → W} (hf : V.HasModerateGrowth f) (hF : V.HasRapidDecay F) :
    V.HasRapidDecay (f • F) :=
  hF.of_norm_le_mul hf fun g ↦ (norm_smul_le (f g) (F g)).trans_eq (mul_comm _ _)

/-- Scalar multiples of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.const_smul {R : Type*} [SeminormedAddGroup R]
    [SMulZeroClass R U] [IsBoundedSMul R U]
    {F : adelicUnitaryGroup E s → U}
    (hF : V.HasModerateGrowth F) (c : R) : V.HasModerateGrowth (c • F) :=
  TauCeti.HasModerateGrowth.const_smul hF c

/-- Scalar multiples of rapidly decaying functions decay rapidly. -/
theorem HasRapidDecay.const_smul {F : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (c : 𝕜) : V.HasRapidDecay (c • F) :=
  (hasModerateGrowth_const c).smul_hasRapidDecay hF

end SMul

section Mul

variable {R : Type*} [NonUnitalSeminormedRing R]

/-- Products of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.mul {f F : adelicUnitaryGroup E s → R} (hf : V.HasModerateGrowth f)
    (hF : V.HasModerateGrowth F) : V.HasModerateGrowth (f * F) :=
  TauCeti.HasModerateGrowth.mul hf hF fun g ↦ (V.height_pos g).le

/-- A rapidly decaying function times a function of moderate growth decays rapidly. -/
theorem HasRapidDecay.mul {f F : adelicUnitaryGroup E s → R} (hf : V.HasRapidDecay f)
    (hF : V.HasModerateGrowth F) : V.HasRapidDecay (f * F) :=
  hf.of_norm_le_mul hF fun g ↦ norm_mul_le (f g) (F g)

/-- A function of moderate growth times a rapidly decaying function decays rapidly. -/
theorem HasModerateGrowth.mul_hasRapidDecay {f F : adelicUnitaryGroup E s → R}
    (hf : V.HasModerateGrowth f) (hF : V.HasRapidDecay F) : V.HasRapidDecay (f * F) :=
  hF.of_norm_le_mul hf fun g ↦ (norm_mul_le (f g) (F g)).trans_eq (mul_comm _ _)

end Mul

/-! ### Invariance under translations -/

/-- **Moderate growth is invariant under right translation** by `h ∈ G(s)`. -/
theorem HasModerateGrowth.comp_mul_right {F : adelicUnitaryGroup E s → T}
    (hF : V.HasModerateGrowth F) (h : adelicUnitaryGroup E s) :
    V.HasModerateGrowth fun g ↦ F (g * h) := by
  obtain ⟨D, -, hle⟩ := V.exists_height_mul_le (isCompact_singleton (x := h))
  exact TauCeti.HasModerateGrowth.comp_mul_right_of_le hF (fun g ↦ (V.height_pos g).le)
    h (D := D) (m := 1) zero_le_one fun g ↦ by simpa using hle h rfl g

/-- **Rapid decay is invariant under right translation** by `h ∈ G(s)`. -/
theorem HasRapidDecay.comp_mul_right {F : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (h : adelicUnitaryGroup E s) : V.HasRapidDecay fun g ↦ F (g * h) := fun B ↦ by
  -- `ht_V(g) = ht_V((g h) h⁻¹) ≤ D·ht_V(g h)`
  obtain ⟨D, hD, hle⟩ := V.exists_height_mul_le (isCompact_singleton (x := h⁻¹))
  obtain ⟨C, hC⟩ := hF B
  refine ⟨D ^ B * C, fun g ↦ ?_⟩
  have hg : V.height g ≤ D * V.height (g * h) := by
    simpa only [mul_inv_cancel_right] using hle h⁻¹ rfl (g * h)
  calc ‖F (g * h)‖ * V.height g ^ B ≤ ‖F (g * h)‖ * (D * V.height (g * h)) ^ B :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.height_pos _).le hg B) (norm_nonneg _)
    _ = D ^ B * (‖F (g * h)‖ * V.height (g * h) ^ B) := by rw [mul_pow]; ring
    _ ≤ D ^ B * C := mul_le_mul_of_nonneg_left (hC _) (pow_nonneg hD.le _)

/-- Moderate growth is invariant under left translation by the rational points `Γ_V`. -/
theorem HasModerateGrowth.comp_rationalEmbedding_mul {F : adelicUnitaryGroup E s → T}
    (hF : V.HasModerateGrowth F) (γ : unitaryGroupOf V.gram) :
    V.HasModerateGrowth fun g ↦ F (V.rationalEmbedding γ * g) := by
  refine TauCeti.HasModerateGrowth.comp hF (φ := fun g ↦ V.rationalEmbedding γ * g)
    ?_ (fun g ↦ (V.height_pos g).le)
  simp only [Function.comp_def, V.height_rationalEmbedding_mul]
  exact V.hasModerateGrowth_height

/-- Rapid decay is invariant under left translation by the rational points `Γ_V`. -/
theorem HasRapidDecay.comp_rationalEmbedding_mul {F : adelicUnitaryGroup E s → W}
    (hF : V.HasRapidDecay F) (γ : unitaryGroupOf V.gram) :
    V.HasRapidDecay fun g ↦ F (V.rationalEmbedding γ * g) := fun B ↦ by
  obtain ⟨C, hF⟩ := hF B
  refine ⟨C, fun g ↦ ?_⟩
  rw [← V.height_rationalEmbedding_mul γ g]
  exact hF _

/-- **Continuous functions with compact support decay rapidly**: the height is bounded on the
support. -/
theorem hasRapidDecay_of_hasCompactSupport {F : adelicUnitaryGroup E s → W} (hF : Continuous F)
    (hc : HasCompactSupport F) : V.HasRapidDecay F := fun B ↦ by
  obtain ⟨H, hH⟩ := V.exists_height_le_of_isCompact hc.isCompact
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max M 0 * max H 1 ^ B, fun g ↦ ?_⟩
  by_cases hg : g ∈ tsupport F
  · exact mul_le_mul ((hM g hg).trans (le_max_left _ _)) (pow_le_pow_left₀ (V.height_pos g).le
      ((hH g hg).trans (le_max_left _ _)) B) (pow_nonneg (V.height_pos g).le _)
      (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero, zero_mul]
    exact mul_nonneg (le_max_right _ _) (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)

end Growth

end TauCeti.FramedHermitianSpace

namespace BoundedContinuousFunction

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} {V : TauCeti.FramedHermitianSpace E s}
  {W : Type*} [SeminormedAddCommGroup W]

/-- Bounded continuous functions on `G(s)` have moderate growth. -/
theorem hasModerateGrowth (F : TauCeti.adelicUnitaryGroup E s →ᵇ W) : V.HasModerateGrowth F :=
  TauCeti.FramedHermitianSpace.hasModerateGrowth_of_norm_le ‖F‖ F.norm_coe_le_norm

end BoundedContinuousFunction

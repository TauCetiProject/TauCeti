/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Lengths
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.StableVectors

/-!
# Units among the stable products give short duals and bound the position

Let `S` be a size for the Gram matrix `J` of the form `⟨v, w⟩ = star v ⬝ᵥ J *ᵥ w` on `ι → A`, let
`e₀, e₁, …` be a family of vectors, `C` a set of close pairs of vectors and `ρ` a unit. The set
`𝔡_a(x, y) = TauCeti.stableProducts J e C a x y` consists of the products `⟨e_a, ω⟩` with `ω`
stable in `Y^(a)` at `x` and `x y`. The first three results assume one property `hC` of the
close pairs: if `(ω₁, ω₂) ∈ C`, then `ω₁` and `(ω₁ - ω₂) / ρ` have size `i`. For a gauge of a
place datum, the close-pair axioms give `hC` with `i = 1`, so units in the sets `𝔡_a` give short
duals and confine the second point near the first.

## Main results

* `TauCeti.GramSize.hasShortDual_of_isStableBelow`,
  `TauCeti.GramSize.hasShortDual_of_mem_stableProducts`: if a unit `c` lies in `𝔡_a(x, y)` and
  `c⁻¹` has size `k`, then `e_a` has a short dual of exponent `k + i` for `(x, x y)` modulo `ρ`.
* `TauCeti.GramSize.smul_sub_one_mem_matsOfSize_of_forall_stableProducts`: let `x, y` be
  isometries of a Hermitian invertible `J`, `ρ` a self-adjoint unit of size `1`, and
  `⟨e_b, e_b'⟩ = 0` for `b, b' < j`. If for each `a < j` the class of `e_a` in `Y^(a)` has
  induced length at most `L ^ m` at `x` and at `x y`, and `𝔡_a(x, y)` contains a unit whose
  inverse has size `k`, and the lengths at `x` and `x y` differ by at most `L ^ t` on `Y^(j)`
  modulo `ρ`, then `(y - 1) / ρ` has size `t + (4 max(m, k + i) + 12) j + 4`.
* `TauCeti.GramSize.mem_stableProducts_of_lengthLeAt`: if a dual `f` of `e_a` has length at most
  `L ^ i` at `x` and at `x y`, and multiplication by `c` maps pairs of vectors of size `i` into
  `C`, then `c ∈ 𝔡_a(x, y)`.

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Frames/Depth.lean`
(`New.Floors.Gauge.hasShortDual_of_mem_stableProducts`,
`New.Floors.Gauge.hasMatrixSize_sub_one_of_forall_stableProducts`,
`New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`). There the close pairs, the lengths
and the comparison on the last quotient come from a gauge of a place datum, and the short dual has
exponent `5`; here the gauge axioms on close pairs, the induced lengths and the comparison on the
last quotient are hypotheses, and the short dual has exponent `k + i`.
-/

public section

open Matrix

namespace TauCeti

namespace GramSize

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  {J : Matrix ι ι A} {S : GramSize J} {e : ℕ → ι → A} {C : Set ((ι → A) × (ι → A))} {ρ : Aˣ}
  {i k : ℕ}

/-- If a vector `ω` stable in `Y^(a)` at `g` and `g'` has product with `e_a` a unit `c`, with
`c⁻¹` of size `k`, then `e_a` has a short dual of exponent `k + i` for `(g, g')` modulo `ρ`,
when for each close pair `(ω₁, ω₂)` both `ω₁` and `(ω₁ - ω₂) / ρ` have size `i`. -/
theorem hasShortDual_of_isStableBelow
    (hC : ∀ ω₁ ω₂, (ω₁, ω₂) ∈ C →
      ω₁ ∈ S.vecsOfSize i ∧ ((ρ⁻¹ : Aˣ) : A) • (ω₁ - ω₂) ∈ S.vecsOfSize i)
    {a : ℕ} {g g' : GL ι A} {ω : ι → A} (hω : IsStableBelow J e C a g g' ω) {c : Aˣ}
    (hωa : star (e a) ⬝ᵥ J *ᵥ ω = c) (hc : ((c⁻¹ : Aˣ) : A) ∈ S.ofSize k) :
    S.HasShortDual e a ρ g g' (k + i) := by
  obtain ⟨hort, ω', hωω', hmem⟩ := isStableBelow_iff.mp hω
  obtain ⟨h₁, h₂⟩ := hC _ _ hmem
  refine hasShortDual_iff.mpr ⟨((c⁻¹ : Aˣ) : A) • ω, fun b hb ↦ ?_, ?_, ?_,
    agreesWithLift_iff.mpr ⟨((c⁻¹ : Aˣ) : A) • ω', ?_, ?_⟩⟩
  · simp only [mulVec_smul, dotProduct_smul, hort b hb, smul_zero]
  · simp only [mulVec_smul, dotProduct_smul, hωa, smul_eq_mul, Units.inv_mul]
  · simpa only [lengthLeAt_iff, mulVec_smul] using S.smul_mem_vecsOfSize hc h₁
  · simpa only [← smul_sub] using Submodule.smul_mem _ ((c⁻¹ : Aˣ) : A) hωω'
  · simpa only [mulVec_smul, ← smul_sub, smul_comm ((ρ⁻¹ : Aˣ) : A) ((c⁻¹ : Aˣ) : A)] using
      S.smul_mem_vecsOfSize hc h₂

/-- **A unit in `𝔡_a` gives a short dual.** If a unit `c` lies in `𝔡_a(x, y)` and `c⁻¹` has size
`k`, then `e_a` has a short dual of exponent `k + i` for `(x, x y)` modulo `ρ`, when for each
close pair `(ω₁, ω₂)` both `ω₁` and `(ω₁ - ω₂) / ρ` have size `i`. -/
theorem hasShortDual_of_mem_stableProducts
    (hC : ∀ ω₁ ω₂, (ω₁, ω₂) ∈ C →
      ω₁ ∈ S.vecsOfSize i ∧ ((ρ⁻¹ : Aˣ) : A) • (ω₁ - ω₂) ∈ S.vecsOfSize i)
    {a : ℕ} {x y : GL ι A} {c : Aˣ} (hc : (c : A) ∈ stableProducts J e C a x y)
    (hc' : ((c⁻¹ : Aˣ) : A) ∈ S.ofSize k) : S.HasShortDual e a ρ x (x * y) (k + i) :=
  let ⟨_, hω, hωa⟩ := mem_stableProducts_iff.mp hc
  hasShortDual_of_isStableBelow hC hω hωa hc'

/-- **Units in the sets `𝔡_a` bound the position.** Let `x` and `y` lie in the unitary group of a
Hermitian invertible Gram matrix `J`, let `ρ` be a self-adjoint unit of size `1`, and let
`⟨e_b, e_b'⟩ = 0` for all `b, b' < j`. Let each close pair `(ω₁, ω₂)` have `ω₁` and
`(ω₁ - ω₂) / ρ` of size `i`. If, for every `a < j`, the class of `e_a` in `Y^(a)` has induced
length at most `L ^ m` at `x` and at `x y` and `𝔡_a(x, y)` contains a unit whose inverse has
size `k`, and the lengths at `x` and `x y` differ by at most `L ^ t` on `Y^(j)` modulo `ρ`, then
`(y - 1) / ρ` has size `t + (4 max(m, k + i) + 12) j + 4`. -/
theorem smul_sub_one_mem_matsOfSize_of_forall_stableProducts (hJ : J.IsHermitian)
    (hJ' : IsUnit J) {x y : GL ι A} (hx : x ∈ unitaryGroupOf J) (hy : y ∈ unitaryGroupOf J)
    (hρ : IsSelfAdjoint (ρ : A)) (hρS : (ρ : A) ∈ S.ofSize 1) {j m t : ℕ}
    (he : ∀ b < j, ∀ b' < j, star (e b) ⬝ᵥ J *ᵥ e b' = 0)
    (hC : ∀ ω₁ ω₂, (ω₁, ω₂) ∈ C →
      ω₁ ∈ S.vecsOfSize i ∧ ((ρ⁻¹ : Aˣ) : A) • (ω₁ - ω₂) ∈ S.vecsOfSize i)
    (hlen : ∀ a < j, S.InducedLengthLe e a x m (e a) ∧ S.InducedLengthLe e a (x * y) m (e a))
    (hunit : ∀ a < j, ∃ c : Aˣ, (c : A) ∈ stableProducts J e C a x y ∧
      ((c⁻¹ : Aˣ) : A) ∈ S.ofSize k)
    (ht : S.LengthsDifferLe e j ρ x (x * y) t) :
    ((ρ⁻¹ : Aˣ) : A) • ((y : Matrix ι ι A) - 1) ∈
      S.matsOfSize (t + (4 * max m (k + i) + 12) * j + 4) := by
  have hd (a : ℕ) (ha : a < j) : S.InducedLengthLe e a x (max m (k + i)) (e a) ∧
      S.InducedLengthLe e a (x * y) (max m (k + i)) (e a) ∧
      S.HasShortDual e a ρ x (x * y) (max m (k + i)) := by
    obtain ⟨c, hc, hc'⟩ := hunit a ha
    exact ⟨(hlen a ha).1.mono (le_max_left _ _), (hlen a ha).2.mono (le_max_left _ _),
      (hasShortDual_of_mem_stableProducts hC hc hc').mono (le_max_right _ _)⟩
  exact (ht.zero_of_hasShortDual hJ hx (Subgroup.mul_mem _ hx hy) hρ hρS he
    hd).smul_sub_one_mem_matsOfSize hJ' hy hρ

/-- **A dual short at both points gives elements of `𝔡_a`.** Let `f` be a dual of `e_a`,
orthogonal to the `e_b`, `b < a`, with `⟨e_a, f⟩ = 1`, of length at most `L ^ i` at `x` and at
`x y`. If multiplication by `c` maps every pair of vectors of size `i` into the close pairs, then
`c ∈ 𝔡_a(x, y)`. -/
theorem mem_stableProducts_of_lengthLeAt {a : ℕ} {x y : GL ι A} {f : ι → A}
    (hf : ∀ b < a, star (e b) ⬝ᵥ J *ᵥ f = 0) (hfa : star (e a) ⬝ᵥ J *ᵥ f = 1)
    (hfx : S.LengthLeAt x i f) (hfxy : S.LengthLeAt (x * y) i f) {c : A}
    (hcC : ∀ ω₁ ∈ S.vecsOfSize i, ∀ ω₂ ∈ S.vecsOfSize i, (c • ω₁, c • ω₂) ∈ C) :
    c ∈ stableProducts J e C a x y := by
  refine mem_stableProducts_iff.mpr ⟨c • f, IsShortFrom.isStableBelow ?_ fun b hb ↦ ?_, ?_⟩
  · simpa only [isShortFrom_iff, mulVec_smul] using
      hcC _ (lengthLeAt_iff.mp hfx) _ (lengthLeAt_iff.mp hfxy)
  · simp only [mulVec_smul, dotProduct_smul, hf b hb, smul_zero]
  · simp only [mulVec_smul, dotProduct_smul, hfa, smul_eq_mul, mul_one]

end GramSize

end TauCeti

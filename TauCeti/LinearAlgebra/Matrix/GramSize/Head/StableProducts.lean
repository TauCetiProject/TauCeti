/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Near
public import TauCeti.LinearAlgebra.Matrix.GramSize.StableProducts

/-!
# Heads give shallow units among the stable products

Let `S` be a size for the split form `J = TauCeti.splitGram ϱ T`, where `T` is invertible, with
frame vectors `e_b` along the flag `TauCeti.GramSize.splitFrameVec`, let `K` be a set of
isometries of size `1`, and let `w_p = TauCeti.splitWeylElement j p T` be the Weyl element of the
first `j` hyperbolic pairs with parameters `p`, and let `Q_j` be the group
`TauCeti.partialUnitriangularSubgroup ϱ T j`. A point `z` is near at `j` if `ξ z ∈ K` for some
`ξ ∈ Q_j` (`TauCeti.IsFloorNear`). For a set `C` of close pairs, `𝔡_a(x, y)` is the set
`TauCeti.stableProducts J e C a x y`.

## Main results

* `TauCeti.GramSize.IsHead.mem_stableProducts_of_isFloorNear`: if `p`, `q` are heads of length
  `j` and `x`, `x y`, `w_p⁻¹ x`, `w_q⁻¹ x y` are near at `j`, then for `a < j` every `c` such that
  multiplication by `c` maps pairs of vectors of size `8ϱ + 7` into `C` lies in `𝔡_a(x, y)`. The
  proof reads the dual frame vectors at `x` and `x y` with
  `TauCeti.GramSize.IsHead.lengthLeAt_eStar_of_isFloorNear` (`GramSize/Near.lean`).
* `TauCeti.GramSize.IsHead.exists_unit_mem_stableProducts_of_isFloorNear`: if moreover for every
  `i` some unit `c` with `c⁻¹` of size `i + 2` maps pairs of vectors of size `i` into `C`, then
  for `a < j` the set `𝔡_a(x, y)` contains a unit whose inverse has size `10n`, `n = ϱ + 1`.
* `TauCeti.GramSize.stableProducts_subset_of_isFloorNear`: if the elements of `K` and the first
  vectors of the close pairs have entries in a subring `O`, and `x` is near at `a + 1`, then
  `𝔡_a(x, y) ⊆ O`.

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Frames/Depth.lean`
(`New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`). There the set `K`, the close pairs
and the scaling of close pairs come from a gauge of a place datum, the last under the hypothesis
that the inverse of the level has size `1`; here `K` is an arbitrary set of isometries of size
`1`, and the scaling of close pairs is a hypothesis.

`stableProducts_subset_of_isFloorNear` is adapted from
`New.Floors.IntegralPlace.IsLargeLatticeData.stableProducts_subset` in
`src/New/Spanning/Frames/FiniteDepth.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
`K` is the group of integral points of a large lattice datum and the close pairs are the
congruent pairs; here both are arbitrary, with entries in a subring.
-/

public section

open Matrix

namespace TauCeti.GramSize

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {S : GramSize (splitGram ϱ T)}
  {K : Set (unitaryGroupOf (splitGram ϱ T))} {j : ℕ} {p q : ℕ → Aˣ}

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

/-- **Over two heads, scaled duals are stable.** Let `T` be invertible, let the elements of `K`
have size `1`, let `p`, `q` be heads of length `j`, and let `x`, `x y`, `w_p⁻¹ x` and `w_q⁻¹ x y`
be near at `j`. If multiplication by `c` maps every pair of vectors of size `8ϱ + 7` into the
close pairs, then `c ∈ 𝔡_a(x, y)` for every `a < j`. -/
theorem IsHead.mem_stableProducts_of_isFloorNear (hT : IsUnit T)
    (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize 1) (hp : S.IsHead j p) (hq : S.IsHead j q)
    {x y : unitaryGroupOf (splitGram ϱ T)} (hx : IsFloorNear K j x)
    (hxy : IsFloorNear K j (x * y))
    (hxp : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * x))
    (hxyq : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ q a) T)⁻¹ * (x * y)))
    {a : Fin ϱ} (ha : (a : ℕ) < j) {C : Set ((BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A))}
    {c : A} (hcC : ∀ ω₁ ∈ S.vecsOfSize (8 * ϱ + 7), ∀ ω₂ ∈ S.vecsOfSize (8 * ϱ + 7),
      (c • ω₁, c • ω₂) ∈ C) :
    c ∈ stableProducts (splitGram ϱ T) (splitFrameVec A ϱ κ) C a x y := by
  have h_dual := star_splitFrameVec_dotProduct_splitGram_mulVec_single_eStar (T := T) (κ := κ) a
  exact mem_stableProducts_of_lengthLeAt h_dual.1 h_dual.2
    (hp.lengthLeAt_eStar_of_isFloorNear hT hK hx hxp ha)
    (hq.lengthLeAt_eStar_of_isFloorNear hT hK hxy hxyq ha) hcC

/-- **Heads keep the first frame vectors shallow.** Let `T` be invertible, let the elements of
`K` have size `1`, let `p`, `q` be heads of length `j`, and let `x`, `x y`, `w_p⁻¹ x` and
`w_q⁻¹ x y` be near at `j`. If for every `i` some unit `c` with `c⁻¹` of size `i + 2` maps every
pair of vectors of size `i` into the close pairs, then for `a < j` the set `𝔡_a(x, y)` contains a
unit whose inverse has size `10 (ϱ + 1)`. -/
theorem IsHead.exists_unit_mem_stableProducts_of_isFloorNear (hT : IsUnit T)
    (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize 1) (hp : S.IsHead j p) (hq : S.IsHead j q)
    {x y : unitaryGroupOf (splitGram ϱ T)} (hx : IsFloorNear K j x)
    (hxy : IsFloorNear K j (x * y))
    (hxp : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * x))
    (hxyq : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ q a) T)⁻¹ * (x * y)))
    {a : Fin ϱ} (ha : (a : ℕ) < j) {C : Set ((BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A))}
    (hC : ∀ i, ∃ c : Aˣ, ((c⁻¹ : Aˣ) : A) ∈ S.ofSize (i + 2) ∧
      ∀ ω₁ ∈ S.vecsOfSize i, ∀ ω₂ ∈ S.vecsOfSize i, ((c : A) • ω₁, (c : A) • ω₂) ∈ C) :
    ∃ c : Aˣ, (c : A) ∈ stableProducts (splitGram ϱ T) (splitFrameVec A ϱ κ) C a x y ∧
      ((c⁻¹ : Aˣ) : A) ∈ S.ofSize (10 * (ϱ + 1)) := by
  obtain ⟨c, hc, hcC⟩ := hC (8 * ϱ + 7)
  exact ⟨c, hp.mem_stableProducts_of_isFloorNear hT hK hq hx hxy hxp hxyq ha hcC,
    S.mem_of_le hc (by omega)⟩

/-- **Near points have integral stable products.** Let `O` be a subring of `A`, let the elements
of `K` have entries in `O`, and let the first vector of every close pair have entries in `O`. If
`x` is near at `a + 1` for `K`, then `𝔡_a(x, y) ⊆ O` for every `y`. -/
theorem stableProducts_subset_of_isFloorNear {O : Subring A} (hK : ∀ k ∈ K, ∀ i l, ⟪k⟫ i l ∈ O)
    {C : Set ((BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A))} (hC : ∀ v ∈ C, ∀ i, v.1 i ∈ O)
    {a : Fin ϱ} {x : unitaryGroupOf (splitGram ϱ T)} (hx : IsFloorNear K (a + 1) x)
    (y : GL (BesselIndex ϱ κ) A) :
    stableProducts (splitGram ϱ T) (splitFrameVec A ϱ κ) C a x y ⊆ O := by
  intro c hc
  obtain ⟨ω, hω_st, rfl⟩ := mem_stableProducts_iff.1 hc
  obtain ⟨h_orth, ω', -, hω⟩ := isStableBelow_iff.1 hω_st
  obtain ⟨ξ, hξ, hξx⟩ := isFloorNear_iff.1 hx
  -- `ξ ω = (ξ x) (x⁻¹ ω)` has entries in `O`, and its coordinate at `e*_a` is `⟨e_a, ω⟩`.
  have h_int : ∀ i, (⟪ξ⟫ *ᵥ ω) i ∈ O := by
    intro i
    have h_eq : ⟪ξ⟫ *ᵥ ω = ⟪ξ * x⟫ *ᵥ (((x : GL (BesselIndex ϱ κ) A)⁻¹ :
        GL (BesselIndex ϱ κ) A) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) *ᵥ ω := by
      simp [Matrix.mulVec_mulVec, mul_assoc]
    rw [h_eq, mulVec, dotProduct]
    exact Subring.sum_mem _ fun l _ ↦ Subring.mul_mem _ (hK _ hξx i l) (hC _ hω l)
  have h_zero (b : Fin ϱ) (hb : (b : ℕ) < a) : ω (.inr (.inr b)) = 0 := by
    have h := star_splitFrameVec_dotProduct_splitGram_mulVec (T := T) b.isLt ω
    rw [h_orth b hb] at h
    exact h.symm
  have h_coord : (⟪ξ⟫ *ᵥ ω) (.inr (.inr a)) = ω (.inr (.inr a)) := by
    conv_rhs => rw [← Matrix.one_mulVec ω, mulVec, dotProduct]
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ∀ b : Fin ϱ, (b : ℕ) < a → k ≠ .inr (.inr b)
    · rw [apply_eStar_of_mem_partialUnitriangularSubgroup hξ (by omega) hk]
    · push Not at hk
      obtain ⟨b, hb, rfl⟩ := hk
      simp [h_zero b hb]
  rw [star_splitFrameVec_dotProduct_splitGram_mulVec a.isLt, ← h_coord]
  exact h_int _

end TauCeti.GramSize

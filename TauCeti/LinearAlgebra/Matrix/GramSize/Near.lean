/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Head

/-!
# Near points for the floors of the split unitary group

Let `G` be the unitary group of the split form `J = TauCeti.splitGram ϱ T`, with frame vectors
`f_b` (`TauCeti.besselFrame`), and write `Q_j`, `H_j` for
`TauCeti.partialUnitriangularSubgroup` and `TauCeti.floorFixingSubgroup`. For a set `K ⊆ G`, a
point `g` is **near (for the floor) at `j`** if `ξ g ∈ K` for some `ξ ∈ Q_j`
(`TauCeti.IsFloorNear`; unrelated to the nearness of filling data). Nearness at `j` is invariant
under `Q_j` (`TauCeti.isFloorNear_mul_iff`), decreases with `j` (`TauCeti.IsFloorNear.anti`), and
passes from `x g` to `g` for `x ∈ H_j` (`TauCeti.IsFloorNear.of_floorFixingSubgroup_mul`).

Let `S` be a size for `J` for which the elements of `K` have size `1`, and let `T` be invertible.
If `g` is near at `j`, every `e_a`, `a < j`, is balanced at `g` with bound `L ^ 5` along the flag
`TauCeti.GramSize.splitFrameVec` (`TauCeti.GramSize.isBalanced_of_isFloorNear`). If `g` has size
`i`, `σ ∈ H_b` and `σ g` is near at `b + 1`, then `σ⁻¹ f_b` has size `i + 6`
(`TauCeti.GramSize.inv_mulVec_besselFrame_mem_vecsOfSize`). If moreover `η γ⁻¹ g` has size `1`
for some `η ∈ Q_j`, the leading minors of `γ` of order at most `j` are bounded by
`TauCeti.GramSize.frameMinor_mem_ofSize_of_mem_partialUnitriangularSubgroup`.

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, files `src/New/Spanning/Frames/Levels.lean`
(`New.Floors.PlaceData.IsNear`) and
`src/New/Spanning/Frames/Correlations.lean` (`New.Floors.PlaceData.isNear_mul_iff`,
`New.Floors.PlaceData.IsNear.anti`, `New.Floors.PlaceData.IsNear.of_floorGroup_mul`,
`New.Floors.Gauge.isBalanced_of_isNear`, `New.Floors.Gauge.orbitPoint_mem_vecsOfSize`). There
the set `K` and the size are fields of a place datum and of a gauge; here `K` is an arbitrary set
whose elements have size `1`.
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

/-! ### Near points -/

/-- A point `g` is **near (for the floor) at `j`** for the set `K`: some element of
`Q_j = TauCeti.partialUnitriangularSubgroup ϱ T j` moves `g` into `K`. -/
def IsFloorNear (K : Set (unitaryGroupOf (splitGram ϱ T))) (j : ℕ)
    (g : unitaryGroupOf (splitGram ϱ T)) : Prop :=
  ∃ ξ ∈ partialUnitriangularSubgroup ϱ T j, ξ * g ∈ K

variable {K : Set (unitaryGroupOf (splitGram ϱ T))} {i j : ℕ}
  {g x ξ : unitaryGroupOf (splitGram ϱ T)}

/-- Nearness at `j` does not change under left multiplication by an element of `Q_j`. -/
@[simp]
theorem isFloorNear_mul_iff (hξ : ξ ∈ partialUnitriangularSubgroup ϱ T j) :
    IsFloorNear K j (ξ * g) ↔ IsFloorNear K j g :=
  ⟨fun ⟨η, hη, h⟩ ↦ ⟨η * ξ, mul_mem hη hξ, by rwa [mul_assoc]⟩,
    fun ⟨η, hη, h⟩ ↦ ⟨η * ξ⁻¹, mul_mem hη (inv_mem hξ), by rwa [mul_assoc, inv_mul_cancel_left]⟩⟩

/-- A point near at `i` is near at every `j ≤ i`, since the groups `Q_j` decrease. -/
theorem IsFloorNear.anti (h : IsFloorNear K i g) (hji : j ≤ i) : IsFloorNear K j g :=
  let ⟨ξ, hξ, hK⟩ := h
  ⟨ξ, partialUnitriangularSubgroup_antitone hji hξ, hK⟩

/-- If `x ∈ H_j` and `x g` is near at some `i ≥ j`, then `g` is near at `j`. -/
theorem IsFloorNear.of_floorFixingSubgroup_mul (h : IsFloorNear K i (x * g))
    (hx : x ∈ floorFixingSubgroup ϱ T j) (hji : j ≤ i) : IsFloorNear K j g :=
  (isFloorNear_mul_iff (floorFixingSubgroup_le_partialUnitriangularSubgroup j hx)).mp (h.anti hji)

namespace GramSize

variable (S : GramSize (splitGram ϱ T))

/-- **Near points are balanced.** If the elements of `K` have size `1` and `g` is near at `j`,
then every `e_a` with `a < j` is balanced at `g` with bound `L ^ 5`: the lift `ξ⁻¹ e_a` and the
dual `ξ⁻¹ e*_a`, for `ξ ∈ Q_j` with `ξ g ∈ K`, have length at most `L ^ 5` at `g`. -/
theorem isBalanced_of_isFloorNear (hT : IsUnit T) (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize 1)
    (h : IsFloorNear K j g) {a : Fin ϱ} (ha : (a : ℕ) < j) :
    S.IsBalanced (splitFrameVec A ϱ κ) a (g : GL (BesselIndex ϱ κ) A) 5 := by
  obtain ⟨ξ, hξ, hξK⟩ := h
  have h_size : ⟪(ξ * g)⁻¹⟫ ∈ S.matsOfSize 5 := by
    simpa using S.inv_mem_matsOfSize_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hT)
      (ξ * g).property (hK _ hξK)
  -- Read at `g`, the images under `ξ⁻¹` of the basis vectors are columns of `(ξ g)⁻¹`.
  have h_col (k : BesselIndex ϱ κ) :
      S.LengthLeAt (g : GL (BesselIndex ϱ κ) A) 5 (⟪ξ⁻¹⟫ *ᵥ Pi.single k 1) := by
    have h_eq : (((g : GL (BesselIndex ϱ κ) A)⁻¹ : GL (BesselIndex ϱ κ) A) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) * ⟪ξ⁻¹⟫ = ⟪(ξ * g)⁻¹⟫ := by
      rw [← Units.val_mul]
      simp
    rw [lengthLeAt_iff, mulVec_mulVec, h_eq, mulVec_single_one]
    exact S.mem_vecsOfSize.2 fun r ↦ S.mem_matsOfSize.1 h_size r k
  -- The row `e*_b`, `b ≤ a`, of `ξ⁻¹ ∈ Q_j` is that of `1` at the column `e*_a`.
  have h_dual (b : ℕ) (hb : b ≤ a) :
      star (splitFrameVec A ϱ κ b) ⬝ᵥ splitGram ϱ T *ᵥ (⟪ξ⁻¹⟫ *ᵥ Pi.single (.inr (.inr a)) 1) =
        if b = a then 1 else 0 := by
    have hbϱ : b < ϱ := by omega
    rw [star_splitFrameVec_dotProduct_splitGram_mulVec hbϱ, mulVec_single_one, col_apply,
      apply_eStar_of_mem_partialUnitriangularSubgroup (inv_mem hξ) (a := ⟨b, hbϱ⟩)
        (by simp only; omega) fun c hc h ↦ by simp only [Sum.inr.injEq, Fin.ext_iff] at h hc; omega]
    simp [Matrix.one_apply, Fin.ext_iff]
  refine isBalanced_iff.2 ⟨inducedLengthLe_iff.2 ⟨_, ?_, h_col (.inl a)⟩, _, fun b hb ↦ ?_, ?_,
    h_col (.inr (.inr a))⟩
  · simpa [splitFrameVec_of_lt a.is_lt] using neg_mem
      (mulVec_splitFrameVec_sub_mem_span_of_mem_partialUnitriangularSubgroup (κ := κ) (inv_mem hξ)
        ha)
  · simpa [hb.ne] using h_dual b hb.le
  · simpa using h_dual a le_rfl

/-- **Frame vectors at near points.** Let the elements of `K` have size `1`, let `g` have size
`i`, let `σ ∈ H_b`, and let `σ g` be near at `b + 1`. Then `σ⁻¹ f_b` has size `i + 6`. -/
theorem inv_mulVec_besselFrame_mem_vecsOfSize (hT : IsUnit T)
    (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize 1) {b : Fin (ϱ + 1)} {σ : unitaryGroupOf (splitGram ϱ T)}
    (hσ : σ ∈ floorFixingSubgroup ϱ T b) (hg : ⟪g⟫ ∈ S.matsOfSize i)
    (h : IsFloorNear K (b + 1) (σ * g)) :
    ⟪σ⁻¹⟫ *ᵥ Pi.single (besselFrame b) 1 ∈ S.vecsOfSize (i + 6) := by
  obtain ⟨ξ, hξ, hξK⟩ := h
  -- `σ⁻¹ ξ⁻¹ = g (ξ σ g)⁻¹` has size `i + 5 + 1`.
  have h_size : ⟪σ⁻¹ * ξ⁻¹⟫ ∈ S.matsOfSize (i + 6) := by
    have h_eq : σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹ := by group
    rw [h_eq, Subgroup.coe_mul, Units.val_mul]
    exact S.mul_mem_matsOfSize hg (S.inv_mem_matsOfSize_of_mem_unitaryGroupOf
      (isUnit_splitGram ϱ hT) (ξ * (σ * g)).property (hK _ hξK))
  have hb := b.is_le
  rw [mulVec_single_one]
  refine S.mem_vecsOfSize.2 fun k ↦ ?_
  rw [col_apply]
  by_cases hk : (b : ℕ) ≤ besselFloor k
  · -- Off the floors below `b`, the column `f_b` of `σ⁻¹ ξ⁻¹` is that of `σ⁻¹`.
    have h_eq : ⟪σ⁻¹ * ξ⁻¹⟫ k (besselFrame b) = ⟪σ⁻¹⟫ k (besselFrame b) := by
      have h_col (m : BesselIndex ϱ κ) (hm : ∀ c, besselFrame c = m → b ≤ c) :=
        apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall (inv_mem hξ) (by omega) hm
      rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (besselFrame b)
        ?_ (by simp), h_col _ fun c hc ↦ (besselFrame_injective hc).ge, one_apply_eq, mul_one]
      intro m _ hmb
      by_cases hm : ∃ c : Fin ϱ, (c : ℕ) < b ∧ m = .inl c
      · obtain ⟨c, hc, rfl⟩ := hm
        rw [(mem_floorFixingSubgroup ϱ T).1 (inv_mem hσ) k (.inl c) (by simpa using hc),
          Matrix.one_apply_ne fun h ↦ by subst h; simp at hk; omega, zero_mul]
      · push Not at hm
        rw [h_col _ fun c hc ↦ ?_, Matrix.one_apply_ne hmb, mul_zero]
        by_contra hcb
        rw [not_le, Fin.lt_def] at hcb
        exact hm ⟨c, by omega⟩ hcb (by rw [← hc, besselFrame_eq_inl])
    rw [← h_eq]
    exact S.mem_matsOfSize.1 h_size k _
  · -- On the floors below `b`, the rows of `σ⁻¹ ∈ H_b` are those of `1`.
    have h_row : ⟪σ⁻¹⟫ k (besselFrame b) =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) k (besselFrame b) := by
      rcases k with c | (r | ⟨⟩) | c
      · exact apply_inl_row_of_mem_floorFixingSubgroup (inv_mem hσ) (by simpa using hk) _
      · simp only [besselFloor_x] at hk; omega
      · simp only [besselFloor_z] at hk; omega
      · exact apply_eStar_of_mem_floorFixingSubgroup (inv_mem hσ) (by simpa using hk) _
    rw [h_row, Matrix.one_apply_ne fun h ↦ by rw [h, besselFloor_besselFrame] at hk; omega]
    exact S.zero_mem _

end GramSize

end TauCeti

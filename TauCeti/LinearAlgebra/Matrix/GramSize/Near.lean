/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Near

/-!
# Near points for the floors of the split unitary group are balanced

Let `G` be the unitary group of the split form `J = TauCeti.splitGram ϱ T`, with frame vectors
`f_b` (`TauCeti.besselFrame`), and write `Q_j`, `H_j` for
`TauCeti.partialUnitriangularSubgroup` and `TauCeti.floorFixingSubgroup`. A point `g` is near (for
the floor) at `j` for a set `K ⊆ G` if `ξ g ∈ K` for some `ξ ∈ Q_j` (`TauCeti.IsFloorNear`, in
`IndefiniteUnitaryGroup/Bessel/Floor/Near.lean`). Floor nearness accepts an arbitrary set `K`; the
two Gram-size estimates below assume that the elements of `K` have size `m`.

Let `S` be a size for `J`, let `T` be invertible, and let the elements of `K` have size `m`.
If `g` is near at `j`, every `e_a` with `a < min(j, ϱ)` is balanced at `g` with bound `L ^ (m + 4)`
along the flag `TauCeti.GramSize.splitFrameVec`: `e_a` has a lift modulo the earlier `e_c` and a
dual vector, both of length at most `L ^ (m + 4)` at `g`
(`TauCeti.GramSize.isBalanced_of_isFloorNear`). If `g` has size `i`, `σ ∈ H_b` and `σ g` is near
at `b + 1`, then `σ⁻¹ f_b` has size `i + m + 5`
(`TauCeti.GramSize.inv_mulVec_single_besselFrame_mem_vecsOfSize`). For `m = 1`, if moreover
`η γ⁻¹ g` has size `1` for some `η ∈ Q_j`, the leading principal minor of order `r` of the frame
Gram matrix of `γ` has size `9r` for every `r ≤ min(j, ϱ + 1)`
(`TauCeti.GramSize.frameMinor_mem_ofSize_of_mem_partialUnitriangularSubgroup`).

Over a head the dual frame vectors are short: for `m = 1`, if `p` is a head of length `j`
(`TauCeti.GramSize.IsHead`) with Weyl element `w_p = TauCeti.splitWeylElement j p T`, and `z`,
`w_p⁻¹ z` are near at `j`, then for `a < j` the vector `e*_a` has length at most `L ^ (8ϱ + 7)`
at `z` (`TauCeti.GramSize.IsHead.lengthLeAt_eStar_of_isFloorNear`).

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/New/Spanning/Frames/Correlations.lean`
(`New.Floors.Gauge.isBalanced_of_isNear`, `New.Floors.Gauge.orbitPoint_mem_vecsOfSize`). The
proof of the orbit-point bound uses `TauCeti.apply_besselFrame_of_mem_floorFixingSubgroup`, the
port of `New.Floors.FloorGroups.floorGroup_apply_besselFrame` of
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`. There the set `K` and its size are fields of a
place datum and of a gauge, with size `1`; here `K` is an arbitrary set whose elements have
size `m`.

The bound on dual frame vectors over a head follows the same project, file
`grh/src/New/Spanning/Frames/Depth.lean`
(`New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`), where `K` comes from a gauge. The
bound on the column `s e*_a` used there is
`TauCeti.GramSize.IsHead.mulVec_single_eStar_mem_vecsOfSize`, the port of
`New.Floors.Size.dual_mem_vecsOfSize` (`src/New/Spanning/Frames/TwoGauges.lean`), credited in
`TauCeti/LinearAlgebra/Matrix/GramSize/Head/Basic.lean`.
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

namespace GramSize

variable (S : GramSize (splitGram ϱ T)) {K : Set (unitaryGroupOf (splitGram ϱ T))} {i j m : ℕ}
  {g : unitaryGroupOf (splitGram ϱ T)}

/-- **Near points are balanced.** Let `T` be invertible, let the elements of `K` have size `m`,
and let `g` be near at `j`. Then every `e_a` with `a < min(j, ϱ)` is balanced at `g` with bound
`L ^ (m + 4)`: `e_a` has a lift modulo the `e_c`, `c < a`, and a dual vector, both of length at
most `L ^ (m + 4)` at `g`. -/
theorem isBalanced_of_isFloorNear (hT : IsUnit T) (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize m)
    (h : IsFloorNear K j g) {a : Fin ϱ} (ha : (a : ℕ) < j) :
    S.IsBalanced (splitFrameVec A ϱ κ) a (g : GL (BesselIndex ϱ κ) A) (m + 4) := by
  obtain ⟨ξ, hξ, hξK⟩ := isFloorNear_iff.1 h
  have h_size : ⟪(ξ * g)⁻¹⟫ ∈ S.matsOfSize (m + 4) := by
    rw [Subgroup.coe_inv]
    exact S.inv_mem_matsOfSize_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hT) (ξ * g).property
      (hK _ hξK)
  -- Read at `g`, the images under `ξ⁻¹` of the basis vectors are columns of `(ξ g)⁻¹`.
  have h_col (k : BesselIndex ϱ κ) :
      S.LengthLeAt (g : GL (BesselIndex ϱ κ) A) (m + 4) (⟪ξ⁻¹⟫ *ᵥ Pi.single k 1) := by
    have h_eq : (((g : GL (BesselIndex ϱ κ) A)⁻¹ : GL (BesselIndex ϱ κ) A) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) * ⟪ξ⁻¹⟫ = ⟪(ξ * g)⁻¹⟫ := by
      simp only [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul]
    rw [lengthLeAt_iff, mulVec_mulVec, h_eq, mulVec_single_one]
    exact S.mem_vecsOfSize.2 fun r ↦ S.mem_matsOfSize.1 h_size r k
  -- The row `e*_b`, `b ≤ a`, of `ξ⁻¹ ∈ Q_j` is that of `1` at the column `e*_a`.
  have h_dual (b : ℕ) (hb : b ≤ a) :
      star (splitFrameVec A ϱ κ b) ⬝ᵥ splitGram ϱ T *ᵥ (⟪ξ⁻¹⟫ *ᵥ Pi.single (.inr (.inr a)) 1) =
        if b = a then 1 else 0 := by
    have hbϱ : b < ϱ := by omega
    rw [star_splitFrameVec_dotProduct_splitGram_mulVec hbϱ, mulVec_single_one, col_apply,
      apply_eStar_eStar_of_mem_partialUnitriangularSubgroup (inv_mem hξ) (by simp only; omega)
        (Fin.le_def.2 hb)]
    simp [Matrix.one_apply, Fin.ext_iff]
  refine isBalanced_iff.2 ⟨inducedLengthLe_iff.2 ⟨_, ?_, h_col (.inl a)⟩, _, fun b hb ↦ ?_, ?_,
    h_col (.inr (.inr a))⟩
  · simpa [splitFrameVec_of_lt a.is_lt] using neg_mem
      (mulVec_splitFrameVec_sub_mem_span_of_mem_partialUnitriangularSubgroup (κ := κ) (inv_mem hξ)
        ha)
  · simpa [hb.ne] using h_dual b hb.le
  · simpa using h_dual a le_rfl

/-- **Frame vectors at near points.** Let `T` be invertible, let the elements of `K` have size
`m`, let `g` have size `i`, let `σ ∈ H_b`, and let `σ g` be near at `b + 1`. Then `σ⁻¹ f_b` has
size `i + m + 5`. -/
theorem inv_mulVec_single_besselFrame_mem_vecsOfSize (hT : IsUnit T)
    (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize m) {b : Fin (ϱ + 1)} {σ : unitaryGroupOf (splitGram ϱ T)}
    (hσ : σ ∈ floorFixingSubgroup ϱ T b) (hg : ⟪g⟫ ∈ S.matsOfSize i)
    (h : IsFloorNear K (b + 1) (σ * g)) :
    ⟪σ⁻¹⟫ *ᵥ Pi.single (besselFrame b) 1 ∈ S.vecsOfSize (i + m + 5) := by
  obtain ⟨ξ, hξ, hξK⟩ := isFloorNear_iff.1 h
  -- `σ⁻¹ ξ⁻¹ = g (ξ σ g)⁻¹` has size `i + (m + 4) + 1`.
  have h_size : ⟪σ⁻¹ * ξ⁻¹⟫ ∈ S.matsOfSize (i + (m + 4) + 1) := by
    rw [show σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹ by group, Subgroup.coe_mul, Subgroup.coe_inv,
      Units.val_mul]
    exact S.mul_mem_matsOfSize hg (S.inv_mem_matsOfSize_of_mem_unitaryGroupOf
      (isUnit_splitGram ϱ hT) (ξ * (σ * g)).property (hK _ hξK))
  -- The column `f_b` of `σ⁻¹` vanishes on the floors below `b` and is that of `σ⁻¹ ξ⁻¹` elsewhere.
  refine S.mem_vecsOfSize.2 fun k ↦ ?_
  rw [mulVec_single_one, col_apply,
    apply_besselFrame_of_mem_floorFixingSubgroup (inv_mem hσ) (inv_mem hξ) k]
  split_ifs
  · exact S.zero_mem _
  · exact S.ofSize_monotone (by omega) (S.mem_matsOfSize.1 h_size k _)

variable {S} in
/-- **Over a head, the dual frame vectors are short.** Let `T` be invertible, let the elements of
`K` have size `1`, let `p` be a head of length `j`, and let `z` and `w_p⁻¹ z` be near at `j`.
Then for `a < j` the vector `e*_a` has length at most `L ^ (8ϱ + 7)` at `z`. -/
theorem IsHead.lengthLeAt_eStar_of_isFloorNear {p : ℕ → Aˣ} (hT : IsUnit T)
    (hK : ∀ y ∈ K, ⟪y⟫ ∈ S.matsOfSize 1) (hp : S.IsHead j p)
    {z : unitaryGroupOf (splitGram ϱ T)} (hz : IsFloorNear K j z)
    (hzp : IsFloorNear K j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * z))
    {a : Fin ϱ} (ha : (a : ℕ) < j) :
    S.LengthLeAt (z : GL (BesselIndex ϱ κ) A) (8 * ϱ + 7) (Pi.single (.inr (.inr a)) 1) := by
  obtain ⟨s, hs, hsK⟩ := isFloorNear_iff.1 hz
  obtain ⟨η, hη, hηK⟩ := isFloorNear_iff.1 hzp
  have hsz := hK _ hsK
  have hηz : ⟪η * (splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * z⟫ ∈ S.matsOfSize 1 := by
    rw [mul_assoc]
    exact hK _ hηK
  -- By Cramer's rule and the head, the column `s e*_a` has size `8ϱ + 1`.
  have h_col := hp.mulVec_single_eStar_mem_vecsOfSize S hT hη hηz hs hsz ha
  -- Read at `z`, the vector `e*_a` is `(s z)⁻¹ (s e*_a)`, and `(s z)⁻¹` has size `5`.
  have h_inv : ⟪(s * z)⁻¹⟫ ∈ S.matsOfSize 5 := by
    rw [Subgroup.coe_inv]
    exact S.inv_mem_matsOfSize_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hT) (s * z).property hsz
  have h_eq : ⟪z⁻¹⟫ = ⟪(s * z)⁻¹⟫ * ⟪s⟫ := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, show (s * z)⁻¹ * s = z⁻¹ by group]
  rw [lengthLeAt_iff, ← Subgroup.coe_inv, h_eq, ← mulVec_mulVec]
  exact S.mem_vecsOfSize_of_le (S.mulVec_mem_vecsOfSize h_inv h_col) (by omega)

end GramSize

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
public import TauCeti.LinearAlgebra.Matrix.GramSize.StableProducts
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Near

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

* `TauCeti.GramSize.IsHead.lengthLeAt_eStar_of_isFloorNear`: if `p` is a head of length `j` and
  `z`, `w_p⁻¹ z` are near at `j`, then for `a < j` the vector `e*_a` has length at most
  `L ^ (8ϱ + 7)` at `z`.
* `TauCeti.GramSize.IsHead.mem_stableProducts_of_isFloorNear`: if `p`, `q` are heads of length
  `j` and `x`, `x y`, `w_p⁻¹ x`, `w_q⁻¹ x y` are near at `j`, then for `a < j` every `c` such that
  multiplication by `c` maps pairs of vectors of size `8ϱ + 7` into `C` lies in `𝔡_a(x, y)`.
* `TauCeti.GramSize.IsHead.exists_unit_mem_stableProducts_of_isFloorNear`: if moreover for every
  `i` some unit `c` with `c⁻¹` of size `i + 2` maps pairs of vectors of size `i` into `C`, then
  for `a < j` the set `𝔡_a(x, y)` contains a unit whose inverse has size `10n`, `n = ϱ + 1`.

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Frames/Depth.lean`
(`New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`). There the set `K`, the close pairs
and the scaling of close pairs come from a gauge of a place datum, the last under the hypothesis
that the inverse of the level has size `1`; here `K` is an arbitrary set of isometries of size
`1`, and the scaling of close pairs is a hypothesis. The bound on the column `s e*_a` used for
the first statement is `TauCeti.GramSize.IsHead.mulVec_single_eStar_mem_vecsOfSize`, the port of
`New.Floors.Size.dual_mem_vecsOfSize` (`src/New/Spanning/Frames/TwoGauges.lean`), credited in
`TauCeti/LinearAlgebra/Matrix/GramSize/Head/Basic.lean`.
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

/-- **Over a head, the dual frame vectors are short.** Let `T` be invertible, let the elements of
`K` have size `1`, let `p` be a head of length `j`, and let `z` and `w_p⁻¹ z` be near at `j`.
Then for `a < j` the vector `e*_a` has length at most `L ^ (8ϱ + 7)` at `z`. -/
theorem IsHead.lengthLeAt_eStar_of_isFloorNear (hT : IsUnit T)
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
  refine mem_stableProducts_of_lengthLeAt (fun b hb ↦ ?_) ?_
    (hp.lengthLeAt_eStar_of_isFloorNear hT hK hx hxp ha)
    (hq.lengthLeAt_eStar_of_isFloorNear hT hK hxy hxyq ha) hcC
  · rw [star_splitFrameVec_dotProduct_splitGram_mulVec (hb.trans a.is_lt)]
    simp [Fin.ext_iff, hb.ne]
  · rw [star_splitFrameVec_dotProduct_splitGram_mulVec a.is_lt]
    simp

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

end TauCeti.GramSize

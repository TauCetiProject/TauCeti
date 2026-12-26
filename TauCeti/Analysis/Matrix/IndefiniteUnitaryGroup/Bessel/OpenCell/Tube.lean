/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OpenCell.Size
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Sobolev.MeanSquare
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Tube
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition

/-!
# Tubes contain the points of the open cell bound

Translation by an element fixing the Bessel frame does not change the frame columns of the inverse.
Hence, for `v` in the base `Ω` of a tube `A` of size `(M ^ (9 (ϱ + 1))) ^ 5` and `h ∈ U(κ)`, every
`z` whose moved frame is bounded by `M` and such that `s γ_Z (v ι(h))⁻¹ z` has right coset length
at most `M` lies in `A`: the element `v⁻¹ z` has norm at most `(M ^ (9 (ϱ + 1))) ^ 5`.

## Main results

* `TauCeti.col_inv_inv_mul_of_mem_frameFixingSubgroup`: frame columns under the frame fixer.
* `TauCeti.IsBesselTube.mem_of_rightCosetLength_le`: tube membership.

## References

* Adapted from `New.norm_inv_mul_le_of_besselLength_le` and
  `New.RealPlace.IsTube.mem_of_besselLength_le`
  in `src/New/Spanning/Bessel/OpenCellBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
-/

public section

open Matrix TauCeti.Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T₁" => middleGram (κ := κ) (1 : ℂ)
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- Left translation by the inverse of an element fixing the frame does not change the columns
of the inverse at the frame vectors. -/
theorem col_inv_inv_mul_of_mem_frameFixingSubgroup {t : unitaryGroupOf (splitGram ϱ T₁)}
    (ht : t ∈ frameFixingSubgroup ϱ T₁) (z : unitaryGroupOf (splitGram ϱ T₁)) (a : Fin (ϱ + 1)) :
    mat((t⁻¹ * z)⁻¹).col (besselFrame a) = mat(z⁻¹).col (besselFrame a) := by
  have h : mat((t⁻¹ * z)⁻¹) = mat(z⁻¹) * mat(t) := by
    rw [_root_.mul_inv_rev, inv_inv]
    -- `mat(·)` is multiplicative: the coercions to `GL` and to matrices are monoid maps.
    rfl
  have ht' := (mem_frameFixingSubgroup _ _).1 ht
  ext i
  rw [h, Matrix.col_apply, Matrix.col_apply, Matrix.mul_apply]
  simp only [ht' _ _ ⟨a, rfl⟩, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A tube contains the points of the open cell bound.** Let `8 (ϱ + 1) ≤ M`,
`M⁻¹ ≤ gramDisc 1 Z`, and let the entries of `Z` have norm at most `M ^ 2`. Let `A` be a tube of
size `M₀ ^ 5` over `Ω`, where `M₀ = M ^ (9 (ϱ + 1))`, and let `s` lie in the Bessel subgroup, `v` in
`Ω` and `h` in `U(κ)`. Then `A` contains every `z` whose inverse has frame columns of norm at most
`M` and such that `s γ_Z (v ι(h))⁻¹ z` has right coset length at most `M`. -/
theorem IsBesselTube.mem_of_rightCosetLength_le
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))] (k : κ)
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ} {M : ℝ}
    {A : Set (unitaryGroupOf (splitGram ϱ T₁))} {Ω : Set (besselU0 ϱ T₁)}
    (h_tube : IsBesselTube ϱ κ ((M ^ (9 * (ϱ + 1))) ^ 5) A Ω) (h_size : 8 * (ϱ + 1) ≤ M)
    (h_disc : M⁻¹ ≤ gramDisc 1 Z) (hZ : ∀ a c, ‖Z a c‖ ≤ M ^ 2)
    {s : unitaryGroupOf (splitGram ϱ T₁)} (hs : s ∈ besselS ϱ T₁) {v : besselU0 ϱ T₁}
    (hv : v ∈ Ω) (h : unitaryGroup κ ℂ) {z : unitaryGroupOf (splitGram ϱ T₁)}
    (hz : ∀ a, ‖WithLp.toLp 2 (mat(z⁻¹).col (besselFrame a))‖ ≤ M)
    (hgz : (besselS ϱ T₁).rightCosetLength
      (s * (besselGramSection k Z * (v.val * splitInclusion ϱ 1 h)⁻¹) * z) ≤ M) :
    z ∈ A := by
  have hM : 1 ≤ M := by linarith [(Nat.cast_nonneg ϱ : (0 : ℝ) ≤ ϱ)]
  have hnM : (ϱ + 1 : ℝ) ≤ M := by linarith [(Nat.cast_nonneg ϱ : (0 : ℝ) ≤ ϱ)]
  set t := v.val * splitInclusion ϱ 1 h
  have ht : t ∈ frameFixingSubgroup ϱ T₁ :=
    Subgroup.mul_mem _ (besselU0_le_frameFixingSubgroup _ _ v.prop)
      (splitInclusion_mem_frameFixingSubgroup 1 h)
  have hgz' : (besselS ϱ T₁).rightCosetLength (besselGramSection k Z * (t⁻¹ * z)) ≤ M := by
    rw [← Subgroup.rightCosetLength_mul_left _ _ ⟨s, hs⟩]
    simpa only [mul_assoc] using hgz
  have hbox (a : Fin (ϱ + 1)) : ‖WithLp.toLp 2 (mat((t⁻¹ * z)⁻¹).col (besselFrame a))‖ ≤ M := by
    rw [col_inv_inv_mul_of_mem_frameFixingSubgroup ht]
    exact hz a
  have hZ_inv := (isBoundedInCell_iff.1 (isBoundedInCell_of_inv_le_gramDisc hnM hZ h_disc
    (pow_le_pow_right₀ hM (by omega : 8 * (ϱ + 1) ≤ 9 * (ϱ + 1))))).2.2.1
  have hw := norm_le_of_rightCosetLength_besselGramSection_mul_le k h_size le_rfl h_disc hZ_inv
    hbox hgz'
  have hvz : mat((v.val)⁻¹ * z) = mat(splitInclusion ϱ 1 h) * mat(t⁻¹ * z) := by
    rw [show (v.val)⁻¹ * z = splitInclusion ϱ 1 h * (t⁻¹ * z) by
      simp only [t, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
    -- `mat(·)` is multiplicative: the coercions to `GL` and to matrices are monoid maps.
    rfl
  have hmem := h_tube.mul_mem v hv ((v.val)⁻¹ * z) (by
    rw [hvz, norm_splitInclusion_mul]
    exact hw)
  rwa [mul_inv_cancel_left] at hmem

end TauCeti

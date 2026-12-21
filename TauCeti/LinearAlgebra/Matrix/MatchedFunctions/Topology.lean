/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.SameSection
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.WeightedCosetSum
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.SectionSums
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Support
import TauCeti.NumberTheory.MulChar.LocallyConstant
import TauCeti.Topology.Instances.Matrix.FromRows

/-!
# Matched data form same-section pairs

Let `O` be an open and compact subring of a topological ring `A`, such as the integers of a
finite product of nonarchimedean local fields, and let `χ` be a character of `A` whose restriction
to `O` is locally constant, as for a tame character (`MulChar.isLocallyConstant_of_comp_eq_inv`).
If `(Φ, Ψ)` are matched over `O` (`Subring.AreMatrixPartners`) and `Ψ` is locally constant, then
`Φ` is locally constant too, and `(Φ, Ψ)` is a same-section pair (`TauCeti.sameSectionPairs`). So
linear functionals of `Φ` with the invariance of
`TauCeti.sameSectionPairs.exists_linear_factor` can be computed from `Ψ`.

## Main results

* `Subring.AreMatrixPartners.isLocallyConstant_row`: the row datum matched to a locally constant
  column datum is locally constant.
* `Subring.AreMatrixPartners.mem_sameSectionPairs`: matched data with a locally constant column
  datum are a same-section pair.

## Formalization source

Ported from `New.AreMatched.isLocallyConstant_comp_transpose` and
`New.AreMatched.mem_sameSectionPairs` in `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6`, `src/New/Determinant/Exchange/MatchingPartners.lean`, Apache 2.0, which descends
from `lsernau/grh-lean`. There the character is tame and the ring is a finite product of local
fields; here only the local constancy of the character on `O` is used, and the ring need not be
Hausdorff.
-/

public section

open Matrix
open TauCeti (sameSectionPairs mem_sameSectionPairs_iff)

namespace Subring.AreMatrixPartners

variable {A a b : Type*} [CommRing A] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {O : Subring A}

/-- The row datum of matched data at the last rows of an invertible matrix `M` over `O`, in terms
of the column datum at the first columns of the adjugate of `M`. -/
private theorem row_apply_toRows₂_eq_adjugate {C : Type*} [CommMonoidWithZero C]
    {χ : MulChar O C} {Φ : Matrix a (b ⊕ a) A → C} {Ψ : Matrix (b ⊕ a) b A → C}
    (h : O.AreMatrixPartners χ Φ Ψ) {M : Matrix (b ⊕ a) (b ⊕ a) O} (hM : IsUnit M.det) :
    Φ (M.toRows₂.map Subtype.val) = Ring.inverse (χ M.det) *
      (χ (M.det ^ Fintype.card b) * Ψ (M.adjugate.toCols₁.map Subtype.val)) := by
  let g : GL (b ⊕ a) O := (nonsingInvUnit M hM)⁻¹
  have hg : g⁻¹.val = M := by simp [g, nonsingInvUnit]
  have hMg : M * g.val = 1 := by rw [← hg, Units.inv_mul]
  -- The scalar matrix of `det M` is a change of basis taking the first columns of `M⁻¹` to those
  -- of the adjugate.
  let u : GL b O := GeneralLinearGroup.scalar b hM.unit
  have hu : u.val = scalar b M.det := GeneralLinearGroup.coe_scalar hM.unit
  have hcols : g.val.toCols₁ * u.val = M.adjugate.toCols₁ := by
    have hadj : M.adjugate = M.det • g.val := by
      rw [← Matrix.mul_one M.adjugate, ← hMg, ← Matrix.mul_assoc, adjugate_mul, smul_mul,
        Matrix.one_mul]
    ext i j
    simp [hu, hadj, mul_comm]
  have hdet : χ g.val.det = Ring.inverse (χ M.det) := by
    have hprod : χ M.det * χ g.val.det = 1 := by rw [← map_mul, ← det_mul, hMg, det_one, map_one]
    rw [← Ring.inverse_mul_cancel_left _ (χ g.val.det) (hM.map χ), hprod, mul_one]
  have hcov := h.col_mul_right g u
  rw [hcols, hu, scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ] at hcov
  rw [← hg, h.apply_toRows₂_inv_eq g, hg, hdet, ← hcov]

variable [TopologicalSpace A] [IsTopologicalRing A]

/-- Let `O` be an open and compact subring of a topological ring `A` and `χ` a locally constant
character of `O`. If `Φ` and `Ψ` are matched over `O` and `Ψ` is locally constant, then `Φ` is
locally constant. -/
theorem isLocallyConstant_row {C : Type*} [CommMonoidWithZero C] {χ : MulChar O C}
    {Φ : Matrix a (b ⊕ a) A → C} {Ψ : Matrix (b ⊕ a) b A → C} (hOo : IsOpen (O : Set A))
    (hOc : IsCompact (O : Set A)) (hχ : IsLocallyConstant χ) (h : O.AreMatrixPartners χ Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : IsLocallyConstant Φ := by
  rcases subsingleton_or_nontrivial C with _ | _
  · exact IsLocallyConstant.of_constant _ fun _ _ ↦ Subsingleton.elim _ _
  have hU : IsOpen {u : O | IsUnit u} := (MulChar.isClopen_setOf_isUnit hχ).isOpen
  have hemb : Topology.IsOpenEmbedding fun X : Matrix a (b ⊕ a) O ↦ X.map Subtype.val :=
    hOo.isOpenEmbedding_subtypeVal.matrix_map
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  by_cases hx : ∃ g : GL (b ⊕ a) O, g⁻¹.val.toRows₂.map Subtype.val = x
  · -- Near the last rows of `g⁻¹`, keep the first rows of `g⁻¹` and vary the last rows `X`.
    obtain ⟨g, rfl⟩ := hx
    let M (X : Matrix a (b ⊕ a) O) : Matrix (b ⊕ a) (b ⊕ a) O := fromRows g⁻¹.val.toRows₁ X
    have hM : Continuous M := continuous_const.matrix_fromRows continuous_id
    have hMg : M g⁻¹.val.toRows₂ = g⁻¹.val := fromRows_toRows _
    let G (X : Matrix a (b ⊕ a) O) : C := Ring.inverse (χ (M X).det) *
      (χ ((M X).det ^ Fintype.card b) * Ψ ((M X).adjugate.toCols₁.map Subtype.val))
    have hG : IsLocallyConstant G :=
      ((hχ.comp_continuous hM.matrix_det).comp Ring.inverse).mul
        ((hχ.comp_continuous (hM.matrix_det.pow _)).mul (hΨ.comp_continuous
          ((hM.matrix_adjugate.matrix_submatrix _ _).matrix_map continuous_subtypeVal)))
    have hΦG {X : Matrix a (b ⊕ a) O} (hX : IsUnit (M X).det) : Φ (X.map Subtype.val) = G X := by
      simpa only [M, toRows₂_fromRows] using h.row_apply_toRows₂_eq_adjugate hX
    have hg : IsUnit (M g⁻¹.val.toRows₂).det := by
      rw [hMg]
      exact isUnits_det_units g⁻¹
    rw [← hemb.map_nhds_eq, Filter.eventually_map]
    filter_upwards [(hU.preimage hM.matrix_det).mem_nhds hg, hG.eventually_eq _] with X hX hGX
    rw [hΦG hX, hΦG hg, hGX]
  · -- The matrices with an integral completion form a closed set, off which `Φ` vanishes.
    have h_off {y : Matrix a (b ⊕ a) A}
        (hy : ¬∃ g : GL (b ⊕ a) O, g⁻¹.val.toRows₂.map Subtype.val = y) : Φ y = 0 :=
      not_not.mp (mt (h.row_support y) hy)
    have hC := (isClopen_setOf_exists_map_toRows₂_inv_eq (a := a) (b := b) hOo hOc hU).isClosed
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
    rw [h_off hy, h_off hx]

/-- Let `O` be an open and compact subring of a topological ring `A` and `χ` a character of `A`
whose restriction to `O` is locally constant, as for a tame character of a finite product of
nonarchimedean local fields. If `Φ` and `Ψ` are matched over `O` and `Ψ` is locally constant, then
`(Φ, Ψ)` is a same-section pair, for any representatives `r` of `GL a A ⧸ GL a O` and `s` of
`GL b A ⧸ GL b O`. -/
theorem mem_sameSectionPairs {χ : MulChar A ℂ} {Φ : Matrix a (b ⊕ a) A → ℂ}
    {Ψ : Matrix (b ⊕ a) b A → ℂ} (hOo : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A))
    (hχ : IsLocallyConstant (χ.domRestrict O)) (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    (hΨ : IsLocallyConstant Ψ)
    {r : GL a A ⧸ (GeneralLinearGroup.map (n := a) O.subtype).range → GL a A}
    (hr : ∀ q, QuotientGroup.mk (r q) = q)
    {s : GL b A ⧸ (GeneralLinearGroup.map (n := b) O.subtype).range → GL b A}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) : (Φ, Ψ) ∈ sameSectionPairs χ r s := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  have hemb : Topology.IsClosedEmbedding (Subtype.val : O → A) :=
    (O.toAddSubgroup.isClosed_of_isOpen hOo).isClosedEmbedding_subtypeVal
  -- Both data vanish off the matrices with entries in `O`, which form a closed compact set.
  have hΦc : HasCompactSupport Φ :=
    HasCompactSupport.intro' (isCompact_range hemb.matrix_map.continuous)
      hemb.matrix_map.isClosed_range fun x hx ↦ by_contra fun hne ↦ hx <|
        (h.row_support x hne).imp' (fun g : GL (b ⊕ a) O ↦ g⁻¹.val.toRows₂) fun _ hg ↦ hg
  have hΨc : HasCompactSupport Ψ :=
    HasCompactSupport.intro' (isCompact_range hemb.matrix_map.continuous)
      hemb.matrix_map.isClosed_range fun y hy ↦ by_contra fun hne ↦ hy <|
        (h.col_support y hne).imp' (fun g : GL (b ⊕ a) O ↦ g.val.toCols₁) fun _ hg ↦ hg
  refine mem_sameSectionPairs_iff.mpr ⟨h.isLocallyConstant_row hOo hOc hχ hΨ,
    hΦc, fun x hx ↦ ?_, hΨ,
    hΨc, fun y hy ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨U, hU, hUx⟩ := h.exists_mem_unimodularFrames_of_row_ne_zero (Z := xᵀ)
      (by rwa [transpose_transpose])
    rw [← hUx]
    exact O.subtype.map_mem_unimodularFrames hU
  · obtain ⟨U, hU, hUy⟩ := h.exists_mem_unimodularFrames_of_col_ne_zero hy
    rw [← hUy]
    exact O.subtype.map_mem_unimodularFrames hU
  · -- Each local section has at most one nonzero term, so it is the weighted coset sum.
    rw [localSection_eq_frameSection _ _ _ _ (subsingleton_support_mul_apply_mul _
        O.subtype_injective hr (fun g ↦ χ g.val.det) (fun Z ↦ Φ Zᵀ) fun _ hq ↦
          h.exists_mem_unimodularFrames_of_row_ne_zero (right_ne_zero_of_mul hq)).finite,
      localSection_eq_frameSection _ _ _ _ (subsingleton_support_mul_apply_mul _
        O.subtype_injective hs (fun g ↦ χ g.val.det) Ψ fun _ hq ↦
          h.exists_mem_unimodularFrames_of_col_ne_zero (right_ne_zero_of_mul hq)).finite]
    exact h.frameSection_transpose_toRows₂_inv_eq_det_mul_frameSection_toCols₁ k hr hs

end Subring.AreMatrixPartners

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Coordinates of a complex vector along orthonormal vectors

Let `O` be a complex matrix with orthonormal columns, `Oᴴ * O = 1`, with rows indexed by `ι` and
columns by `κ`. For `u ∈ ℂ^ι` the entries of `Oᴴ u` are the coordinates of `u` along the columns of
`O`. Extend these columns to the columns of a unitary matrix. Its conjugate transpose sends `u` to
the vector formed by `Oᴴ u` and `#ι - #κ` further coordinates, and it preserves Lebesgue measure and
the length `|u|² = ∑ i, |u i|²`.

It follows that, for nonempty `κ`, the negative power `|Oᴴ u|^{-2 (#κ - 1)}` is integrable over
balls: in `ℂ^κ` the measure of the shell `|x|² = r` has density `π ^ #κ r ^ (#κ - 1) / (#κ - 1)!`
in `r`, which cancels this power exactly.

## Main results

* `Matrix.exists_measurePreserving_prod_fst_eq_conjTranspose_mulVec`: `u ↦ Oᴴ u` is the first
  component of a map from `ℂ^ι` to `ℂ^κ × ℂ^(#ι - #κ)` that preserves the measure and the length.
* `Matrix.setLIntegral_inv_sum_norm_sq_conjTranspose_mulVec_pow_le`: for nonempty `κ`, the integral
  of `|Oᴴ u|^{-2 (#κ - 1)}` over the ball `|u|² ≤ a` is at most
  `π ^ #ι / (#κ - 1)! * a ^ (#ι - #κ + 1)`.
* `Matrix.setLIntegral_pi_inv_sum_norm_sq_conjTranspose_mulVec_pow_le`: the same, again for
  nonempty `κ`, over the vectors with entries of modulus at most `R`, with `a = #ι R ^ 2`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealPlaceGauge.lean`, declarations
`New.Floors.measurePreserving_normSq_prod_compl` and `New.Floors.setLIntegral_inv_normSq_le`. There
the sizes and the bound are those of one application; here they are arbitrary and the bound is
explicit.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real Nat

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Coordinates along orthonormal vectors.** Let `O` have orthonormal columns indexed by `κ`.
There is a map `Φ` from `ℂ^ι` to `ℂ^κ × ℂ^(#ι - #κ)` that preserves Lebesgue measure and the length,
and whose first component is `u ↦ Oᴴ u`. -/
theorem exists_measurePreserving_prod_fst_eq_conjTranspose_mulVec [DecidableEq κ]
    (O : Matrix ι κ ℂ) (hO : Oᴴ * O = 1) :
    ∃ Φ : (ι → ℂ) → (κ → ℂ) × (Fin (Fintype.card ι - Fintype.card κ) → ℂ),
      MeasurePreserving Φ volume (volume.prod volume) ∧ (∀ u, (Φ u).1 = Oᴴ *ᵥ u) ∧
        ∀ u, ∑ k, ‖(Φ u).1 k‖ ^ 2 + ∑ i, ‖(Φ u).2 i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  classical
  have h_card := card_le_card_of_mul_eq_one hO
  obtain ⟨σ⟩ : Nonempty (κ ⊕ Fin (Fintype.card ι - Fintype.card κ) ≃ ι) :=
    ⟨Fintype.equivOfCardEq (by simp [Nat.add_sub_cancel' h_card])⟩
  -- `Q` is a unitary matrix whose rows `σ (inl k)` are the rows of `Oᴴ`
  obtain ⟨Q, hQ, hQO⟩ := exists_mul_conjTranspose_eq_one_and_submatrix_eq Oᴴ
    (σ.injective.comp Sum.inl_injective) (by rwa [conjTranspose_conjTranspose])
  let g : GL ι ℂ := ⟨Q, Qᴴ, hQ, mul_eq_one_comm.1 hQ⟩
  have hg : g ∈ unitaryGroupOf (1 : Matrix ι ι ℂ) := by
    simpa [mem_unitaryGroupOf_iff, star_eq_conjTranspose] using mul_eq_one_comm.1 hQ
  -- `Φ` multiplies by `Q` and splits the coordinates along `σ`
  have h_split : MeasurePreserving
      (fun w : ι → ℂ ↦ (fun k ↦ w (σ (.inl k)), fun i ↦ w (σ (.inr i)))) volume
        (volume.prod volume) := by
    have h := (volume_measurePreserving_sumPiEquivProdPi fun _ ↦ ℂ).comp
      (TauCeti.measurePreserving_pi_comp_equiv (fun _ : ι ↦ (volume : Measure ℂ)) σ)
    convert h using 1
    ext w i <;> simp [MeasurableEquiv.coe_sumPiEquivProdPi]
  have h_mulVec : MeasurePreserving (fun u : ι → ℂ ↦ Q *ᵥ u) :=
    unitaryGroupOf.measurePreserving_mulVec isUnit_one ⟨g, hg⟩ volume
  refine ⟨fun u ↦ (fun k ↦ (Q *ᵥ u) (σ (.inl k)), fun i ↦ (Q *ᵥ u) (σ (.inr i))),
    h_split.comp h_mulVec, ?_, ?_⟩
  · intro u
    have h := submatrix_mulVec_equiv Q u (σ ∘ Sum.inl) (Equiv.refl ι)
    rw [Equiv.coe_refl, hQO] at h
    ext k
    simp [h]
  · intro u
    rw [← sum_norm_sq_mulVec_of_mem_unitaryGroupOf_one hg u, ← σ.sum_comp, Fintype.sum_sum_type]

/-- **The negative power `|Oᴴ u|^{-2 (#κ - 1)}` is integrable over balls.** Let `O` have orthonormal
columns indexed by a nonempty `κ`. The integral of this power over the vectors `u ∈ ℂ^ι` with
`|u|² ≤ a` is at most `π ^ #ι / (#κ - 1)! * a ^ (#ι - #κ + 1)`. -/
theorem setLIntegral_inv_sum_norm_sq_conjTranspose_mulVec_pow_le [DecidableEq κ] [Nonempty κ]
    (O : Matrix ι κ ℂ) (hO : Oᴴ * O = 1) (a : ℝ) :
    ∫⁻ u : ι → ℂ in {u | ∑ i, ‖u i‖ ^ 2 ≤ a},
        (ENNReal.ofReal (∑ k, ‖(Oᴴ *ᵥ u) k‖ ^ 2))⁻¹ ^ (Fintype.card κ - 1) ≤
      ENNReal.ofReal (π ^ Fintype.card ι / (Fintype.card κ - 1)! *
        a ^ (Fintype.card ι - Fintype.card κ + 1)) := by
  have h_card := card_le_card_of_mul_eq_one hO
  obtain ha | ha := lt_or_ge a 0
  · have h_empty : {u : ι → ℂ | ∑ i, ‖u i‖ ^ 2 ≤ a} = ∅ :=
      eq_empty_of_forall_notMem fun u hu ↦ (ha.trans_le (by positivity)).not_ge hu
    simp [h_empty]
  have h_coord := O.exists_measurePreserving_prod_fst_eq_conjTranspose_mulVec hO
  set s := Fintype.card κ - 1
  set d := Fintype.card ι - Fintype.card κ
  have h_eq : Fintype.card ι = Fintype.card κ + d := (Nat.add_sub_cancel' h_card).symm
  obtain ⟨Φ, hΦ, hΦ_fst, hΦ_norm⟩ := h_coord
  -- the ball lies over the product of a ball in `ℂ^κ` and a polydisc
  let A : Set (κ → ℂ) := {x | ∑ k, ‖x k‖ ^ 2 ≤ a}
  let B : Set (Fin d → ℂ) := Metric.closedBall 0 √a
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have h_subset : {u : ι → ℂ | ∑ i, ‖u i‖ ^ 2 ≤ a} ⊆ Φ ⁻¹' (A ×ˢ B) := by
    intro u hu
    rw [mem_ofPred_eq, ← hΦ_norm] at hu
    have h₁ : 0 ≤ ∑ k, ‖(Φ u).1 k‖ ^ 2 := by positivity
    have h₂ : 0 ≤ ∑ i, ‖(Φ u).2 i‖ ^ 2 := by positivity
    refine ⟨(le_add_of_nonneg_right h₂).trans hu, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg a)).2 fun i ↦ Real.le_sqrt_of_sq_le ?_)⟩
    exact ((Finset.single_le_sum (f := fun i ↦ ‖(Φ u).2 i‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left h₁)).trans hu
  let f : (κ → ℂ) → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (∑ k, ‖x k‖ ^ 2))⁻¹ ^ s
  have hf : Measurable f := by fun_prop
  calc ∫⁻ u in {u : ι → ℂ | ∑ i, ‖u i‖ ^ 2 ≤ a}, f (Oᴴ *ᵥ u)
      ≤ ∫⁻ u in Φ ⁻¹' (A ×ˢ B), f (Φ u).1 := by
        simp_rw [hΦ_fst]
        exact lintegral_mono_set h_subset
    _ = ∫⁻ p in A ×ˢ B, f p.1 ∂(volume.prod volume) :=
        hΦ.setLIntegral_comp_preimage (f := fun p ↦ f p.1)
          (hA.prod Metric.isClosed_closedBall.measurableSet) (hf.comp measurable_fst)
    _ = (∫⁻ x in A, f x) * volume B := by
        rw [← Measure.prod_restrict,
          lintegral_prod (fun p : (κ → ℂ) × (Fin d → ℂ) ↦ f p.1)
            (hf.comp measurable_fst).aemeasurable]
        simp only [lintegral_const, Measure.restrict_apply_univ]
        rw [lintegral_mul_const _ hf]
    _ = ENNReal.ofReal (π ^ Fintype.card κ / (s)!) * ENNReal.ofReal a * volume B := by
        rw [TauCeti.setLIntegral_inv_sum_norm_sq_pow a]
    _ = _ := by
        have h_real : π ^ Fintype.card κ / (s)! * a * (π * a) ^ d =
            π ^ Fintype.card ι / (s)! * a ^ (d + 1) := by
          rw [h_eq]
          ring
        rw [Complex.volume_pi_closedBall _ (Real.sqrt_nonneg a), Real.sq_sqrt ha, Fintype.card_fin,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h_real]

/-- The integral of `|Oᴴ u|^{-2 (#κ - 1)}`, for `O` with orthonormal columns indexed by a
nonempty `κ`, over the vectors `u ∈ ℂ^ι` with entries of modulus at most `R` is at most
`π ^ #ι / (#κ - 1)! * (#ι R ^ 2) ^ (#ι - #κ + 1)`. -/
theorem setLIntegral_pi_inv_sum_norm_sq_conjTranspose_mulVec_pow_le [DecidableEq κ] [Nonempty κ]
    (O : Matrix ι κ ℂ) (hO : Oᴴ * O = 1) (R : ℝ) :
    ∫⁻ u : ι → ℂ in {u | ∀ i, ‖u i‖ ≤ R},
        (ENNReal.ofReal (∑ k, ‖(Oᴴ *ᵥ u) k‖ ^ 2))⁻¹ ^ (Fintype.card κ - 1) ≤
      ENNReal.ofReal (π ^ Fintype.card ι / (Fintype.card κ - 1)! *
        (Fintype.card ι * R ^ 2) ^ (Fintype.card ι - Fintype.card κ + 1)) := by
  refine (lintegral_mono_set fun u hu ↦ ?_).trans
    (O.setLIntegral_inv_sum_norm_sq_conjTranspose_mulVec_pow_le hO _)
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : ι, R ^ 2 := by
        gcongr with i
        exact hu i
    _ = Fintype.card ι * R ^ 2 := by simp

end Matrix

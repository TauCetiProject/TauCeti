/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius

/-!
# Coordinates of a complex vector along orthonormal vectors

Let `O` be a complex matrix with orthonormal columns, `Oᴴ * O = 1`, with rows indexed by `ι` and
columns by `κ`. For `u ∈ ℂ^ι` the entries of `Oᴴ u` are the coordinates of `u` along the columns of
`O`. A unitary matrix that has these columns among its own turns `u` into `Oᴴ u` and `#ι - #κ`
further coordinates, and preserves Lebesgue measure and the length `|u|² = ∑ i, |u i|²`.

It follows that the negative power `|Oᴴ u|^{-2 (#κ - 1)}` is integrable over balls: in `ℂ^κ` the
measure of the shell `|x|² = r` has density `π ^ #κ r ^ (#κ - 1) / (#κ - 1)!` in `r`, which cancels
this power exactly.

## Main results

* `Matrix.exists_measurePreserving_prod_fst_eq_conjTranspose_mulVec`: `u ↦ Oᴴ u` is the first
  component of a map from `ℂ^ι` to `ℂ^κ × ℂ^(#ι - #κ)` that preserves the measure and the length.
* `Matrix.lintegral_inv_sum_norm_sq_conjTranspose_mulVec_pow_le`: the integral of
  `|Oᴴ u|^{-2 (#κ - 1)}` over the ball `|u|² ≤ a` is at most
  `π ^ #ι / (#κ - 1)! * a ^ (#ι - #κ + 1)`.
* `Matrix.lintegral_pi_inv_sum_norm_sq_conjTranspose_mulVec_pow_le`: the same over the vectors with
  entries of modulus at most `R`, with `a = #ι R ^ 2`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealPlaceGauge.lean`, declarations
`New.Floors.measurePreserving_normSq_prod_compl`, `New.Floors.setLIntegral_inv_pow_sphereDensity_le`
and `New.Floors.setLIntegral_inv_normSq_le`. There the sizes and the bound are those of one
application; here they are arbitrary and the bound is explicit.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real Nat

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix with orthonormal columns has at least as many rows as columns. -/
private theorem card_le_card_of_conjTranspose_mul_self_eq_one [DecidableEq κ] {O : Matrix ι κ ℂ}
    (hO : Oᴴ * O = 1) : Fintype.card κ ≤ Fintype.card ι := by
  have h := (rank_mul_le_right Oᴴ O).trans O.rank_le_card_height
  rwa [hO, rank_one] at h

/-- The polydisc of radius `√a` in `ℂ^d` has volume `(π a) ^ d`. -/
private theorem volume_closedBall_sqrt {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    volume (Metric.closedBall (0 : Fin d → ℂ) √a) = ENNReal.ofReal ((π * a) ^ d) := by
  simp only [closedBall_pi _ (Real.sqrt_nonneg a), volume_pi_pi, Pi.zero_apply,
    Complex.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt ha,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_pow (by positivity), mul_comm]

/-- The integral of `|x|^{-2 (#κ - 1)}` over the vectors `x ∈ ℂ^κ` with `|x|² ≤ a`. -/
private theorem lintegral_inv_sum_norm_sq_pow [Nonempty κ] (a : ℝ) :
    ∫⁻ x : κ → ℂ in {x | ∑ k, ‖x k‖ ^ 2 ≤ a},
        (ENNReal.ofReal (∑ k, ‖x k‖ ^ 2))⁻¹ ^ (Fintype.card κ - 1) ≤
      ENNReal.ofReal (π ^ Fintype.card κ / (Fintype.card κ - 1)!) * ENNReal.ofReal a := by
  set s := Fintype.card κ - 1
  set c : ℝ := π ^ Fintype.card κ / (s)!
  have h_set : MeasurableSet (Iic a) := measurableSet_Iic
  calc ∫⁻ x : κ → ℂ in {x | ∑ k, ‖x k‖ ^ 2 ≤ a}, (ENNReal.ofReal (∑ k, ‖x k‖ ^ 2))⁻¹ ^ s
      = ∫⁻ r in Iic a, (ENNReal.ofReal r)⁻¹ ^ s ∂((volume.restrict (Ioi 0)).withDensity
          fun r ↦ ENNReal.ofReal (π ^ Fintype.card κ * r ^ s / (s)!)) :=
        (TauCeti.measurePreserving_sum_norm_sq (ι := κ)).setLIntegral_comp_preimage
          (f := fun r ↦ (ENNReal.ofReal r)⁻¹ ^ s) h_set (by fun_prop)
    _ = ∫⁻ r in Ioc 0 a, ENNReal.ofReal (π ^ Fintype.card κ * r ^ s / (s)!) *
          (ENNReal.ofReal r)⁻¹ ^ s := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) h_set,
          Measure.restrict_restrict h_set, Iic_inter_Ioi]
        rfl
    _ ≤ ∫⁻ _ in Ioc 0 a, ENNReal.ofReal c := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ le_of_eq ?_
        -- the density cancels the negative power
        have hr0 : 0 < r := hr.1
        rw [← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [c]
        rw [inv_pow]
        field_simp
    _ = ENNReal.ofReal c * ENNReal.ofReal a := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

/-- **Coordinates along orthonormal vectors.** Let `O` have orthonormal columns indexed by `κ`.
There is a map `Φ` from `ℂ^ι` to `ℂ^κ × ℂ^(#ι - #κ)` that preserves Lebesgue measure and the length,
and whose first component is `u ↦ Oᴴ u`. -/
theorem exists_measurePreserving_prod_fst_eq_conjTranspose_mulVec [DecidableEq κ]
    {O : Matrix ι κ ℂ} (hO : Oᴴ * O = 1) :
    ∃ Φ : (ι → ℂ) → (κ → ℂ) × (Fin (Fintype.card ι - Fintype.card κ) → ℂ),
      MeasurePreserving Φ volume (volume.prod volume) ∧ (∀ u, (Φ u).1 = Oᴴ *ᵥ u) ∧
        ∀ u, ∑ k, ‖(Φ u).1 k‖ ^ 2 + ∑ i, ‖(Φ u).2 i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  classical
  have h_card := card_le_card_of_conjTranspose_mul_self_eq_one hO
  obtain ⟨σ⟩ : Nonempty (κ ⊕ Fin (Fintype.card ι - Fintype.card κ) ≃ ι) :=
    ⟨Fintype.equivOfCardEq (by simp [Nat.add_sub_cancel' h_card])⟩
  -- `Q` is a unitary matrix whose rows `σ (inl k)` are the rows of `Oᴴ`
  obtain ⟨Q, hQ, hQO⟩ := exists_mul_conjTranspose_eq_one_and_submatrix_eq Oᴴ
    (σ.injective.comp Sum.inl_injective) (by rwa [conjTranspose_conjTranspose])
  let g : GL ι ℂ := ⟨Q, Qᴴ, hQ, mul_eq_one_comm.1 hQ⟩
  have hg : g ∈ unitaryGroupOf (1 : Matrix ι ι ℂ) := by
    simpa [mem_unitaryGroupOf_iff, star_eq_conjTranspose] using mul_eq_one_comm.1 hQ
  refine ⟨fun u ↦ (fun k ↦ (Q *ᵥ u) (σ (.inl k)), fun i ↦ (Q *ᵥ u) (σ (.inr i))), ?_, ?_, ?_⟩
  · exact ((volume_measurePreserving_sumPiEquivProdPi fun _ ↦ ℂ).comp
      (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℂ) σ).symm).comp
        (unitaryGroupOf.measurePreserving_mulVec isUnit_one ⟨g, hg⟩ volume)
  · intro u
    rw [← hQO]
    rfl
  · intro u
    rw [← sum_norm_sq_mulVec_of_mem_unitaryGroupOf_one hg u, ← σ.sum_comp, Fintype.sum_sum_type]

/-- **Negative powers of the length of the coordinates along orthonormal vectors are integrable
over balls.** Let `O` have orthonormal columns indexed by `κ`. The integral of
`|Oᴴ u|^{-2 (#κ - 1)}` over the vectors `u ∈ ℂ^ι` with `|u|² ≤ a` is at most
`π ^ #ι / (#κ - 1)! * a ^ (#ι - #κ + 1)`. -/
theorem lintegral_inv_sum_norm_sq_conjTranspose_mulVec_pow_le [DecidableEq κ] [Nonempty κ]
    {O : Matrix ι κ ℂ} (hO : Oᴴ * O = 1) (a : ℝ) :
    ∫⁻ u : ι → ℂ in {u | ∑ i, ‖u i‖ ^ 2 ≤ a},
        (ENNReal.ofReal (∑ k, ‖(Oᴴ *ᵥ u) k‖ ^ 2))⁻¹ ^ (Fintype.card κ - 1) ≤
      ENNReal.ofReal (π ^ Fintype.card ι / (Fintype.card κ - 1)! *
        a ^ (Fintype.card ι - Fintype.card κ + 1)) := by
  have h_card := card_le_card_of_conjTranspose_mul_self_eq_one hO
  obtain ha | ha := lt_or_ge a 0
  · have h_empty : {u : ι → ℂ | ∑ i, ‖u i‖ ^ 2 ≤ a} = ∅ :=
      eq_empty_of_forall_notMem fun u hu ↦ (ha.trans_le (by positivity)).not_ge hu
    simp [h_empty]
  have h_coord := exists_measurePreserving_prod_fst_eq_conjTranspose_mulVec hO
  set s := Fintype.card κ - 1
  set d := Fintype.card ι - Fintype.card κ with hd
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
    _ ≤ ENNReal.ofReal (π ^ Fintype.card κ / (s)!) * ENNReal.ofReal a * volume B := by
        gcongr
        exact lintegral_inv_sum_norm_sq_pow a
    _ = _ := by
        rw [volume_closedBall_sqrt ha, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Nat.add_sub_cancel' h_card, ← hd]
        congr 1
        ring

/-- The integral of `|Oᴴ u|^{-2 (#κ - 1)}`, for `O` with orthonormal columns indexed by `κ`, over
the vectors `u ∈ ℂ^ι` with entries of modulus at most `R` is at most
`π ^ #ι / (#κ - 1)! * (#ι R ^ 2) ^ (#ι - #κ + 1)`. -/
theorem lintegral_pi_inv_sum_norm_sq_conjTranspose_mulVec_pow_le [DecidableEq κ] [Nonempty κ]
    {O : Matrix ι κ ℂ}
    (hO : Oᴴ * O = 1) (R : ℝ) :
    ∫⁻ u : ι → ℂ in {u | ∀ i, ‖u i‖ ≤ R},
        (ENNReal.ofReal (∑ k, ‖(Oᴴ *ᵥ u) k‖ ^ 2))⁻¹ ^ (Fintype.card κ - 1) ≤
      ENNReal.ofReal (π ^ Fintype.card ι / (Fintype.card κ - 1)! *
        (Fintype.card ι * R ^ 2) ^ (Fintype.card ι - Fintype.card κ + 1)) := by
  refine (lintegral_mono_set fun u hu ↦ ?_).trans
    (lintegral_inv_sum_norm_sq_conjTranspose_mulVec_pow_le hO _)
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : ι, R ^ 2 := by
        gcongr with i
        exact hu i
    _ = Fintype.card ι * R ^ 2 := by simp

end Matrix

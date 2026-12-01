/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.Height.ScalarSum
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic

import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Logarithmic directions in the large-height regime of the unit equation

The local logarithms of a tuple of positive affine height can be divided by that height.
For a subgroup of rank at most `r`, the resulting vectors lie in a real subspace of dimension
at most `r`. The scalar-sum height inequality bounds their `ℓ¹` norms by `2n`, where `n` is
the number of coordinates. Hence at most `(1 + 2 q n) ^ r` patterns suffice to approximate all
the normalized vectors to within `2 / q` in `ℓ¹`. Each pattern has sum zero over the places in
each coordinate, by the product formula. In the unit equation, a pattern fixes the local
logarithmic data for a class of large solutions, and the error for a tuple of height `h` is at
most `2h / q` before dividing by its height. With `q = 4n` and `n > 0`, this gives the
error `h / (2n)` in Evertse, Schlickewei and Schmidt's large-height argument.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), Corollary 8.2
  and §9, equations (9.2)–(9.6).
-/

public section

open TauCeti.GlobalNumberFields IsDedekindDomain Module NumberField
open scoped NNReal

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ}

open WithLp in
/-- The degree-normalized local logarithms of a tuple in the group, in the finite
`ℓ¹` product indexed by coordinates and by places. -/
private noncomputable def localLogMap
    (Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
    Additive Γ →+ PiLp 1 (fun _ : Fin n × (S ⊕ InfinitePlace K) ↦ ℝ) where
  toFun x := toLp 1 fun (i, v) ↦
    Real.log (normAbs (v.map Subtype.val id) ((x.toMul.val i : Kˣ) : K))
  map_zero' := by
    ext ⟨i, v⟩
    simp [PiLp.zero_apply]
  map_add' x y := by
    ext ⟨i, v⟩
    simp [PiLp.add_apply, Real.log_mul (normAbs_pos _ (x.toMul.val i : Kˣ).ne_zero).ne'
      (normAbs_pos _ (y.toMul.val i : Kˣ).ne_zero).ne']

/-- Evaluate the local logarithmic vector at a coordinate and a place. -/
private theorem localLogMap_apply
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)}
    (x : Γ) (i : Fin n) (v : S ⊕ InfinitePlace K) :
    localLogMap S Γ (Additive.ofMul x) (i, v) =
      Real.log (normAbs (v.map Subtype.val id) ((x.val i : Kˣ) : K)) :=
  (rfl)

/-- Summing a function of the degree-normalized logarithms over the places used by an
`S`-unit is equivalent to summing it over all places, provided it vanishes at zero. -/
private theorem sum_comp_log_normAbs_unit
    (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ v : S ⊕ InfinitePlace K, f (Real.log (normAbs (v.map Subtype.val id) (x : Kˣ))) =
      ∑ᶠ v : Place K, f (Real.log (normalizedAbsValue v (x : Kˣ)) / Module.finrank ℚ K) := by
  have hS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      HeightOneSpectrum.adicAbv K v ((x : Kˣ) : K) = 1 := by
    rw [HeightOneSpectrum.adicAbv_def, Set.unit_valuation_eq_one _ _ x hv]
    simp
  have hlog (v : Place K) :
      Real.log (normAbs v (x : Kˣ)) =
        Real.log (normalizedAbsValue v (x : Kˣ)) / Module.finrank ℚ K := by
    rw [normAbs_apply, Real.log_rpow (normalizedAbsValue_pos v (x : Kˣ).ne_zero),
      one_div_mul_eq_div]
  simp only [hlog]
  rw [finsum_comp_log_normalizedAbsValue_eq_sum S (f := fun t ↦ f (t / Module.finrank ℚ K))
    (by simpa using hf) hS, Fintype.sum_sum_type]
  simp only [Sum.map_inl, Sum.map_inr, id_eq, normalizedAbsValue_inl, normalizedAbsValue_inr,
    Real.log_pow]
  rw [S.sum_coe_sort (fun v ↦ f (Real.log (HeightOneSpectrum.adicAbv K v (x : Kˣ)) /
    Module.finrank ℚ K))]

/-- The `ℓ¹` norm of the degree-normalized logarithmic vector is twice the scalar-sum
height. -/
private theorem norm_localLogMap
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (x : Γ) :
    ‖localLogMap S Γ (Additive.ofMul x)‖ =
      2 * scalarSumHeight (fun i ↦ ((x.val i : Kˣ) : K)) := by
  simp only [PiLp.norm_eq_of_L1, Fintype.sum_prod_type, localLogMap_apply, Real.norm_eq_abs]
  rw [scalarSumHeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_comp_log_normAbs_unit S (x.val i) abs abs_zero]
  simp_rw [abs_div, Nat.abs_cast]
  simp_rw [div_eq_mul_inv]
  rw [← finsum_mul, ← two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue,
    absLogHeight₁_eq_div, div_eq_mul_inv, mul_assoc]

/-- The local logarithmic vector divided by the positive affine height has `ℓ¹` norm
at most twice the number of coordinates. -/
private theorem norm_inv_height_smul_localLogMap_le
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (x : Γ)
    (hx : 0 < absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))) :
    ‖(absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K)))⁻¹ •
      localLogMap S Γ (Additive.ofMul x)‖ ≤ 2 * n := by
  rw [norm_smul_of_nonneg (inv_nonneg.2 hx.le), ← div_eq_inv_mul, div_le_iff₀ hx,
    norm_localLogMap, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (scalarSumHeight_le_mul_absoluteLogHeightAff _ fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
    zero_le_two

/-- A common scalar multiple of the local logarithms still sums to zero over the places. -/
private theorem sum_smul_localLogMap
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (x : Γ)
    (i : Fin n) (c : ℝ) :
    ∑ v, (c • localLogMap S Γ (Additive.ofMul x)) (i, v) = 0 := by
  have h := sum_comp_log_normAbs_unit S (x.val i) id rfl
  simp only [id_eq, div_eq_mul_inv] at h
  rw [← finsum_mul, finsum_log_normalizedAbsValue, zero_mul] at h
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, localLogMap_apply]
  rw [h, mul_zero]

/-- **Finite cover of logarithmic directions.** For a subgroup of rank at most `r` of
`n`-tuples of `S`-units and `q > 0`, there are at most `(1 + 2 q n) ^ r` real logarithmic
patterns. Each has sum zero over the places in every coordinate and total absolute sum at
most `2n`. For every group element of positive absolute affine logarithmic height `h`, one
pattern multiplied by `h` approximates its local logarithms with total absolute error at most
`2h / q`. The finite places outside `S` have zero logarithms and may be assigned zero entries. -/
theorem exists_finset_log_normAbs_cover
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {q : ℝ} (hq : 0 < q) :
    ∃ B : Finset (Fin n → (S ⊕ InfinitePlace K) → ℝ),
      (B.card : ℝ) ≤ (1 + 2 * q * n) ^ r ∧
        (∀ m ∈ B, (∀ i, ∑ v, m i v = 0) ∧ ∑ i, ∑ v, |m i v| ≤ 2 * n) ∧
        ∀ x : Γ,
          let h := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
          0 < h → ∃ m ∈ B,
            ∑ i, ∑ v, |Real.log (normAbs (v.map Subtype.val id) ((x.val i : Kˣ) : K)) -
              h * m i v| ≤ 2 * h / q := by
  classical
  let L := localLogMap S Γ
  let N := L.toIntLinearMap.range
  let V := Submodule.span ℝ (N : Set (PiLp 1 (fun _ : Fin n × (S ⊕ InfinitePlace K) ↦ ℝ)))
  have hV : Module.rank ℝ V ≤ r := by
    simpa [V, N] using (Cardinal.lift_le.2 (Submodule.rank_span_le_rank (K := ℝ) N)).trans
      ((lift_rank_range_le L.toIntLinearMap).trans (Cardinal.lift_le.2 hr))
  let logInSpan (x : Γ) : V := ⟨L (Additive.ofMul x), Submodule.subset_span ⟨_, rfl⟩⟩
  let h (x : Γ) := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
  let direction (x : Γ) := (h x)⁻¹ • logInSpan x
  let ε : ℝ≥0 := ⟨2 / q, by positivity⟩
  have hε : (ε : ℝ) = 2 / q := rfl
  have hA : direction '' {x : Γ | 0 < h x} ⊆ Metric.closedBall (0 : V) (2 * n) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_inv_height_smul_localLogMap_le S x hx
  obtain ⟨B, hBA, hB, hcard⟩ := exists_finset_isCover_of_subset_closedBall (r := 2 * n)
    (NNReal.coe_ne_zero.1 (hε.trans_ne (div_pos two_pos hq).ne'))
    (by simpa only [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast] using hA)
  let coords (v : V) (i : Fin n) (w : S ⊕ InfinitePlace K) := v.val (i, w)
  refine ⟨B.image coords, ?_, ?_, ?_⟩
  · have hscale : (1 + 2 * ((2 * n : ℝ≥0) : ℝ) / ε : ℝ) = 1 + 2 * q * n := by
      rw [hε, NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast]
      field_simp
    rw [hscale] at hcard
    exact (Nat.cast_le.2 Finset.card_image_le).trans <|
      hcard.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
        (Module.finrank_le_of_rank_le hV))
  · intro m hm
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨x, hx, rfl⟩ := hBA hv
    exact ⟨fun i ↦ sum_smul_localLogMap S x i _, by
      simpa only [coords, direction, Submodule.coe_smul, logInSpan, PiLp.norm_eq_of_L1,
        Fintype.sum_prod_type, Real.norm_eq_abs]
        using norm_inv_height_smul_localLogMap_le S x hx⟩
  · refine fun x hx ↦ ?_
    obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.1
      (hB.subset_iUnion_closedBall (Set.mem_image_of_mem direction hx))
    refine ⟨coords v, Finset.mem_image_of_mem coords hv, ?_⟩
    have hsub : h x • (direction x - v) = logInSpan x - h x • v := by
      rw [smul_sub, smul_inv_smul₀ hx.ne']
    have hd' : ‖logInSpan x - h x • v‖ ≤ 2 * h x / q :=
      calc _ = h x * dist (direction x) v := by
            rw [← hsub, dist_eq_norm]
            exact norm_smul_of_nonneg hx.le _
        _ ≤ h x * ε := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hd) hx.le
        _ = _ := by rw [hε]; ring
    simpa only [coords, ← Submodule.norm_coe, Submodule.coe_sub, Submodule.coe_smul,
      PiLp.norm_eq_of_L1, Fintype.sum_prod_type, Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply,
      logInSpan, L, localLogMap_apply, smul_eq_mul] using hd'

end TauCeti.NumberField.SUnit

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.NumberTheory.NumberField.SUnits.ScalarHeightNorm

import Mathlib.Basic.Rel.Cover
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Basic.Rel.Separated
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import TauCeti.NumberTheory.NumberField.SUnits.FinitelyGenerated

/-!
# Packing groups of `S`-unit tuples of finite rank by the scalar height

Let `Γ` be a group of tuples of `S`-units of a number field, of rank at most `r`, and measure a
tuple `x` by its scalar-sum height `h_s(x) = ∑ i, h(x i)`. The distance `h_s(x / y)` between two
tuples vanishes exactly when `x / y` is torsion. This file proves the packing bound for it:
a finite subset of `Γ` in which `h_s ≤ C` and whose distinct points satisfy `h_s(x / y) ≥ δ > 0`
has at most `(1 + 2 C / δ) ^ r` elements. Consequently the tuples of `Γ` with `h_s ≤ C` lie within
`h_s`-distance less than `δ` of at most `(1 + 2 C / δ) ^ r` of them.

The scalar-sum height is a seminorm of the logarithmic images of the coordinates
(`TauCeti.NumberField.SUnit.scalarSumHeightSeminorm_logEmbedding`), so this is the volumetric
packing bound `Seminorm.card_le_of_rank_le` in the real span of the logarithmic image of `Γ`.
Torsion has zero logarithms, and the bound does not depend on its size or on the field.

With `C = 4 n² log n` and `δ = 1 / (2 q)` for `n`-tuples and `q ≥ 1`, the tuples of absolute
affine logarithmic height at most `4 n log n` lie within scalar-sum distance less than `1 / (2 q)`
of at most `(16 n³ q) ^ r` centres in `Γ`. This is the small-height regime in counting the
solutions of unit equations in groups of finite rank, where the centres translate the equation
to one with solutions of small height.

The same scalar-height bounds hold for algebraic tuples in a group of tuples of units of any field
of characteristic zero, of rank at most `r`: each finite test family descends to tuples of
`S`-units of one number field. The ambient group may have infinitely many generators, and only the
tuples in the set under consideration need to be algebraic. Centres come from a maximal separated
subset, and torsion does not enlarge the bound, since two tuples with torsion quotient cannot be
separated at positive distance.

For positive affine height, the degree-normalized local logarithms `log (normAbs v (x i))`
divided by the absolute affine logarithmic height lie in the ball of radius `2n` in the real span
of the logarithmic image.
For `q > 0`, `TauCeti.exists_finset_isCover_of_subset_closedBall` selects at most
`(1 + 2 q n) ^ r` centres from these directions with total absolute error at most `2 / q`.
At `q = 4n` with `n > 0`, this gives error `h / (2n)` before dividing by the height `h`.
This is twice the error printed in (9.6) of Evertse, Schlickewei and Schmidt at that value of `q`.
The product formula bounds each of the positive and negative error sums by `h / q`.

## Main results

* `TauCeti.NumberField.SUnit.card_le_of_scalarSumHeight_le`: the packing bound.
* `TauCeti.NumberField.SUnit.exists_finset_scalarSumHeight_div_lt`: at most `(1 + 2 C / δ) ^ r`
  centres in `Γ` for the tuples of `Γ` with `h_s ≤ C`.
* `TauCeti.NumberField.SUnit.exists_finset_scalarSumHeight_div_lt_of_absoluteLogHeightAff_le`:
  at most `(16 n³ q) ^ r` centres for the tuples of affine height at most `4 n log n`.
* `TauCeti.NumberField.SUnit.exists_finset_cover_log_normAbs_div_absoluteLogHeightAff`:
  a finite cover of the height-normalized logarithms over all places.
* `TauCeti.encard_le_floor_of_scalarSumHeight_le`: the packing bound for separated sets of
  algebraic tuples in a group of tuples of units of rank at most `r`.
* `TauCeti.exists_finset_scalarSumHeight_div_lt`: at most `(1 + 2 C / δ) ^ r` centres drawn from
  a set of algebraic tuples of such a group with `h_s ≤ C`.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), §§6–8,
  equations (9.2)–(9.6), and Lemma 11.2.
-/

public section

open Height IsDedekindDomain NumberField

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
variable {κ : Type*} [Fintype κ]

/-- The coordinatewise `S`-logarithmic embedding of a group of tuples of `S`-units. -/
private noncomputable def tupleLogEmbedding
    (Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
    Additive Γ →+ (κ → logSpace S) :=
  AddMonoidHom.pi fun k ↦ (logEmbedding S).comp ((Pi.evalMonoidHom _ k).comp Γ.subtype).toAdditive

omit [Fintype κ] in
/-- The coordinates of the logarithmic image are the logarithms of the coordinates. -/
private theorem tupleLogEmbedding_ofMul
    (Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) (x : Γ) :
    tupleLogEmbedding S Γ (Additive.ofMul x) = fun k ↦ logEmbedding S (Additive.ofMul (x.val k)) :=
  (rfl)

/-- The scalar-sum height seminorm of the logarithmic image is the scalar-sum height. -/
private theorem scalarSumHeightSeminorm_tupleLogEmbedding
    (Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) (x : Γ) :
    scalarSumHeightSeminorm S (tupleLogEmbedding S Γ (Additive.ofMul x)) =
      scalarSumHeight (fun k ↦ ((x.val k : Kˣ) : K)) := by
  rw [tupleLogEmbedding_ofMul, scalarSumHeightSeminorm_logEmbedding]

/-- The scalar-sum height seminorm of the logarithmic image of a difference is the scalar-sum
height of the quotient. -/
private theorem scalarSumHeightSeminorm_tupleLogEmbedding_sub
    (Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) (x y : Γ) :
    scalarSumHeightSeminorm S
        (tupleLogEmbedding S Γ (Additive.ofMul x) - tupleLogEmbedding S Γ (Additive.ofMul y)) =
      scalarSumHeight (fun k ↦ (((x.val / y.val) k : Kˣ) : K)) := by
  rw [← map_sub, ← ofMul_div, scalarSumHeightSeminorm_tupleLogEmbedding, Subgroup.coe_div]

/-- **Packing by the scalar height.** In a group `Γ` of tuples of `S`-units of rank at most `r`,
a finite set of tuples of scalar-sum height at most `C ≥ 0`, any two distinct of which have
quotient of scalar-sum height at least `δ > 0`, has at most `(1 + 2 C / δ) ^ r` elements. -/
theorem card_le_of_scalarSumHeight_le
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r)
    {s : Finset (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (hsΓ : ∀ x ∈ s, x ∈ Γ)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsC : ∀ x ∈ s, scalarSumHeight (fun k ↦ ((x k : Kˣ) : K)) ≤ C)
    (hsδ : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ scalarSumHeight (fun k ↦ (((x / y) k : Kˣ) : K))) :
    (s.card : ℝ) ≤ (1 + 2 * C / δ) ^ r := by
  classical
  let t : Finset (Additive Γ) := (s.subtype (· ∈ Γ)).map Additive.ofMul.toEmbedding
  have ht : t.card = s.card := by
    rw [Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem hsΓ]
  have hmem {x : Additive Γ} (hx : x ∈ t) : x.toMul.val ∈ s := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_subtype.1 hy
  rw [← ht]
  refine Seminorm.card_le_of_rank_le (scalarSumHeightSeminorm S) (tupleLogEmbedding S Γ) hr hC hδ
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
  · rw [← ofMul_toMul x, scalarSumHeightSeminorm_tupleLogEmbedding]
    exact hsC _ (hmem hx)
  · rw [← ofMul_toMul x, ← ofMul_toMul y, scalarSumHeightSeminorm_tupleLogEmbedding_sub]
    refine hsδ _ (hmem hx) _ (hmem hy) fun h ↦ hxy ?_
    exact Additive.toMul.injective (Subtype.ext h)

/-- **Centres for the tuples of bounded scalar height.** In a group `Γ` of tuples of `S`-units of
rank at most `r`, for `C ≥ 0` and `δ > 0`, there are at most `(1 + 2 C / δ) ^ r` tuples `b ∈ Γ`
of scalar-sum height at most `C` such that every `x ∈ Γ` of scalar-sum height at most `C` has
`h_s(x / b) < δ` for one of them. -/
theorem exists_finset_scalarSumHeight_div_lt
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ B : Finset (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K),
      (∀ b ∈ B, b ∈ Γ ∧ scalarSumHeight (fun k ↦ ((b k : Kˣ) : K)) ≤ C) ∧
      (B.card : ℝ) ≤ (1 + 2 * C / δ) ^ r ∧
      ∀ x ∈ Γ, scalarSumHeight (fun k ↦ ((x k : Kˣ) : K)) ≤ C →
        ∃ b ∈ B, scalarSumHeight (fun k ↦ (((x / b) k : Kˣ) : K)) < δ := by
  let A : Set (Additive Γ) :=
    {x | scalarSumHeight (fun k ↦ ((x.toMul.val k : Kˣ) : K)) ≤ C}
  obtain ⟨B, hBA, hB, hcover⟩ := Seminorm.exists_finset_card_le_of_rank_le
    (scalarSumHeightSeminorm S) (tupleLogEmbedding S Γ) hr (A := A) hC hδ fun x hx ↦ by
      rw [← ofMul_toMul x, scalarSumHeightSeminorm_tupleLogEmbedding]
      exact hx
  let e : Additive Γ ↪ (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
    Additive.toMul.toEmbedding.trans (Function.Embedding.subtype _)
  have he (b : Additive Γ) : e b = b.toMul.val := rfl
  refine ⟨B.map e, fun b hb ↦ ?_, by rwa [Finset.card_map], fun x hxΓ hx ↦ ?_⟩
  · obtain ⟨b, hbB, rfl⟩ := Finset.mem_map.1 hb
    rw [he]
    exact ⟨b.toMul.property, hBA hbB⟩
  · obtain ⟨b, hb, hxb⟩ := hcover (Additive.ofMul ⟨x, hxΓ⟩) hx
    refine ⟨e b, Finset.mem_map_of_mem e hb, ?_⟩
    rwa [← ofMul_toMul b, scalarSumHeightSeminorm_tupleLogEmbedding_sub, ← he] at hxb

/-- **Centres for the tuples of small affine height.** Let `Γ` be a group of `n`-tuples of
`S`-units of rank at most `r`, with `n ≥ 1`, and let `q ≥ 1`. There are at most `(16 n³ q) ^ r`
tuples `b ∈ Γ` such that every `x ∈ Γ` of absolute affine logarithmic height at most `4 n log n`
has `h_s(x / b) < 1 / (2 q)` for one of them. -/
theorem exists_finset_scalarSumHeight_div_lt_of_absoluteLogHeightAff_le {n : ℕ} (hn : 1 ≤ n)
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {q : ℝ} (hq : 1 ≤ q) :
    ∃ B : Finset (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K), (∀ b ∈ B, b ∈ Γ) ∧
      (B.card : ℝ) ≤ (16 * n ^ 3 * q) ^ r ∧
      ∀ x ∈ Γ, absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) ≤ 4 * n * Real.log n →
        ∃ b ∈ B, scalarSumHeight (fun i ↦ (((x / b) i : Kˣ) : K)) < 1 / (2 * q) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨B, hBΓ, hB, hcover⟩ := exists_finset_scalarSumHeight_div_lt S hr
    (C := 4 * n ^ 2 * Real.log n) (δ := 1 / (2 * q)) (by positivity) (by positivity)
  refine ⟨B, fun b hb ↦ (hBΓ b hb).1, hB.trans (pow_le_pow_left₀ (by positivity) ?_ r),
    fun x hxΓ hx ↦ hcover x hxΓ ?_⟩
  · -- `1 + 16 n² q log n ≤ 16 n³ q`, from `log n ≤ n - 1` and `1 ≤ 16 n² q`.
    have h1 : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 ≤ 16 * (n : ℝ) ^ 2 * q := by nlinarith
    have h3 : 16 * (n : ℝ) ^ 2 * q * Real.log n ≤ 16 * n ^ 2 * q * (n - 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 1 + 2 * (4 * (n : ℝ) ^ 2 * Real.log n) / (1 / (2 * q)) =
        1 + 16 * n ^ 2 * q * Real.log n := by
      field_simp
      ring
    rw [h4]
    nlinarith
  · calc scalarSumHeight (fun i ↦ ((x i : Kˣ) : K))
        ≤ n * absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) := by
          simpa using scalarSumHeight_le_mul_absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K))
            (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
      _ ≤ n * (4 * n * Real.log n) := by gcongr
      _ = 4 * n ^ 2 * Real.log n := by ring

section LogarithmicCover

open GlobalNumberFields Module WithLp
open scoped NNReal

omit [Fintype κ] in
/-- The degree-normalized logarithms of the tuple as an ℓ¹ vector. -/
private noncomputable def localLogMap
    (Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
    Additive Γ →+ PiLp 1 (fun _ : κ × ↥(S.disjSum (Finset.univ : Finset (InfinitePlace K))) ↦ ℝ) :=
  (WithLp.linearEquiv 1 ℝ _).symm.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.pi fun p ↦
    ((Pi.evalAddMonoidHom _ p.2).comp (localLogEmbedding S)).comp
      ((Pi.evalMonoidHom _ p.1).comp Γ.subtype).toAdditive)

omit [Fintype κ] in
private theorem localLogMap_apply
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)}
    (x : Γ) (i : κ) (v : ↥(S.disjSum (Finset.univ : Finset (InfinitePlace K)))) :
    localLogMap S Γ (Additive.ofMul x) (i, v) =
      Real.log (normAbs v ((x.val i : Kˣ) : K)) := by
  simp only [localLogMap, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, WithLp.coe_symm_linearEquiv, PiLp.toLp_apply, AddMonoidHom.pi_apply,
    Pi.evalAddMonoidHom_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul, MonoidHom.comp_apply,
    Pi.evalMonoidHom_apply, Subgroup.subtype_apply, localLogEmbedding_apply]

/-- The ℓ¹ norm of a vector on the selected places is the sum over all places of the
absolute values of its zero extension. -/
private theorem norm_eq_sum_abs_of_eq
    (z : PiLp 1 (fun _ : κ × ↥(S.disjSum (Finset.univ : Finset (InfinitePlace K))) ↦ ℝ))
    (f : κ → Place K → ℝ) (hf : ∀ i v, v ∉ S → f i (.inl v) = 0)
    (hz : ∀ i v, z (i, v) = f i v) :
    ‖z‖ = ∑ i, ∑ᶠ v, |f i v| := by
  classical
  simp only [PiLp.norm_eq_of_L1, Fintype.sum_prod_type, Real.norm_eq_abs, hz]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finsum_eq_sum_sum_infinitePlace S _ (fun v hv ↦ by simp [hf i v hv]),
    Finset.sum_coe_sort _ (fun v : Place K ↦ |f i v|), Finset.sum_disjSum, Fintype.sum_sum_type]
  simp only [Sum.map_inl, Sum.map_inr, id]
  rw [S.sum_coe_sort (fun v ↦ |f i (.inl v)|)]

/-- Degree-normalized logarithms of an `S`-unit vanish at finite places outside `S`. -/
private theorem log_normAbs_inl_eq_zero_of_notMem
    (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    Real.log (normAbs (.inl v) ((x : Kˣ) : K)) = 0 := by
  rw [log_normAbs_eq_div, normalizedAbsValue_inl_eq_one_of_notMem S x hv, Real.log_one, zero_div]

/-- The degree-normalized tuple logarithms have norm twice the scalar-sum height. -/
private theorem norm_localLogMap
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (x : Γ) :
    ‖localLogMap S Γ (Additive.ofMul x)‖ =
      2 * scalarSumHeight (fun i ↦ ((x.val i : Kˣ) : K)) := by
  rw [norm_eq_sum_abs_of_eq S _ (fun i v ↦ Real.log (normAbs v ((x.val i : Kˣ) : K)))
    (fun i _ hv ↦ log_normAbs_inl_eq_zero_of_notMem S (x.val i) hv) (localLogMap_apply S x),
    scalarSumHeight_def, Finset.mul_sum]
  simp_rw [two_mul_absLogHeight₁_eq_finsum_abs_log_normAbs]

open Classical in
/-- The ℓ¹ norm of a height-normalized logarithmic direction is at most twice the
number of coordinates. -/
private theorem norm_inv_height_smul_localLogMap_le
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (x : Γ)
    (hx : 0 < absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))) :
    ‖(absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K)))⁻¹ •
      localLogMap S Γ (Additive.ofMul x)‖ ≤ 2 * Fintype.card κ := by
  rw [norm_inv_smul_le_iff hx, norm_localLogMap, mul_comm _ (2 * _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (scalarSumHeight_le_mul_absoluteLogHeightAff _ fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
    zero_le_two

open Classical in
/-- The height-normalized logarithmic vectors in the real span have a finite cover by
vectors of the same form, using the volumetric bound. -/
private theorem exists_finset_logDirection_centers
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {q : ℝ} (hq : 0 < q) :
    let h (x : Γ) := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
    ∃ B : Finset Γ, (B.card : ℝ) ≤ (1 + 2 * q * Fintype.card κ) ^ r ∧
      (∀ y ∈ B, 0 < h y) ∧
      ∀ x : Γ, 0 < h x → ∃ y ∈ B,
        ‖(h x)⁻¹ • localLogMap S Γ (Additive.ofMul x) -
          (h y)⁻¹ • localLogMap S Γ (Additive.ofMul y)‖ ≤ 2 / q := by
  classical
  dsimp only
  let h (x : Γ) := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
  let L := localLogMap S Γ
  let V := Submodule.span ℝ (Set.range L)
  let direction (x : Γ) : V :=
    (h x)⁻¹ • ⟨L (Additive.ofMul x), Submodule.subset_span (Set.mem_range_self _)⟩
  have hdir (x : Γ) : (direction x : _) = (h x)⁻¹ • L (Additive.ofMul x) := by
    dsimp only [direction]
    rw [Submodule.coe_smul, Submodule.coe_mk]
  let ε : ℝ≥0 := ⟨2 / q, by positivity⟩
  have hε : (ε : ℝ) = 2 / q := rfl
  have hA : direction '' {x : Γ | 0 < h x} ⊆ Metric.closedBall (0 : V) (2 * Fintype.card κ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← Submodule.norm_coe, hdir]
    exact norm_inv_height_smul_localLogMap_le S x hx
  obtain ⟨B, hBA, hB, hcard⟩ := exists_finset_isCover_of_subset_closedBall
    (r := 2 * Fintype.card κ) (ε := ε)
    (NNReal.coe_ne_zero.1 (hε.trans_ne (div_pos two_pos hq).ne'))
    (by simpa only [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast] using hA)
  obtain ⟨C, hC, hInj, hImage⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn _ B (fun _ hv ↦ hBA hv)
  have hscale : (1 + 2 * ((2 * Fintype.card κ : ℝ≥0) : ℝ) / ε : ℝ) =
      1 + 2 * q * Fintype.card κ := by
    rw [hε, NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast]
    field_simp
  rw [hscale] at hcard
  have hbase : (1 : ℝ) ≤ 1 + 2 * q * Fintype.card κ := le_add_of_nonneg_right (by positivity)
  have hrank : Module.rank ℝ V ≤ r := by
    have hrange := L.toIntLinearMap.lift_rank_span_range_le (K := ℝ)
    simp only [Cardinal.lift_id, LinearMap.coe_range, AddMonoidHom.coe_toIntLinearMap] at hrange
    exact hrange.trans hr
  have hCardEq : C.card = B.card := (Finset.card_image_of_injOn hInj).symm.trans (congrArg _ hImage)
  refine ⟨C, (Nat.cast_le.2 hCardEq.le).trans
    (hcard.trans (pow_le_pow_right₀ hbase (finrank_le_of_rank_le hrank))), fun _ hy ↦ hC hy, ?_⟩
  intro x hx
  obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.1
    (hB.subset_iUnion_closedBall (Set.mem_image_of_mem direction hx))
  rw [← hImage] at hv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
  have hdist := Metric.mem_closedBall.1 hd
  rw [dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub, hdir, hdir, hε] at hdist
  exact ⟨y, hy, hdist⟩

/-- **Finite cover of logarithmic directions.** For a group of S-unit tuples with finite
coordinate type of cardinality `n`, rank at most `r` and `q > 0`, there are at most
`(1 + 2 q n) ^ r` patterns supported on S and the infinite places. Each coordinate sums
to zero over all places, the total absolute sum is at most `2n`, and the positive parts of
the local coordinate maxima sum to one. For each tuple `x` with positive absolute affine
logarithmic height `h`, the degree-normalized logarithms `log (normAbs v (x i))` divided by
`h` are within `2 / q` in ℓ¹ of a pattern. Equivalently, the degree-normalized logarithms
have total absolute error at most `2h / q` from the pattern multiplied by `h`. -/
theorem exists_finset_cover_log_normAbs_div_absoluteLogHeightAff
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {q : ℝ} (hq : 0 < q) :
    ∃ B : Finset (κ → Place K → ℝ),
      (B.card : ℝ) ≤ (1 + 2 * q * Fintype.card κ) ^ r ∧
      (∀ m ∈ B, (∀ i v, v ∉ S → m i (.inl v) = 0) ∧ (∀ i, ∑ᶠ v, m i v = 0) ∧
        (∑ i, ∑ᶠ v, |m i v|) ≤ 2 * Fintype.card κ ∧
        (∑ᶠ v, max 0 (⨆ i, m i v)) = 1) ∧
      ∀ x : Γ,
        let h := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
        0 < h → ∃ m ∈ B, (∑ i, ∑ᶠ v,
          |Real.log (normAbs v ((x.val i : Kˣ) : K)) / h - m i v|) ≤ 2 / q := by
  classical
  let h (x : Γ) := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
  let pattern (x : Γ) (i : κ) (v : Place K) :=
    Real.log (normAbs v ((x.val i : Kˣ) : K)) / h x
  have hzero (x : Γ) (i : κ) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      pattern x i (.inl v) = 0 := by
    simp only [pattern, log_normAbs_inl_eq_zero_of_notMem S (x.val i) hv, zero_div]
  obtain ⟨B, hcard, hpos, hcover⟩ := exists_finset_logDirection_centers S hr hq
  refine ⟨B.image pattern, (Nat.cast_le.2 Finset.card_image_le).trans hcard, ?_, ?_⟩
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
    refine ⟨hzero x, fun i ↦ ?_, ?_,
      finsum_max_log_normAbs_div_absoluteLogHeightAff_eq_one _ (hpos x hx)⟩
    · simp_rw [pattern, div_eq_mul_inv, ← finsum_mul, finsum_log_normAbs, zero_mul]
    · have hn := norm_inv_height_smul_localLogMap_le S x (hpos x hx)
      rw [norm_eq_sum_abs_of_eq S _ (pattern x) (hzero x)] at hn
      · exact hn
      · intro i v
        simp only [PiLp.smul_apply, smul_eq_mul, localLogMap_apply, pattern, h, div_eq_inv_mul]
  · intro x
    dsimp only
    intro hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    refine ⟨pattern y, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [norm_eq_sum_abs_of_eq S _ (pattern x - pattern y)
      (fun i v hv ↦ by simp [hzero x i v hv, hzero y i v hv])] at hxy
    · exact hxy
    · intro i v
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, localLogMap_apply, Pi.sub_apply,
        pattern, h, div_eq_inv_mul]

end LogarithmicCover

end TauCeti.NumberField.SUnit

namespace TauCeti

variable {ι F : Type*} [Fintype ι] [Field F] [CharZero F]

/-- A separated set of algebraic tuples of scalar-sum height at most `C` in a group of rank at
most `r` has at most `(1 + 2 C / δ) ^ r` elements, where `δ > 0` bounds the height of every
quotient of distinct tuples from below. -/
theorem encard_le_floor_of_scalarSumHeight_le {Γ : Subgroup (ι → Fˣ)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {s : Set (ι → Fˣ)} (hsΓ : s ⊆ Γ)
    (hsalg : ∀ x ∈ s, ∀ i, IsAlgebraic ℚ (x i : F)) {C δ : ℝ} (hδ : 0 < δ)
    (hsC : ∀ x ∈ s, scalarSumHeight (fun i ↦ (x i : F)) ≤ C)
    (hsδ : s.Pairwise fun x y ↦ δ ≤ scalarSumHeight (fun i ↦ ((x / y) i : F))) :
    s.encard ≤ ⌊(1 + 2 * C / δ) ^ r⌋₊ := by
  classical
  let k := ⌊(1 + 2 * C / δ) ^ r⌋₊
  by_contra! h
  have hk : ((k + 1 : ℕ) : ℕ∞) ≤ s.encard := by
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top k)]
    exact h
  obtain ⟨x, hxs, hxi⟩ := (Set.le_encard_iff_exists_fin_injective s _).mp hk
  have hC : 0 ≤ C := (scalarSumHeight_nonneg _).trans (hsC _ (hxs 0))
  -- Descend the finite test family without increasing the rank.
  obtain ⟨E, hE, S, Δ, x', _, _, hΔr, hΔ, hx', _⟩ :=
    Γ.exists_numberField_subgroup_pi_unit_rank_le (z := (Empty.elim : Empty → ι → Fˣ))
      (fun j ↦ hsΓ (hxs j)) (fun j ↦ hsalg _ (hxs j)) (fun j ↦ j.elim)
  have hx'i : Function.Injective x' := by
    intro a b hab
    apply hxi
    funext i
    apply Units.ext
    rw [← hx' a i, ← hx' b i, hab]
  have hcard := NumberField.SUnit.card_le_of_scalarSumHeight_le S (hΔr.trans hr)
    (s := Finset.univ.image x') (fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hΔ]
      exact Subgroup.subset_closure (Set.mem_range_self j)) hC hδ (by
      rintro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [← scalarSumHeight_comp (algebraMap E F)]
      simpa only [Function.comp_def, hx'] using hsC _ (hxs j)) (by
      rintro y hy z hz hyz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
      rw [← scalarSumHeight_comp (algebraMap E F)]
      simpa only [Function.comp_def, Pi.div_apply, Subgroup.coe_div, Units.val_div_eq_div_val,
        map_div₀, hx'] using hsδ (hxs a) (hxs b) (hxi.ne fun hab ↦ hyz (congrArg x' hab)))
  rw [Finset.card_image_of_injective _ hx'i, Finset.card_univ, Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self k) (Nat.le_floor hcard)

/-- A set of algebraic tuples of scalar-sum height at most `C` in a group of rank at most `r`
admits a set of at most `(1 + 2 C / δ) ^ r` centres drawn from it. Every tuple of the original
set has quotient height strictly less than `δ` from one of these centres. -/
theorem exists_finset_scalarSumHeight_div_lt {Γ : Subgroup (ι → Fˣ)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {s : Set (ι → Fˣ)} (hsΓ : s ⊆ Γ)
    (hsalg : ∀ x ∈ s, ∀ i, IsAlgebraic ℚ (x i : F)) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsC : ∀ x ∈ s, scalarSumHeight (fun i ↦ (x i : F)) ≤ C) :
    ∃ B : Finset (ι → Fˣ), (B : Set (ι → Fˣ)) ⊆ s ∧ (B.card : ℝ) ≤ (1 + 2 * C / δ) ^ r ∧
      ∀ x ∈ s, ∃ b ∈ B, scalarSumHeight (fun i ↦ ((x / b) i : F)) < δ := by
  let R : SetRel (ι → Fˣ) (ι → Fˣ) := {p | scalarSumHeight (fun i ↦ ((p.1 / p.2) i : F)) < δ}
  have hdiag (a : ι → Fˣ) : (fun i ↦ ((a / a) i : F)) = 1 := funext fun i ↦ by simp
  have : R.IsRefl := ⟨fun a ↦ by
    simpa only [R, Set.mem_ofPred_eq, hdiag, scalarSumHeight_one] using hδ⟩
  have : R.IsSymm := ⟨fun a b hab ↦ by
    have heq : (fun i ↦ ((b / a) i : F)) = (fun i ↦ ((a / b) i : F))⁻¹ := by
      funext i
      simp
    simpa only [R, Set.mem_ofPred_eq, heq, scalarSumHeight_inv] using hab⟩
  obtain ⟨B, -, hB⟩ := SetRel.IsSeparated.empty.exists_le_maximal (R := R) (Set.empty_subset s)
  have hcard := encard_le_floor_of_scalarSumHeight_le hr (hB.1.1.trans hsΓ)
    (fun x hx ↦ hsalg x (hB.1.1 hx)) hδ (fun x hx ↦ hsC x (hB.1.1 hx))
    (fun x hx y hy hxy ↦ le_of_not_gt (hB.1.2 hx hy hxy))
  have hfin := Set.finite_of_encard_le_coe hcard
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hcard
  refine ⟨hfin.toFinset, by simpa using hB.1.1, (Nat.le_floor_iff (by positivity)).mp hcard, ?_⟩
  intro x hx
  obtain ⟨b, hb, hxb⟩ := SetRel.IsCover.of_maximal_isSeparated hB hx
  exact ⟨b, hfin.mem_toFinset.mpr hb, hxb⟩

end TauCeti

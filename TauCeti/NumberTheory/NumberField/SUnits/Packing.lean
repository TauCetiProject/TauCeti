/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.NumberTheory.NumberField.SUnits.ScalarHeightNorm
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.InformationTheory.Coding.ParityExtension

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

For positive affine height, the local logarithms divided by the absolute affine logarithmic
height lie in the ball of radius `2n` in the real span of the logarithmic image.
For `q > 0`, `TauCeti.exists_finset_isCover_of_subset_closedBall` selects at most
`(1 + 2 q n) ^ r` centers from these directions with total absolute error at most `2 / q`.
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

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), Corollary 8.2,
  equations (9.2)–(9.6), and §11.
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
        ≤ n * absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) :=
          scalarSumHeight_le_mul_absoluteLogHeightAff _
            fun i ↦ Algebra.IsAlgebraic.isAlgebraic _
      _ ≤ n * (4 * n * Real.log n) := by gcongr
      _ = 4 * n ^ 2 * Real.log n := by ring

section LogarithmicCover

open GlobalNumberFields Module WithLp NumberField.Units.dirichletUnitTheorem
open scoped NNReal

/-- Reindex the logarithmic coordinates after restoring the distinguished infinite place. -/
private noncomputable def logPlaceEquiv :
    Option ({w : InfinitePlace K // w ≠ w₀} ⊕ S) ≃ S ⊕ InfinitePlace K := by
  classical
  refine ⟨(fun
    | none => .inr w₀
    | some (.inl w) => .inr w.val
    | some (.inr v) => .inl v), (fun
    | .inl v => some (.inr v)
    | .inr w => if hw : w = w₀ then none else some (.inl ⟨w, hw⟩)), ?_, ?_⟩
  · rintro (_ | (w | v))
    · simp
    · simp [w.property]
    · rfl
  · rintro (v | w)
    · rfl
    · by_cases hw : w = w₀ <;> simp [hw]

open Classical in
omit [Fintype κ] in
/-- Restore the missing logarithmic coordinate and divide by the field degree. -/
private noncomputable def localLogMap
    (Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
    Additive Γ →+ PiLp 1 (fun _ : κ × Option ({w : InfinitePlace K // w ≠ w₀} ⊕ S) ↦ ℝ) :=
  ((WithLp.linearEquiv 1 ℝ _).symm.toLinearMap.toAddMonoidHom.comp
    (AddMonoidHom.pi fun p ↦
      (Module.finrank ℚ K : ℝ)⁻¹ •
        (((LinearMap.proj p.2).comp parityExtend).toAddMonoidHom.comp
          (Pi.evalAddMonoidHom _ p.1)))).comp (tupleLogEmbedding S Γ)

omit [Fintype κ] in
/-- The restored coordinates are the degree-normalized logarithms at the selected places. -/
private theorem localLogMap_apply
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)}
    (x : Γ) (i : κ) (v : Option ({w : InfinitePlace K // w ≠ w₀} ⊕ S)) :
    localLogMap S Γ (Additive.ofMul x) (i, v) =
      Real.log (normAbs ((logPlaceEquiv S v).map Subtype.val id) ((x.val i : Kˣ) : K)) := by
  classical
  change (Module.finrank ℚ K : ℝ)⁻¹ * parityExtend (logEmbedding S (Additive.ofMul (x.val i))) v = _
  rw [log_normAbs_eq_div, div_eq_inv_mul]
  congr 1
  rcases v with _ | (w | v)
  · rw [parityExtend_none, sum_logEmbedding]
    simp [logPlaceEquiv, Real.log_pow]
  · simp [logPlaceEquiv, parityExtend_some, Real.log_pow]
  · simp [logPlaceEquiv, parityExtend_some, FinitePlace.mk_apply, FinitePlace.norm_embedding]

open Classical in
/-- Compute the ℓ¹ norm as an iterated sum in the restored logarithmic coordinates. -/
private theorem norm_eq_sum_logCoordinates
    (z : PiLp 1 (fun _ : κ × Option ({w : InfinitePlace K // w ≠ w₀} ⊕ S) ↦ ℝ)) :
    ‖z‖ = ∑ i, ∑ v, |z (i, v)| := by
  simp only [PiLp.norm_eq_of_L1, Fintype.sum_prod_type, Real.norm_eq_abs]

open Classical in
/-- The restored degree-normalized tuple logarithms have norm twice the scalar-sum height. -/
private theorem norm_localLogMap
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (x : Γ) :
    ‖localLogMap S Γ (Additive.ofMul x)‖ =
      2 * scalarSumHeight (fun i ↦ ((x.val i : Kˣ) : K)) := by
  classical
  rw [norm_eq_sum_logCoordinates, ← scalarSumHeightSeminorm_logEmbedding S x.val,
    scalarSumHeightSeminorm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [absLogHeight₁Seminorm_apply]
  change (∑ v, |(Module.finrank ℚ K : ℝ)⁻¹ *
    parityExtend (logEmbedding S (Additive.ofMul (x.val i))) v|) = _
  simp only [abs_mul, abs_inv, Nat.abs_cast, ← Finset.mul_sum, Fintype.sum_option,
    parityExtend_none, parityExtend_some, abs_neg]
  ring

open Classical in
/-- Restrict a sum supported on the selected places to the restored coordinates. -/
private theorem finsum_eq_sum_logPlaces (f : Place K → ℝ)
    (hf : ∀ v ∉ S, f (.inl v) = 0) :
    ∑ᶠ v, f v = ∑ v, f ((logPlaceEquiv S v).map Subtype.val id) := by
  classical
  rw [(logPlaceEquiv S).sum_comp (fun v ↦ f (v.map Subtype.val id)),
    finsum_eq_sum_of_support_subset (s := S.disjSum Finset.univ),
    Fintype.sum_sum_type, Finset.sum_disjSum]
  · simp only [Sum.map_inl, Sum.map_inr, id_eq]
    rw [S.sum_coe_sort (fun v ↦ f (.inl v))]
  · rintro (v | w) hv
    · contrapose hv
      simpa using hf v (by simpa using hv)
    · simp

/-- Local logarithms of an S-unit vanish at finite places outside S. -/
private theorem log_normAbs_unit_eq_zero
    (x : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    Real.log (normAbs (.inl v) ((x : Kˣ) : K)) = 0 := by
  rw [log_normAbs_eq_div, normalizedAbsValue_inl_eq_one_of_notMem S x hv, Real.log_one, zero_div]

/-- Each positive-height normalized logarithmic direction has local maxima summing to one. -/
private theorem finsum_max_log_normAbs_div_eq_one {ι : Type*} [Finite ι] (x : ι → K)
    (hx : 0 < logHeightAff x / Module.finrank ℚ K) :
    ∑ᶠ v : Place K, max 0
      (⨆ i, Real.log (normAbs v (x i)) / (logHeightAff x / Module.finrank ℚ K)) = 1 := by
  have hheight : logHeightAff x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, max 0 (⨆ i, Real.log (normAbs v (x i))) := by
    have hx : (fun o : Option ι ↦ o.elim 1 x) ≠ 0 := fun h ↦
      one_ne_zero (congrFun h none)
    rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff_def,
      mulHeight_eq_finprod_iSup_normalizedAbsValue hx,
      Real.log_finprod (fun v ↦ zero_lt_one.trans_le (one_le_iSup_option_elim
        (normalizedAbsValue v) x))]
    simp only [div_eq_inv_mul, mul_finsum]
    refine congrArg finsum (funext fun v ↦ ?_)
    simp only [iSup_option_elim_eq_max, log_normAbs_eq_div]
    have hd : 0 ≤ (Module.finrank ℚ K : ℝ)⁻¹ := by positivity
    simp only [div_eq_inv_mul, ← Real.mul_iSup_of_nonneg hd]
    rw [← mul_zero ((Module.finrank ℚ K : ℝ)⁻¹), ← mul_max_of_nonneg _ _ hd]
    congr 1
    rcases isEmpty_or_nonempty ι with h | h
    · simp
    rw [max_comm (⨆ i, normalizedAbsValue v (x i)),
      ← Real.posLog_eq_log_max_one (Real.iSup_nonneg fun i ↦ normalizedAbsValue_nonneg v (x i)),
      Finite.map_iSup_of_monotoneOn Real.monotoneOn_posLog
        (fun i ↦ Set.mem_Ici.2 ((by norm_num : (-1 : ℝ) ≤ 0).trans
          (normalizedAbsValue_nonneg v (x i))))]
    exact (Finite.map_iSup_of_monotoneOn (g := max (0 : ℝ))
      (f := fun i : ι ↦ Real.log (normalizedAbsValue v (x i)))
      ((monotone_const.max monotone_id).monotoneOn (s := Set.univ)) (fun _ ↦ Set.mem_univ _)).symm
  simp only [div_eq_inv_mul (b := logHeightAff x / Module.finrank ℚ K),
    ← Real.mul_iSup_of_nonneg (inv_nonneg.2 hx.le)]
  have hmax (v : Place K) :
      max 0 ((logHeightAff x / Module.finrank ℚ K)⁻¹ * ⨆ i, Real.log (normAbs v (x i))) =
        (logHeightAff x / Module.finrank ℚ K)⁻¹ * max 0 (⨆ i, Real.log (normAbs v (x i))) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hx.le), mul_zero]
  simp_rw [hmax, ← mul_finsum, ← hheight, inv_mul_cancel₀ hx.ne']

open Classical in
/-- The ℓ¹ norm of a height-normalized logarithmic direction is at most twice the
number of coordinates. -/
private theorem norm_inv_height_smul_localLogMap_le
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} (x : Γ)
    (hx : 0 < logHeightAff (fun i ↦ ((x.val i : Kˣ) : K)) / Module.finrank ℚ K) :
    ‖(logHeightAff (fun i ↦ ((x.val i : Kˣ) : K)) / Module.finrank ℚ K)⁻¹ •
      localLogMap S Γ (Additive.ofMul x)‖ ≤ 2 * Fintype.card κ := by
  rw [norm_inv_smul_le_iff hx, norm_localLogMap, scalarSumHeight_eq_div, mul_comm _ (2 * _),
    mul_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset κ))
    (fun i _ ↦ logHeight₁_le_logHeightAff (fun j ↦ ((x.val j : Kˣ) : K)) i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum zero_le_two) (Nat.cast_nonneg _)

open Classical in
/-- The height-normalized logarithmic vectors in the real span have a finite cover by
vectors of the same form, using the volumetric bound. -/
private theorem exists_finset_logDirection_centres
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {q : ℝ} (hq : 0 < q) :
    let h (x : Γ) := logHeightAff (fun i ↦ ((x.val i : Kˣ) : K)) / Module.finrank ℚ K
    ∃ B : Finset Γ, (B.card : ℝ) ≤ (1 + 2 * q * Fintype.card κ) ^ r ∧
      (∀ y ∈ B, 0 < h y) ∧
      ∀ x : Γ, 0 < h x → ∃ y ∈ B,
        ‖(h x)⁻¹ • localLogMap S Γ (Additive.ofMul x) -
          (h y)⁻¹ • localLogMap S Γ (Additive.ofMul y)‖ ≤ 2 / q := by
  classical
  dsimp only
  let h (x : Γ) := logHeightAff (fun i ↦ ((x.val i : Kˣ) : K)) / Module.finrank ℚ K
  let L := localLogMap S Γ
  let V := Submodule.span ℝ L.toIntLinearMap.range.carrier
  let direction (x : Γ) : V :=
    (h x)⁻¹ • ⟨L (Additive.ofMul x), Submodule.subset_span ⟨_, rfl⟩⟩
  have hdir (x : Γ) : (direction x : _) = (h x)⁻¹ • L (Additive.ofMul x) := by
    dsimp only [direction]
    rw [Submodule.coe_smul, Submodule.coe_mk]
  let ε : ℝ≥0 := ⟨2 / q, by positivity⟩
  have hA : direction '' {x : Γ | 0 < h x} ⊆ Metric.closedBall (0 : V) (2 * Fintype.card κ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← Submodule.norm_coe, hdir]
    exact norm_inv_height_smul_localLogMap_le S x hx
  obtain ⟨B, hBA, hB, hcard⟩ := exists_finset_isCover_of_subset_closedBall
    (r := 2 * Fintype.card κ) (ε := ε) (NNReal.coe_ne_zero.1 (div_pos two_pos hq).ne')
    (by simpa only [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast] using hA)
  have hcentres (v : B) : ∃ y : Γ, 0 < h y ∧ direction y = (v : V) := hBA v.property
  choose centre hpos hcentre using hcentres
  refine ⟨B.attach.image centre, ?_, ?_, ?_⟩
  · have hscale : (1 + 2 * ((2 * Fintype.card κ : ℝ≥0) : ℝ) / ε : ℝ) =
        1 + 2 * q * Fintype.card κ := by
      change (1 + 2 * ((2 * Fintype.card κ : ℝ≥0) : ℝ) / (2 / q) : ℝ) = _
      rw [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast]
      field_simp
    rw [hscale] at hcard
    have hbase : (1 : ℝ) ≤ 1 + 2 * q * Fintype.card κ := le_add_of_nonneg_right (by positivity)
    exact (Nat.cast_le.2 (Finset.card_image_le.trans_eq B.card_attach)).trans <|
      hcard.trans (pow_le_pow_right₀ hbase (finrank_le_of_rank_le (L.rank_span_range_le hr)))
  · rintro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hy
    exact hpos v
  · intro x hx
    obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.1
      (hB.subset_iUnion_closedBall (Set.mem_image_of_mem direction hx))
    let b : B := ⟨v, hv⟩
    refine ⟨centre b, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    have hdist : dist (direction x) (b : V) ≤ (ε : ℝ) := Metric.mem_closedBall.1 hd
    rw [← hcentre b, dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub, hdir, hdir] at hdist
    exact hdist

/-- **Finite cover of logarithmic directions.** For a group of S-unit tuples with finite
coordinate type of cardinality `n`, rank at most `r` and `q > 0`, there are at most
`(1 + 2 q n) ^ r` patterns supported on S and the infinite places. Each coordinate sums
to zero over all places, the total absolute sum is at most `2n`, and the nonnegative
local maxima sum to one. The local logarithms of every positive-height group element,
divided by its absolute affine logarithmic height `h`, are within `2 / q` in ℓ¹ of one
of these patterns. Equivalently the unscaled logarithms have error at most `2h / q`
from the pattern multiplied by `h`. -/
theorem exists_finset_cover_log_normAbs_div_absoluteLogHeightAff
    {Γ : Subgroup (κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {q : ℝ} (hq : 0 < q) :
    ∃ B : Finset (κ → Place K → ℝ),
      (B.card : ℝ) ≤ (1 + 2 * q * Fintype.card κ) ^ r ∧
      (∀ m ∈ B, (∀ i v, v ∉ S → m i (.inl v) = 0) ∧ (∀ i, ∑ᶠ v, m i v = 0) ∧
        (∑ i, ∑ᶠ v, |m i v|) ≤ 2 * Fintype.card κ ∧
        (∑ᶠ v, max 0 (⨆ i, m i v)) = 1) ∧
      ∀ x : Γ,
        let h := logHeightAff (fun i ↦ ((x.val i : Kˣ) : K)) / Module.finrank ℚ K
        0 < h → ∃ m ∈ B, (∑ i, ∑ᶠ v,
          |Real.log (normAbs v ((x.val i : Kˣ) : K)) / h - m i v|) ≤ 2 / q := by
  classical
  let h (x : Γ) := logHeightAff (fun i ↦ ((x.val i : Kˣ) : K)) / Module.finrank ℚ K
  let pattern (x : Γ) (i : κ) (v : Place K) :=
    Real.log (normAbs v ((x.val i : Kˣ) : K)) / h x
  have hzero (x : Γ) (i : κ) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      pattern x i (.inl v) = 0 := by
    simp only [pattern, log_normAbs_unit_eq_zero S (x.val i) hv, zero_div]
  obtain ⟨B, hcard, hpos, hcover⟩ := exists_finset_logDirection_centres S hr hq
  refine ⟨B.image pattern, (Nat.cast_le.2 Finset.card_image_le).trans hcard, ?_, ?_⟩
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
    refine ⟨hzero x, fun i ↦ ?_, ?_, finsum_max_log_normAbs_div_eq_one _ (hpos x hx)⟩
    · simp_rw [pattern, div_eq_mul_inv, ← finsum_mul, finsum_log_normAbs, zero_mul]
    · have hn := norm_inv_height_smul_localLogMap_le S x (hpos x hx)
      rw [norm_eq_sum_logCoordinates] at hn
      simp only [PiLp.smul_apply, smul_eq_mul, localLogMap_apply, ← div_eq_inv_mul] at hn
      refine le_trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_) hn
      exact finsum_eq_sum_logPlaces S (fun v ↦ |pattern x i v|)
        (fun v hv ↦ by simp [hzero x i v hv])
  · intro x
    dsimp only
    intro hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    refine ⟨pattern y, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [norm_eq_sum_logCoordinates] at hxy
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, localLogMap_apply,
      ← div_eq_inv_mul] at hxy
    refine le_trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_) hxy
    exact finsum_eq_sum_logPlaces S (fun v ↦ |pattern x i v - pattern y i v|)
      (fun v hv ↦ by simp [hzero x i v hv, hzero y i v hv])

end LogarithmicCover

end TauCeti.NumberField.SUnit

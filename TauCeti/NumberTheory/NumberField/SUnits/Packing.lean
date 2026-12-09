/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.NumberTheory.NumberField.SUnits.ScalarHeightNorm

import Mathlib.Basic.Rel.Cover
import TauCeti.Basic.Rel.Separated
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

For `n ≥ 1` and `q ≥ 1`, take `C = 4 n² log n` and `δ = 1 / (2 q)`. The `n`-tuples of absolute
affine logarithmic height at most `4 n log n` lie within scalar-sum distance less than `1 / (2 q)`
of at most `(16 n³ q) ^ r` centres in `Γ`. This is the small-height regime in counting the
solutions of unit equations in groups of finite rank, where the centres translate the equation
to one with solutions of small height.

The same bounds hold for algebraic tuples in a group of tuples of units of any field of
characteristic zero, of rank at most `r`: each finite test family descends to tuples of `S`-units
of one number field. The ambient group may have infinitely many generators, and only the tuples in
the set under consideration need to be algebraic. Centres come from a maximal separated subset,
and torsion does not enlarge the bound, since two tuples with torsion quotient cannot be separated
at positive distance.

## Main results

* `TauCeti.NumberField.SUnit.card_le_of_scalarSumHeight_le`: the packing bound.
* `TauCeti.NumberField.SUnit.exists_finset_scalarSumHeight_div_lt`: at most `(1 + 2 C / δ) ^ r`
  centres in `Γ` for the tuples of `Γ` with `h_s ≤ C`.
* `TauCeti.encard_le_floor_of_scalarSumHeight_le`: the packing bound for separated sets of
  algebraic tuples in a group of tuples of units of rank at most `r`.
* `TauCeti.exists_finset_scalarSumHeight_div_lt`: at most `(1 + 2 C / δ) ^ r` centres drawn from
  a set of algebraic tuples of such a group with `h_s ≤ C`.
* `TauCeti.exists_finset_scalarSumHeight_div_lt_of_absoluteLogHeightAff_le`:
  for `n ≥ 1` and `q ≥ 1`, at most `(16 n³ q) ^ r` centres for the tuples of affine height
  at most `4 n log n`.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), §§6–8 and §11, Lemma 11.2.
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

/-- **Centres for the tuples of small affine height.** Let `Γ` be a group of `n`-tuples of
units in an algebraic extension of `ℚ`, of rank at most `r`, with `n ≥ 1`, and let `q ≥ 1`.
There are at most `(16 n³ q) ^ r` tuples `b ∈ Γ` such that every `x ∈ Γ` of absolute affine
logarithmic height at most `4 n log n` has `h_s(x / b) < 1 / (2 q)` for one of them. -/
theorem exists_finset_scalarSumHeight_div_lt_of_absoluteLogHeightAff_le
    [Algebra.IsAlgebraic ℚ F] {n : ℕ} (hn : 1 ≤ n)
    {Γ : Subgroup (Fin n → Fˣ)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {q : ℝ} (hq : 1 ≤ q) :
    ∃ B : Finset (Fin n → Fˣ), (∀ b ∈ B, b ∈ Γ) ∧
      (B.card : ℝ) ≤ (16 * n ^ 3 * q) ^ r ∧
      ∀ x ∈ Γ, absoluteLogHeightAff (fun i ↦ (x i : F)) ≤ 4 * n * Real.log n →
        ∃ b ∈ B, scalarSumHeight (fun i ↦ ((x / b) i : F)) < 1 / (2 * q) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let A : Set (Fin n → Fˣ) :=
    {x ∈ Γ | absoluteLogHeightAff (fun i ↦ (x i : F)) ≤ 4 * n * Real.log n}
  have hheight (x : Fin n → Fˣ) (hx : x ∈ A) :
      scalarSumHeight (fun i ↦ (x i : F)) ≤ 4 * n ^ 2 * Real.log n := by
    calc
      _ ≤ n * absoluteLogHeightAff (fun i ↦ (x i : F)) :=
        scalarSumHeight_le_mul_absoluteLogHeightAff _ fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
      _ ≤ n * (4 * n * Real.log n) := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _)
      _ = 4 * n ^ 2 * Real.log n := by ring
  obtain ⟨B, hBA, hB, hcover⟩ := exists_finset_scalarSumHeight_div_lt hr
    (fun _ hx ↦ hx.1 : A ⊆ Γ) (fun _ _ _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
    (C := 4 * n ^ 2 * Real.log n) (δ := 1 / (2 * q)) (by positivity) (by positivity) hheight
  refine ⟨B, fun b hb ↦ (hBA hb).1, hB.trans (pow_le_pow_left₀ (by positivity) ?_ r),
    fun x hxΓ hx ↦ hcover x ⟨hxΓ, hx⟩⟩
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

end TauCeti

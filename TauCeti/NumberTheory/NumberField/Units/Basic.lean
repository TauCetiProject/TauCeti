/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Order.Filter.TendstoCofinite
import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Ring.Semireal
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Units of a number field

Basic facts about the units of the ring of integers of a number field `K`, beyond Mathlib's
`Mathlib.NumberTheory.NumberField.Units.Basic`.

The norm of a unit is `±1`, so the constant coefficient of its minimal polynomial over `ℤ` is
`±1`. The units of `ℤ` are `±1`, so a unit of `𝓞 K` whose image in `K` is rational is a root of
unity: its absolute value is the same at every infinite place, and the product formula forces
that value to be `1`. Read the other way, a non-torsion unit lies outside the base field `ℚ`,
which is what field-generation and primitive-element arguments about units need, for instance
to see that a non-torsion unit of a field of prime degree generates the field.

The torsion results below need no finiteness: they assume only that `K` is a field, together
with semireality, a real place, or torsion order `2`. A semireal field (one in which `-1` is not
a sum of squares, such as a field with a real infinite place, or `ℝ(X)`, which has none) has no
roots of unity other than `±1`: it carries a compatible linear order
(`IsSemireal.exists_linearOrder`), and in a linearly ordered ring a root of unity is `1` or `-1`
according to its sign (Mathlib's `IsOfFinOrder.eq_one` and `IsOfFinOrder.eq_neg_one`). So the
torsion subgroup of `(𝓞 K)ˣ` is `μ₂ = {1, -1}` and the torsion order is `2`. This generalises
Mathlib's `NumberField.Units.torsionOrder_eq_two_of_odd_finrank`, which obtains a real place from
odd degree, in particular to the real quadratic fields.

## Main results

* `TauCeti.NumberField.Units.val_unitsMap_algebraMap_ringOfIntegers_subfield`: the image in
  `(𝓞 K)ˣ` of an integral unit of a subfield `F` has the same value in `K`.
* `TauCeti.NumberField.Units.val_map_algebraMap_ringOfIntegers_subfield`: the image in `Kˣ` of
  an integral unit of a subfield `F` has the same value in `K`.
* `TauCeti.NumberField.Units.coeff_zero_minpoly_eq_one_or_neg_one`: the constant coefficient
  of the minimal polynomial of a unit is `±1`.
* `TauCeti.NumberField.Units.mem_torsion_of_mem_bot`: a unit whose image in `K` lies in the
  base field `ℚ` is torsion.
* `Units.prod_norm_embedding_eq_one`: the absolute values of the conjugates of a unit have
  product `|N(u)| = 1`.
* `Units.abs_norm_smul`, `Units.abs_norm_val_smul`: multiplying by a unit does not change the
  absolute value of the norm.
* `NumberField.InfinitePlace.exists_torsion_mul_embedding_eq_abs`: a torsion sign makes a
  unit's real embedding equal its absolute value at a real place.
* `IsOfFinOrder.pow_torsionOrder_eq_one`: every root of unity `ζ` of `K` satisfies
  `ζ ^ torsionOrder K = 1`.
* `TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isSemireal`: in a semireal field,
  every torsion unit is `1` or `-1`.
* `TauCeti.NumberField.Units.torsion_eq_rootsOfUnity_two_of_isSemireal`: in a semireal field,
  the torsion subgroup is `μ₂`.
* `TauCeti.NumberField.Units.torsionOrder_eq_two_of_isSemireal`,
  `TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal`: in a semireal field, in particular
  in a field with a real place, the torsion order is `2`.
* `TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two`: with torsion
  order `2`, every torsion unit is `1` or `-1`.
* `TauCeti.NumberField.norm_apply_pow_mult_eq_abs_norm`: over a field with one infinite place,
  `|ι x|` raised to the multiplicity of that place is `|N(x)|`, for a complex embedding `ι`.
* `TauCeti.NumberField.norm_apply_eq_one_of_isUnit`,
  `TauCeti.NumberField.two_le_sq_norm_apply`: over a field with one infinite place, a complex
  embedding sends units to the unit circle and nonzero non-units on or outside the circle of
  radius `√2`.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K]

/-- At a real place, multiply a unit by a torsion unit so that its real embedding is its
(positive) absolute value. -/
theorem exists_torsion_mul_embedding_eq_abs (w : InfinitePlace K) (hw : w.IsReal)
    (v : (𝓞 K)ˣ) :
    ∃ ε : torsion K,
      embedding_of_isReal hw ((ε.val * v : (𝓞 K)ˣ) : K) = w v := by
  let φ := embedding_of_isReal hw
  have hv : |φ (v : K)| = w v := by
    simpa [Real.norm_eq_abs] using (norm_embedding_of_isReal hw (v : K))
  by_cases h : 0 ≤ φ (v : K)
  · refine ⟨1, ?_⟩
    simpa [φ, abs_of_nonneg h] using hv
  · refine ⟨⟨-1, neg_one_mem_torsion⟩, ?_⟩
    have hneg : φ (v : K) < 0 := lt_of_not_ge h
    simpa [φ, abs_of_neg hneg] using hv

end NumberField.InfinitePlace

namespace Units

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute values of the conjugates of a unit `u` have product `|N(u)| = 1`. -/
@[simp]
theorem prod_norm_embedding_eq_one (u : (𝓞 K)ˣ) : ∏ σ : K →+* ℂ, ‖σ u‖ = 1 := by
  simp [NumberField.prod_norm_embedding_eq_abs_norm, ← Rat.cast_abs, NumberField.Units.norm]

/-- Multiplying by a unit `u` of `𝓞 K` does not change the absolute value of the norm, since
`|N(u)| = 1`. -/
@[simp]
theorem abs_norm_smul (u : (𝓞 K)ˣ) (x : K) :
    |Algebra.norm ℚ (u • x)| = |Algebra.norm ℚ x| := by
  rw [Units.smul_def, Algebra.smul_def, map_mul, abs_mul, NumberField.Units.norm, one_mul]

/-- `Units.abs_norm_smul` for the action of a unit `u` of `𝓞 K` on `Kˣ`, with the norm cast
to `ℝ`. -/
theorem abs_norm_val_smul (u : (𝓞 K)ˣ) (x : Kˣ) :
    |(Algebra.norm ℚ ((u • x : Kˣ) : K) : ℝ)| = |(Algebra.norm ℚ (x : K) : ℝ)| := by
  rw [Units.val_smul]
  exact_mod_cast abs_norm_smul u (x : K)

end Units

namespace IsOfFinOrder

variable {K : Type*} [Field K]

/-- **The torsion order kills every root of unity of the field.** A root of unity of `K` is an
algebraic integer, hence a torsion unit of `𝓞 K`, so its `torsionOrder K`-th power is `1`. So
`torsionOrder K` kills all roots of unity of `K`, not only the torsion units of `𝓞 K`. -/
theorem pow_torsionOrder_eq_one {x : K} (hx : IsOfFinOrder x) :
    x ^ torsionOrder K = 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx.isIntegral⟩, RingOfIntegers.map_mk _ _⟩
  have hy : IsOfFinOrder y :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).isOfFinOrder_iff
      (f := (algebraMap (𝓞 K) K : 𝓞 K →* K)) |>.mp hx
  simpa using congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) <|
    NumberField.Units.pow_torsionOrder_eq_one K
      (ζ := hy.unit) ((CommGroup.mem_torsion _).mpr (Units.isOfFinOrder_val.mp hy))

end IsOfFinOrder

namespace TauCeti.NumberField.Units

section Coe

variable {K : Type*} [Field K]

/-- The image in `(𝓞 K)ˣ` of an integral unit of a subfield `F` has the same value in `K`. -/
theorem val_unitsMap_algebraMap_ringOfIntegers_subfield (F : Subfield K) (u : (𝓞 F)ˣ) :
    (((Units.map (algebraMap (𝓞 F) (𝓞 K)).toMonoidHom u : (𝓞 K)ˣ) : 𝓞 K) : K) =
      (((u : 𝓞 F) : F) : K) := by
  simp [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
    IsScalarTower.algebraMap_apply (𝓞 F) F K, Subfield.algebraMap_ofSubfield]

/-- The image in `Kˣ` of an integral unit of a subfield `F` has the same value in `K`. -/
theorem val_map_algebraMap_ringOfIntegers_subfield (F : Subfield K) (u : (𝓞 F)ˣ) :
    ((Units.map (algebraMap (𝓞 F) K).toMonoidHom u : Kˣ) : K) = (((u : 𝓞 F) : F) : K) := by
  rw [← val_unitsMap_algebraMap_ringOfIntegers_subfield]
  simp [← IsScalarTower.algebraMap_apply]

/-- The inclusion of the integral units of a subfield into those of the ambient field is
injective. -/
theorem unitsMap_algebraMap_ringOfIntegers_subfield_injective (F : Subfield K) :
    Function.Injective (Units.map (algebraMap (𝓞 F) (𝓞 K)).toMonoidHom) := by
  intro a b h
  apply NumberField.Units.coe_injective F
  apply Subtype.ext
  have h' := congrArg (fun x : (𝓞 K)ˣ ↦ (x : K)) h
  simpa only [val_unitsMap_algebraMap_ringOfIntegers_subfield] using h'

/-- The inclusion of the integral units of a subfield preserves negation. -/
theorem unitsMap_algebraMap_ringOfIntegers_subfield_neg (F : Subfield K) (u : (𝓞 F)ˣ) :
    Units.map (algebraMap (𝓞 F) (𝓞 K)).toMonoidHom (-u) =
      -Units.map (algebraMap (𝓞 F) (𝓞 K)).toMonoidHom u := by
  ext
  simp

/-- An integral unit of `K` whose value lies in the subfield `F` comes from an integral unit
of `F`. -/
theorem exists_unitsMap_algebraMap_ringOfIntegers_subfield_eq (F : Subfield K) (x : (𝓞 K)ˣ)
    (hx : (x : K) ∈ F) :
    ∃ η : (𝓞 F)ˣ, Units.map (algebraMap (𝓞 F) (𝓞 K)).toMonoidHom η = x := by
  let y : F := ⟨x, hx⟩
  have hy : IsIntegral ℤ y :=
    (isIntegral_algebraMap_iff (A := F) (B := K)).1 (RingOfIntegers.isIntegral_coe (x : 𝓞 K))
  let a : 𝓞 F := ⟨y, hy⟩
  have ha : algebraMap (𝓞 F) (𝓞 K) a = (x : 𝓞 K) := by
    apply NumberField.RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap]
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 F) F K]
    rfl -- `a` was constructed from the underlying value of `x`.
  exact (TauCeti.mem_range_iff_exists_units_map_eq (algebraMap (𝓞 F) (𝓞 K)) x).1 ⟨a, ha⟩

end Coe

section Torsion

variable {K : Type*} [Field K]

/-- In a semireal field, every torsion unit of the ring of integers is `1` or `-1`. -/
theorem torsion_eq_one_or_neg_one_of_isSemireal [IsSemireal K] (x : torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have hx : IsOfFinOrder (x : (𝓞 K)ˣ) := by
    simpa only [torsion, CommGroup.mem_torsion] using x.property
  have hxK : IsOfFinOrder (((x : (𝓞 K)ˣ) : 𝓞 K) : K) :=
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom _)).isOfFinOrder hx
  rcases le_total 0 (((x : (𝓞 K)ˣ) : 𝓞 K) : K) with h | h
  · exact .inl (Units.ext (RingOfIntegers.coe_injective (by simpa using hxK.eq_one h)))
  · exact .inr (Units.ext (RingOfIntegers.coe_injective (by simpa using hxK.eq_neg_one h)))

/-- In a semireal field, the torsion units of the ring of integers are the square roots of
unity. -/
theorem torsion_eq_rootsOfUnity_two_of_isSemireal [IsSemireal K] :
    torsion K = rootsOfUnity 2 (𝓞 K) := by
  ext x
  rw [mem_rootsOfUnity]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases torsion_eq_one_or_neg_one_of_isSemireal ⟨x, hx⟩ with h | h <;>
      rw [Subgroup.coe_mk] at h <;> simp [h]
  · rw [torsion, CommGroup.mem_torsion]
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hx⟩

/-- In a semireal field, the torsion order is `2`. -/
theorem torsionOrder_eq_two_of_isSemireal [IsSemireal K] : torsionOrder K = 2 := by
  have : IsSemireal (𝓞 K) := .of_ringHom (algebraMap (𝓞 K) K)
  rw [torsionOrder, torsion_eq_rootsOfUnity_two_of_isSemireal,
    card_rootsOfUnity_two_eq_two_iff.2 two_ne_zero]

/-- In a field with a real infinite place, the torsion order is `2`. -/
theorem torsionOrder_eq_two_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    torsionOrder K = 2 :=
  have : IsSemireal K := .of_ringHom (embedding_of_isReal hw)
  torsionOrder_eq_two_of_isSemireal

/-- In a field with torsion order `2`, every torsion unit is `1` or `-1`. -/
theorem torsion_eq_one_or_neg_one_of_torsionOrder_eq_two (h : torsionOrder K = 2)
    (x : torsion K) : (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  have hx : ((x : (𝓞 K)ˣ) : 𝓞 K) * ((x : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    rw [← Units.val_mul, ← sq, ← h, pow_torsionOrder_eq_one K x.property, Units.val_one]
  rcases mul_self_eq_one_iff.mp hx with hx | hx
  · exact .inl (Units.ext hx)
  · exact .inr (Units.ext hx)

/-- In a semireal field, an integral unit whose square is `1` or `-1` is itself `1` or `-1`. -/
theorem eq_one_or_neg_one_of_sq_eq_one_or_neg_one [IsSemireal K] (w : (𝓞 K)ˣ)
    (hw : w ^ 2 = 1 ∨ w ^ 2 = -1) : w = 1 ∨ w = -1 := by
  apply torsion_eq_one_or_neg_one_of_isSemireal ⟨w, ?_⟩
  rw [torsion, CommGroup.mem_torsion]
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, ?_⟩
  have h4 : w ^ 4 = (w ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4]
  rcases hw with h | h <;> rw [h]
  · simp
  · exact neg_one_sq

/-- A totally real number field is semireal. -/
theorem isSemireal_of_isTotallyReal (F : Type*) [Field F] [NumberField F] [IsTotallyReal F] :
    IsSemireal F := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact .of_ringHom (embedding_of_isReal (IsTotallyReal.isReal w))

end Torsion

variable {K : Type*} [Field K] [NumberField K]

/-- The coercion from units of the ring of integers to the number field has finite fibers. -/
instance : Filter.TendstoCofinite (fun u : (𝓞 K)ˣ ↦ (u : K)) :=
  Filter.tendstoCofinite_of_injective (Units.coe_injective K)

open scoped IntermediateField in
/-- The constant coefficient of the minimal polynomial of a unit is `±1`. -/
theorem coeff_zero_minpoly_eq_one_or_neg_one (v : (𝓞 K)ˣ) :
    (minpoly ℤ (v : 𝓞 K)).coeff 0 = 1 ∨ (minpoly ℤ (v : 𝓞 K)).coeff 0 = -1 := by
  have hint : IsIntegral ℚ ((v : 𝓞 K) : K) := IsIntegral.of_finite ℚ _
  -- The norm of `v` from `ℚ(v)` is `±` the constant coefficient, and its norm from `K` is a
  -- power of that; the latter is a unit of `ℤ`.
  have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (IntermediateField.adjoin.powerBasis hint)
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
    RingOfIntegers.minpoly_rat_coe, Polynomial.coeff_map, eq_intCast] at hpb
  have hadj := Algebra.norm_eq_norm_adjoin ℚ ((v : 𝓞 K) : K)
  rw [← Algebra.coe_norm_int, hpb] at hadj
  have hZ : Algebra.norm ℤ (v : 𝓞 K) =
      ((-1) ^ (IntermediateField.adjoin.powerBasis hint).dim * (minpoly ℤ (v : 𝓞 K)).coeff 0) ^
        Module.finrank ℚ⟮((v : 𝓞 K) : K)⟯ K := by
    exact_mod_cast hadj
  have hu : IsUnit (((-1) ^ (IntermediateField.adjoin.powerBasis hint).dim *
      (minpoly ℤ (v : 𝓞 K)).coeff 0) ^ Module.finrank ℚ⟮((v : 𝓞 K) : K)⟯ K) := by
    rw [← hZ]
    exact v.isUnit.map (Algebra.norm ℤ)
  rw [isUnit_pow_iff Module.finrank_pos.ne'] at hu
  exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)

/-- A unit whose image in `K` lies in the base field `ℚ` is torsion. -/
theorem mem_torsion_of_mem_bot {v : (𝓞 K)ˣ} (hv : (v : K) ∈ (⊥ : IntermediateField ℚ K)) :
    v ∈ torsion K := by
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hv
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact coe_ne_zero v (by rw [← hq, map_zero])
  have hval : ∀ w : InfinitePlace K, w v = ‖q‖ := fun w => by
    rw [← hq, eq_ratCast, InfinitePlace.map_ratCast]
  have hlog : (Module.finrank ℚ K : ℝ) * Real.log ‖q‖ = 0 := by
    have h := sum_mult_mul_log v
    simp_rw [hval] at h
    rwa [← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq] at h
  have h1 : ‖q‖ = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr hq0)
      ((mul_eq_zero.mp hlog).resolve_left (by exact_mod_cast Module.finrank_pos.ne'))
  exact (mem_torsion K).mpr fun w => by rw [hval, h1]

end TauCeti.NumberField.Units

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)

/-- Over a field with one infinite place, `|ι x|` raised to the multiplicity of the place is the
absolute value of the norm of `x`. -/
theorem norm_apply_pow_mult_eq_abs_norm (hK : Fintype.card (InfinitePlace K) = 1)
    (x : K) :
    ‖ι x‖ ^ (InfinitePlace.mk ι).mult = |(Algebra.norm ℚ x : ℝ)| := by
  have : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.mp hK.le
  have h := InfinitePlace.prod_eq_abs_norm x
  rw [Fintype.prod_subsingleton _ (InfinitePlace.mk ι), InfinitePlace.apply] at h
  rw [h, Rat.cast_abs]

/-- Over a field with one infinite place, every complex embedding sends units of `𝓞 K` to the
unit circle. -/
theorem norm_apply_eq_one_of_isUnit (hK : Fintype.card (InfinitePlace K) = 1) {u : 𝓞 K}
    (hu : IsUnit u) : ‖ι u‖ = 1 := by
  have h := norm_apply_pow_mult_eq_abs_norm ι hK u
  have hN : |(Algebra.norm ℚ (u : K) : ℝ)| = 1 := by
    have := _root_.NumberField.isUnit_iff_norm.mp hu
    rw [_root_.NumberField.RingOfIntegers.coe_norm] at this
    exact_mod_cast this
  rw [hN] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) InfinitePlace.mult_pos.ne').mp h

/-- Over a field with one infinite place, a nonzero non-unit `c` of `𝓞 K` has `|ι c|² ≥ 2`. -/
theorem two_le_sq_norm_apply (hK : Fintype.card (InfinitePlace K) = 1) {c : 𝓞 K} (hc : c ≠ 0)
    (hu : ¬IsUnit c) : 2 ≤ ‖ι c‖ ^ 2 := by
  -- `|N c|` is an integer other than `0` and `±1`
  have hN : (2 : ℝ) ≤ |(Algebra.norm ℚ (c : K) : ℝ)| := by
    have h0 : Algebra.norm ℤ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc
    have h1 : |Algebra.norm ℤ c| ≠ 1 := fun h ↦ hu <| _root_.NumberField.isUnit_iff_norm.mpr <| by
      rw [_root_.NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int]
      exact_mod_cast h
    have h2 : 2 ≤ |Algebra.norm ℤ c| := by
      have := abs_pos.mpr h0
      omega
    rw [← Algebra.coe_norm_int]
    exact_mod_cast h2
  rw [← norm_apply_pow_mult_eq_abs_norm ι hK c, InfinitePlace.mult] at hN
  split_ifs at hN
  · nlinarith
  · exact hN

end TauCeti.NumberField

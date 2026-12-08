/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Reduction of projective points modulo the maximal ideal of a valuation ring

Let `R` be a valuation ring with fraction field `K` and residue field `k`, and let `ι` be a finite
index type. Every point `P` of the projective space `ℙ(K^ι)` has a *primitive integral
representative*: a vector `y : ι → R` with a unit coordinate whose image in `K^ι` represents `P`.
To find one, divide a representative by a coordinate of largest valuation. Two such
representatives of the same point differ by a unit of `R`, so the residues of their coordinates
define the same point of `ℙ(k^ι)`. This is the reduction map `ℙ(K^ι) → ℙ(k^ι)`, which is
surjective.

For the projective line `ℙ¹(K) = ℙ(K²)`, with affine points `[x : 1]` and `∞ = [1 : 0]`, the
point at infinity reduces to `∞`, an integral affine point `[a : 1]` reduces to `[ā : 1]`, and an
affine point `[x : 1]` reduces to `∞` exactly when `x` is not integral. Reduction of points is
what compares the dynamics of a rational map with good reduction over `K` to that of its
reduction over `k`.

## Main definitions

* `Projectivization.reduction R`: the reduction map `ℙ(K^ι) → ℙ(k^ι)`.

## Main results

* `Projectivization.exists_isUnit_mk_algebraMap_comp_eq`: every point of `ℙ(K^ι)` has a primitive
  integral representative.
* `Projectivization.mk_algebraMap_comp_eq_mk_iff`: two primitive integral representatives define
  the same point exactly when they differ by a unit of `R`.
* `Projectivization.reduction_mk`: a point with primitive integral representative `y` reduces to
  the point defined by the residues of `y`.
* `Projectivization.reduction_surjective`: reduction is surjective.
* `Projectivization.reduction_mk_one_zero`, `Projectivization.reduction_mk_algebraMap_one` and
  `Projectivization.reduction_mk_one_eq_mk_one_zero_iff`: reduction on the projective line.

## References

* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics 241,
  Springer (2007), §2.3.
* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §6.
-/

public section

open IsLocalRing
open scoped LinearAlgebra.Projectivization

/-- A vector with a unit coordinate stays nonzero under an injective algebra map. -/
theorem IsUnit.algebraMap_comp_ne_zero {R K ι : Type*} [CommSemiring R] [Nontrivial R]
    [Semiring K] [Algebra R K] [FaithfulSMul R K] {y : ι → R} {i : ι} (hi : IsUnit (y i)) :
    algebraMap R K ∘ y ≠ 0 := fun h ↦
  hi.ne_zero (FaithfulSMul.algebraMap_injective R K (by simpa using congrFun h i))

/-- A vector over a local ring with a unit coordinate has nonzero residue. -/
theorem IsUnit.residue_comp_ne_zero {R ι : Type*} [CommRing R] [IsLocalRing R] {y : ι → R}
    {i : ι} (hi : IsUnit (y i)) : residue R ∘ y ≠ 0 := fun h ↦
  (residue_ne_zero_iff_isUnit (y i)).mpr hi (congrFun h i)

namespace Projectivization

variable {R K ι : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Primitive integral representatives.** Every point of `ℙ(K^ι)` is represented by the image of
a vector `y : ι → R` with a unit coordinate: divide any representative by a coordinate of largest
valuation. -/
theorem exists_isUnit_mk_algebraMap_comp_eq [Finite ι] (P : ℙ K (ι → K)) :
    ∃ (y : ι → R) (i : ι) (hi : IsUnit (y i)),
      mk K (algebraMap R K ∘ y) (hi.algebraMap_comp_ne_zero) = P := by
  induction P using Projectivization.ind with
  | h x hx =>
  set v := ValuationRing.valuation R K
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun l ↦ v (x l)
  have hxi : x i ≠ 0 := fun h ↦ hj <| (map_eq_zero v).mp <|
    le_antisymm (by simpa [h] using hi j) zero_le
  -- Each `x l / x i` has valuation at most one, so it is the image of an element of `R`.
  have hint (l : ι) : ∃ a : R, algebraMap R K a = x l / x i := by
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ (hi l) zero_le
  choose y hy using hint
  have hyx : algebraMap R K ∘ y = (x i)⁻¹ • x := by
    ext l
    simp [hy, div_eq_inv_mul]
  have hyi : y i = 1 := IsFractionRing.injective R K (by simp [hy, hxi])
  refine ⟨y, i, hyi ▸ isUnit_one, ?_⟩
  rw [mk_eq_mk_iff']
  exact ⟨(x i)⁻¹, hyx.symm⟩

/-- **Primitive integral representatives are unique up to a unit.** Two vectors over `R`, each
with a unit coordinate, define the same point of `ℙ(K^ι)` exactly when they differ by a unit
of `R`. -/
theorem mk_algebraMap_comp_eq_mk_iff {y y' : ι → R} {i i' : ι} (hi : IsUnit (y i))
    (hi' : IsUnit (y' i')) :
    mk K (algebraMap R K ∘ y) (hi.algebraMap_comp_ne_zero) =
        mk K (algebraMap R K ∘ y') (hi'.algebraMap_comp_ne_zero) ↔
      ∃ u : Rˣ, u • y' = y := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    -- If `a • y' = y` over `K` with `a = b` or `a⁻¹ = b` integral, then `b` is a unit of `R`.
    have key {z z' : ι → R} {j : ι} (b : R) (hz : IsUnit (z j))
        (hb : algebraMap R K ∘ z = algebraMap R K b • algebraMap R K ∘ z') :
        ∃ u : Rˣ, z = (u : R) • z' := by
      have hz' : z = b • z' := funext fun l ↦ IsFractionRing.injective R K (by
        simpa using congrFun hb l)
      have hbz : IsUnit (b * z' j) := by
        rw [hz'] at hz
        simpa using hz
      exact ⟨(isUnit_of_mul_isUnit_left hbz).unit, hz'⟩
    obtain ⟨b, hb⟩ | ⟨b, hb⟩ := ValuationRing.isInteger_or_isInteger R a
    · obtain ⟨u, hu⟩ := key b hi (by rw [hb, ha])
      exact ⟨u, hu.symm⟩
    · have ha0 : a ≠ 0 := by
        rintro rfl
        exact hi.algebraMap_comp_ne_zero (by rw [← ha, zero_smul])
      obtain ⟨u, hu⟩ := key b hi' (by rw [hb, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul])
      refine ⟨u⁻¹, ?_⟩
      rw [hu, ← Units.smul_def, inv_smul_smul]
  · rintro ⟨u, rfl⟩
    refine ⟨algebraMap R K u, funext fun l ↦ ?_⟩
    simp [Units.smul_def]

variable (R) in
/-- **Reduction of projective points.** The point of `ℙ(k^ι)`, for `k` the residue field of `R`,
defined by the residues of a primitive integral representative of `P : ℙ(K^ι)`. It does not
depend on the representative (`Projectivization.reduction_mk`). -/
noncomputable def reduction [Finite ι] (P : ℙ K (ι → K)) :
    ℙ (ResidueField R) (ι → ResidueField R) :=
  mk _ (residue R ∘ (exists_isUnit_mk_algebraMap_comp_eq (R := R) P).choose)
    (IsUnit.residue_comp_ne_zero
      (exists_isUnit_mk_algebraMap_comp_eq (R := R) P).choose_spec.choose_spec.choose)

/-- A point with a primitive integral representative `y` reduces to the point defined by the
residues of the coordinates of `y`. -/
theorem reduction_mk [Finite ι] {y : ι → R} {i : ι} (hi : IsUnit (y i)) :
    reduction R (mk K (algebraMap R K ∘ y) (hi.algebraMap_comp_ne_zero)) =
      mk _ (residue R ∘ y) hi.residue_comp_ne_zero := by
  obtain ⟨hj, hP⟩ := (exists_isUnit_mk_algebraMap_comp_eq (R := R)
    (mk K (algebraMap R K ∘ y) (hi.algebraMap_comp_ne_zero))).choose_spec.choose_spec
  obtain ⟨u, hu⟩ := (mk_algebraMap_comp_eq_mk_iff hj hi).mp hP
  rw [reduction, mk_eq_mk_iff]
  refine ⟨Units.map (residue R : R →* ResidueField R) u, funext fun l ↦ ?_⟩
  simp [← hu, Units.smul_def]

/-- Reduction of projective points is surjective. -/
theorem reduction_surjective [Finite ι] :
    Function.Surjective (reduction R : ℙ K (ι → K) → ℙ (ResidueField R) (ι → ResidueField R)) := by
  intro Q
  induction Q using Projectivization.ind with
  | h z hz =>
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  choose y hy using fun l ↦ residue_surjective (z l)
  have hyi : IsUnit (y i) := (residue_ne_zero_iff_isUnit _).mp (by simpa [hy] using hi)
  refine ⟨mk K (algebraMap R K ∘ y) (hyi.algebraMap_comp_ne_zero), ?_⟩
  rw [reduction_mk hyi]
  congr
  exact funext hy

/-! ### The projective line -/

/-- The point at infinity `[1 : 0]` reduces to the point at infinity. -/
@[simp]
theorem reduction_mk_one_zero :
    reduction R (mk K ![1, 0] (by simp)) = mk (ResidueField R) ![1, 0] (by simp) := by
  have hP : mk K ![1, 0] (by simp) = mk K (algebraMap R K ∘ ![1, 0])
      (IsUnit.algebraMap_comp_ne_zero (i := 0) (by simp)) := by
    congr 1
    ext l
    fin_cases l <;> simp
  rw [hP, reduction_mk (i := 0) (by simp)]
  congr 1
  ext l
  fin_cases l <;> simp

/-- An integral affine point `[a : 1]` reduces to `[ā : 1]`. -/
@[simp]
theorem reduction_mk_algebraMap_one (a : R) :
    reduction R (mk K ![algebraMap R K a, 1] (by simp)) =
      mk (ResidueField R) ![residue R a, 1] (by simp) := by
  have hP : mk K ![algebraMap R K a, 1] (by simp) = mk K (algebraMap R K ∘ ![a, 1])
      (IsUnit.algebraMap_comp_ne_zero (i := 1) (by simp)) := by
    congr 1
    ext l
    fin_cases l <;> simp
  rw [hP, reduction_mk (i := 1) (by simp)]
  congr 1
  ext l
  fin_cases l <;> simp

/-- An affine point `[x : 1]` reduces to the point at infinity exactly when `x` is not
integral. -/
theorem reduction_mk_one_eq_mk_one_zero_iff (x : K) :
    reduction R (mk K ![x, 1] (by simp)) = mk (ResidueField R) ![1, 0] (by simp) ↔
      ¬IsLocalization.IsInteger R x := by
  constructor
  · rintro h ⟨a, rfl⟩
    rw [reduction_mk_algebraMap_one, mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    simpa using congrFun hc 1
  · intro hx
    obtain ⟨b, hb⟩ := (ValuationRing.isInteger_or_isInteger R x).resolve_left hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx ⟨0, map_zero _⟩
    -- `b` is not a unit, since otherwise `x = b⁻¹` would be integral.
    have hb' : ¬IsUnit b := fun hbu ↦ hx ⟨(hbu.unit⁻¹ : Rˣ), by
      rw [← inv_inv x, ← hb, map_units_inv, hbu.unit_spec]⟩
    have h := reduction_mk (K := K) (y := ![1, b]) (i := 0) (by simp)
    have hP : mk K ![x, 1] (by simp) = mk K (algebraMap R K ∘ ![1, b]) (by
        exact IsUnit.algebraMap_comp_ne_zero (i := 0) (by simp)) := by
      rw [mk_eq_mk_iff']
      refine ⟨x, funext fun l ↦ ?_⟩
      fin_cases l <;> simp [hb, hx0]
    rw [hP, h, mk_eq_mk_iff']
    refine ⟨1, funext fun l ↦ ?_⟩
    fin_cases l <;> simp [(residue_eq_zero_iff b).mpr ((mem_maximalIdeal b).mpr hb')]

end Projectivization

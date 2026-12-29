/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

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

* `Projectivization.exists_mk_algebraMap_comp_eq`: over the fraction field `K` of any commutative
  ring `R`, every point of `ℙ(K^ι)` has an integral representative `y : ι → R`.
* `Projectivization.exists_isUnit_mk_algebraMap_comp_eq`: every point of `ℙ(K^ι)` has a primitive
  integral representative.
* `Projectivization.mk_algebraMap_comp_eq_mk_iff_of_span_range_eq_top`: two integral
  representatives whose coordinates generate the unit ideal define the same point exactly when
  they differ by a unit of `R`.
* `Projectivization.mk_algebraMap_comp_eq_mk_iff`: in particular, two primitive integral
  representatives define the same point exactly when they differ by a unit of `R`.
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

/-- A vector whose coordinates generate the unit ideal stays nonzero under an algebra map to a
nontrivial semiring, since its image generates the unit ideal there. -/
theorem TauCeti.algebraMap_comp_ne_zero_of_span_range_eq_top {R K ι : Type*} [CommSemiring R]
    [Semiring K] [Nontrivial K] [Algebra R K] {y : ι → R} (hy : Ideal.span (Set.range y) = ⊤) :
    algebraMap R K ∘ y ≠ 0 :=
  ne_zero_of_span_range_eq_top (by rw [Set.range_comp, ← Ideal.map_span, hy, Ideal.map_top])

/-- A vector with a unit coordinate stays nonzero under an injective algebra map. -/
theorem IsUnit.algebraMap_comp_ne_zero {R K ι : Type*} [CommSemiring R] [Nontrivial R]
    [Semiring K] [Algebra R K] [FaithfulSMul R K] {y : ι → R} {i : ι} (hi : IsUnit (y i)) :
    algebraMap R K ∘ y ≠ 0 :=
  have := (FaithfulSMul.algebraMap_injective R K).nontrivial
  TauCeti.algebraMap_comp_ne_zero_of_span_range_eq_top
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) hi)

/-- A vector over a local ring with a unit coordinate has nonzero residue. -/
theorem IsUnit.residue_comp_ne_zero {R ι : Type*} [CommRing R] [IsLocalRing R] {y : ι → R}
    {i : ι} (hi : IsUnit (y i)) : residue R ∘ y ≠ 0 := fun h ↦
  (residue_ne_zero_iff_isUnit (y i)).mpr hi (congrFun h i)

namespace Projectivization

/-- **Representatives generating the unit ideal are unique up to a unit.** Two vectors over `R`,
each with coordinates generating the unit ideal, define the same point of `ℙ(K^ι)` exactly when
they differ by a unit of `R`. -/
theorem mk_algebraMap_comp_eq_mk_iff_of_span_range_eq_top {R K ι : Type*} [CommSemiring R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {y y' : ι → R} (hy : Ideal.span (Set.range y) = ⊤)
    (hy' : Ideal.span (Set.range y') = ⊤) :
    mk K (algebraMap R K ∘ y) (TauCeti.algebraMap_comp_ne_zero_of_span_range_eq_top hy) =
        mk K (algebraMap R K ∘ y') (TauCeti.algebraMap_comp_ne_zero_of_span_range_eq_top hy') ↔
      ∃ u : Rˣ, u • y' = y := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    -- The `r ∈ R` with `a r ∈ R` form an ideal containing the coordinates of `y'`, hence `1`.
    have hle : Ideal.span (Set.range y') ≤
        (LinearMap.range (Algebra.linearMap R K)).comap (a • Algebra.linearMap R K) :=
      Ideal.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩
        exact ⟨y i, by simpa using (congrFun ha i).symm⟩
    obtain ⟨b, hb⟩ := hle (hy' ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span (Set.range y'))
    obtain rfl : algebraMap R K b = a := by simpa using hb
    have hyb : y = b • y' := funext fun i ↦ FaithfulSMul.algebraMap_injective R K (by
      simpa using (congrFun ha i).symm)
    -- `b` divides the coordinates of `y`, which generate the unit ideal, so `b` is a unit.
    have hbu : IsUnit b := by
      rw [← Ideal.span_singleton_eq_top, eq_top_iff, ← hy, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_span_singleton'.mpr ⟨y' i, by simp [hyb, mul_comm]⟩
    exact ⟨hbu.unit, hyb.symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨algebraMap R K u, funext fun i ↦ ?_⟩
    simp [Units.smul_def]

/-- **Primitive integral representatives are unique up to a unit.** Two vectors over `R`, each
with a unit coordinate, define the same point of `ℙ(K^ι)` exactly when they differ by a unit
of `R`. -/
theorem mk_algebraMap_comp_eq_mk_iff {R K ι : Type*} [CommSemiring R] [Nontrivial R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {y y' : ι → R} {i i' : ι} (hi : IsUnit (y i))
    (hi' : IsUnit (y' i')) :
    mk K (algebraMap R K ∘ y) (hi.algebraMap_comp_ne_zero) =
        mk K (algebraMap R K ∘ y') (hi'.algebraMap_comp_ne_zero) ↔
      ∃ u : Rˣ, u • y' = y :=
  mk_algebraMap_comp_eq_mk_iff_of_span_range_eq_top
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) hi)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i')) hi')

/-- **Integral representatives.** Over the fraction field `K` of `R`, every point of `ℙ(K^ι)` is
represented by the image of a vector `y : ι → R`: clear the denominators of any representative. -/
theorem exists_mk_algebraMap_comp_eq (R : Type*) {K ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Finite ι] (P : ℙ K (ι → K)) :
    ∃ (y : ι → R) (hy : algebraMap R K ∘ y ≠ 0), mk K (algebraMap R K ∘ y) hy = P := by
  induction P using Projectivization.ind with
  | h x hx =>
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose y hy using hb
  have hyx : algebraMap R K ∘ y = algebraMap R K b • x :=
    funext fun i ↦ (hy i).trans (algebraMap_smul K (b : R) (x i)).symm
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  exact ⟨y, hyx ▸ smul_ne_zero hb0 hx, (mk_eq_mk_iff' ..).2 ⟨_, hyx.symm⟩⟩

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
  have := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i, -, hxi, hdiv⟩ :=
    (ValuationRing.valuation R K).valuationSubring.exists_ne_zero_and_div_mem (s := .univ)
      ⟨j, Finset.mem_univ _, hj⟩
  have hint (l : ι) : ∃ a : R, algebraMap R K a = x l / x i :=
    (ValuationRing.mem_integer_iff R K _).mp (hdiv l (Finset.mem_univ _))
  choose y hy using hint
  have hyx : algebraMap R K ∘ y = (x i)⁻¹ • x := by
    ext l
    simp [hy, div_eq_inv_mul]
  have hyi : y i = 1 := IsFractionRing.injective R K (by simp [hy, hxi])
  refine ⟨y, i, hyi ▸ isUnit_one, ?_⟩
  rw [mk_eq_mk_iff']
  exact ⟨(x i)⁻¹, hyx.symm⟩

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

/-- A variant of `Projectivization.reduction_mk` for a representative `x` that equals the image
of a primitive integral vector `y`. -/
theorem reduction_mk_of_eq [Finite ι] {x : ι → K} (hx : x ≠ 0) {y : ι → R} {i : ι}
    (hi : IsUnit (y i)) (h : algebraMap R K ∘ y = x) :
    reduction R (mk K x hx) = mk _ (residue R ∘ y) hi.residue_comp_ne_zero := by
  subst h
  exact reduction_mk hi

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
  rw [reduction_mk_of_eq _ (y := ![1, 0]) (i := 0) (by simp) (by ext l; fin_cases l <;> simp)]
  congr 1
  ext l
  fin_cases l <;> simp

/-- An integral affine point `[a : 1]` reduces to `[ā : 1]`. -/
@[simp]
theorem reduction_mk_algebraMap_one (a : R) :
    reduction R (mk K ![algebraMap R K a, 1] (by simp)) =
      mk (ResidueField R) ![residue R a, 1] (by simp) := by
  rw [reduction_mk_of_eq _ (y := ![a, 1]) (i := 1) (by simp) (by ext l; fin_cases l <;> simp)]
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
    -- `[x : 1] = [1 : b]`, a primitive integral representative.
    have hP : mk K ![x, 1] (by simp) = mk K (algebraMap R K ∘ ![1, b])
        (IsUnit.algebraMap_comp_ne_zero (i := 0) (by simp)) := by
      rw [mk_eq_mk_iff']
      refine ⟨x, funext fun l ↦ ?_⟩
      fin_cases l <;> simp [hb, hx0]
    rw [hP, reduction_mk (i := 0) (by simp), mk_eq_mk_iff']
    refine ⟨1, funext fun l ↦ ?_⟩
    fin_cases l <;> simp [(residue_eq_zero_iff b).mpr ((mem_maximalIdeal b).mpr hb')]

end Projectivization

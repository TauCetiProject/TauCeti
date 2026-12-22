/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.MvPolynomial.Laurent.InitialForm
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.RingTheory.HahnSeries.Inverse
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Branches of Laurent rings and initial forms along them

Let `k` be a field and `R` a `k`-algebra. A **branch** of the Laurent ring
`TauCeti.LaurentRing R K` is a `k`-algebra map `φ` from it to the field `LaurentSeries k` of
Laurent series in one variable `s`. For `R = k`, the expansion of the coordinates of a branch of a
curve in the torus `(kˣ)^K` in a local parameter `s` at a point of a compactification is such a
map. The variables `xᵢ` are units, so each `φ xᵢ` is a nonzero Laurent series, with an order and a
nonzero leading coefficient:

* `TauCeti.LaurentRing.branchWeight φ i` is the order of `φ xᵢ`, the weight vector of the branch;
* `TauCeti.LaurentRing.branchLeadingCoeff φ i` is the leading coefficient of `φ xᵢ`, a point of the
  torus.

A monomial `x^α` goes to a Laurent series of order `⟨ν, α⟩` (`ν` the weight of the branch) with
leading coefficient the value of `x^α` at that point
(`TauCeti.LaurentRing.order_apply_single_one`, `TauCeti.LaurentRing.leadingCoeff_apply_single_one`).

The main theorem, `TauCeti.LaurentRing.aeval_initialForm_eq_zero_of_branch`, compares the lowest
coefficients of `φ F = 0`. Suppose every coefficient `c ∈ R` is sent to a power series with constant
term `r c`, for a `k`-algebra map `r : R → k`, and that no exponent of `F` has smaller weight than
the least weight of the exponents of the image `r F` of `F` under `r`. Then the initial form of
`r F` for the weight of `φ` vanishes at the point of leading coefficients. With `R = k` and `r` the
identity (`TauCeti.LaurentRing.aeval_initialForm_eq_zero_of_apply_eq_zero`): a Laurent polynomial
vanishing along a branch has the leading coefficients of the branch as a zero of its initial form
for the weight of the branch. This is how the zeros of a system that escape to infinity in the
torus produce common zeros of its initial forms, the input of Bernstein's non-degeneracy
condition. With `R` a ring of parameters it applies to families of systems.

A branch over `k` has weight `0` exactly when it sends every Laurent polynomial to a power series
(`TauCeti.LaurentRing.branchWeight_eq_zero_iff`): the branch is then centred at a point of the
torus rather than at infinity.

## Main definitions

* `TauCeti.LaurentRing.branchWeight φ`: the orders of the images of the variables.
* `TauCeti.LaurentRing.branchLeadingCoeff φ`: the leading coefficients of the images of the
  variables.

## Main results

* `TauCeti.LaurentRing.aeval_initialForm_eq_zero_of_branch`: initial forms along a branch.
* `TauCeti.LaurentRing.aeval_initialForm_eq_zero_of_apply_eq_zero`: the case `R = k`, for a
  Laurent polynomial killed by a branch.
* `TauCeti.LaurentRing.branchWeight_eq_zero_iff`: a branch has weight `0` if and only if every
  Laurent polynomial is sent to a power series.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Lemma 2.16 and Lemma 2.20, and the computation in the proof of Claim 3.15.
-/

public section

open AddMonoidAlgebra TauCeti.GradedAlgebra

namespace TauCeti.LaurentRing

variable {k R K : Type*} [Field k] [CommSemiring R] [Algebra k R]

/-- The image of a monomial `x^α` under a `k`-algebra map to Laurent series is nonzero, since
`x^α` is a unit. -/
theorem apply_single_one_ne_zero (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (α : K →₀ ℤ) :
    φ (single α 1) ≠ 0 :=
  ((isUnit_single (AddGroup.isAddUnit α) isUnit_one).map φ).ne_zero

/-- The **weight of a branch** `φ`: the vector of orders of the Laurent series `φ xᵢ`. -/
noncomputable def branchWeight (φ : LaurentRing R K →ₐ[k] LaurentSeries k) : K → ℤ :=
  fun i ↦ (φ (X i)).order

@[simp]
theorem branchWeight_apply (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (i : K) :
    branchWeight φ i = (φ (X i)).order :=
  (rfl)

/-- The **leading coefficients of a branch** `φ`: the leading coefficients of the Laurent series
`φ xᵢ`, a point of the torus `(kˣ)^K`. -/
noncomputable def branchLeadingCoeff (φ : LaurentRing R K →ₐ[k] LaurentSeries k) : K → kˣ :=
  fun i ↦ Units.mk0 (φ (X i)).leadingCoeff
    (HahnSeries.leadingCoeff_ne_zero.2 (by simpa [X_def] using apply_single_one_ne_zero φ _))

@[simp]
theorem val_branchLeadingCoeff (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (i : K) :
    (branchLeadingCoeff φ i : k) = (φ (X i)).leadingCoeff :=
  (rfl)

/-- A branch sends `xᵢ ^ n` to the `n`-th power of the image of `xᵢ`, for every integer `n`. -/
private theorem apply_single_single_one (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (i : K)
    (n : ℤ) : φ (single (Finsupp.single i n) 1) = φ (X i) ^ n := by
  rw [← val_unitX_zpow, ← val_unitX]
  exact (Units.coe_map (φ : LaurentRing R K →* LaurentSeries k) _).symm.trans <| by
    rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_ofClass]

/-- A branch `φ` sends the monomial `x^α` to a Laurent series of order `⟨ν, α⟩`, where `ν` is the
weight of the branch. -/
theorem order_apply_single_one (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (α : K →₀ ℤ) :
    (φ (single α 1)).order = Finsupp.weight (branchWeight φ) α := by
  induction α using Finsupp.induction_linear with
  | zero => simp [← one_def]
  | add α β hα hβ =>
    rw [← mul_one (1 : R), ← single_mul_single, map_mul,
      HahnSeries.order_mul (apply_single_one_ne_zero φ α) (apply_single_one_ne_zero φ β), hα, hβ,
      map_add]
  | single i n =>
    rw [apply_single_single_one, HahnSeries.order_zpow, Finsupp.weight_single, branchWeight_apply]

/-- A branch `φ` sends the monomial `x^α` to a Laurent series whose leading coefficient is the
value of `x^α` at the leading coefficients of the branch. -/
theorem leadingCoeff_apply_single_one (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (α : K →₀ ℤ) :
    (φ (single α 1)).leadingCoeff = ((α.prod fun i n ↦ branchLeadingCoeff φ i ^ n : kˣ) : k) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [← one_def]
  | add α β hα hβ =>
    rw [← mul_one (1 : R), ← single_mul_single, map_mul, HahnSeries.leadingCoeff_mul, hα, hβ,
      Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ ↦ zpow_add _), Units.val_mul]
  | single i n =>
    rw [apply_single_single_one, ← HahnSeries.leadingCoeffHom_apply, map_zpow₀,
      Finsupp.prod_single_index (zpow_zero _), Units.val_zpow_eq_zpow_val,
      HahnSeries.leadingCoeffHom_apply, val_branchLeadingCoeff]

/-- The coefficient of `s ^ d` in the image of a term `c x^α` whose weight is at least `d`, under a
branch sending each coefficient `c` to a power series with constant term `r c`: it is `r c` times
the value of `x^α` at the leading coefficients of the branch if `α` has weight `d`, and `0`
otherwise. -/
private theorem coeff_apply_single_of_le (r : R →ₐ[k] k)
    (φ : LaurentRing R K →ₐ[k] LaurentSeries k)
    (hφ : ∀ c : R, 0 ≤ (φ (single 0 c)).order ∧ (φ (single 0 c)).coeff 0 = r c)
    {d : ℤ} {α : K →₀ ℤ} (hd : d ≤ Finsupp.weight (branchWeight φ) α) (c : R) :
    (φ (single α c)).coeff d = if Finsupp.weight (branchWeight φ) α = d then
      r c * ((α.prod fun i n ↦ branchLeadingCoeff φ i ^ n : kˣ) : k) else 0 := by
  have hmul : (single α c : LaurentRing R K) = single 0 c * single α 1 := by
    rw [single_mul_single, zero_add, mul_one]
  rw [hmul, map_mul]
  have hx : ∀ i ∈ (φ (single 0 c)).support, 0 ≤ i := fun i hi ↦
    (hφ c).1.trans (HahnSeries.order_le_of_coeff_ne_zero hi)
  have hy : ∀ j ∈ (φ (single α 1)).support, Finsupp.weight (branchWeight φ) α ≤ j :=
    fun j hj ↦ order_apply_single_one φ α ▸ HahnSeries.order_le_of_coeff_ne_zero hj
  split_ifs with h
  · rw [← h, ← zero_add (Finsupp.weight (branchWeight φ) α),
      HahnSeries.coeff_mul_add_of_forall_le hx hy, (hφ c).2, ← order_apply_single_one,
      ← HahnSeries.leadingCoeff_eq, leadingCoeff_apply_single_one]
  · by_contra hne
    have := HahnSeries.add_le_of_mem_support_mul hx hy d hne
    rw [zero_add] at this
    exact h (le_antisymm this hd)

/-- **Initial forms along a branch.** Let `φ` be a branch of the Laurent ring over a `k`-algebra
`R`, sending every coefficient `c ∈ R` to a power series with constant term `r c`, and let `F` be a
Laurent polynomial killed by `φ`. If no exponent of `F` has smaller weight, for the weight of the
branch, than the least weight of the exponents of the image `r F` of `F` under `r`, then the initial
form of `r F` for that weight vanishes at the leading coefficients of the branch. -/
theorem aeval_initialForm_eq_zero_of_branch (r : R →ₐ[k] k)
    (φ : LaurentRing R K →ₐ[k] LaurentSeries k)
    (hφ : ∀ c : R, 0 ≤ (φ (single 0 c)).order ∧ (φ (single 0 c)).coeff 0 = r c)
    {F : LaurentRing R K}
    (hF : ∀ α ∈ F.coeff.support, ∃ β ∈ (mapAlgHom _ r F).coeff.support,
      Finsupp.weight (branchWeight φ) β ≤ Finsupp.weight (branchWeight φ) α)
    (hφF : φ F = 0) :
    aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) (mapAlgHom _ r F)) = 0 := by
  set w : (K →₀ ℤ) →+ ℤ := Finsupp.weight (branchWeight φ)
  set G := mapAlgHom (K →₀ ℤ) r F
  set e : (K →₀ ℤ) → k := fun α ↦ ((α.prod fun i n ↦ branchLeadingCoeff φ i ^ n : kˣ) : k)
  -- The least weight `d` of the exponents of `G`; every exponent of `F` has weight at least `d`.
  set d := minDeg (gradeBy k w) G
  have hd : ∀ α ∈ F.coeff.support, d ≤ w α := fun α hα ↦
    let ⟨_, hβ, hle⟩ := hF α hα
    (minDeg_gradeBy_le_of_mem_support w hβ).trans hle
  have hGF : G.coeff.support ⊆ F.coeff.support := fun α hα ↦ by
    rw [Finsupp.mem_support_iff, coeff_mapAlgHom] at hα
    exact Finsupp.mem_support_iff.2 fun h ↦ hα (by rw [h, map_zero])
  -- Evaluating the initial form of `G` at the leading coefficients of the branch.
  have heval : aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) G) =
      ∑ α ∈ F.coeff.support, if w α = d then r (F.coeff α) * e α else 0 := by
    conv_lhs => rw [← sum_coeff_single (initialForm _ G)]
    rw [map_finsuppSum, Finsupp.sum_of_support_subset _
      (support_initialForm_subset.trans hGF) _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [aeval_single, smul_eq_mul, initialForm_def, minHomogPart_def, coeff_decompose_gradeBy,
      coeff_mapAlgHom]
    split_ifs <;> simp [e]
  -- The coefficient of `s ^ d` in `φ F = 0` is the same sum.
  have hcoeff : (φ F).coeff d =
      ∑ α ∈ F.coeff.support, if w α = d then r (F.coeff α) * e α else 0 := by
    conv_lhs => rw [← sum_coeff_single F]
    rw [map_finsuppSum, Finsupp.sum, HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun α hα ↦ coeff_apply_single_of_le r φ hφ (hd α hα) _
  rw [heval, ← hcoeff, hφF, HahnSeries.coeff_zero]

/-- A branch of the Laurent ring over `k` sends the constant `c` to the constant series `c`. -/
private theorem apply_single_zero (φ : LaurentRing k K →ₐ[k] LaurentSeries k) (c : k) :
    φ (single 0 c) = HahnSeries.single 0 c := by
  have hc : (single 0 c : LaurentRing k K) = algebraMap k _ c := by
    rw [coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply]
  rw [hc, AlgHom.commutes, HahnSeries.algebraMap_apply']
  simp

/-- **Initial forms along a branch over `k`.** If a branch `φ` of the Laurent ring over `k` kills
`f`, the initial form of `f` for the weight of the branch vanishes at the leading coefficients of
the branch. -/
theorem aeval_initialForm_eq_zero_of_apply_eq_zero (φ : LaurentRing k K →ₐ[k] LaurentSeries k)
    {f : LaurentRing k K} (hf : φ f = 0) :
    aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) f) = 0 := by
  have h := aeval_initialForm_eq_zero_of_branch (AlgHom.id k k) φ
    (fun c ↦ ⟨by by_cases hc : c = 0 <;> simp [apply_single_zero, hc], by simp [apply_single_zero]⟩)
    (F := f) (fun α hα ↦ ⟨α, by simpa [mapAlgHom_id] using hα, le_rfl⟩) hf
  rwa [mapAlgHom_id, AlgHom.id_apply] at h

/-- A branch `φ` of the Laurent ring over `k` has weight `0` if and only if it sends every Laurent
polynomial to a power series, that is to a Laurent series of nonnegative order. -/
theorem branchWeight_eq_zero_iff (φ : LaurentRing k K →ₐ[k] LaurentSeries k) :
    branchWeight φ = 0 ↔ ∀ g, 0 ≤ (φ g).order := by
  refine ⟨fun h g ↦ ?_, fun h ↦ funext fun i ↦ le_antisymm ?_ (h (X i))⟩
  · induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add]
      by_cases hfg : φ f + φ g = 0
      · simp [hfg]
      · exact (le_min hf hg).trans (HahnSeries.min_order_le_order_add hfg)
    | single α c =>
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      have hmul : (single α c : LaurentRing k K) = single 0 c * single α 1 := by
        rw [single_mul_single, zero_add, mul_one]
      rw [hmul, map_mul, apply_single_zero, HahnSeries.order_mul (by simpa using hc)
        (apply_single_one_ne_zero φ α), order_apply_single_one, h, HahnSeries.order_single hc]
      simp [Finsupp.weight_apply]
  · have := h (single (Finsupp.single i (-1)) 1)
    rw [order_apply_single_one, Finsupp.weight_single, neg_one_zsmul, Right.nonneg_neg_iff] at this
    simpa [Pi.zero_apply] using this

end TauCeti.LaurentRing

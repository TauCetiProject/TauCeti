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

* `AlgHom.coeff_apply_minWeight_of_branch`: the coefficient of least weight in the
  image of a Laurent polynomial under a branch is a value of an initial form.
* `TauCeti.LaurentRing.aeval_initialForm_eq_zero_of_branch`: initial forms along a branch.
* `TauCeti.LaurentRing.aeval_initialForm_eq_zero_of_apply_eq_zero`: the case `R = k`, for a
  Laurent polynomial killed by a branch.
* `AlgHom.order_apply_eq_minWeight_of_branch`: the order of the image of a Laurent polynomial `F`
  under a branch is the least weight of the exponents of `r F`, unless the initial form of `r F`
  vanishes at the leading coefficients; `AlgHom.order_apply_eq_minWeight` is the case `R = k`.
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
    (HahnSeries.leadingCoeff_ne_zero.2 ((isUnit_X i).map φ).ne_zero)

@[simp]
theorem val_branchLeadingCoeff (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (i : K) :
    (branchLeadingCoeff φ i : k) = (φ (X i)).leadingCoeff :=
  (rfl)

/-- A branch `φ` sends the monomial `x^α` to a Laurent series of order `⟨ν, α⟩`, where `ν` is the
weight of the branch. -/
@[simp]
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
@[simp]
theorem leadingCoeff_apply_single_one (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (α : K →₀ ℤ) :
    (φ (single α 1)).leadingCoeff = ((α.prod fun i n ↦ branchLeadingCoeff φ i ^ n : kˣ) : k) := by
  rw [apply_single_one_eq_prod, ← HahnSeries.leadingCoeffHom_apply, map_finsuppProd]
  simp [Finsupp.prod, Units.coe_prod, map_zpow₀, Units.val_zpow_eq_zpow_val]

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
  · rw [← h, ← leadingCoeff_apply_single_one]
    simpa [(hφ c).2, HahnSeries.leadingCoeff_eq] using HahnSeries.coeff_mul_add_of_forall_le hx hy
  · by_contra hne
    have := HahnSeries.add_le_of_mem_support_mul hx hy d hne
    rw [zero_add] at this
    exact h (le_antisymm this hd)

/-- The coefficient of `s ^ d` in the image of `F` under a branch sending each coefficient `c` to a
power series with constant term `r c`, if no exponent of `F` has weight less than `d`. -/
private theorem coeff_apply_of_forall_le (r : R →ₐ[k] k)
    (φ : LaurentRing R K →ₐ[k] LaurentSeries k)
    (hφ : ∀ c : R, 0 ≤ (φ (single 0 c)).order ∧ (φ (single 0 c)).coeff 0 = r c)
    {F : LaurentRing R K} {d : ℤ}
    (hd : ∀ α ∈ F.coeff.support, d ≤ Finsupp.weight (branchWeight φ) α) :
    (φ F).coeff d = ∑ α ∈ F.coeff.support, if Finsupp.weight (branchWeight φ) α = d then
      r (F.coeff α) * ((α.prod fun i n ↦ branchLeadingCoeff φ i ^ n : kˣ) : k) else 0 := by
  conv_lhs => rw [← sum_coeff_single F]
  rw [map_finsuppSum, Finsupp.sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun α hα ↦ coeff_apply_single_of_le r φ hφ (hd α hα) _

/-- **The coefficient of least weight along a branch.** Let `φ` be a branch of the Laurent ring over
a `k`-algebra `R`, sending every coefficient `c ∈ R` to a power series with constant term `r c`, and
let `F` be a Laurent polynomial. If no exponent of `F` has smaller weight, for the weight of the
branch, than the least weight `d` of the exponents of the image `r F` of `F` under `r`, then the
coefficient of `s ^ d` in `φ F` is the value of the initial form of `r F` at the leading
coefficients of the branch. -/
theorem _root_.AlgHom.coeff_apply_minWeight_of_branch
    (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (r : R →ₐ[k] k)
    (hφ : ∀ c : R, 0 ≤ (φ (single 0 c)).order ∧ (φ (single 0 c)).coeff 0 = r c)
    {F : LaurentRing R K}
    (hF : ∀ α ∈ F.coeff.support, ∃ β ∈ (mapAlgHom _ r F).coeff.support,
      Finsupp.weight (branchWeight φ) β ≤ Finsupp.weight (branchWeight φ) α) :
    (φ F).coeff (minWeight (branchWeight φ) (mapAlgHom _ r F).coeff.support) =
      aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) (mapAlgHom _ r F)) := by
  set G := mapAlgHom (K →₀ ℤ) r F
  have hGF : G.coeff.support ⊆ F.coeff.support := fun α hα ↦ by
    rw [Finsupp.mem_support_iff, coeff_mapAlgHom] at hα
    exact Finsupp.mem_support_iff.2 fun h ↦ hα (by rw [h, map_zero])
  rw [coeff_apply_of_forall_le r φ hφ fun α hα ↦
    let ⟨_, hβ, hle⟩ := hF α hα; (minWeight_le hβ).trans hle]
  conv_rhs => rw [← sum_coeff_single (initialForm _ G)]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset _
    (support_initialForm_subset.trans hGF) _ (fun _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [aeval_single, smul_eq_mul, ← coeff_mapAlgHom]
  by_cases hα : α ∈ (initialForm (branchWeight φ) G).coeff.support
  · rw [ite_eq_left (mem_support_initialForm_iff_weight_eq_minWeight.1 hα).2,
      coeff_initialForm_of_forall_le (mem_support_initialForm_iff.1 hα).2]
  · rw [Finsupp.notMem_support_iff.1 hα, zero_mul, ite_eq_right_iff]
    intro hw
    rw [mem_support_initialForm_iff_weight_eq_minWeight, not_and'] at hα
    rw [Finsupp.notMem_support_iff.1 (hα hw), zero_mul]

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
  rw [← φ.coeff_apply_minWeight_of_branch r hφ hF, hφF, HahnSeries.coeff_zero]

/-- **The order along a branch.** Let `φ` be a branch of the Laurent ring over a `k`-algebra `R`,
sending every coefficient `c ∈ R` to a power series with constant term `r c`, and let `F` be a
Laurent polynomial none of whose exponents has smaller weight, for the weight of the branch, than
the least weight `d` of the exponents of the image `r F` of `F` under `r`. If the initial form of
`r F` for that weight does not vanish at the leading coefficients of the branch, then `φ F` has
order `d`. -/
theorem _root_.AlgHom.order_apply_eq_minWeight_of_branch
    (φ : LaurentRing R K →ₐ[k] LaurentSeries k) (r : R →ₐ[k] k)
    (hφ : ∀ c : R, 0 ≤ (φ (single 0 c)).order ∧ (φ (single 0 c)).coeff 0 = r c)
    {F : LaurentRing R K}
    (hF : ∀ α ∈ F.coeff.support, ∃ β ∈ (mapAlgHom _ r F).coeff.support,
      Finsupp.weight (branchWeight φ) β ≤ Finsupp.weight (branchWeight φ) α)
    (h : aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) (mapAlgHom _ r F)) ≠ 0) :
    (φ F).order = minWeight (branchWeight φ) (mapAlgHom _ r F).coeff.support := by
  have hcoeff := φ.coeff_apply_minWeight_of_branch r hφ hF
  have hne : φ F ≠ 0 := mt (aeval_initialForm_eq_zero_of_branch r φ hφ hF) h
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (hcoeff ▸ h))
    (le_of_not_gt fun hlt ↦ HahnSeries.coeff_order_eq_zero.not.2 hne ?_)
  -- below the least weight of the exponents of `r F` the coefficients of `φ F` vanish
  have hα {α : K →₀ ℤ} (hα : α ∈ F.coeff.support) :
      (φ F).order < Finsupp.weight (branchWeight φ) α :=
    let ⟨_, hβ, hle⟩ := hF α hα; hlt.trans_le ((minWeight_le hβ).trans hle)
  rw [coeff_apply_of_forall_le r φ hφ fun α h ↦ (hα h).le]
  exact Finset.sum_eq_zero fun α h ↦ ite_eq_right (hα h).ne'

/-- A branch of the Laurent ring over `k` sends the constant `c` to the constant series `c`. -/
private theorem apply_single_zero (φ : LaurentRing k K →ₐ[k] LaurentSeries k) (c : k) :
    φ (single 0 c) = HahnSeries.single 0 c := by
  have hc : (single 0 c : LaurentRing k K) = algebraMap k _ c := by
    rw [coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply]
  rw [hc, AlgHom.commutes, HahnSeries.algebraMap_apply']
  simp

/-- A branch of the Laurent ring over `k` sends the constant `c` to a power series with constant
term `c`. -/
private theorem order_apply_single_zero_and_coeff (φ : LaurentRing k K →ₐ[k] LaurentSeries k)
    (c : k) : 0 ≤ (φ (single 0 c)).order ∧ (φ (single 0 c)).coeff 0 = AlgHom.id k k c :=
  ⟨by by_cases hc : c = 0 <;> simp [apply_single_zero, hc], by simp [apply_single_zero]⟩

/-- The coefficient of least weight along a branch `φ` over `k`: if `d` is the least weight of the
exponents of `f`, for the weight of the branch, the coefficient of `s ^ d` in `φ f` is the value of
the initial form of `f` at the leading coefficients of the branch. -/
theorem _root_.AlgHom.coeff_apply_minWeight (φ : LaurentRing k K →ₐ[k] LaurentSeries k)
    (f : LaurentRing k K) :
    (φ f).coeff (minWeight (branchWeight φ) f.coeff.support) =
      aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) f) := by
  have h := φ.coeff_apply_minWeight_of_branch (AlgHom.id k k)
    (order_apply_single_zero_and_coeff φ) (F := f) fun α hα ↦
      ⟨α, by simpa [mapAlgHom_id] using hα, le_rfl⟩
  rwa [mapAlgHom_id, AlgHom.id_apply] at h

/-- **Initial forms along a branch over `k`.** If a branch `φ` of the Laurent ring over `k` kills
`f`, the initial form of `f` for the weight of the branch vanishes at the leading coefficients of
the branch. -/
theorem aeval_initialForm_eq_zero_of_apply_eq_zero (φ : LaurentRing k K →ₐ[k] LaurentSeries k)
    {f : LaurentRing k K} (hf : φ f = 0) :
    aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) f) = 0 := by
  rw [← φ.coeff_apply_minWeight, hf, HahnSeries.coeff_zero]

/-- **The order along a branch over `k`.** If the initial form of `f` for the weight of a branch `φ`
does not vanish at the leading coefficients of the branch, the order of `φ f` is the least weight of
the exponents of `f`. -/
theorem _root_.AlgHom.order_apply_eq_minWeight (φ : LaurentRing k K →ₐ[k] LaurentSeries k)
    {f : LaurentRing k K} (hf : aeval (branchLeadingCoeff φ) (initialForm (branchWeight φ) f) ≠ 0) :
    (φ f).order = minWeight (branchWeight φ) f.coeff.support := by
  have h := φ.order_apply_eq_minWeight_of_branch (AlgHom.id k k)
    (order_apply_single_zero_and_coeff φ) (F := f)
    (fun α hα ↦ ⟨α, by simpa [mapAlgHom_id] using hα, le_rfl⟩) (by simpa [mapAlgHom_id] using hf)
  rwa [mapAlgHom_id, AlgHom.id_apply] at h

/-- A branch `φ` of the Laurent ring over `k` has weight `0` if and only if it sends every Laurent
polynomial to a power series, that is to a Laurent series of nonnegative order. -/
theorem branchWeight_eq_zero_iff (φ : LaurentRing k K →ₐ[k] LaurentSeries k) :
    branchWeight φ = 0 ↔ ∀ g, 0 ≤ (φ g).order := by
  refine ⟨fun h g ↦ ?_, fun h ↦ funext fun i ↦ le_antisymm ?_
    (by simpa [branchWeight_apply] using h (X i))⟩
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

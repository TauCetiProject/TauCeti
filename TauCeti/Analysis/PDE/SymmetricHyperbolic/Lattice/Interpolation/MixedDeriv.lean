/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Mixed derivatives of multilinear lattice interpolation

The multilinear interpolant agrees on each open lattice cell with a polynomial, hence is
smooth there. Its mixed derivative in distinct coordinates is an explicit alternating sum
of the corner values: differentiation replaces the corresponding affine weight by its
slope, leaving the weights in the other coordinates unchanged. The mesh contributes one
inverse factor for each derivative.

These local formulas apply to operator-valued lattice symbols as well as vector-valued
lattice data. They isolate the coordinate calculus needed to express derivatives of tensor
hat extensions through mixed finite differences.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.7.11.
-/

public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial extending the multilinear interpolant from the cell with lower
corner `h * k`. Unlike the interpolant, it uses this fixed cell at every point. -/
private def interpCellPolynomial (h : ℝ) (v : (Fin n → ℤ) → E) (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : E :=
  ∑ s : Finset (Fin n), interpWeight (fun i ↦ x i / h - k i) s •
    v (k + latticeIndicator s)

/-- The formula for the polynomial on a fixed lattice cell. -/
private theorem interpCellPolynomial_def (h : ℝ) (v : (Fin n → ℤ) → E) (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    interpCellPolynomial h v k x =
      ∑ s : Finset (Fin n), interpWeight (fun i ↦ x i / h - k i) s •
        v (k + latticeIndicator s) := (rfl)

private def mixedWeight (h : ℝ) (k : Fin n → ℤ) (A s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∏ i ∈ A, if i ∈ s then h⁻¹ else -h⁻¹) *
    ∏ i ∈ Aᶜ, if i ∈ s then x i / h - k i else 1 - (x i / h - k i)

private theorem mixedWeight_empty (h : ℝ) (k : Fin n → ℤ) (s : Finset (Fin n)) :
    mixedWeight h k ∅ s = fun x ↦ interpWeight (fun i ↦ x i / h - k i) s := by
  ext x
  simp only [mixedWeight, Finset.prod_empty, Finset.compl_empty, one_mul]
  rw [interpWeight_def, Finset.prod_ite]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sdiff_eq_filter, ← Finset.compl_eq_univ_sdiff]

private theorem interpCellPolynomial_eq_sum_mixedWeight (h : ℝ)
    (v : (Fin n → ℤ) → E) (k : Fin n → ℤ) :
    interpCellPolynomial h v k =
      ∑ s : Finset (Fin n), fun x ↦ mixedWeight h k ∅ s x • v (k + latticeIndicator s) := by
  ext x
  simp [interpCellPolynomial_def, mixedWeight_empty]

private theorem contDiff_mixedWeight (h : ℝ) (k : Fin n → ℤ) (A s : Finset (Fin n)) :
    ContDiff ℝ ∞ (mixedWeight h k A s) := by
  have hc (i : Fin n) : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  unfold mixedWeight
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  split_ifs <;> fun_prop

/-- The polynomial attached to any fixed cell is smooth, even for zero mesh. -/
private theorem contDiff_interpCellPolynomial (h : ℝ) (v : (Fin n → ℤ) → E) (k : Fin n → ℤ) :
    ContDiff ℝ ∞ (interpCellPolynomial h v k) := by
  rw [interpCellPolynomial_eq_sum_mixedWeight]
  rw [Finset.sum_fn]
  exact ContDiff.sum fun s _ ↦ (contDiff_mixedWeight h k ∅ s).smul contDiff_const

/-- On its open cell, the interpolant equals the corresponding polynomial. -/
private theorem interp_eq_interpCellPolynomial (h : ℝ) (v : (Fin n → ℤ) → E)
    (k : Fin n → ℤ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i / h ∈ Ioo (k i : ℝ) (k i + 1)) :
    interp h v x = interpCellPolynomial h v k x := by
  have hk : interpIndex h x = k := by
    ext i
    rw [interpIndex_apply]
    exact Int.floor_eq_iff.mpr ⟨(hx i).1.le, (hx i).2⟩
  have hθ : interpFrac h x = fun i ↦ x i / h - k i := by
    ext i
    rw [interpFrac_apply, ← Int.self_sub_floor, ← interpIndex_apply, hk]
  rw [interp_def, hk, hθ, interpCellPolynomial_def]

/-- Near any point of an open lattice cell the interpolant is its fixed-cell polynomial. -/
private theorem eventuallyEq_interpCellPolynomial (h : ℝ) (v : (Fin n → ℤ) → E)
    (k : Fin n → ℤ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i / h ∈ Ioo (k i : ℝ) (k i + 1)) :
    interp h v =ᶠ[𝓝 x] interpCellPolynomial h v k := by
  have hc (i : Fin n) : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y i / h) := by
    fun_prop
  have hi (i : Fin n) : ∀ᶠ y : EuclideanSpace ℝ (Fin n) in 𝓝 x,
      y i / h ∈ Ioo (k i : ℝ) (k i + 1) :=
    (hc i).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hx i))
  filter_upwards [eventually_all.mpr hi] with y hy
  exact interp_eq_interpCellPolynomial h v k hy

/-- Multilinear interpolation is smooth at every point off the coordinate grid hyperplanes.
The mesh may have either sign. -/
theorem contDiffAt_interp {h : ℝ} (v : (Fin n → ℤ) → E)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i / h ∉ range (Int.cast : ℤ → ℝ)) :
    ContDiffAt ℝ ∞ (interp h v) x := by
  have hc : ∀ i, x i / h ∈ Ioo (interpIndex h x i : ℝ) (interpIndex h x i + 1) :=
    fun i ↦ by
      simp only [interpIndex_apply]
      exact ⟨Int.floor_lt_self_iff.mpr (hx i), Int.lt_floor_add_one _⟩
  exact (contDiff_interpCellPolynomial h v (interpIndex h x)).contDiffAt.congr_of_eventuallyEq
    (eventuallyEq_interpCellPolynomial h v (interpIndex h x) hc)

private theorem fderiv_mixedWeight (h : ℝ) (k : Fin n → ℤ) (A s : Finset (Fin n))
    {j : Fin n} (hj : j ∉ A) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mixedWeight h k A s) x (EuclideanSpace.single j 1) =
      mixedWeight h k (insert j A) s x := by
  let w (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :=
    if i ∈ s then y i / h - k i else 1 - (y i / h - k i)
  have ha (i : Fin n) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i / h - k i)
      (h⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    simpa [L, div_eq_mul_inv, mul_comm] using
      (L.hasFDerivAt.const_mul h⁻¹).sub_const (k i : ℝ)
  have hw (i : Fin n) : DifferentiableAt ℝ (w i) x := by
    dsimp [w]
    split_ifs
    · exact (ha i).differentiableAt
    · exact ((ha i).const_sub 1).differentiableAt
  have hd (i : Fin n) : fderiv ℝ (w i) x (EuclideanSpace.single j 1) =
      if i = j then (if i ∈ s then h⁻¹ else -h⁻¹) else 0 := by
    dsimp [w]
    by_cases his : i ∈ s
    · simp [his, (ha i).fderiv, eq_comm]
    · simp only [his, reduceIte]
      rw [((ha i).const_sub 1).fderiv]
      by_cases hij : i = j <;> simp [hij]
  have hm : mixedWeight h k A s =
      (∏ i ∈ A, if i ∈ s then h⁻¹ else -h⁻¹) • (fun y ↦ ∏ i ∈ Aᶜ, w i y) := by
    ext y
    simp [mixedWeight, w]
  have hprod := (HasFDerivAt.finsetProd (u := Aᶜ)
    (fun i _ ↦ (hw i).hasFDerivAt)).differentiableAt
  rw [hm, fderiv_const_smul hprod, fderiv_finsetProd (fun i _ ↦ hw i)]
  simp only [smul_apply, sum_apply, smul_eq_mul, hd, mixedWeight]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
    (fun hj' ↦ (hj' (Finset.mem_compl.mpr hj)).elim)]
  simp only [Finset.prod_insert hj]
  have hcompl : (insert j A)ᶜ = Aᶜ.erase j := by ext i; simp
  rw [hcompl]
  dsimp [w]
  ring

private theorem coordinateDeriv_mixedWeight (h : ℝ) (k : Fin n → ℤ)
    (A s : Finset (Fin n)) (α : List (Fin n)) (hα : α.Nodup)
    (hA : ∀ j ∈ α, j ∉ A) :
    coordinateDeriv α (mixedWeight h k A s) = mixedWeight h k (α.toFinset ∪ A) s := by
  induction α generalizing A with
  | nil => simp
  | cons j js ih =>
    have hj : j ∉ js.toFinset ∪ A := by
      simpa using And.intro (List.nodup_cons.mp hα).1 (hA j (by simp))
    have heq := ih A hα.of_cons (fun i hi ↦ hA i (by simp [hi]))
    ext x
    rw [coordinateDeriv_cons, heq, fderiv_mixedWeight h k _ _ hj]
    simp [Finset.insert_union]

private theorem coordinateDeriv_mixedWeight_smul (h : ℝ) (k : Fin n → ℤ)
    (A s : Finset (Fin n)) (α : List (Fin n)) (hα : α.Nodup)
    (hA : ∀ j ∈ α, j ∉ A) (c : E) (x : EuclideanSpace ℝ (Fin n)) :
    coordinateDeriv α (fun y ↦ mixedWeight h k A s y • c) x =
      mixedWeight h k (α.toFinset ∪ A) s x • c := by
  have hs :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c).coordinateDeriv_comp_left α
      ((contDiff_mixedWeight h k A s).of_le (by simp)) x
  simp only [Function.comp_def, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply] at hs
  rw [hs, coordinateDeriv_mixedWeight h k A s α hα hA]

/-- Mixed coordinate derivatives of a multilinear interpolant on an open cell. Each
coordinate is differentiated at most once; its corner weight is replaced by its signed
slope, and all other coordinate weights remain unchanged. -/
theorem coordinateDeriv_interp (h : ℝ) (v : (Fin n → ℤ) → E) (k : Fin n → ℤ)
    (α : List (Fin n)) (hα : α.Nodup) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i / h ∈ Ioo (k i : ℝ) (k i + 1)) :
    coordinateDeriv α (interp h v) x =
      ∑ s : Finset (Fin n),
        ((∏ i ∈ α.toFinset, if i ∈ s then h⁻¹ else -h⁻¹) *
          ∏ i ∈ α.toFinsetᶜ,
            if i ∈ s then x i / h - k i else 1 - (x i / h - k i)) •
          v (k + latticeIndicator s) := by
  rw [((eventuallyEq_interpCellPolynomial h v k hx).coordinateDeriv α).eq_of_nhds]
  rw [interpCellPolynomial_eq_sum_mixedWeight, coordinateDeriv_sum α (f := fun s y ↦
    mixedWeight h k ∅ s y • v (k + latticeIndicator s)) (fun s _ ↦
    ((contDiff_mixedWeight h k ∅ s).smul contDiff_const).of_le (by simp))]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [coordinateDeriv_mixedWeight_smul h k ∅ s α hα (by simp), Finset.union_empty]
  rfl

/-- Every iterated coordinate derivative of the interpolant is smooth away from the
coordinate grid hyperplanes, including derivatives with repeated coordinates. -/
theorem contDiffAt_coordinateDeriv_interp {h : ℝ} (v : (Fin n → ℤ) → E)
    (α : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i / h ∉ range (Int.cast : ℤ → ℝ)) :
    ContDiffAt ℝ ∞ (coordinateDeriv α (interp h v)) x := by
  have hc : ∀ i, x i / h ∈ Ioo (interpIndex h x i : ℝ) (interpIndex h x i + 1) := by
    intro i
    simp only [interpIndex_apply]
    exact ⟨Int.floor_lt_self_iff.mpr (hx i), Int.lt_floor_add_one _⟩
  have hg := (eventuallyEq_interpCellPolynomial h v (interpIndex h x) hc).coordinateDeriv α
  exact ((contDiff_interpCellPolynomial h v (interpIndex h x)).coordinateDeriv α).contDiffAt
    |>.congr_of_eventuallyEq hg

/-- On open lattice cells, mixed derivatives in distinct coordinates depend only on
the set of coordinates, not on their ordering. -/
theorem coordinateDeriv_interp_eq_of_toFinset_eq (h : ℝ) (v : (Fin n → ℤ) → E)
    {α β : List (Fin n)} (hα : α.Nodup) (hβ : β.Nodup) (hαβ : α.toFinset = β.toFinset)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, x i / h ∉ range (Int.cast : ℤ → ℝ)) :
    coordinateDeriv α (interp h v) x = coordinateDeriv β (interp h v) x := by
  have hc : ∀ i, x i / h ∈ Ioo (⌊x i / h⌋ : ℝ) (⌊x i / h⌋ + 1) :=
    fun i ↦ ⟨Int.floor_lt_self_iff.mpr (hx i), Int.lt_floor_add_one _⟩
  rw [coordinateDeriv_interp h v _ α hα hc, coordinateDeriv_interp h v _ β hβ hc, hαβ]

end TauCeti.SymmetricHyperbolic.LatticeGrid

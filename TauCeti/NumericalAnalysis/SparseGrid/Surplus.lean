/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.NumericalAnalysis.SparseGrid.Hierarchical
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.TangentCone.Pi

/-!
# Hierarchical surpluses on sparse grids

The hierarchical surplus `v_{l,i}` of a function `u` on the unit cube, for a level vector `l` and
an index vector `i`, is the tensor product of the stencils `[-1/2, 1, -1/2]` with mesh widths
`2^{-lⱼ}`, applied to `u` at the grid point `x_{l,i} = (iⱼ 2^{-lⱼ})ⱼ`. For continuous `u` that
vanish on the boundary of the cube, the surpluses with `lⱼ ≥ 1` and odd `iⱼ` are the coefficients of
`u` in the hierarchical basis of tensor-product hat functions.

In one direction the stencil is `-1/2` times a second difference, so the mean value theorem for
second differences applies to each direction in turn: a tensor-product stencil of a `C^{2n}`
function is `(-1/2)ⁿ` times its `2n`-th derivative, twice in each direction, at an intermediate
point. For the surplus this gives, for `u` of class `C^{2d}` on the closed cube and an interior grid
point, `|v_{l,i}| ≤ 2^{-d} 2^{-2|l|₁} |u|_{2,∞}`, where `|u|_{2,∞}` is the supremum of
`|∂^{2d} u / ∂x₁² ⋯ ∂x_d²|` over the cube. No boundary condition on `u` is needed.

## Main definitions

* `TauCeti.stencilWeight`: the weights `(-1/2, 1, -1/2)`.
* `TauCeti.surplus u l i`: the hierarchical surplus `v_{l,i}`.
* `TauCeti.mixedSecondDerivative u x`: the mixed derivative `∂^{2d} u / ∂x₁² ⋯ ∂x_d²` within the
  closed unit cube.
* `TauCeti.mixedSupSeminorm u`: the supremum `|u|_{2,∞}` of its absolute value over the cube.

## Main results

* `TauCeti.sum_stencilWeight_mul`: summing against the stencil weights is `-1/2` times a second
  difference.
* `TauCeti.exists_sum_prod_stencilWeight_mul_eq`: the mean value theorem for tensor-product
  stencils, for real functions on a normed space and arbitrary directions.
* `TauCeti.surplus_add`, `TauCeti.surplus_const_smul`, `TauCeti.surplus_prod`,
  `TauCeti.surplus_const`: the surplus is linear, multiplicative on products of functions of one
  variable each, and zero on constants in positive dimension.
* `TauCeti.mixedSecondDerivative_of_notMem`: the mixed derivative is zero outside the cube.
* `TauCeti.eNorm_mixedSecondDerivative_le`: the mixed derivative is at most `|u|_{2,∞}` in absolute
  value.
* `TauCeti.mixedSecondDerivative_add`, `TauCeti.mixedSecondDerivative_const_smul`,
  `TauCeti.mixedSupSeminorm_const_smul`: linearity of the mixed derivative, where additivity is for
  functions of class `C^{2d}` on the cube, and homogeneity of its supremum.
* `ContDiffOn.continuousOn_mixedSecondDerivative`, `ContDiffOn.mixedSupSeminorm_lt_top`: for `u` of
  class `C^{2d}` on the cube the mixed derivative is continuous there and `|u|_{2,∞}` is finite.
* `TauCeti.exists_surplus_eq`: the mean value form of the surplus.
* `TauCeti.enorm_surplus_le`: the bound `|v_{l,i}| ≤ 2^{-d} 2^{-2|l|₁} |u|_{2,∞}`.

## References

* H.-J. Bungartz, M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269, §3:
  (3.3), p. 155, (3.23) and Lemma 3.2, p. 159, and Lemma 3.3, p. 160. The proof there integrates by
  parts and assumes that `u` vanishes on the boundary; the mean value argument here does not.
-/

public section

open Set Function
open scoped ENNReal

namespace TauCeti

variable {d : ℕ}

/-- The weights `(-1/2, 1, -1/2)` of the one-dimensional hierarchical stencil, at the offsets
`-1`, `0`, `1`. -/
noncomputable def stencilWeight : Fin 3 → ℝ := ![-1 / 2, 1, -1 / 2]

/-- The defining formula of the stencil weights. -/
theorem stencilWeight_def : stencilWeight = ![-1 / 2, 1, -1 / 2] := (rfl)

/-- Summing against the stencil weights gives minus one half of the second difference. -/
theorem sum_stencilWeight_mul (g : Fin 3 → ℝ) :
    ∑ k, stencilWeight k * g k = -(1 / 2) * (g 2 + g 0 - 2 * g 1) := by
  simp only [stencilWeight_def, Fin.sum_univ_three, Matrix.cons_val]
  ring

section MeanValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The mean value theorem for the stencil `(-1/2, 1, -1/2)` in one direction `v`, applied to a
finite linear combination of values of a `C²` function. -/
private theorem exists_sum_stencilWeight_mul_sum_eq {ι : Type*} [Fintype ι] (hs : UniqueDiffOn ℝ s)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f s) (c : ι → ℝ) (p : ι → E) (v : E)
    (hp : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, p i + t • v ∈ s) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, ∑ k : Fin 3, stencilWeight k * ∑ i, c i * f (p i + ((k : ℝ) - 1) • v) =
      -(1 / 2) * ∑ i, c i *
        fderivWithin ℝ (fun y ↦ fderivWithin ℝ f s y v) s (p i + t • v) v := by
  have hline (i : ι) {g : E → ℝ} (hg : DifferentiableOn ℝ g s) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ ↦ g (p i + r • v)) (fderivWithin ℝ g s (p i + t • v) v)
        (Icc (-1) 1) t := by
    have h : HasDerivAt (fun r : ℝ ↦ p i + r • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add (p i)
    exact (hg _ (hp i t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t h.hasDerivWithinAt (hp i)
  have hsum {g : E → ℝ} (hg : DifferentiableOn ℝ g s) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ ↦ ∑ i, c i * g (p i + r • v))
        (∑ i, c i * fderivWithin ℝ g s (p i + t • v) v) (Icc (-1) 1) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hline i hg ht).const_mul (c i)
  have hf' : DifferentiableOn ℝ (fun y ↦ fderivWithin ℝ f s y v) s :=
    ((hf.fderivWithin hs (m := 1) (by norm_num)).clm_apply contDiffOn_const).differentiableOn
      one_ne_zero
  have hf₀ := hf.differentiableOn two_ne_zero
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_add_sub_two_mul_eq (x := 0) (h := 1)
    (f := fun r ↦ ∑ i, c i * f (p i + r • v)) one_pos
    (fun t ht ↦ (hsum hf₀ (by simpa using ht)).continuousWithinAt.mono (by simp))
    (fun t ht ↦ (hsum hf₀ (Ioo_subset_Icc_self (by simpa using ht))).hasDerivAt
      (Icc_mem_nhds (by simpa using ht.1) (by simpa using ht.2)))
    (fun t ht ↦ (hsum hf' (Ioo_subset_Icc_self (by simpa using ht))).hasDerivAt
      (Icc_mem_nhds (by simpa using ht.1) (by simpa using ht.2)))
  refine ⟨t, by simpa using ht, ?_⟩
  rw [sum_stencilWeight_mul, ← one_mul (∑ i, _ * fderivWithin ℝ _ s _ v), ← one_pow 2, ← h]
  norm_num

/-- A derivative of order `2 (n + 1)`, twice in each of the directions `v₀, …, vₙ`, is the
derivative of order `2 n`, twice in each of `v₀, …, vₙ₋₁`, of the second derivative in the
direction `vₙ`. -/
private theorem iteratedFDerivWithin_two_mul_succ_apply {n : ℕ} (hs : UniqueDiffOn ℝ s)
    {f : E → ℝ} (hf : ContDiffOn ℝ (2 * n + 1 + 1 : ℕ) f s) (v : Fin (n + 1) → E) {y : E}
    (hy : y ∈ s) :
    iteratedFDerivWithin ℝ (2 * (n + 1)) f s y (fun k ↦ v ⟨k / 2, by omega⟩) =
      iteratedFDerivWithin ℝ (2 * n) (fun y ↦ fderivWithin ℝ
        (fun z ↦ fderivWithin ℝ f s z (v (Fin.last n))) s y (v (Fin.last n))) s y
        (fun k ↦ v (Fin.castSucc ⟨k / 2, by omega⟩)) := by
  have hf₁ : ContDiffOn ℝ (2 * n + 1 : ℕ) (fun y ↦ fderivWithin ℝ f s y (v (Fin.last n))) s :=
    (hf.fderivWithin hs le_rfl).clm_apply contDiffOn_const
  have hsnoc : Fin.snoc (α := fun _ ↦ E) (Fin.snoc (α := fun _ ↦ E)
      (fun k : Fin (2 * n) ↦ v (Fin.castSucc ⟨k / 2, by omega⟩)) (v (Fin.last n)))
      (v (Fin.last n)) = fun k : Fin (2 * n + 1 + 1) ↦ v ⟨k / 2, by omega⟩ := by
    refine funext fun k ↦ Fin.lastCases ?_ (fun k ↦ Fin.lastCases ?_ (fun k ↦ ?_) k) k
    · rw [Fin.snoc_last]
      exact congrArg v (Fin.ext (by simp; omega))
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact congrArg v (Fin.ext (by simp))
    · simp
  rw [ContDiffWithinAt.iteratedFDerivWithin_fderivWithin_apply_eq_iteratedFDerivWithin_snoc
      (mod_cast hf₁ y hy) hs hy,
    ContDiffWithinAt.iteratedFDerivWithin_fderivWithin_apply_eq_iteratedFDerivWithin_snoc
      (mod_cast hf y hy) hs hy, hsnoc]
  -- The orders `2 * (n + 1)` and `2 * n + 1 + 1` are equal by the definition of multiplication.
  rfl

/-- **Mean value theorem for tensor-product stencils.** Let `f` be a real function of class `C^{2n}`
on a set `s` with unique derivatives, and suppose that `s` contains the points `x + ∑ⱼ tⱼ vⱼ` with
`tⱼ ∈ [-1, 1]`. Then the tensor product of the stencils `(-1/2, 1, -1/2)` in the directions
`v₁, …, vₙ` at `x` is `(-1/2)ⁿ` times the `2n`-th derivative of `f` within `s`, twice in each
direction, at one of these points. -/
theorem exists_sum_prod_stencilWeight_mul_eq {n : ℕ} (hs : UniqueDiffOn ℝ s) {f : E → ℝ}
    (hf : ContDiffOn ℝ (2 * n) f s) {x : E} {v : Fin n → E}
    (hx : ∀ t ∈ Icc (-1 : Fin n → ℝ) 1, x + ∑ j, t j • v j ∈ s) :
    ∃ t ∈ Icc (-1 : Fin n → ℝ) 1,
      ∑ σ : Fin n → Fin 3, (∏ j, stencilWeight (σ j)) * f (x + ∑ j, ((σ j : ℝ) - 1) • v j) =
        (-(1 / 2)) ^ n * iteratedFDerivWithin ℝ (2 * n) f s (x + ∑ j, t j • v j)
          (fun k ↦ v ⟨k / 2, by omega⟩) := by
  induction n generalizing f x with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    have hf' : ContDiffOn ℝ (2 * n + 1 + 1 : ℕ) f s := by exact_mod_cast hf
    have hgrid (σ : Fin n → Fin 3) : (fun j ↦ (σ j : ℝ) - 1) ∈ Icc (-1 : Fin n → ℝ) 1 := by
      refine ⟨fun j ↦ by simp, fun j ↦ ?_⟩
      have : (σ j : ℝ) ≤ 2 := mod_cast Nat.le_of_lt_succ (σ j).isLt
      simpa using by linarith
    have hsnoc {r : Fin n → ℝ} (hr : r ∈ Icc (-1 : Fin n → ℝ) 1) {t : ℝ}
        (ht : t ∈ Icc (-1 : ℝ) 1) :
        Fin.snoc (α := fun _ ↦ ℝ) r t ∈ Icc (-1 : Fin (n + 1) → ℝ) 1 :=
      ⟨fun j ↦ Fin.lastCases (by simpa using ht.1) (fun j ↦ by simpa using hr.1 j) j,
        fun j ↦ Fin.lastCases (by simpa using ht.2) (fun j ↦ by simpa using hr.2 j) j⟩
    have hmem {r : Fin n → ℝ} (hr : r ∈ Icc (-1 : Fin n → ℝ) 1) {t : ℝ}
        (ht : t ∈ Icc (-1 : ℝ) 1) :
        x + t • v (Fin.last n) + ∑ j, r j • v j.castSucc ∈ s := by
      simpa [Fin.sum_univ_castSucc, add_assoc, add_comm] using hx _ (hsnoc hr ht)
    have hf₂ : ContDiffOn ℝ (2 * n : ℕ) (fun y ↦ fderivWithin ℝ
        (fun z ↦ fderivWithin ℝ f s z (v (Fin.last n))) s y (v (Fin.last n))) s :=
      (((hf'.fderivWithin hs le_rfl).clm_apply contDiffOn_const).fderivWithin hs
        le_rfl).clm_apply contDiffOn_const
    -- The mean value theorem in the last direction, for the stencil sum in the other directions.
    obtain ⟨t, ht, h⟩ := exists_sum_stencilWeight_mul_sum_eq hs
      (hf'.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * n + 1 + 1)))
      (fun σ : Fin n → Fin 3 ↦ ∏ j, stencilWeight (σ j))
      (fun σ ↦ x + ∑ j, ((σ j : ℝ) - 1) • v j.castSucc) (v (Fin.last n))
      fun σ t ht ↦ by simpa [add_right_comm] using hmem (hgrid σ) ht
    replace ht := Ioo_subset_Icc_self ht
    obtain ⟨r, hr, h'⟩ := ih (x := x + t • v (Fin.last n)) (v := fun j ↦ v j.castSucc)
      (by exact_mod_cast hf₂) fun r hr ↦ hmem hr ht
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) r t, hsnoc hr ht, ?_⟩
    have hξ : x + ∑ j, Fin.snoc (α := fun _ ↦ ℝ) r t j • v j =
        x + t • v (Fin.last n) + ∑ j, r j • v j.castSucc := by
      simp [Fin.sum_univ_castSucc, add_assoc, add_comm]
    rw [hξ, iteratedFDerivWithin_two_mul_succ_apply hs hf' v (hmem hr ht), pow_succ', mul_assoc,
      ← h', ← (Fin.snocEquiv fun _ ↦ Fin 3).sum_comp, Fintype.sum_prod_type]
    simp only [add_right_comm x (t • _), ← h, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun k ↦ Fintype.sum_congr _ _ fun σ ↦ ?_
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, add_assoc]
    ring

end MeanValue

/-! ### The surplus -/

/-- The hierarchical surplus `v_{l,i}` of `u`: the tensor product of the stencils
`[-1/2, 1, -1/2]` with mesh widths `2^{-lⱼ}`, applied to `u` at the grid point
`x_{l,i} = (iⱼ 2^{-lⱼ})ⱼ`. -/
noncomputable def surplus (u : (Fin d → ℝ) → ℝ) (l i : Fin d → ℕ) : ℝ :=
  ∑ σ : Fin d → Fin 3, (∏ j, stencilWeight (σ j)) *
    u (fun j ↦ ((i j : ℝ) + (σ j : ℝ) - 1) / (2 : ℝ) ^ l j)

/-- The defining formula of the hierarchical surplus. -/
theorem surplus_def (u : (Fin d → ℝ) → ℝ) (l i : Fin d → ℕ) :
    surplus u l i = ∑ σ : Fin d → Fin 3, (∏ j, stencilWeight (σ j)) *
      u (fun j ↦ ((i j : ℝ) + (σ j : ℝ) - 1) / (2 : ℝ) ^ l j) := (rfl)

/-- The surplus is additive in the function. -/
theorem surplus_add (u w : (Fin d → ℝ) → ℝ) (l i : Fin d → ℕ) :
    surplus (u + w) l i = surplus u l i + surplus w l i := by
  simp only [surplus_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The surplus commutes with multiplication by constants. -/
theorem surplus_const_smul (c : ℝ) (u : (Fin d → ℝ) → ℝ) (l i : Fin d → ℕ) :
    surplus (c • u) l i = c * surplus u l i := by
  simp only [surplus_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm c]

/-- The surplus of a product of functions of one variable each is the product of `-1/2` times their
second differences. -/
theorem surplus_prod (g : Fin d → ℝ → ℝ) (l i : Fin d → ℕ) :
    surplus (fun x ↦ ∏ j, g j (x j)) l i =
      ∏ j, -(1 / 2) * (g j ((i j + 1) / 2 ^ l j) + g j ((i j - 1) / 2 ^ l j) -
        2 * g j (i j / 2 ^ l j)) := by
  have h (j : Fin d) : -(1 / 2) * (g j ((i j + 1) / 2 ^ l j) + g j ((i j - 1) / 2 ^ l j) -
      2 * g j (i j / 2 ^ l j)) =
        ∑ k : Fin 3, stencilWeight k * g j (((i j : ℝ) + (k : ℝ) - 1) / 2 ^ l j) := by
    rw [sum_stencilWeight_mul]
    norm_num [add_sub_assoc]
  simp only [h, Finset.prod_univ_sum, Fintype.piFinset_univ, surplus_def, Finset.prod_mul_distrib]

/-- In positive dimension the surplus of a constant function is zero. -/
@[simp]
theorem surplus_const [NeZero d] (c : ℝ) (l i : Fin d → ℕ) : surplus (fun _ ↦ c) l i = 0 := by
  have h : (fun _ : Fin d → ℝ ↦ c) = c • fun x ↦ ∏ j, (fun _ ↦ 1 : Fin d → ℝ → ℝ) j (x j) := by
    ext
    simp
  rw [h, surplus_const_smul, surplus_prod]
  norm_num [NeZero.ne d]

/-! ### The mixed derivative and its supremum -/

/-- The mixed derivative `∂^{2d} u / ∂x₁² ⋯ ∂x_d²` of `u` within the closed unit cube. -/
noncomputable def mixedSecondDerivative (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (2 * d) u (Icc 0 1) x (fun k ↦ Pi.single ⟨k.val / 2, by omega⟩ 1)

/-- The defining formula of the mixed derivative. -/
theorem mixedSecondDerivative_def (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    mixedSecondDerivative u x = iteratedFDerivWithin ℝ (2 * d) u (Icc 0 1) x
      (fun k ↦ Pi.single ⟨k.val / 2, by omega⟩ 1) := (rfl)

/-- The supremum `|u|_{2,∞}` of the absolute value of the mixed derivative
`∂^{2d} u / ∂x₁² ⋯ ∂x_d²` over the closed unit cube. -/
noncomputable def mixedSupSeminorm (u : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Icc (0 : Fin d → ℝ) 1, ‖mixedSecondDerivative u x‖ₑ

/-- The defining formula of `|u|_{2,∞}`. -/
theorem mixedSupSeminorm_def (u : (Fin d → ℝ) → ℝ) :
    mixedSupSeminorm u = ⨆ x ∈ Icc (0 : Fin d → ℝ) 1, ‖mixedSecondDerivative u x‖ₑ := (rfl)

private theorem uniqueDiffOn_cube : UniqueDiffOn ℝ (Icc (0 : Fin d → ℝ) 1) :=
  uniqueDiffOn_pi_Icc fun _ ↦ zero_lt_one

/-- The mixed derivative is zero outside the cube. -/
theorem mixedSecondDerivative_of_notMem (u : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hx : x ∉ Icc 0 1) : mixedSecondDerivative u x = 0 := by
  rw [mixedSecondDerivative_def]
  cases d with
  | zero => exact (hx (by simp)).elim
  | succ d =>
    refine (iteratedFDerivWithin_succ_apply_left (n := 2 * d + 1) _).trans ?_
    rw [fderivWithin_zero_of_notMem_closure (by rwa [isClosed_Icc.closure_eq])]
    simp

/-- The mixed derivative is bounded by `|u|_{2,∞}`, at every point of the space. -/
theorem eNorm_mixedSecondDerivative_le (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ‖mixedSecondDerivative u x‖ₑ ≤ mixedSupSeminorm u := by
  by_cases hx : x ∈ Icc 0 1
  · rw [mixedSupSeminorm_def]
    exact le_iSup₂ (f := fun x _ ↦ ‖mixedSecondDerivative u x‖ₑ) x hx
  · simp [mixedSecondDerivative_of_notMem u hx]

/-- The mixed derivative commutes with multiplication by constants. -/
theorem mixedSecondDerivative_const_smul (c : ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    mixedSecondDerivative (c • u) x = c * mixedSecondDerivative u x := by
  by_cases hx : x ∈ Icc 0 1
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [mixedSecondDerivative_def]
    · have h : c • u = (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : ℝ ≃L[ℝ] ℝ) ∘ u := by
        ext
        simp [Units.smul_def]
      rw [mixedSecondDerivative_def, h,
        ContinuousLinearEquiv.iteratedFDerivWithin_comp_left _ _ uniqueDiffOn_cube hx]
      simp [mixedSecondDerivative_def, Units.smul_def]
  · simp [mixedSecondDerivative_of_notMem _ hx]

/-- `|c u|_{2,∞} = |c| |u|_{2,∞}`. -/
theorem mixedSupSeminorm_const_smul (c : ℝ) (u : (Fin d → ℝ) → ℝ) :
    mixedSupSeminorm (c • u) = ‖c‖ₑ * mixedSupSeminorm u := by
  simp only [mixedSupSeminorm_def, mixedSecondDerivative_const_smul, eNorm_mul, ENNReal.mul_iSup]

/-- The mixed derivative is additive on functions of class `C^{2d}` on the cube. -/
theorem mixedSecondDerivative_add {u w : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ (2 * d) u (Icc 0 1))
    (hw : ContDiffOn ℝ (2 * d) w (Icc 0 1)) (x : Fin d → ℝ) :
    mixedSecondDerivative (u + w) x = mixedSecondDerivative u x + mixedSecondDerivative w x := by
  by_cases hx : x ∈ Icc 0 1
  · simp only [mixedSecondDerivative_def]
    rw [iteratedFDerivWithin_add_apply (mod_cast hu x hx) (mod_cast hw x hx) uniqueDiffOn_cube hx,
      add_apply]
  · simp [mixedSecondDerivative_of_notMem _ hx]

/-- For `u` of class `C^{2d}` on the closed cube, the mixed derivative is continuous there. -/
theorem _root_.ContDiffOn.continuousOn_mixedSecondDerivative {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ (2 * d) u (Icc 0 1)) : ContinuousOn (mixedSecondDerivative u) (Icc 0 1) :=
  ((ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp_continuousOn
    (hu.continuousOn_iteratedFDerivWithin (by norm_cast) uniqueDiffOn_cube)).congr
      fun x _ ↦ mixedSecondDerivative_def u x

/-- For `u` of class `C^{2d}` on the closed cube, `|u|_{2,∞}` is finite. -/
theorem _root_.ContDiffOn.mixedSupSeminorm_lt_top {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiffOn ℝ (2 * d) u (Icc 0 1)) : mixedSupSeminorm u < ∞ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn_mixedSecondDerivative
  rw [mixedSupSeminorm_def]
  exact (iSup₂_le fun x hx ↦ (Real.eNorm_eq_ofReal_abs _).trans_le
    (ENNReal.ofReal_le_ofReal (hC x hx))).trans_lt ENNReal.ofReal_lt_top

/-! ### The surplus bound -/

/-- The product of the mesh widths `2^{-lⱼ}`, each taken twice. -/
private theorem prod_mesh_doubled (l : Fin d → ℕ) :
    ∏ k : Fin (2 * d), ((2 : ℝ) ^ l ⟨k / 2, by omega⟩)⁻¹ = (2 : ℝ) ^ (-2 * ∑ j, (l j : ℤ)) := by
  rw [← (finProdFinEquiv.trans (finCongr (mul_comm d 2))).prod_comp, Fintype.prod_prod_type]
  have h (j : Fin d) (k : Fin 2) :
      (⟨(finProdFinEquiv.trans (finCongr (mul_comm d 2)) (j, k) : ℕ) / 2, by omega⟩ : Fin d) = j :=
    Fin.ext (by simp; omega)
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [neg_mul, zpow_neg, mul_comm, zpow_mul, ← Nat.cast_sum, zpow_natCast, inv_pow]
  norm_cast

/-- The cell of an interior grid point lies in the closed unit cube. -/
private theorem cell_subset {l i : Fin d → ℕ} (hi : ∀ j, i j ∈ Ioo 0 (2 ^ l j)) :
    Icc (fun j ↦ ((i j : ℝ) - 1) / 2 ^ l j) (fun j ↦ ((i j : ℝ) + 1) / 2 ^ l j) ⊆ Icc 0 1 := by
  refine Icc_subset_Icc (fun j ↦ div_nonneg ?_ (by positivity))
    fun j ↦ (div_le_one (by positivity)).2 ?_
  · exact sub_nonneg.2 (mod_cast (hi j).1)
  · exact_mod_cast (hi j).2

/-- **Mean value form of the hierarchical surplus.** If `u` is of class `C^{2d}` on the closed cube
and `0 < iⱼ < 2^{lⱼ}` for all `j`, then the surplus is `(-1)^d 2^{-d} 2^{-2|l|₁}` times the mixed
derivative `∂^{2d} u / ∂x₁² ⋯ ∂x_d²` at some point of the cell with sides
`[(iⱼ - 1) 2^{-lⱼ}, (iⱼ + 1) 2^{-lⱼ}]`. -/
theorem exists_surplus_eq {u : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ (2 * d) u (Icc 0 1))
    {l i : Fin d → ℕ} (hi : ∀ j, i j ∈ Ioo 0 (2 ^ l j)) :
    ∃ y ∈ Icc (fun j ↦ ((i j : ℝ) - 1) / 2 ^ l j) (fun j ↦ ((i j : ℝ) + 1) / 2 ^ l j),
      surplus u l i = (-1) ^ d * ((2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ (-2 * ∑ j, (l j : ℤ))) *
        mixedSecondDerivative u y := by
  have hpos (j : Fin d) : (0 : ℝ) < 2 ^ l j := by positivity
  -- The points `x_{l,i} + ∑ⱼ tⱼ 2^{-lⱼ} eⱼ`.
  have hpt (t : Fin d → ℝ) : (fun j ↦ (i j : ℝ) / 2 ^ l j) +
      ∑ j, t j • ((2 : ℝ) ^ l j)⁻¹ • (Pi.single j 1 : Fin d → ℝ) =
        fun j ↦ ((i j : ℝ) + t j) / 2 ^ l j := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, div_eq_mul_inv, add_mul]
  have hcell {t : Fin d → ℝ} (ht : t ∈ Icc (-1) 1) : (fun j ↦ ((i j : ℝ) + t j) / 2 ^ l j) ∈
      Icc (fun j ↦ ((i j : ℝ) - 1) / 2 ^ l j) (fun j ↦ ((i j : ℝ) + 1) / 2 ^ l j) :=
    ⟨fun j ↦ div_le_div_of_nonneg_right (add_le_add_right (ht.1 j) _) (hpos j).le,
      fun j ↦ div_le_div_of_nonneg_right (add_le_add_right (ht.2 j) _) (hpos j).le⟩
  obtain ⟨t, ht, h⟩ := exists_sum_prod_stencilWeight_mul_eq uniqueDiffOn_cube hu
    (x := fun j ↦ (i j : ℝ) / 2 ^ l j) (v := fun j ↦ ((2 : ℝ) ^ l j)⁻¹ • Pi.single j 1)
    fun t ht ↦ hpt t ▸ cell_subset hi (hcell ht)
  refine ⟨_, hcell ht, ?_⟩
  simp only [hpt, ← add_sub_assoc] at h
  rw [surplus_def, h, ContinuousMultilinearMap.map_smul_univ, prod_mesh_doubled,
    mixedSecondDerivative_def, neg_pow, one_div, inv_pow, zpow_neg, zpow_natCast, smul_eq_mul]
  ring

/-- **Hierarchical surplus bound.** If `u` is of class `C^{2d}` on the closed unit cube and
`0 < iⱼ < 2^{lⱼ}` for all `j`, then `|v_{l,i}| ≤ 2^{-d} 2^{-2|l|₁} |u|_{2,∞}`. The indices
`i ∈ hierarchicalIndices l` satisfy this condition (`mem_Ioo_of_mem_hierarchicalIndices`), and no
boundary condition on `u` is needed. -/
theorem enorm_surplus_le (u : (Fin d → ℝ) → ℝ) (hu : ContDiffOn ℝ (2 * d) u (Icc 0 1))
    (l i : Fin d → ℕ) (hi : ∀ j, i j ∈ Ioo 0 (2 ^ l j)) :
    ‖surplus u l i‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ (-2 * ∑ j, (l j : ℤ))) *
        mixedSupSeminorm u := by
  obtain ⟨y, -, h⟩ := exists_surplus_eq hu hi
  rw [h, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_pos (by positivity)]
  gcongr
  exact eNorm_mixedSecondDerivative_le u y

end TauCeti

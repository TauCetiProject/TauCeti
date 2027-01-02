/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.WeightMomentNormSq
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Minimal degeneracy of the norm square of a weight moment map

Let `E` be a real inner product space, `W ⊆ E` a subspace, `ν ∈ E`, and `w i ∈ E`, for `i` in a
finite type `ι`, weights. In symplectic slice coordinates near an orbit, the norm square of a torus
moment map is the polynomial

`p(η, z) = ‖u(η, z)‖²`, with residual `u(η, z) = ν + η + ∑ ‖zᵢ‖² wᵢ`,

on `W × ℂ^ι` (see `TauCeti.exists_mul_abs_sub_pow_three_le_norm_fderiv_pow_four` for its
Łojasiewicz inequality). Its critical points are degenerate in general, but Kirwan showed that the
norm square of a moment map is *minimally degenerate*: along each critical set `C` there is a
submanifold `Σ ⊇ C` on which the function attains its minimum exactly on `C`, and whose tangent
space at each point of `C` is a maximal subspace on which the Hessian is positive semidefinite.
Kirwan's Morse theory of the norm-square stratification rests on this property. This file proves
it for `p`, near every critical point `x₀`, with residual `b = u(x₀)`.

* **The critical set.** The derivatives and the critical set of `p` are computed in
  `TauCeti.Analysis.Calculus.WeightMomentNormSq`: `x` is critical exactly when `u(x) ⊥ W` and
  `⟪u(x), wᵢ⟫ zᵢ = 0` for every `i` (`TauCeti.fderiv_norm_add_sum_smul_sq_eq_zero_iff`). Near `x₀`,
  the critical points are exactly the points with `u(x) = b` and `zᵢ = 0` whenever `⟪b, wᵢ⟫ ≠ 0`
  (`TauCeti.eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff`); in particular the critical value
  is locally constant.
* **The minimizing subspace.** On the linear subspace `Σ` of the points with `zᵢ = 0` whenever
  `⟪b, wᵢ⟫ < 0`, `p` is bounded below by `p(x₀)`
  (`TauCeti.norm_add_sum_smul_sq_le_of_fderiv_eq_zero`), and near `x₀` the points of `Σ` where this
  minimum is attained are exactly the critical points of `p`
  (`TauCeti.eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq`).
* **The Hessian.** At every point the Hessian of `p` is
  `v ↦ 2 ‖v.1 + ∑ 2 ⟪zᵢ, vᵢ⟫ wᵢ‖² + 4 ∑ ‖vᵢ‖² ⟪u, wᵢ⟫`
  (`TauCeti.hessianQuadraticForm_norm_add_sum_smul_sq_apply`). It is positive semidefinite on `Σ`
  and, at a critical point, negative definite on the complementary coordinate directions `zᵢ` with
  `⟪b, wᵢ⟫ < 0`. So the Morse index of `p` at `x₀` is twice the number of weights pairing negatively
  with `b` (`TauCeti.morseIndex_norm_add_sum_smul_sq`), and `Σ` is a maximal subspace on which the
  Hessian is positive semidefinite
  (`TauCeti.finrank_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq`,
  `TauCeti.eq_of_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq`), whose dimension
  is that of `W × ℂ^ι` minus the Morse index
  (`TauCeti.finrank_add_morseIndex_norm_add_sum_smul_sq`).
* **Pulling back along a submersion.** In slice coordinates the norm square of a moment map is
  `p ∘ Φ` for a map `Φ` whose derivative has a continuous right inverse. Minimal degeneracy passes
  to `p ∘ Φ` along `Φ⁻¹ Σ`: near a critical point `x`, the function is bounded below by its value at
  `x` there (`TauCeti.eventually_le_of_eventuallyEq_norm_add_sum_smul_sq_comp`), its critical
  points are the points of `Φ⁻¹ Σ` where it takes that value
  (`TauCeti.eventually_fderiv_eq_zero_iff_of_eventuallyEq_norm_add_sum_smul_sq_comp`), and the
  preimage of `Σ` under `DΦ(x)` is a maximal subspace on which the Hessian is positive
  semidefinite (`TauCeti.hessianQuadraticForm_nonneg_of_eventuallyEq_norm_add_sum_smul_sq_comp`,
  `TauCeti.finrank_comap_add_morseIndex_of_eventuallyEq_norm_add_sum_smul_sq_comp`). The critical
  points of `f` near `x` all have the residual `u(Φ x)`
  (`TauCeti.eventually_add_sum_smul_eq_of_eventuallyEq_norm_add_sum_smul_sq_comp`), so the
  subspace `Σ` of `x` is also the subspace of each of them.

Here `ℂ` is a real inner product space, `⟪z, z'⟫ = re (conj z * z')`.

## References

* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984 (minimally degenerate functions, and the minimal
  degeneracy of the norm square of a moment map).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (the local normal form of the norm square of a moment map).
-/

public section

noncomputable section

open Filter Finset Module Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {W : Submodule ℝ E} {ν : E} {w : ι → E}

/-! ### The minimizing subspace -/

omit [Fintype ι] in
/-- If `zᵢ = 0` whenever `⟪b, wᵢ⟫ < 0`, then every term `‖zᵢ‖² ⟪b, wᵢ⟫` is nonnegative. -/
private theorem sq_norm_mul_inner_nonneg {b : E} {z : ι → ℂ} (h : ∀ i, ⟪b, w i⟫ < 0 → z i = 0)
    (i : ι) : 0 ≤ ‖z i‖ ^ 2 * ⟪b, w i⟫ := by
  rcases lt_or_ge ⟪b, w i⟫ 0 with hi | hi
  · simp [h i hi]
  · exact mul_nonneg (sq_nonneg _) hi

/-- If `zᵢ = 0` whenever `⟪b, wᵢ⟫ < 0`, then `∑ ‖zᵢ‖² ⟪b, wᵢ⟫` is nonnegative. -/
private theorem sum_sq_norm_mul_inner_nonneg {b : E} {z : ι → ℂ}
    (h : ∀ i, ⟪b, w i⟫ < 0 → z i = 0) : 0 ≤ ∑ i, ‖z i‖ ^ 2 * ⟪b, w i⟫ :=
  Finset.sum_nonneg fun i _ ↦ sq_norm_mul_inner_nonneg h i

/-- **The norm square of a weight moment map is minimal on `Σ`.** If `x₀` is a critical point of
`p = ‖u‖²`, with residual `b = u(x₀)`, then `p ≥ p(x₀)` on the linear subspace `Σ` of the points
whose coordinates `zᵢ` vanish whenever `⟪b, wᵢ⟫ < 0`. -/
theorem norm_add_sum_smul_sq_le_of_fderiv_eq_zero {x₀ x : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (hx : ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0 → x.2 i = 0) :
    ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 ≤ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 := by
  rw [norm_add_sum_smul_sq_eq_of_fderiv_eq_zero hx₀ x]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    (mul_nonneg zero_le_two (sum_sq_norm_mul_inner_nonneg hx))

/-- **The minimum of the norm square of a weight moment map on `Σ`.** If `x₀` is a critical point
of `p = ‖u‖²`, with residual `b = u(x₀)`, and `x` lies in the linear subspace `Σ` of the points
whose coordinates `zᵢ` vanish whenever `⟪b, wᵢ⟫ < 0`, then `p(x) = p(x₀)` exactly when `u(x) = b`
and `zᵢ = 0` whenever `⟪b, wᵢ⟫ ≠ 0`. -/
theorem norm_add_sum_smul_sq_eq_iff_of_fderiv_eq_zero {x₀ x : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (hx : ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0 → x.2 i = 0) :
    ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 = ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 ↔
      ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i = ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i ∧
        ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ ≠ 0 → x.2 i = 0 := by
  set a := ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  -- `p(x) - p(x₀)` is the sum of the two nonnegative terms `‖a - b‖²` and
  -- `2 ∑ ‖zᵢ‖² ⟪b, wᵢ⟫`, so it vanishes exactly when both do.
  have h0 := add_eq_zero_iff_of_nonneg_left (sq_nonneg ‖a - b‖)
    (mul_nonneg zero_le_two (sum_sq_norm_mul_inner_nonneg hx))
  rw [norm_add_sum_smul_sq_eq_of_fderiv_eq_zero hx₀ x, add_assoc, add_eq_left, h0]
  simp [sub_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_norm_mul_inner_nonneg hx i,
    or_iff_not_imp_right]

/-- **Minimal degeneracy of the norm square of a weight moment map.** Near a critical point `x₀`
of `p = ‖u‖²`, with residual `b = u(x₀)`, the critical points of `p` are exactly the points of the
linear subspace `Σ = {x | zᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}` at which `p` takes its minimum value
`p(x₀)` on `Σ` (`TauCeti.norm_add_sum_smul_sq_le_of_fderiv_eq_zero`). -/
theorem eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀,
      fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x = 0 ↔
        (∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0 → x.2 i = 0) ∧
          ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 = ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 := by
  filter_upwards [eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff hx₀] with x hx
  rw [hx]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h.2 i hi.ne, ?_⟩, fun ⟨hS, h⟩ ↦ ?_⟩
  · exact (norm_add_sum_smul_sq_eq_iff_of_fderiv_eq_zero hx₀ fun i hi ↦ h.2 i hi.ne).2 h
  · exact (norm_add_sum_smul_sq_eq_iff_of_fderiv_eq_zero hx₀ hS).1 h

/-! ### The Hessian and the Morse index -/

/-- **The Hessian of the norm square of a weight moment map.** At every point `x = (η, z)`, with
residual `u = u(x)`, the Hessian of `p = ‖u‖²` is
`v ↦ 2 ‖v.1 + ∑ 2 ⟪zᵢ, vᵢ⟫ wᵢ‖² + 4 ∑ ‖vᵢ‖² ⟪u, wᵢ⟫`. -/
theorem hessianQuadraticForm_norm_add_sum_smul_sq_apply (x v : W × (ι → ℂ)) :
    hessianQuadraticForm (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v =
      2 * ‖(v.1 : E) + ∑ i, (2 * ⟪x.2 i, v.2 i⟫) • w i‖ ^ 2 +
        4 * ∑ i, ‖v.2 i‖ ^ 2 * ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ := by
  rw [hessianQuadraticForm_apply, fderiv_fderiv_norm_add_sum_smul_sq_apply]

/-- **The Hessian is positive semidefinite on `Σ`.** At every point `x`, with residual `u = u(x)`,
the Hessian of `p = ‖u‖²` is nonnegative on the vectors `v` whose coordinates `vᵢ` vanish whenever
`⟪u, wᵢ⟫ < 0`. -/
theorem hessianQuadraticForm_norm_add_sum_smul_sq_nonneg {x v : W × (ι → ℂ)}
    (hv : ∀ i, ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ < 0 → v.2 i = 0) :
    0 ≤ hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v := by
  rw [hessianQuadraticForm_norm_add_sum_smul_sq_apply]
  exact add_nonneg (by positivity) (mul_nonneg zero_le_four (sum_sq_norm_mul_inner_nonneg hv))

/-- **The Hessian is negative definite on the descending directions.** At a critical point `x₀`,
with residual `b = u(x₀)`, the Hessian of `p = ‖u‖²` is negative on every nonzero vector `v` with
`v.1 = 0` whose coordinates `vᵢ` vanish whenever `⟪b, wᵢ⟫ ≥ 0`. -/
theorem hessianQuadraticForm_norm_add_sum_smul_sq_neg {x₀ v : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (hv₁ : v.1 = 0) (hv₂ : ∀ i, 0 ≤ ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ → v.2 i = 0)
    (hv : v ≠ 0) :
    hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ v < 0 := by
  rw [fderiv_norm_add_sum_smul_sq_eq_zero_iff] at hx₀
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  -- Each coordinate `vᵢ` is zero or sees `zᵢ = 0` at `x₀`, so the first-order term vanishes.
  have hDv : (v.1 : E) + ∑ i, (2 * ⟪x₀.2 i, v.2 i⟫) • w i = 0 := by
    rw [hv₁, ZeroMemClass.coe_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_or_ge ⟪b, w i⟫ 0 with h | h
    · simp [(hx₀.2 i).resolve_left h.ne]
    · simp [hv₂ i h]
  obtain ⟨i, hi⟩ : ∃ i, v.2 i ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext hv₁ (funext h))
  have hneg : ⟪b, w i⟫ < 0 := lt_of_not_ge fun h ↦ hi (hv₂ i h)
  rw [hessianQuadraticForm_norm_add_sum_smul_sq_apply, hDv, norm_zero]
  have hsum : ∑ j, ‖v.2 j‖ ^ 2 * ⟪b, w j⟫ < ∑ _j : ι, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases lt_or_ge ⟪b, w j⟫ 0 with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
      · simp [hv₂ j h]
    · exact mul_neg_of_pos_of_neg (by positivity) hneg
  rw [Finset.sum_const_zero] at hsum
  linarith

/-! #### The splitting into ascending and descending directions -/

/-- The descending directions at residual `b`: the extension by zero of the coordinates `zᵢ` with
`⟪b, wᵢ⟫ < 0`. -/
private def descExt (W : Submodule ℝ E) (w : ι → E) (b : E) :
    ({i // ⟪b, w i⟫ < 0} → ℂ) →ₗ[ℝ] W × (ι → ℂ) :=
  LinearMap.inr ℝ W (ι → ℂ) ∘ₗ
    Function.ExtendByZero.linearMap ℝ ℂ (Subtype.val : {i // ⟪b, w i⟫ < 0} → ι)

/-- The restriction to the coordinates `zᵢ` with `⟪b, wᵢ⟫ < 0`. -/
private def descRestr (W : Submodule ℝ E) (w : ι → E) (b : E) :
    W × (ι → ℂ) →ₗ[ℝ] ({i // ⟪b, w i⟫ < 0} → ℂ) :=
  LinearMap.funLeft ℝ ℂ (Subtype.val : {i // ⟪b, w i⟫ < 0} → ι) ∘ₗ LinearMap.snd ℝ W (ι → ℂ)

omit [Fintype ι] in
private theorem descExt_apply (b : E) (g : {i // ⟪b, w i⟫ < 0} → ℂ) :
    descExt W w b g = (0, fun i ↦ if h : ⟪b, w i⟫ < 0 then g ⟨i, h⟩ else 0) := by
  ext i
  · simp [descExt]
  · by_cases h : ⟪b, w i⟫ < 0
    · simp only [descExt, LinearMap.comp_apply, LinearMap.inr_apply, h, ↓reduceDIte]
      exact Function.ExtendByZero.linearMap_apply_of_injective ℝ Subtype.val_injective g ⟨i, h⟩
    · simp only [descExt, LinearMap.comp_apply, LinearMap.inr_apply, h, ↓reduceDIte]
      exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℝ g (by simpa using h)

omit [Fintype ι] in
private theorem descRestr_descExt (b : E) (g : {i // ⟪b, w i⟫ < 0} → ℂ) :
    descRestr W w b (descExt W w b g) = g := by
  simp only [descRestr, descExt, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply]
  exact Function.ExtendByZero.funLeft_linearMap ℝ Subtype.val_injective g

omit [Fintype ι] in
private theorem mem_ker_descRestr {b : E} {v : W × (ι → ℂ)} :
    v ∈ LinearMap.ker (descRestr W w b) ↔ ∀ i, ⟪b, w i⟫ < 0 → v.2 i = 0 := by
  simp only [LinearMap.mem_ker, descRestr, LinearMap.comp_apply, funext_iff,
    LinearMap.funLeft_apply, LinearMap.snd_apply, Pi.zero_apply, Subtype.forall]

omit [Fintype ι] in
private theorem isCompl_range_descExt_ker_descRestr (b : E) :
    IsCompl (LinearMap.range (descExt W w b)) (LinearMap.ker (descRestr W w b)) :=
  LinearMap.isCompl_range_ker_of_leftInverse (descRestr_descExt b)

omit [Fintype ι] in
/-- `Σ` is the kernel of the restriction to the descending directions. -/
private theorem prod_pi_eq_ker_descRestr (b : E) :
    (⊤ : Submodule ℝ W).prod (Submodule.pi {i | ⟪b, w i⟫ < 0} fun _ ↦ (⊥ : Submodule ℝ ℂ)) =
      LinearMap.ker (descRestr W w b) := by
  ext v
  rw [mem_ker_descRestr]
  simp

omit [Fintype ι] in
private theorem finrank_range_descExt [Finite ι] (b : E) :
    finrank ℝ (LinearMap.range (descExt W w b)) = 2 * {i | ⟪b, w i⟫ < 0}.ncard := by
  have := Fintype.ofFinite {i // ⟪b, w i⟫ < 0}
  rw [LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (descRestr_descExt b))]
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]
  exact congrArg _ (Nat.card_coe_set_eq {i | ⟪b, w i⟫ < 0})

variable [FiniteDimensional ℝ W]

/-- At a critical point, the Hessian is negative definite on the descending directions and
nonnegative on their complement `Σ`, so its negative index is the dimension of the descending
directions. -/
private theorem sigNeg_hessianQuadraticForm_eq_finrank_range_descExt {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    sigNeg (hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀) =
      finrank ℝ (LinearMap.range (descExt W w (ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i))) := by
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  refine QuadraticForm.sigNeg_eq_finrank_of_codisjoint_of_negDef _
    (isCompl_range_descExt_ker_descRestr b).codisjoint (fun v hv ↦ ?_)
    fun v hv ↦ hessianQuadraticForm_norm_add_sum_smul_sq_nonneg (mem_ker_descRestr.1 hv)
  obtain ⟨g, hg⟩ := LinearMap.mem_range.1 v.property
  rw [QuadraticMap.restrict_apply, neg_apply, neg_pos]
  refine hessianQuadraticForm_norm_add_sum_smul_sq_neg hx₀ (by rw [← hg, descExt_apply])
    (fun i hi ↦ by
      rw [← hg, descExt_apply]
      exact dite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hi)) fun h ↦ hv (Subtype.ext h)

/-- **The Morse index of the norm square of a weight moment map.** At a critical point `x₀` of
`p = ‖u‖²`, with residual `b = u(x₀)`, the Morse index of `p` is twice the number of weights `wᵢ`
with `⟪b, wᵢ⟫ < 0`. -/
theorem morseIndex_norm_add_sum_smul_sq {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    morseIndex (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ =
      2 * {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}.ncard := by
  rw [morseIndex_def, sigNeg_hessianQuadraticForm_eq_finrank_range_descExt hx₀,
    finrank_range_descExt]

/-- **The dimension of `Σ`.** At a critical point `x₀` of `p = ‖u‖²`, with residual `b = u(x₀)`, the
dimension of `Σ = {v | vᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}` plus the Morse index of `p` at `x₀` is the
dimension of `W × ℂ^ι`. So `Σ` attains the bound `TauCeti.finrank_add_morseIndex_le` for the
subspaces on which the Hessian is positive semidefinite. -/
theorem finrank_add_morseIndex_norm_add_sum_smul_sq {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    finrank ℝ ((⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ))) +
      morseIndex (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ =
      finrank ℝ (W × (ι → ℂ)) := by
  rw [prod_pi_eq_ker_descRestr, morseIndex_def,
    sigNeg_hessianQuadraticForm_eq_finrank_range_descExt hx₀, add_comm]
  exact Submodule.finrank_add_eq_of_isCompl (isCompl_range_descExt_ker_descRestr _)

/-- **`Σ` is a maximal subspace on which the Hessian is positive semidefinite.** At a critical
point `x₀` of `p = ‖u‖²`, with residual `b = u(x₀)`, every subspace on which the Hessian of `p` is
nonnegative has dimension at most that of `Σ = {v | vᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}`. -/
theorem finrank_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq
    {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    {V : Submodule ℝ (W × (ι → ℂ))}
    (hV : ∀ v ∈ V, 0 ≤ hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ v) :
    finrank ℝ V ≤ finrank ℝ ((⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ))) := by
  have h₁ := finrank_add_morseIndex_le hV
  have h₂ := finrank_add_morseIndex_norm_add_sum_smul_sq hx₀
  omega

/-- **`Σ` is a maximal subspace on which the Hessian is positive semidefinite.** At a critical
point `x₀` of `p = ‖u‖²`, with residual `b = u(x₀)`, a subspace containing
`Σ = {v | vᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}` on which the Hessian of `p` is nonnegative is `Σ` itself.
The Hessian is nonnegative on `Σ` by `TauCeti.hessianQuadraticForm_norm_add_sum_smul_sq_nonneg`. -/
theorem eq_of_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq
    {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    {V : Submodule ℝ (W × (ι → ℂ))}
    (hSV : (⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ)) ≤ V)
    (hV : ∀ v ∈ V, 0 ≤ hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ v) :
    V = (⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ)) :=
  (Submodule.eq_of_le_of_finrank_le hSV
    (finrank_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq hx₀ hV)).symm

/-! ### Pulling back along a submersion

In slice coordinates the norm square of a moment map is `p ∘ Φ` for a submersion `Φ` onto the
variables of `W × ℂ^ι`. Minimal degeneracy passes from `p` to `p ∘ Φ`, along the preimage `Φ⁻¹ Σ`,
whose tangent space at a point is the preimage of `Σ` under the derivative of `Φ`. -/

section Comp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
  {Φ : F → W × (ι → ℂ)} {x : F} {R : W × (ι → ℂ) →L[ℝ] F}

omit [FiniteDimensional ℝ W] in
/-- Near a point where `f = p ∘ Φ` for a `C¹` map `Φ` whose derivative has a continuous right
inverse, the critical points of `f` are the points mapped by `Φ` to critical points of `p`. -/
private theorem eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 ↔
      fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) (Φ y) = 0 :=
  eventually_fderiv_eq_zero_iff_of_eventuallyEq_comp hf
    ((hΦ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    (hΦ.fderiv_right (m := 0) le_rfl).continuousAt hR
    (Eventually.of_forall fun _ ↦
      (contDiff_norm_add_sum_smul_sq (n := 1)).differentiable one_ne_zero _)

omit [FiniteDimensional ℝ W] in
/-- **The norm square read through a submersion is minimal on `Φ⁻¹ Σ`.** Let `f = p ∘ Φ` near a
critical point `x` of `f`, where `p = ‖u‖²` and `Φ` is `C¹` with derivative at `x` having a
continuous right inverse. With residual `b = u(Φ x)`, near `x` the function `f` is bounded below by
`f x` at the points `y` with `Φ y ∈ Σ = {zᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}`. -/
theorem eventually_le_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    ∀ᶠ y in 𝓝 x,
      (∀ i, ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0 → (Φ y).2 i = 0) → f x ≤ f y := by
  have hp := (eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf hΦ hR).self_of_nhds.1 hx
  filter_upwards [hf] with y hy hS
  rw [hy, hf.self_of_nhds]
  exact norm_add_sum_smul_sq_le_of_fderiv_eq_zero hp hS

omit [FiniteDimensional ℝ W] in
/-- **Minimal degeneracy read through a submersion.** Let `f = p ∘ Φ` near a critical point `x` of
`f`, where `p = ‖u‖²` and `Φ` is `C¹` with derivative at `x` having a continuous right inverse.
With residual `b = u(Φ x)`, near `x` the critical points of `f` are exactly the points `y` with
`Φ y ∈ Σ = {zᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}` at which `f` takes its minimum value `f x` there
(`TauCeti.eventually_le_of_eventuallyEq_norm_add_sum_smul_sq_comp`). -/
theorem eventually_fderiv_eq_zero_iff_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 ↔
      (∀ i, ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0 → (Φ y).2 i = 0) ∧
        f y = f x := by
  have hcrit := eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf hΦ hR
  filter_upwards [hcrit, hΦ.continuousAt.eventually
    (eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq (hcrit.self_of_nhds.1 hx)), hf]
    with y h₁ h₂ hy
  rw [h₁, h₂, hy, hf.self_of_nhds, Function.comp_apply, Function.comp_apply]

omit [FiniteDimensional ℝ W] in
/-- **The residual is constant along the critical set.** Let `f = p ∘ Φ` near a critical point `x`
of `f`, where `p = ‖u‖²` and `Φ` is `C¹` with derivative at `x` having a continuous right inverse.
Then every critical point `y` of `f` near `x` has the residual of `x`: `u(Φ y) = u(Φ x)`. So the
subspace `Σ = {zᵢ = 0 whenever ⟪u, wᵢ⟫ < 0}` attached to the residual is the same at all these
critical points. -/
theorem eventually_add_sum_smul_eq_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 →
      ν + (Φ y).1 + ∑ i, ‖(Φ y).2 i‖ ^ 2 • w i = ν + (Φ x).1 + ∑ i, ‖(Φ x).2 i‖ ^ 2 • w i := by
  have hcrit := eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf hΦ hR
  filter_upwards [hcrit, hΦ.continuousAt.eventually
    (eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff (hcrit.self_of_nhds.1 hx))]
    with y h₁ h₂ hy
  exact (h₂.1 (h₁.1 hy)).1

omit [FiniteDimensional ℝ W] in
/-- **The Hessian read through a submersion is positive semidefinite on the tangent space of
`Φ⁻¹ Σ`.** Let `f = p ∘ Φ` near a critical point `x` of `f`, where `p = ‖u‖²` and `Φ` is `C²` with
derivative at `x` having a continuous right inverse. With residual `b = u(Φ x)`, the Hessian of `f`
at `x` is nonnegative on every `v` with `DΦ(x) v ∈ Σ = {vᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}`. -/
theorem hessianQuadraticForm_nonneg_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) {v : F}
    (hv : ∀ i, ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0 → (fderiv ℝ Φ x v).2 i = 0) :
    0 ≤ hessianQuadraticForm f x v := by
  have hp := (eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf (hΦ.of_le one_le_two)
    hR).self_of_nhds.1 hx
  rw [hessianQuadraticForm_congr_of_eventuallyEq hf,
    hessianQuadraticForm_comp contDiff_norm_add_sum_smul_sq.contDiffAt hΦ hp]
  exact hessianQuadraticForm_norm_add_sum_smul_sq_nonneg hv

/-- **The tangent space of `Φ⁻¹ Σ` is a maximal subspace on which the Hessian is positive
semidefinite.** Let `f = p ∘ Φ` near a critical point `x` of `f`, where `p = ‖u‖²` and `Φ` is `C²`
with derivative at `x` having a continuous right inverse. With residual `b = u(Φ x)`, the preimage
under `DΦ(x)` of `Σ = {vᵢ = 0 whenever ⟪b, wᵢ⟫ < 0}` has dimension that of `F` minus the Morse
index of `f` at `x`, the bound of `TauCeti.finrank_add_morseIndex_le`. -/
theorem finrank_comap_add_morseIndex_of_eventuallyEq_norm_add_sum_smul_sq_comp
    [FiniteDimensional ℝ F]
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    finrank ℝ (((⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ))).comap (fderiv ℝ Φ x : F →ₗ[ℝ] W × (ι → ℂ))) +
      morseIndex f x = finrank ℝ F := by
  have hp := (eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf (hΦ.of_le one_le_two)
    hR).self_of_nhds.1 hx
  have hsurj : Function.Surjective (fderiv ℝ Φ x) := fun z ↦
    ⟨R z, by simpa using DFunLike.congr_fun hR z⟩
  -- The Morse index of `f` at `x` is that of `p` at `Φ x`.
  have hidx : morseIndex f x =
      morseIndex (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) (Φ x) := by
    rw [morseIndex_congr_of_eventuallyEq hf,
      morseIndex_comp_of_surjective contDiff_norm_add_sum_smul_sq.contDiffAt hΦ hp hsurj]
  refine le_antisymm (finrank_add_morseIndex_le fun v hv ↦
    hessianQuadraticForm_nonneg_of_eventuallyEq_norm_add_sum_smul_sq_comp hf hΦ hR hx
      fun i hi ↦ ?_) ?_
  · simpa using (Submodule.mem_pi.1 (Submodule.mem_prod.1 (Submodule.mem_comap.1 hv)).2) i hi
  · have h₁ := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank
      (fderiv ℝ Φ x : F →ₗ[ℝ] W × (ι → ℂ)) ((⊤ : Submodule ℝ W).prod
        (Submodule.pi {i | ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0}
          fun _ ↦ (⊥ : Submodule ℝ ℂ)))
    have h₂ := finrank_add_morseIndex_norm_add_sum_smul_sq hp
    omega

end Comp

end TauCeti

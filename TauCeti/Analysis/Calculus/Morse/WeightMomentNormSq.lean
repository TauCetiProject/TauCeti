/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.SecondDerivative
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

* **The critical set.** `x` is critical exactly when `u(x) ⊥ W` and `⟪u(x), wᵢ⟫ zᵢ = 0` for every
  `i` (`TauCeti.fderiv_norm_add_sum_smul_sq_eq_zero_iff`). Near `x₀`, the critical points are
  exactly the points with `u(x) = b` and `zᵢ = 0` whenever `⟪b, wᵢ⟫ ≠ 0`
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
  `TauCeti.eq_of_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq`).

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

/-! ### The residual and its derivatives -/

/-- The continuous bilinear map `(x, y) ↦ ∑ ⟪xᵢ, yᵢ⟫ wᵢ` on `W × ℂ^ι`, whose diagonal is the
quadratic part `∑ ‖zᵢ‖² wᵢ` of the residual. -/
private def quadPart (W : Submodule ℝ E) (w : ι → E) :
    (W × (ι → ℂ)) →L[ℝ] (W × (ι → ℂ)) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.compL ℝ (W × (ι → ℂ)) ℝ E
      (ContinuousLinearMap.toSpanSingleton ℝ (w i))).comp
    ((innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ W (ι → ℂ)))
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ W (ι → ℂ))))

private theorem quadPart_apply (W : Submodule ℝ E) (w : ι → E) (x y : W × (ι → ℂ)) :
    quadPart W w x y = ∑ i, ⟪x.2 i, y.2 i⟫ • w i := by
  simp only [quadPart, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, innerSL_apply_apply]

/-- The linear part `(η, z) ↦ η` of the residual. -/
private abbrev linPart (W : Submodule ℝ E) : (W × (ι → ℂ)) →L[ℝ] E :=
  W.subtypeL.comp (ContinuousLinearMap.fst ℝ W (ι → ℂ))

/-- The residual `u(η, z) = ν + η + ∑ ‖zᵢ‖² wᵢ` is affine plus the diagonal of `quadPart`. -/
private theorem residual_eq (W : Submodule ℝ E) (ν : E) (w : ι → E) :
    (fun x : W × (ι → ℂ) ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i) =
      fun x ↦ ν + linPart W x + quadPart W w x x := by
  funext x
  simp only [quadPart_apply, real_inner_self_eq_norm_sq, linPart, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ContinuousLinearMap.coe_fst']

private theorem hasFDerivAt_residual (W : Submodule ℝ E) (ν : E) (w : ι → E) (x : W × (ι → ℂ)) :
    HasFDerivAt (fun x : W × (ι → ℂ) ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i)
      (linPart W + (quadPart W w).flip x + quadPart W w x) x := by
  rw [residual_eq, add_assoc]
  exact ((linPart W).hasFDerivAt.const_add ν).add ((quadPart W w).hasFDerivAt_apply_self x)

private theorem contDiff_residual (W : Submodule ℝ E) (ν : E) (w : ι → E) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : W × (ι → ℂ) ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i := by
  rw [residual_eq]
  exact (contDiff_const.add (linPart W).contDiff).add
    ((quadPart W w).contDiff.clm_apply contDiff_id)

/-- The derivative of the residual: `Du(x) v = v.1 + ∑ 2 ⟪xᵢ, vᵢ⟫ wᵢ`. -/
private theorem fderiv_residual_apply (W : Submodule ℝ E) (ν : E) (w : ι → E)
    (x v : W × (ι → ℂ)) :
    fderiv ℝ (fun x : W × (ι → ℂ) ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i) x v =
      v.1 + ∑ i, (2 * ⟪x.2 i, v.2 i⟫) • w i := by
  rw [(hasFDerivAt_residual W ν w x).fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, quadPart_apply,
    linPart, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.coe_fst', add_assoc, ← Finset.sum_add_distrib, ← add_smul,
    real_inner_comm (v.2 _)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [two_mul])

/-- The second derivative of the residual: `D²u(x)(v, v) = 2 ∑ ‖vᵢ‖² wᵢ`. -/
private theorem fderiv_fderiv_residual_apply (W : Submodule ℝ E) (ν : E) (w : ι → E)
    (x v : W × (ι → ℂ)) :
    fderiv ℝ (fderiv ℝ fun x : W × (ι → ℂ) ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i) x v v =
      ∑ i, (2 * ‖v.2 i‖ ^ 2) • w i := by
  have hu : (fun x : W × (ι → ℂ) ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i) =
      (fun x ↦ ν + linPart W x) + fun x ↦ quadPart W w x x := by
    rw [residual_eq]
    rfl
  have hlin : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ν + linPart W x) = fun _ ↦ linPart W :=
    funext fun y ↦ by rw [fderiv_const_add, (linPart W).fderiv]
  have hq : ContDiff ℝ 2 fun x : W × (ι → ℂ) ↦ quadPart W w x x :=
    (quadPart W w).contDiff.clm_apply contDiff_id
  rw [hu, fderiv_fderiv_add (by fun_prop) hq.contDiffAt, hlin, fderiv_fun_const,
    ContinuousLinearMap.fderiv_fderiv_apply_self]
  simp only [Pi.zero_apply, zero_add, add_apply, ContinuousLinearMap.flip_apply, quadPart_apply,
    real_inner_self_eq_norm_sq, ← Finset.sum_add_distrib, ← add_smul, two_mul]

/-- At a vector `c ⊥ W`, the residual difference pairs only with the weights:
`⟪c, u x - u y⟫ = ∑ (‖xᵢ‖² - ‖yᵢ‖²) ⟪c, wᵢ⟫`. -/
private theorem inner_residual_sub_residual {c : E} (hc : c ∈ Wᗮ) (x y : W × (ι → ℂ)) :
    ⟪c, (ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i) - (ν + y.1 + ∑ i, ‖y.2 i‖ ^ 2 • w i)⟫ =
      ∑ i, (‖x.2 i‖ ^ 2 - ‖y.2 i‖ ^ 2) * ⟪c, w i⟫ := by
  have h : (ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i) - (ν + y.1 + ∑ i, ‖y.2 i‖ ^ 2 • w i) =
      ((x.1 : E) - y.1) + ∑ i, (‖x.2 i‖ ^ 2 - ‖y.2 i‖ ^ 2) • w i := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [h, inner_add_right, inner_sub_right, Submodule.inner_left_of_mem_orthogonal x.1.property hc,
    Submodule.inner_left_of_mem_orthogonal y.1.property hc, sub_self, zero_add, inner_sum]
  simp only [real_inner_smul_right]

/-! ### The derivative and the critical set -/

/-- **The derivative of the norm square of a weight moment map.** The differential of
`p(η, z) = ‖u(η, z)‖²`, with residual `u(η, z) = ν + η + ∑ ‖zᵢ‖² wᵢ`, is
`v ↦ 2 ⟪u, v.1 + ∑ 2 ⟪zᵢ, vᵢ⟫ wᵢ⟫`. -/
theorem fderiv_norm_add_sum_smul_sq_apply (x v : W × (ι → ℂ)) :
    fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v =
      2 * ⟪ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i, v.1 + ∑ i, (2 * ⟪x.2 i, v.2 i⟫) • w i⟫ := by
  have h := hasFDerivAt_residual W ν w x
  rw [h.norm_sq.fderiv, ← h.fderiv,
    smul_apply, ContinuousLinearMap.comp_apply, fderiv_residual_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- **The critical points of the norm square of a weight moment map.** A point `x = (η, z)` is
critical for `p = ‖u‖²`, `u = ν + η + ∑ ‖zᵢ‖² wᵢ`, exactly when `u ⊥ W` and, for each `i`,
`⟪u, wᵢ⟫ = 0` or `zᵢ = 0`. -/
theorem fderiv_norm_add_sum_smul_sq_eq_zero_iff (x : W × (ι → ℂ)) :
    fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x = 0 ↔
      ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i ∈ Wᗮ ∧
        ∀ i, ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ = 0 ∨ x.2 i = 0 := by
  classical
  set u := ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i
  have hD (v : W × (ι → ℂ)) : fderiv ℝ (fun x : W × (ι → ℂ) ↦
      ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v =
        2 * ⟪u, v.1⟫ + 4 * ∑ i, ⟪x.2 i, v.2 i⟫ * ⟪u, w i⟫ := by
    simp only [fderiv_norm_add_sum_smul_sq_apply, inner_add_right, inner_sum,
      real_inner_smul_right, mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine ⟨fun h ↦ ⟨(Submodule.mem_orthogonal' _ _).2 fun η hη ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hW, hi⟩ ↦ ?_⟩
  · have := hD (⟨η, hη⟩, 0)
    simp only [h, zero_apply, Pi.zero_apply, inner_zero_right, zero_mul,
      Finset.sum_const_zero, mul_zero, add_zero] at this
    linarith
  · have := hD (0, Pi.single i (x.2 i))
    have hs : ∑ j, ⟪x.2 j, (Pi.single i (x.2 i) : ι → ℂ) j⟫ * ⟪u, w j⟫ =
        ‖x.2 i‖ ^ 2 * ⟪u, w i⟫ := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same, real_inner_self_eq_norm_sq]
    simp only [h, zero_apply, ZeroMemClass.coe_zero, inner_zero_right, mul_zero,
      zero_add, hs] at this
    rcases mul_eq_zero.1 (mul_eq_zero.1 this.symm |>.resolve_left four_ne_zero) with h' | h'
    · exact Or.inr (by simpa using h')
    · exact Or.inl h'
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hD, zero_apply, Submodule.inner_left_of_mem_orthogonal v.1.property hW,
      Finset.sum_eq_zero fun i _ ↦ ?_]
    · ring
    · rcases hi i with h | h <;> simp [h]

/-- **The critical set near a critical point.** Near a critical point `x₀` of `p = ‖u‖²`, with
residual `b = u(x₀)`, the critical points of `p` are exactly the points `x` with `u(x) = b` and
`zᵢ = 0` whenever `⟪b, wᵢ⟫ ≠ 0`. In particular `p` is constant, equal to `‖b‖²`, on the critical
points near `x₀`. -/
theorem eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀,
      fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x = 0 ↔
        ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i = ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i ∧
          ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ ≠ 0 → x.2 i = 0 := by
  have hc : Continuous fun x : W × (ι → ℂ) ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i :=
    (contDiff_residual W ν w (n := 0)).continuous
  rw [fderiv_norm_add_sum_smul_sq_eq_zero_iff] at hx₀
  obtain ⟨hW₀, hi₀⟩ := hx₀
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  -- Near `x₀`, the coordinates `zᵢ` and the pairings `⟪u, wᵢ⟫` that are nonzero at `x₀` stay
  -- nonzero.
  have hz : ∀ᶠ x in 𝓝 x₀, ∀ i, x₀.2 i ≠ 0 → x.2 i ≠ 0 :=
    eventually_all.2 fun i ↦ by
      by_cases h : x₀.2 i = 0
      · exact Eventually.of_forall fun _ h' ↦ absurd h h'
      · exact (((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne h).mono
          fun _ hx _ ↦ hx
  have hb : ∀ᶠ x : W × (ι → ℂ) in 𝓝 x₀, ∀ i, ⟪b, w i⟫ ≠ 0 →
      ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ ≠ 0 :=
    eventually_all.2 fun i ↦ by
      by_cases h : ⟪b, w i⟫ = 0
      · exact Eventually.of_forall fun _ h' ↦ absurd h h'
      · exact ((hc.inner continuous_const).continuousAt.eventually_ne h).mono fun _ hx _ ↦ hx
  filter_upwards [hz, hb] with x hzx hbx
  rw [fderiv_norm_add_sum_smul_sq_eq_zero_iff]
  set a := ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i
  refine ⟨fun ⟨hW, hi⟩ ↦ ?_, fun ⟨hab, hi⟩ ↦ ?_⟩
  · have hvan : ∀ i, ⟪b, w i⟫ ≠ 0 → x.2 i = 0 := fun i h ↦ (hi i).resolve_left (hbx i h)
    refine ⟨?_, hvan⟩
    -- Both `⟪a, a - b⟫` and `⟪b, a - b⟫` vanish, hence so does `‖a - b‖²`.
    have h1 : ⟪a, a - b⟫ = 0 := by
      rw [inner_residual_sub_residual hW]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hi i with h | h
      · rw [h, mul_zero]
      · by_cases h₀ : x₀.2 i = 0
        · simp [h, h₀]
        · exact absurd h (hzx i h₀)
    have h2 : ⟪b, a - b⟫ = 0 := by
      rw [inner_residual_sub_residual hW₀]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h : ⟪b, w i⟫ = 0
      · rw [h, mul_zero]
      · simp [hvan i h, (hi₀ i).resolve_left h]
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, h1, h2, sub_zero]
  · refine ⟨hab ▸ hW₀, fun i ↦ ?_⟩
    by_cases h : ⟪b, w i⟫ = 0
    · exact Or.inl (hab ▸ h)
    · exact Or.inr (hi i h)

/-! ### The minimizing subspace -/

/-- **The norm square of a weight moment map at a critical point.** If `x₀` is a critical point
of `p = ‖u‖²`, with residual `b = u(x₀)`, then for every `x`,
`p(x) = p(x₀) + ‖u(x) - b‖² + 2 ∑ ‖zᵢ‖² ⟪b, wᵢ⟫`. -/
theorem norm_add_sum_smul_sq_eq_of_fderiv_eq_zero {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (x : W × (ι → ℂ)) :
    ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 =
      ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 +
        ‖(ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i) - (ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i)‖ ^ 2 +
        2 * ∑ i, ‖x.2 i‖ ^ 2 * ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ := by
  rw [fderiv_norm_add_sum_smul_sq_eq_zero_iff] at hx₀
  obtain ⟨hW₀, hi₀⟩ := hx₀
  set a := ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  have h : ⟪b, a - b⟫ = ∑ i, ‖x.2 i‖ ^ 2 * ⟪b, w i⟫ := by
    rw [inner_residual_sub_residual hW₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hi₀ i with h | h <;> simp [h]
  have hab : a = b + (a - b) := (add_sub_cancel b a).symm
  rw [hab, norm_add_sq_real, ← hab, h]
  ring

/-- **The norm square of a weight moment map is minimal on `Σ`.** If `x₀` is a critical point of
`p = ‖u‖²`, with residual `b = u(x₀)`, then `p ≥ p(x₀)` on the linear subspace `Σ` of the points
whose coordinates `zᵢ` vanish whenever `⟪b, wᵢ⟫ < 0`. -/
theorem norm_add_sum_smul_sq_le_of_fderiv_eq_zero {x₀ x : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (hx : ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0 → x.2 i = 0) :
    ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 ≤ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 := by
  have h := norm_add_sum_smul_sq_eq_of_fderiv_eq_zero hx₀ x
  set a := ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  have hsum : 0 ≤ ∑ i, ‖x.2 i‖ ^ 2 * ⟪b, w i⟫ := Finset.sum_nonneg fun i _ ↦ by
    rcases lt_or_ge ⟪b, w i⟫ 0 with h | h
    · simp [hx i h]
    · exact mul_nonneg (sq_nonneg _) h
  nlinarith [sq_nonneg ‖a - b‖]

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
  have h := norm_add_sum_smul_sq_eq_of_fderiv_eq_zero hx₀ x
  set a := ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  have hterm (i : ι) : 0 ≤ ‖x.2 i‖ ^ 2 * ⟪b, w i⟫ := by
    rcases lt_or_ge ⟪b, w i⟫ 0 with h | h
    · simp [hx i h]
    · exact mul_nonneg (sq_nonneg _) h
  have hsum : 0 ≤ ∑ i, ‖x.2 i‖ ^ 2 * ⟪b, w i⟫ := Finset.sum_nonneg fun i _ ↦ hterm i
  rw [h, add_assoc (‖b‖ ^ 2), add_eq_left,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hsum), sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, mul_eq_zero, or_iff_right two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero]
  tauto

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
  have hp : (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) =
      (fun y : E ↦ ‖y‖ ^ 2) ∘ fun x ↦ ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i := rfl
  have hN (y : E) : fderiv ℝ (fderiv ℝ fun y : E ↦ ‖y‖ ^ 2) y = (2 : ℕ) • innerSL ℝ := by
    rw [fderiv_norm_sq]
    exact ((innerSL ℝ (E := E)).hasFDerivAt.const_smul (2 : ℕ)).fderiv
  rw [hessianQuadraticForm_apply, hp, fderiv_fderiv_comp_apply (contDiff_norm_sq ℝ).contDiffAt
    (contDiff_residual W ν w).contDiffAt, hN, fderiv_norm_sq_apply, fderiv_residual_apply,
    fderiv_fderiv_residual_apply]
  simp only [smul_apply, innerSL_apply_apply, inner_sum, real_inner_smul_right, nsmul_eq_mul,
    Nat.cast_ofNat, Finset.mul_sum]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **The Hessian is positive semidefinite on `Σ`.** At every point `x`, with residual `u = u(x)`,
the Hessian of `p = ‖u‖²` is nonnegative on the vectors `v` whose coordinates `vᵢ` vanish whenever
`⟪u, wᵢ⟫ < 0`. -/
theorem hessianQuadraticForm_norm_add_sum_smul_sq_nonneg {x v : W × (ι → ℂ)}
    (hv : ∀ i, ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ < 0 → v.2 i = 0) :
    0 ≤ hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v := by
  rw [hessianQuadraticForm_norm_add_sum_smul_sq_apply]
  refine add_nonneg (by positivity) (mul_nonneg zero_le_four (Finset.sum_nonneg fun i _ ↦ ?_))
  rcases lt_or_ge ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ 0 with h | h
  · simp [hv i h]
  · exact mul_nonneg (sq_nonneg _) h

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
    · simpa [descExt, h] using Subtype.val_injective.extend_apply g 0 ⟨i, h⟩
    · simp [descExt, h]

omit [Fintype ι] in
private theorem descRestr_descExt (b : E) (g : {i // ⟪b, w i⟫ < 0} → ℂ) :
    descRestr W w b (descExt W w b g) = g := by
  funext j
  simp [descRestr, descExt_apply, j.property]

omit [Fintype ι] in
private theorem mem_ker_descRestr {b : E} {v : W × (ι → ℂ)} :
    v ∈ LinearMap.ker (descRestr W w b) ↔ ∀ i, ⟪b, w i⟫ < 0 → v.2 i = 0 := by
  simp only [LinearMap.mem_ker, descRestr, LinearMap.comp_apply, funext_iff,
    LinearMap.funLeft_apply, LinearMap.snd_apply, Pi.zero_apply, Subtype.forall]

omit [Fintype ι] in
private theorem isCompl_range_descExt_ker_descRestr (b : E) :
    IsCompl (LinearMap.range (descExt W w b)) (LinearMap.ker (descRestr W w b)) := by
  have hinj : Function.Injective (descExt W w b) :=
    Function.LeftInverse.injective (descRestr_descExt b)
  have h := LinearMap.isCompl_of_proj (f := (descExt W w b).rangeRestrict ∘ₗ descRestr W w b)
    fun ⟨_, g, hg⟩ ↦ by
      subst hg
      ext1
      simp [descRestr_descExt]
  rwa [LinearMap.ker_comp_of_ker_eq_bot _
    ((LinearMap.ker_rangeRestrict (descExt W w b)).trans (LinearMap.ker_eq_bot.2 hinj))] at h

omit [Fintype ι] in
private theorem finrank_range_descExt [Finite ι] (b : E) :
    finrank ℝ (LinearMap.range (descExt W w b)) = 2 * {i | ⟪b, w i⟫ < 0}.ncard := by
  have := Fintype.ofFinite {i // ⟪b, w i⟫ < 0}
  rw [LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (descRestr_descExt b)),
    Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, mul_comm, ← Nat.card_eq_fintype_card]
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
  refine QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _
    (isCompl_range_descExt_ker_descRestr b) (fun v hv ↦ ?_)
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
  have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -hessianQuadraticForm
    (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀) (V := V)
    fun v hv ↦ neg_nonpos.2 (hV v hv)
  rw [sigPos_neg, sigNeg_hessianQuadraticForm_eq_finrank_range_descExt hx₀] at hle
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  have hS : (⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪b, w i⟫ < 0} fun _ ↦ (⊥ : Submodule ℝ ℂ)) =
      LinearMap.ker (descRestr W w b) := by
    ext v
    rw [mem_ker_descRestr]
    simp
  rw [hS]
  have := Submodule.finrank_add_eq_of_isCompl
    (isCompl_range_descExt_ker_descRestr (W := W) (w := w) b)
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

end TauCeti

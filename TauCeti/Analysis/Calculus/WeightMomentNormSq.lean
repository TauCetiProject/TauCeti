/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Derivatives and critical points of the norm square of a weight moment map

Let `E` be a real inner product space, `W ⊆ E` a subspace, `ν ∈ E`, and `w i ∈ E`, for `i` in a
finite type `ι`, weights. In symplectic slice coordinates near an orbit, the norm square of a torus
moment map is the polynomial

`p(η, z) = ‖u(η, z)‖²`, with residual `u(η, z) = ν + η + ∑ ‖zᵢ‖² wᵢ`,

on `W × ℂ^ι`. This file computes its first and second derivatives and describes its critical
points. These are shared by its Łojasiewicz inequality
(`TauCeti.exists_mul_abs_sub_pow_three_le_norm_fderiv_pow_four`) and its minimal degeneracy
(`TauCeti.morseIndex_norm_add_sum_smul_sq` and the surrounding results).

* **The derivatives.** The polynomial `p` is smooth (`TauCeti.contDiff_norm_add_sum_smul_sq`). The
  differential of `p` is `v ↦ 2 ⟪u, v.1 + ∑ 2 ⟪zᵢ, vᵢ⟫ wᵢ⟫`
  (`TauCeti.fderiv_norm_add_sum_smul_sq_apply`), and its second derivative along `v` is
  `2 ‖v.1 + ∑ 2 ⟪zᵢ, vᵢ⟫ wᵢ‖² + 4 ∑ ‖vᵢ‖² ⟪u, wᵢ⟫`
  (`TauCeti.fderiv_fderiv_norm_add_sum_smul_sq_apply`).
* **The critical set.** `x` is critical exactly when `u(x) ⊥ W` and `⟪u(x), wᵢ⟫ zᵢ = 0` for every
  `i` (`TauCeti.fderiv_norm_add_sum_smul_sq_eq_zero_iff`). Near a critical point `x₀`, with
  residual `b = u(x₀)`, the critical points are exactly the points with `u(x) = b` and `zᵢ = 0`
  whenever `⟪b, wᵢ⟫ ≠ 0` (`TauCeti.eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff`); in
  particular the critical value is locally constant.
* **The expansion at a critical point.** `p(x) = p(x₀) + ‖u(x) - b‖² + 2 ∑ ‖zᵢ‖² ⟪b, wᵢ⟫`
  (`TauCeti.norm_add_sum_smul_sq_eq_of_fderiv_eq_zero`).

Here `ℂ` is a real inner product space, `⟪z, z'⟫ = re (conj z * z')`.
-/

public section

noncomputable section

open Filter Finset Topology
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
    funext x
    simp only [Pi.add_apply, add_assoc]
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

/-! ### The derivatives -/

/-- The norm square `p(η, z) = ‖u(η, z)‖²` of a weight moment map, with residual
`u(η, z) = ν + η + ∑ ‖zᵢ‖² wᵢ`, is smooth. -/
theorem contDiff_norm_add_sum_smul_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 :=
  (contDiff_norm_sq ℝ).comp (contDiff_residual W ν w)

/-- **The derivative of the norm square of a weight moment map.** The differential of
`p(η, z) = ‖u(η, z)‖²`, with residual `u(η, z) = ν + η + ∑ ‖zᵢ‖² wᵢ`, is
`v ↦ 2 ⟪u, v.1 + ∑ 2 ⟪zᵢ, vᵢ⟫ wᵢ⟫`. -/
theorem fderiv_norm_add_sum_smul_sq_apply (x v : W × (ι → ℂ)) :
    fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v =
      2 * ⟪ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i, v.1 + ∑ i, (2 * ⟪x.2 i, v.2 i⟫) • w i⟫ := by
  have h := ((contDiff_residual W ν w (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  rw [h.norm_sq.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderiv_residual_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- **The second derivative of the norm square of a weight moment map.** At every point
`x = (η, z)`, with residual `u = u(x)`, the second derivative of `p = ‖u‖²` along `v` is
`2 ‖v.1 + ∑ 2 ⟪zᵢ, vᵢ⟫ wᵢ‖² + 4 ∑ ‖vᵢ‖² ⟪u, wᵢ⟫`. -/
theorem fderiv_fderiv_norm_add_sum_smul_sq_apply (x v : W × (ι → ℂ)) :
    fderiv ℝ (fderiv ℝ fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v v =
      2 * ‖(v.1 : E) + ∑ i, (2 * ⟪x.2 i, v.2 i⟫) • w i‖ ^ 2 +
        4 * ∑ i, ‖v.2 i‖ ^ 2 * ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ := by
  have h := fderiv_fderiv_norm_sq_sub_comp_apply (a := 0) (contDiff_residual W ν w).contDiffAt
    (x := x) v v
  simp only [sub_zero] at h
  rw [h, fderiv_residual_apply, fderiv_fderiv_residual_apply,
    real_inner_self_eq_norm_sq, inner_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [real_inner_smul_right]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-! ### The critical set -/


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

/-! ### The expansion at a critical point -/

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


end TauCeti

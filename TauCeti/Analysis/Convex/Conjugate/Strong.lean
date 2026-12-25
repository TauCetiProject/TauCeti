/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.ClosedProperConvex
import TauCeti.Analysis.Convex.Cocoercive
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Strong.ConvexMinimizer
import TauCeti.Analysis.InnerProductSpace.Young

/-!
# Strong convexity and smoothness of the conjugate

Let `H` be a real Hilbert space, with the inner product as pairing, and let `μ > 0`. For a lower
semicontinuous function `f : H → EReal` with convex real epigraph that never takes the value `⊥`,
the following are equivalent:

* `f` is `μ`-strongly convex, in the sense that `f - μ/2 ‖·‖²` has a convex real epigraph;
* the conjugate `f⋆` never takes the value `⊤`, and its real representative is differentiable
  with `μ⁻¹`-Lipschitz gradient.

In that case, if `f` is finite somewhere, `f⋆` is finite everywhere and `∇f⋆` is the inverse of
the subdifferential of `f`: `∇f⋆ y = x` exactly when `y ∈ ∂f(x)`.

Dually, a lower semicontinuous convex function `g : H → ℝ` has an `L`-Lipschitz gradient, `L > 0`,
exactly when `g⋆ - L⁻¹/2 ‖·‖²` has a convex real epigraph. That a Lipschitz gradient makes the
conjugate strongly convex needs neither convexity of `g` nor completeness of the space. It holds
for every real function `g` that has at each point a tangent paraboloid of curvature `β ≥ 0`
lying above it.

## Main results

* `TauCeti.convex_epigraph_fenchelConjugate_sub_of_le_add_inner_add`: the conjugate of a function
  lying below tangent paraboloids of curvature `β` is `β⁻¹`-strongly convex.
* `LipschitzWith.convex_epigraph_fenchelConjugate_sub`: the conjugate of a function with
  `L`-Lipschitz gradient is `L⁻¹`-strongly convex.
* `TauCeti.strongConvex_gradient_fenchelConjugate_eq_iff`: the gradient of the conjugate of a
  strongly convex function is the inverse of the subdifferential.
* `TauCeti.strongConvex_iff_lipschitzWith_gradient_fenchelConjugate`: **strong convexity is dual to
  Lipschitz continuity of the gradient**.
* `ConvexOn.lipschitzWith_gradient_iff_convex_epigraph_fenchelConjugate_sub`: the same equivalence
  read from the side of the function with Lipschitz gradient.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Theorem 18.15, p. 322.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren 306, Springer, 1993, Chapter X, Theorems 4.2.1 and 4.2.2, pp. 82–83.
-/

public section

open Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Conjugates of functions below their tangent paraboloids -/

section Paraboloid

variable {g : H → ℝ} {G : H → H}

/-- If `g` lies below the paraboloids `z ↦ g w + ⟪G w, z - w⟫ + β/2 ‖z - w‖²`, then the
Fenchel–Young inequality improves to `⟪w, x⟫ - g w + β⁻¹/2 ‖x - G w‖² ≤ g⋆ x`. -/
private theorem inner_sub_add_le_fenchelConjugate {β : ℝ}
    (h : ∀ w z, g z ≤ g w + ⟪G w, z - w⟫ + β / 2 * ‖z - w‖ ^ 2) (w x : H) :
    ((⟪w, x⟫ - g w + β⁻¹ / 2 * ‖x - G w‖ ^ 2 : ℝ) : EReal) ≤
      fenchelConjugate (innerₗ H) (fun y ↦ (g y : EReal)) x := by
  -- Test the supremum at the point `w + β⁻¹ (x - G w)`.
  refine le_trans ?_ (sub_le_fenchelConjugate (innerₗ H) _ (w + β⁻¹ • (x - G w)) x)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hw := h w (w + β⁻¹ • (x - G w))
  have hβ : β * β⁻¹ ^ 2 = β⁻¹ := by
    rcases eq_or_ne β 0 with rfl | hβ
    · simp
    · field_simp
  have hsq : ⟪x - G w, x⟫ - ⟪G w, x - G w⟫ = ‖x - G w‖ ^ 2 := by
    rw [real_inner_comm (x - G w) (G w), ← inner_sub_right, real_inner_self_eq_norm_sq]
  rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right] at hw
  rw [inner_add_left, real_inner_smul_left]
  linear_combination hw - β⁻¹ * hsq + ‖x - G w‖ ^ 2 / 2 * hβ

/-- If a real function `g` lies below the paraboloids `z ↦ g w + ⟪G w, z - w⟫ + β/2 ‖z - w‖²` of
curvature `β ≥ 0`, one for each point `w`, then `g⋆ - β⁻¹/2 ‖·‖²` has a convex real epigraph. No
convexity of `g` is needed. For `β = 0` the subtracted term is `0`. -/
theorem convex_epigraph_fenchelConjugate_sub_of_le_add_inner_add {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ w z, g z ≤ g w + ⟪G w, z - w⟫ + β / 2 * ‖z - w‖ ^ 2) :
    Convex ℝ {p : H × ℝ | fenchelConjugate (innerₗ H) (fun y ↦ (g y : EReal)) p.1 -
      ((β⁻¹ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  -- Expanding the square, `⟪w, x⟫ - g w + β⁻¹/2 ‖x - G w‖² - β⁻¹/2 ‖x‖²` is affine in `x`.
  have haff (w x : H) : ⟪w, x⟫ - g w + β⁻¹ / 2 * ‖x - G w‖ ^ 2 - β⁻¹ / 2 * ‖x‖ ^ 2 =
      ⟪w - β⁻¹ • G w, x⟫ + (β⁻¹ / 2 * ‖G w‖ ^ 2 - g w) := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_comm (G w) x]
    ring
  -- So the epigraph is an intersection of half-spaces.
  have hset : {p : H × ℝ | fenchelConjugate (innerₗ H) (fun y ↦ (g y : EReal)) p.1 -
      ((β⁻¹ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      ⋂ w, {p : H × ℝ | (innerₗ H (w - β⁻¹ • G w) ∘ₗ LinearMap.fst ℝ H ℝ - LinearMap.snd ℝ H ℝ) p ≤
        g w - β⁻¹ / 2 * ‖G w‖ ^ 2} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, mem_iInter, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, innerₗ_apply_apply]
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_add]
    constructor
    · intro hx w
      have hw := EReal.coe_le_coe_iff.1 ((inner_sub_add_le_fenchelConjugate h w x).trans hx)
      linarith [haff w x]
    · refine fun hx ↦ fenchelConjugate_le _ fun w ↦ ?_
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hnn : 0 ≤ β⁻¹ / 2 * ‖x - G w‖ ^ 2 := by positivity
      linarith [haff w x, hx w]
  rw [hset]
  exact convex_iInter fun w ↦ convex_halfSpace_le (LinearMap.isLinear _) _

/-- **The conjugate of a function with Lipschitz gradient is strongly convex.** If `g` has an
`L`-Lipschitz gradient `G`, then `g⋆ - L⁻¹/2 ‖·‖²` has a convex real epigraph. Neither convexity of
`g` nor completeness of the space is needed. -/
theorem _root_.LipschitzWith.convex_epigraph_fenchelConjugate_sub {L : ℝ≥0}
    (hG : LipschitzWith L G) (hg : ∀ x, HasFDerivAt g (innerSL ℝ (G x)) x) :
    Convex ℝ {p : H × ℝ | fenchelConjugate (innerₗ H) (fun y ↦ (g y : EReal)) p.1 -
      (((L : ℝ)⁻¹ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
  convex_epigraph_fenchelConjugate_sub_of_le_add_inner_add L.coe_nonneg
    (le_add_inner_add_of_lipschitzWith hg hG)

end Paraboloid

variable [CompleteSpace H]

/-! ### The conjugate of a strongly convex function -/

section StrongConvex

variable {f : H → EReal} {μ : ℝ}
  (hconv : Convex ℝ {p : H × ℝ | f p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2})

omit [CompleteSpace H] in
include hconv in
/-- A selection of the inverse of the subdifferential of a `μ`-strongly convex function, `μ > 0`, is
`μ⁻¹`-Lipschitz. -/
private theorem lipschitzWith_of_forall_mem_subdifferential (hμ : 0 < μ) {T : H → H}
    (hT : ∀ y, y ∈ subdifferential (innerₗ H) f (T y)) :
    LipschitzWith (Real.toNNReal μ⁻¹) T := .of_dist_le_mul fun y₁ y₂ ↦ by
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hμ.le), ← div_eq_inv_mul]
  exact strongConvex_norm_sub_le_of_mem_subdifferential hconv hμ (hT y₁) (hT y₂)

include hconv in
/-- If `f` is `μ`-strongly convex, `μ > 0`, and `y ∈ ∂f(x)`, then `f⋆` has gradient `x` at `y`. The
subgradient already makes `f` proper, and `f` need not be lower semicontinuous. -/
theorem strongConvex_hasGradientAt_fenchelConjugate (hμ : 0 < μ) {x y : H}
    (hy : y ∈ subdifferential (innerₗ H) f x) :
    HasGradientAt (fun z ↦ (fenchelConjugate (innerₗ H) f z).toReal) x y := by
  have hx := mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hy
  have hyx := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hy
  rw [innerₗ_apply_apply] at hyx
  -- The paraboloid supporting `f` at `x` gives a paraboloid of curvature `μ⁻¹` above `f⋆` at `y`.
  have hup (z : H) : fenchelConjugate (innerₗ H) f z ≤
      (((fenchelConjugate (innerₗ H) f y).toReal + ⟪x, z - y⟫ + μ⁻¹ / 2 * ‖z - y‖ ^ 2 : ℝ) :
        EReal) := by
    refine fenchelConjugate_le _ fun x' ↦ (EReal.sub_le_sub le_rfl
      (strongConvex_add_inner_add_le_of_mem_subdifferential hconv hy x')).trans ?_
    rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential _ hy)
      (ne_bot_of_mem_subdifferential _ hy), innerₗ_apply_apply, ← EReal.coe_add,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hyoung := two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ) (x' - x) (z - y) hμ
    rw [RCLike.re_to_real] at hyoung
    have hexp : ⟪x', z⟫ = ⟪x, y⟫ + ⟪x, z - y⟫ + ⟪x' - x, y⟫ + ⟪x' - x, z - y⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    linarith
  -- The subgradient `x` of `f⋆` at `y` bounds `f⋆` below by its tangent, so the error is `O(‖·‖²)`.
  rw [hasGradientAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound (μ⁻¹ / 2) (.of_forall fun z ↦ ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub y one_lt_two)
  have hz := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hup z)
  have h₁ := toReal_add_le_toReal_of_mem_subdifferential _ hx hz
  have h₂ := EReal.toReal_le_toReal (hup z) (apply_ne_bot_of_mem_subdifferential _ hx z)
    (EReal.coe_ne_top _)
  rw [LinearMap.flip_apply, innerₗ_apply_apply] at h₁
  rw [EReal.toReal_coe] at h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  linarith

variable (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤) (hlsc : LowerSemicontinuous f) (hμ : 0 < μ)
include hconv hbot hdom hlsc hμ

/-- The conjugate of a proper lower semicontinuous `μ`-strongly convex function, `μ > 0`, never
takes the value `⊤`. -/
theorem strongConvex_fenchelConjugate_ne_top (y : H) : fenchelConjugate (innerₗ H) f y ≠ ⊤ := by
  obtain ⟨x, hx, -⟩ := strongConvex_existsUnique_mem_subdifferential hconv hbot hdom hlsc hμ y
  exact fenchelConjugate_ne_top_of_mem_subdifferential _ hx

/-- The conjugate of a proper lower semicontinuous `μ`-strongly convex function, `μ > 0`, is
differentiable. -/
theorem strongConvex_differentiable_fenchelConjugate :
    Differentiable ℝ fun y ↦ (fenchelConjugate (innerₗ H) f y).toReal := fun y ↦ by
  obtain ⟨x, hx, -⟩ := strongConvex_existsUnique_mem_subdifferential hconv hbot hdom hlsc hμ y
  exact (strongConvex_hasGradientAt_fenchelConjugate hconv hμ hx).differentiableAt

/-- **The gradient of the conjugate of a strongly convex function inverts the subdifferential**:
if `f` is proper, lower semicontinuous and `μ`-strongly convex, `μ > 0`, then `∇f⋆ y = x` exactly
when `y ∈ ∂f(x)`. -/
theorem strongConvex_gradient_fenchelConjugate_eq_iff {x y : H} :
    gradient (fun z ↦ (fenchelConjugate (innerₗ H) f z).toReal) y = x ↔
      y ∈ subdifferential (innerₗ H) f x := by
  refine ⟨?_, fun hy ↦ (strongConvex_hasGradientAt_fenchelConjugate hconv hμ hy).gradient⟩
  rintro rfl
  obtain ⟨x, hx, -⟩ := strongConvex_existsUnique_mem_subdifferential hconv hbot hdom hlsc hμ y
  rwa [(strongConvex_hasGradientAt_fenchelConjugate hconv hμ hx).gradient]

/-- The conjugate of a proper lower semicontinuous `μ`-strongly convex function, `μ > 0`, has a
`μ⁻¹`-Lipschitz gradient. -/
theorem strongConvex_lipschitzWith_gradient_fenchelConjugate :
    LipschitzWith (Real.toNNReal μ⁻¹)
      (gradient fun y ↦ (fenchelConjugate (innerₗ H) f y).toReal) :=
  lipschitzWith_of_forall_mem_subdifferential hconv hμ fun _ ↦
    (strongConvex_gradient_fenchelConjugate_eq_iff hconv hbot hdom hlsc hμ).1 rfl

end StrongConvex

/-! ### The equivalence -/

/-- **Strong convexity is dual to Lipschitz continuity of the gradient.** Let `f` be a lower
semicontinuous function on a real Hilbert space with convex real epigraph, never `⊥`, and let
`μ > 0`. Then `f - μ/2 ‖·‖²` has a convex real epigraph exactly when `f⋆` never takes the value `⊤`
and its real representative is differentiable with `μ⁻¹`-Lipschitz gradient. The function
`f ≡ ⊤`, for which `f⋆ ≡ ⊥` has real representative `0`, satisfies both conditions. -/
theorem strongConvex_iff_lipschitzWith_gradient_fenchelConjugate {f : H → EReal} {μ : ℝ}
    (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hlsc : LowerSemicontinuous f) (hμ : 0 < μ) :
    Convex ℝ {p : H × ℝ | f p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} ↔
      (∀ y, fenchelConjugate (innerₗ H) f y ≠ ⊤) ∧
        Differentiable ℝ (fun y ↦ (fenchelConjugate (innerₗ H) f y).toReal) ∧
        LipschitzWith (Real.toNNReal μ⁻¹)
          (gradient fun y ↦ (fenchelConjugate (innerₗ H) f y).toReal) := by
  by_cases hdom : ∃ x, f x ≠ ⊤
  swap
  · -- If `f ≡ ⊤`, the epigraph is empty and `f⋆ ≡ ⊥`.
    obtain rfl : f = ⊤ := funext fun x ↦ not_not.1 fun hx ↦ hdom ⟨x, hx⟩
    simp only [Pi.top_apply, EReal.top_sub_coe, top_le_iff, EReal.coe_ne_top, ofPred_false,
      convex_empty, fenchelConjugate_top, EReal.toReal_bot]
    simp [LipschitzWith.const']
  refine ⟨fun hconv ↦ ⟨strongConvex_fenchelConjugate_ne_top hconv hbot hdom hlsc hμ,
    strongConvex_differentiable_fenchelConjugate hconv hbot hdom hlsc hμ,
    strongConvex_lipschitzWith_gradient_fenchelConjugate hconv hbot hdom hlsc hμ⟩, ?_⟩
  rintro ⟨htop, hd, hlip⟩
  -- By Fenchel–Moreau, `f` is the conjugate of the real function `f⋆`.
  obtain ⟨x₀, hx₀⟩ := hdom
  have hcoe : (fun y ↦ ((fenchelConjugate (innerₗ H) f y).toReal : EReal)) =
      fenchelConjugate (innerₗ H) f :=
    funext fun y ↦ EReal.coe_toReal (htop y) (fenchelConjugate_ne_bot _ hx₀ y)
  have h := hlip.convex_epigraph_fenchelConjugate_sub fun y ↦ (hd y).hasGradientAt.hasFDerivAt
  rwa [hcoe, fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf hlsc hbot,
    Real.coe_toNNReal _ (inv_nonneg.2 hμ.le), inv_inv] at h

/-- **Lipschitz continuity of the gradient is dual to strong convexity.** A lower semicontinuous
convex function `g` on a real Hilbert space is differentiable with `L`-Lipschitz gradient, `L > 0`,
exactly when `g⋆ - L⁻¹/2 ‖·‖²` has a convex real epigraph. -/
theorem _root_.ConvexOn.lipschitzWith_gradient_iff_convex_epigraph_fenchelConjugate_sub
    {g : H → ℝ} (hg : ConvexOn ℝ univ g) (hlsc : LowerSemicontinuous g) {L : ℝ≥0} (hL : 0 < L) :
    Differentiable ℝ g ∧ LipschitzWith L (gradient g) ↔
      Convex ℝ {p : H × ℝ | fenchelConjugate (innerₗ H) (fun y ↦ (g y : EReal)) p.1 -
        (((L : ℝ)⁻¹ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  have hcl := hg.closedProperConvex_coe hlsc
  have hbi := fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hcl.convex_epigraph
    hcl.lowerSemicontinuous hcl.ne_bot
  rw [strongConvex_iff_lipschitzWith_gradient_fenchelConjugate
    (f := fenchelConjugate (innerₗ H) fun y ↦ (g y : EReal))
    (convex_epigraph_fenchelConjugate _ _) (fenchelConjugate_ne_bot _ (EReal.coe_ne_top (g 0)))
    (lowerSemicontinuous_fenchelConjugate_innerₗ _) (inv_pos.2 (NNReal.coe_pos.2 hL)), hbi]
  simp only [EReal.toReal_coe, inv_inv, Real.toNNReal_coe, ne_eq, EReal.coe_ne_top,
    not_false_eq_true, implies_true, true_and]

end TauCeti

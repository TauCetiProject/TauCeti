/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Smooth
public import TauCeti.Geometry.Lie.SchwartzFunction.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Operations on Schwartz functions on a Lie group

Let `G` be a real Lie group with a height `H`. This file proves that the following operations
preserve the Schwartz functions relative to `H` and are continuous on `LieSchwartzFunction I H`:

* left and right differentiation `L_X`, `R_X`, which shift the words of the seminorms;
* left translation `f ↦ f (y⁻¹ ·)` and right translation `f ↦ f (· y)` by a fixed element `y`,
  which act on the words through the adjoint representation and on the height by
  submultiplicativity;
* inversion `f ↦ f (·⁻¹)`, by the polynomial bound of `H g⁻¹`, and complex conjugation, hence the
  involution `f^* g = conj (f g⁻¹)`.

It also proves that the space depends on the height only up to polynomial equivalence.

The conventions are those of test functions on `G` (`TauCeti.LieTestFunction`).

## Main definitions

* `TauCeti.LieSchwartzFunction.changeHeight`: if `H'` is polynomially dominated by `H`, a Schwartz
  function relative to `H` is one relative to `H'`.
* `TauCeti.LieSchwartzFunction.congrHeight`: polynomially equivalent heights have the same Schwartz
  functions, with the same topology.
* `TauCeti.LieSchwartzFunction.leftDeriv`, `TauCeti.LieSchwartzFunction.rightDeriv`.
* `TauCeti.LieSchwartzFunction.leftTranslate`, `TauCeti.LieSchwartzFunction.rightTranslate`.
* `TauCeti.LieSchwartzFunction.inversion`, `TauCeti.LieSchwartzFunction.conj`,
  `TauCeti.LieSchwartzFunction.involution`.

## Main results

* `TauCeti.LieSchwartzFunction.exists_coe_eq_invariantDeriv`: the iterated derivatives `L_w R_v f`
  of a Schwartz function are Schwartz functions.
* `TauCeti.LieSchwartzFunction.exists_forall_pow_mul_invariantDeriv_mul_le`: the weighted
  derivatives of `f χ` are bounded in terms of bounds for the derivatives of the smooth function
  `χ`.
* `TauCeti.LieSchwartzFunction.leftDeriv_leftTranslate`,
  `TauCeti.LieSchwartzFunction.rightDeriv_rightTranslate`: translations transform the derivatives
  through the adjoint representation.
* `TauCeti.LieSchwartzFunction.leftDeriv_inversion`,
  `TauCeti.LieSchwartzFunction.rightDeriv_inversion`: inversion exchanges left and right
  differentiation up to sign.
* `TauCeti.LieSchwartzFunction.leftDeriv_conj`, `TauCeti.LieSchwartzFunction.rightDeriv_conj`:
  conjugation commutes with differentiation, so the involution also exchanges left and right
  differentiation up to sign (`TauCeti.LieSchwartzFunction.leftDeriv_involution`,
  `TauCeti.LieSchwartzFunction.rightDeriv_involution`).
* `TauCeti.subset_schwartzSubmodule`: a set of smooth functions stable under left and right
  differentiation consists of Schwartz functions if each of them decreases faster than every power
  of the height.
* `TauCeti.LieSchwartzFunction.const_mem_schwartzSubmodule`: if the height is bounded, constants are
  Schwartz functions. For an unbounded height only zero is
  (`TauCeti.LieSchwartzFunction.const_mem_schwartzSubmodule_iff`).

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H H' : GroupHeight G}

namespace LieSchwartzFunction

/-- The estimate behind the change of the height, translations and inversion. If the invariant
derivatives of `T f` at `g` are invariant derivatives of `f` at `φ g`, and the height `H' g` is
polynomially bounded by `H (φ g)`, then the Schwartz seminorms of `T f` relative to `H'` are bounded
by continuous seminorms of `f`. -/
private theorem exists_continuous_seminorm_of_comp
    {T : LieSchwartzFunction I H → G → ℂ} {φ : G → G} (hφ : HasModerateGrowth (H ∘ φ) H')
    {w v w' v' : List (GroupLieAlgebra I G)}
    (hT : ∀ f g, invariantDeriv w v (T f) g = invariantDeriv w' v' f (φ g)) (r : ℕ) :
    ∃ q : Seminorm ℂ (LieSchwartzFunction I H), Continuous q ∧
      ∀ f g, H' g ^ r * ‖invariantDeriv w v (T f) g‖ ≤ q f := by
  obtain ⟨C, N, hC⟩ := (HasModerateGrowth.iff_nat fun g ↦ H.one_le (φ g)).1 hφ
  have hH (g : G) : H' g ≤ max C 0 * H (φ g) ^ N := (Real.le_norm_self _).trans <| (hC g).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (H.nonneg _) N)
  obtain ⟨q, hq, hle⟩ :=
    exists_continuous_seminorm_ge (I := I) (H := H) (max C 0 ^ r) (N * r) w' v'
  refine ⟨q, hq, fun f g ↦ le_trans ?_ (hle f)⟩
  calc H' g ^ r * ‖invariantDeriv w v (T f) g‖
      ≤ (max C 0 * H (φ g) ^ N) ^ r * ‖invariantDeriv w' v' f (φ g)‖ := by
        rw [hT]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H'.nonneg g) (hH g) r) (norm_nonneg _)
    _ = max C 0 ^ r * (H (φ g) ^ (N * r) * ‖invariantDeriv w' v' f (φ g)‖) := by
        rw [mul_pow, pow_mul, mul_assoc]
    _ ≤ max C 0 ^ r * seminorm (N * r) w' v' f :=
        mul_le_mul_of_nonneg_left (le_seminorm _ w' v' f _) (by positivity)

/-! ### Independence of the height -/

/-- If the height `H'` is polynomially dominated by `H`, then a Schwartz function relative to `H`
is one relative to `H'`, and this inclusion is continuous. -/
def changeHeight (h : HasModerateGrowth ⇑H ⇑H') :
    LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H' :=
  mkCLM (toContMDiffMap I H) fun r _ _ ↦
    exists_continuous_seminorm_of_comp (φ := id) h
      (fun f g ↦ by rw [coe_toContMDiffMap, id_eq]) r

@[simp]
theorem changeHeight_apply (h : HasModerateGrowth ⇑H ⇑H') (f : LieSchwartzFunction I H) (g : G) :
    changeHeight h f g = f g := by
  rw [changeHeight, coe_mkCLM, coe_toContMDiffMap]

/-- **The space of Schwartz functions depends on the height only up to polynomial equivalence**:
for heights which dominate each other polynomially the Schwartz functions are the same, with the
same topology. -/
def congrHeight (h : HasModerateGrowth ⇑H ⇑H') (h' : HasModerateGrowth ⇑H' ⇑H) :
    LieSchwartzFunction I H ≃L[ℂ] LieSchwartzFunction I H' :=
  .ofContinuousLinearMap (changeHeight h) (changeHeight h')
    (ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp)
    (ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp)

@[simp]
theorem congrHeight_apply (h : HasModerateGrowth ⇑H ⇑H') (h' : HasModerateGrowth ⇑H' ⇑H)
    (f : LieSchwartzFunction I H) (g : G) : congrHeight h h' f g = f g := by
  rw [congrHeight, ContinuousLinearEquiv.coe_ofContinuousLinearMap, changeHeight_apply]

@[simp]
theorem congrHeight_symm (h : HasModerateGrowth ⇑H ⇑H') (h' : HasModerateGrowth ⇑H' ⇑H) :
    (congrHeight (I := I) h h').symm = congrHeight h' h := by
  rw [congrHeight, ContinuousLinearEquiv.symm_ofContinuousLinearMap, congrHeight]

/-! ### Differentiation -/

/-- **Right differentiation** `R_X f (g) = d/dt|₀ f (g exp(tX))` of Schwartz functions, a continuous
linear map. -/
def rightDeriv (X : GroupLieAlgebra I G) : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (smoothRightDeriv X ∘ₗ toContMDiffMap I H) fun r w v ↦
    ⟨seminorm r w (v ++ [X]), continuous_seminorm _ _ _, fun f g ↦ by
      simpa [invariantDeriv_frameDeriv_mulInvariantVectorField] using
        le_seminorm r w (v ++ [X]) f g⟩

@[simp]
theorem toContMDiffMap_rightDeriv (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    toContMDiffMap I H (rightDeriv X f) = smoothRightDeriv X (toContMDiffMap I H f) := by
  rw [rightDeriv, toContMDiffMap_mkCLM, LinearMap.comp_apply]

@[simp]
theorem coe_rightDeriv (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    ⇑(rightDeriv X f) = frameDeriv I mulInvariantVectorField X f := by
  rw [← coe_toContMDiffMap, toContMDiffMap_rightDeriv, coe_smoothRightDeriv, coe_toContMDiffMap]

/-- The Schwartz seminorms of a right derivative. -/
theorem seminorm_rightDeriv (r : ℕ) (w v : List (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G)
    (f : LieSchwartzFunction I H) :
    seminorm r w v (rightDeriv X f) = seminorm r w (v ++ [X]) f := by
  simp only [seminorm_apply, coe_rightDeriv, invariantDeriv_frameDeriv_mulInvariantVectorField]

/-- Right differentiation is additive in the Lie algebra element. -/
theorem rightDeriv_add (X Y : GroupLieAlgebra I G) :
    rightDeriv (X + Y) = rightDeriv (H := H) X + rightDeriv Y :=
  ContinuousLinearMap.ext fun f ↦ toContMDiffMap_injective <| by simp [smoothRightDeriv_add]

/-- Right differentiation is real homogeneous in the Lie algebra element. -/
theorem rightDeriv_smul (c : ℝ) (X : GroupLieAlgebra I G) :
    rightDeriv (c • X) = (c : ℂ) • rightDeriv (H := H) X :=
  ContinuousLinearMap.ext fun f ↦ toContMDiffMap_injective <| by simp [smoothRightDeriv_smul]

/-- Right differentiation commutes with the change of the height. -/
theorem rightDeriv_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (X : GroupLieAlgebra I G)
    (f : LieSchwartzFunction I H) :
    rightDeriv X (changeHeight h f) = changeHeight h (rightDeriv X f) := by
  rw [← DFunLike.coe_fn_eq, coe_rightDeriv, funext (changeHeight_apply h f),
    funext (changeHeight_apply h _), coe_rightDeriv]

/-- **A criterion for Schwartz functions.** If a set `S` of smooth functions is stable under left
and right differentiation, and every function in `S` has bounded product with every power of the
height, then all functions in `S` are Schwartz functions. -/
theorem _root_.TauCeti.subset_schwartzSubmodule {S : Set C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hL : ∀ X, ∀ f ∈ S, smoothLeftDeriv X f ∈ S) (hR : ∀ X, ∀ f ∈ S, smoothRightDeriv X f ∈ S)
    (hb : ∀ f ∈ S, ∀ r : ℕ, ∃ C : ℝ, ∀ g, H g ^ r * ‖f g‖ ≤ C) :
    S ⊆ schwartzSubmodule I H := fun f hf ↦ by
  refine mem_schwartzSubmodule.2 fun r w v ↦ ?_
  obtain ⟨f', hf', h⟩ := exists_mem_coe_eq_invariantDeriv hL hR hf w v
  simpa only [← h] using hb f' hf' r

/-- **Constants are Schwartz functions** relative to a bounded height. For an unbounded height see
`TauCeti.LieSchwartzFunction.const_mem_schwartzSubmodule_iff`. -/
theorem const_mem_schwartzSubmodule (hH : BddAbove (range H)) (c : ℂ) :
    ContMDiffMap.const c ∈ schwartzSubmodule I H := by
  refine subset_schwartzSubmodule
    (S := range ContMDiffMap.const) ?_ ?_ ?_ ⟨c, rfl⟩
  · rintro X _ ⟨c, rfl⟩
    refine ⟨0, ContMDiffMap.coe_injective ?_⟩
    rw [coe_smoothLeftDeriv, funext (ContMDiffMap.const_apply c), frameDeriv_const]
    exact funext (ContMDiffMap.const_apply 0)
  · rintro X _ ⟨c, rfl⟩
    refine ⟨0, ContMDiffMap.coe_injective ?_⟩
    rw [coe_smoothRightDeriv, funext (ContMDiffMap.const_apply c), frameDeriv_const]
    exact funext (ContMDiffMap.const_apply 0)
  · rintro _ ⟨c, rfl⟩ r
    obtain ⟨B, hB⟩ := hH
    refine ⟨B ^ r * ‖c‖, fun g ↦ ?_⟩
    rw [ContMDiffMap.const_apply]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (H.nonneg g) (hB (mem_range_self g)) r) (norm_nonneg _)

section LeftDeriv

variable [CompleteSpace E]

/-- **Left differentiation** `L_X f (g) = d/dt|₀ f (exp(tX) g)` of Schwartz functions, a continuous
linear map. -/
def leftDeriv (X : GroupLieAlgebra I G) : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (smoothLeftDeriv X ∘ₗ toContMDiffMap I H) fun r w v ↦
    ⟨seminorm r (w ++ [X]) v, continuous_seminorm _ _ _, fun f g ↦ by
      simpa [invariantDeriv_frameDeriv_mulRightInvariantVectorField f.contMDiff] using
        le_seminorm r (w ++ [X]) v f g⟩

@[simp]
theorem toContMDiffMap_leftDeriv (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    toContMDiffMap I H (leftDeriv X f) = smoothLeftDeriv X (toContMDiffMap I H f) := by
  rw [leftDeriv, toContMDiffMap_mkCLM, LinearMap.comp_apply]

@[simp]
theorem coe_leftDeriv (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    ⇑(leftDeriv X f) = frameDeriv I mulRightInvariantVectorField X f := by
  rw [← coe_toContMDiffMap, toContMDiffMap_leftDeriv, coe_smoothLeftDeriv, coe_toContMDiffMap]

/-- The Schwartz seminorms of a left derivative. -/
theorem seminorm_leftDeriv (r : ℕ) (w v : List (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G)
    (f : LieSchwartzFunction I H) :
    seminorm r w v (leftDeriv X f) = seminorm r (w ++ [X]) v f := by
  simp only [seminorm_apply, coe_leftDeriv,
    invariantDeriv_frameDeriv_mulRightInvariantVectorField f.contMDiff]

/-- Left and right differentiation of Schwartz functions commute. -/
theorem leftDeriv_rightDeriv (X Y : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    leftDeriv X (rightDeriv Y f) = rightDeriv Y (leftDeriv X f) :=
  toContMDiffMap_injective <| by simp [smoothLeftDeriv_smoothRightDeriv]

/-- Left differentiation is additive in the Lie algebra element. -/
theorem leftDeriv_add (X Y : GroupLieAlgebra I G) :
    leftDeriv (X + Y) = leftDeriv (H := H) X + leftDeriv Y :=
  ContinuousLinearMap.ext fun f ↦ toContMDiffMap_injective <| by simp [smoothLeftDeriv_add]

/-- Left differentiation is real homogeneous in the Lie algebra element. -/
theorem leftDeriv_smul (c : ℝ) (X : GroupLieAlgebra I G) :
    leftDeriv (c • X) = (c : ℂ) • leftDeriv (H := H) X :=
  ContinuousLinearMap.ext fun f ↦ toContMDiffMap_injective <| by simp [smoothLeftDeriv_smul]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Right differentiation respects brackets: `R_⁅X, Y⁆ f = R_X (R_Y f) - R_Y (R_X f)`. -/
theorem rightDeriv_lie (X Y : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    rightDeriv ⁅X, Y⁆ f = rightDeriv X (rightDeriv Y f) - rightDeriv Y (rightDeriv X f) :=
  toContMDiffMap_injective <| by simp [smoothRightDeriv_lie]

/-- Left differentiation reverses brackets: `L_⁅X, Y⁆ f = L_Y (L_X f) - L_X (L_Y f)`. -/
theorem leftDeriv_lie (X Y : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    leftDeriv ⁅X, Y⁆ f = leftDeriv Y (leftDeriv X f) - leftDeriv X (leftDeriv Y f) :=
  toContMDiffMap_injective <| by simp [smoothLeftDeriv_lie]

/-- Left differentiation commutes with the change of the height. -/
theorem leftDeriv_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (X : GroupLieAlgebra I G)
    (f : LieSchwartzFunction I H) :
    leftDeriv X (changeHeight h f) = changeHeight h (leftDeriv X f) := by
  rw [← DFunLike.coe_fn_eq, coe_leftDeriv, funext (changeHeight_apply h f),
    funext (changeHeight_apply h _), coe_leftDeriv]

/-- **The invariant derivatives `L_w R_v f` of a Schwartz function are Schwartz functions.** -/
theorem exists_coe_eq_invariantDeriv (w v : List (GroupLieAlgebra I G))
    (f : LieSchwartzFunction I H) : ∃ f' : LieSchwartzFunction I H, ⇑f' = invariantDeriv w v f := by
  obtain ⟨_, ⟨f', rfl⟩, h⟩ := exists_mem_coe_eq_invariantDeriv
    (S := Set.range (toContMDiffMap I H))
    (by rintro X _ ⟨f, rfl⟩; exact ⟨leftDeriv X f, toContMDiffMap_leftDeriv X f⟩)
    (by rintro X _ ⟨f, rfl⟩; exact ⟨rightDeriv X f, toContMDiffMap_rightDeriv X f⟩)
    (mem_range_self f) w v
  exact ⟨f', by simpa only [coe_toContMDiffMap] using h⟩

/-! ### Multiplication -/

omit [CompleteSpace E] in
/-- Weighted bounds for an invariant derivative of two smooth functions add up to a bound for their
sum. This is the estimate in both induction steps of `exists_forall_pow_mul_invariantDeriv_mul_le`,
where the two functions are the terms of the product rule. -/
private theorem pow_mul_norm_invariantDeriv_add_le {r : ℕ} {w v : List (GroupLieAlgebra I G)}
    {a b : G → ℂ} (ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ b) {g : G} {B₁ B₂ : ℝ}
    (h₁ : H g ^ r * ‖invariantDeriv w v a g‖ ≤ B₁) (h₂ : H g ^ r * ‖invariantDeriv w v b g‖ ≤ B₂) :
    H g ^ r * ‖invariantDeriv w v (a + b) g‖ ≤ B₁ + B₂ := by
  rw [invariantDeriv_add ha _ _ hb]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (H.nonneg g) r)).trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₂

/-- **Multiplication of a Schwartz function by a function with bounded derivatives.** For a Schwartz
function `f`, the function `H ^ r |L_w R_v (f χ)|` has a bound that only depends on bounds `C` for
the invariant derivatives of the smooth function `χ`. -/
theorem exists_forall_pow_mul_invariantDeriv_mul_le (r : ℕ) (w v : List (GroupLieAlgebra I G))
    (C : List (GroupLieAlgebra I G) → List (GroupLieAlgebra I G) → ℝ)
    (f : LieSchwartzFunction I H) :
    ∃ B : ℝ, ∀ χ : G → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ χ → (∀ w v g, ‖invariantDeriv w v χ g‖ ≤ C w v) →
      ∀ g, H g ^ r * ‖invariantDeriv w v (⇑f * χ) g‖ ≤ B := by
  -- Apply the product rule to the innermost derivative, first for all `R`, then for all `L`.
  induction v using List.reverseRecOn generalizing C f with
  | append_singleton v X ih =>
    obtain ⟨B₁, h₁⟩ := ih (fun w v ↦ C w (v ++ [X])) f
    obtain ⟨B₂, h₂⟩ := ih C (rightDeriv X f)
    refine ⟨B₁ + B₂, fun χ hχ hC g ↦ ?_⟩
    have hχ' := hχ.frameDeriv contMDiff_mulInvariantVectorField_infty X
    rw [← invariantDeriv_frameDeriv_mulInvariantVectorField, frameDeriv_mul _ _
      (f.contMDiff.mdifferentiable (by simp)) (hχ.mdifferentiable (by simp)), ← coe_rightDeriv]
    exact pow_mul_norm_invariantDeriv_add_le (f.contMDiff.mul hχ')
      ((rightDeriv X f).contMDiff.mul hχ) (h₁ _ hχ' (fun w v g ↦ by
        rw [invariantDeriv_frameDeriv_mulInvariantVectorField]; exact hC _ _ g) g) (h₂ χ hχ hC g)
  | nil =>
    induction w using List.reverseRecOn generalizing C f with
    | append_singleton w X ih =>
      obtain ⟨B₁, h₁⟩ := ih (fun w v ↦ C (w ++ [X]) v) f
      obtain ⟨B₂, h₂⟩ := ih C (leftDeriv X f)
      refine ⟨B₁ + B₂, fun χ hχ hC g ↦ ?_⟩
      have hχ' := hχ.frameDeriv contMDiff_mulRightInvariantVectorField_infty X
      rw [← invariantDeriv_frameDeriv_mulRightInvariantVectorField (f.contMDiff.mul hχ),
        frameDeriv_mul _ _ (f.contMDiff.mdifferentiable (by simp)) (hχ.mdifferentiable (by simp)),
        ← coe_leftDeriv]
      exact pow_mul_norm_invariantDeriv_add_le (f.contMDiff.mul hχ')
        ((leftDeriv X f).contMDiff.mul hχ) (h₁ _ hχ' (fun w v g ↦ by
          rw [invariantDeriv_frameDeriv_mulRightInvariantVectorField hχ]; exact hC _ _ g) g)
        (h₂ χ hχ hC g)
    | nil =>
      refine ⟨seminorm r [] [] f * C [] [], fun χ _ hC g ↦ ?_⟩
      have hf := le_seminorm r [] [] f g
      have hχ := hC [] [] g
      rw [invariantDeriv_nil_nil] at hf hχ ⊢
      rw [Pi.mul_apply, norm_mul, ← mul_assoc]
      exact mul_le_mul hf hχ (norm_nonneg _) (apply_nonneg _ _)

end LeftDeriv

/-! ### Translation -/

/-- Precomposition of a Schwartz function with a smooth self-map of the group, as a smooth
function. -/
private def compSmooth {φ : G → G} (hφ : ContMDiff I I ∞ φ) :
    LieSchwartzFunction I H →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (ContMDiffMap.compRightComplexAlgHom ⟨φ, hφ⟩).toLinearMap ∘ₗ toContMDiffMap I H

private theorem coe_compSmooth {φ : G → G} (hφ : ContMDiff I I ∞ φ)
    (f : LieSchwartzFunction I H) : ⇑(compSmooth hφ f) = f ∘ φ :=
  congrArg (fun a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ ⇑a)
    (ContMDiffMap.compRightComplexAlgHom_apply ⟨φ, hφ⟩ (toContMDiffMap I H f))

/-- **Right translation** `f ↦ f (· y)` of Schwartz functions, a continuous linear map. -/
def rightTranslate (y : G) : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (compSmooth contMDiff_mul_right) fun r w v ↦ by
    refine exists_continuous_seminorm_of_comp (H.hasModerateGrowth_comp_mul_right y)
      (w' := w) (v' := v.map (adjointContinuousLinearMap (I := I) y⁻¹)) (fun f g ↦ ?_) r
    rw [coe_compSmooth]
    exact congrFun (invariantDeriv_comp_mul_right f.contMDiff w v y) g

@[simp]
theorem rightTranslate_apply (y : G) (f : LieSchwartzFunction I H) (g : G) :
    rightTranslate y f g = f (g * y) := by
  rw [rightTranslate, coe_mkCLM, coe_compSmooth, comp_apply]

@[simp]
theorem rightTranslate_one (f : LieSchwartzFunction I H) : rightTranslate 1 f = f :=
  ext fun g ↦ by simp

theorem rightTranslate_mul (x y : G) (f : LieSchwartzFunction I H) :
    rightTranslate (x * y) f = rightTranslate x (rightTranslate y f) :=
  ext fun g ↦ by simp [mul_assoc]

/-- **Left translation** `f ↦ f (y⁻¹ ·)` of Schwartz functions, a continuous linear map. -/
def leftTranslate (y : G) : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (compSmooth contMDiff_mul_left) fun r w v ↦ by
    refine exists_continuous_seminorm_of_comp (H.hasModerateGrowth_comp_mul_left y⁻¹)
      (w' := w.map (adjointContinuousLinearMap (I := I) y⁻¹)) (v' := v) (fun f g ↦ ?_) r
    rw [coe_compSmooth]
    exact congrFun (invariantDeriv_comp_mul_left f.contMDiff w v y⁻¹) g

@[simp]
theorem leftTranslate_apply (y : G) (f : LieSchwartzFunction I H) (g : G) :
    leftTranslate y f g = f (y⁻¹ * g) := by
  rw [leftTranslate, coe_mkCLM, coe_compSmooth, comp_apply]

@[simp]
theorem leftTranslate_one (f : LieSchwartzFunction I H) : leftTranslate 1 f = f :=
  ext fun g ↦ by simp

theorem leftTranslate_mul (x y : G) (f : LieSchwartzFunction I H) :
    leftTranslate (x * y) f = leftTranslate x (leftTranslate y f) :=
  ext fun g ↦ by simp [mul_assoc]

theorem leftTranslate_rightTranslate (x y : G) (f : LieSchwartzFunction I H) :
    leftTranslate x (rightTranslate y f) = rightTranslate y (leftTranslate x f) :=
  ext fun g ↦ by simp [mul_assoc]

theorem leftTranslate_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (y : G)
    (f : LieSchwartzFunction I H) :
    leftTranslate y (changeHeight h f) = changeHeight h (leftTranslate y f) :=
  ext fun g ↦ by simp

theorem rightTranslate_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (y : G)
    (f : LieSchwartzFunction I H) :
    rightTranslate y (changeHeight h f) = changeHeight h (rightTranslate y f) :=
  ext fun g ↦ by simp

/-- Right differentiation commutes with left translation. -/
theorem rightDeriv_leftTranslate (X : GroupLieAlgebra I G) (y : G) (f : LieSchwartzFunction I H) :
    rightDeriv X (leftTranslate y f) = leftTranslate y (rightDeriv X f) := by
  simp only [← DFunLike.coe_fn_eq, coe_rightDeriv, funext (leftTranslate_apply y _)]
  exact frameDeriv_comp (f.contMDiff.mdifferentiable (by simp))
    (fun _ ↦ mdifferentiableAt_mul_left) (mfderiv_mul_left_mulInvariantVectorField y⁻¹ · X)

/-- **Right differentiation of a right translate**:
`R_X (f (· y)) = (R_{Ad(y⁻¹) X} f) (· y)`. -/
theorem rightDeriv_rightTranslate (X : GroupLieAlgebra I G) (y : G)
    (f : LieSchwartzFunction I H) :
    rightDeriv X (rightTranslate y f) =
      rightTranslate y (rightDeriv (adjointContinuousLinearMap (I := I) y⁻¹ X) f) := by
  simp only [← DFunLike.coe_fn_eq, coe_rightDeriv, funext (rightTranslate_apply y _)]
  exact frameDeriv_comp (f.contMDiff.mdifferentiable (by simp))
    (fun _ ↦ mdifferentiableAt_mul_right) (mfderiv_mul_right_mulInvariantVectorField y · X)

/-- **Left differentiation of a left translate**:
`L_X (f (y⁻¹ ·)) = (L_{Ad(y⁻¹) X} f) (y⁻¹ ·)`. -/
theorem leftDeriv_leftTranslate [CompleteSpace E] (X : GroupLieAlgebra I G) (y : G)
    (f : LieSchwartzFunction I H) :
    leftDeriv X (leftTranslate y f) =
      leftTranslate y (leftDeriv (adjointContinuousLinearMap (I := I) y⁻¹ X) f) := by
  simp only [← DFunLike.coe_fn_eq, coe_leftDeriv, funext (leftTranslate_apply y _)]
  exact frameDeriv_comp (f.contMDiff.mdifferentiable (by simp))
    (fun _ ↦ mdifferentiableAt_mul_left) (mfderiv_mul_left_mulRightInvariantVectorField y⁻¹ · X)

/-- Left differentiation commutes with right translation. -/
theorem leftDeriv_rightTranslate [CompleteSpace E] (X : GroupLieAlgebra I G) (y : G)
    (f : LieSchwartzFunction I H) :
    leftDeriv X (rightTranslate y f) = rightTranslate y (leftDeriv X f) := by
  simp only [← DFunLike.coe_fn_eq, coe_leftDeriv, funext (rightTranslate_apply y _)]
  exact frameDeriv_comp (f.contMDiff.mdifferentiable (by simp))
    (fun _ ↦ mdifferentiableAt_mul_right) (mfderiv_mul_right_mulRightInvariantVectorField X · y)

/-! ### Conjugation, inversion and the involution -/

/-- **Complex conjugation** of Schwartz functions, a continuous conjugate-linear map. -/
def conj : LieSchwartzFunction I H →L⋆[ℂ] LieSchwartzFunction I H :=
  mkCLM
    { toFun f := ContMDiffMap.conj (toContMDiffMap I H f)
      map_add' f f' := by simp
      map_smul' c f := by simp }
    fun r w v ↦ ⟨seminorm r w v, continuous_seminorm _ _ _, fun f g ↦ by
      have h := congrFun
        (invariantDeriv_clm_comp f.contMDiff w v Complex.conjCLE.toContinuousLinearMap) g
      rw [LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_conj_eq_conjCLE_comp,
        coe_toContMDiffMap, h, comp_apply]
      simpa using le_seminorm r w v f g⟩

@[simp]
theorem toContMDiffMap_conj (f : LieSchwartzFunction I H) :
    toContMDiffMap I H (conj f) = ContMDiffMap.conj (toContMDiffMap I H f) := by
  rw [conj, toContMDiffMap_mkCLM, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem conj_apply (f : LieSchwartzFunction I H) (g : G) : conj f g = starRingEnd ℂ (f g) := by
  rw [← coe_toContMDiffMap, toContMDiffMap_conj, ContMDiffMap.conj_apply, coe_toContMDiffMap,
    starRingEnd_apply]

@[simp]
theorem conj_conj (f : LieSchwartzFunction I H) : conj (conj f) = f :=
  ext fun g ↦ by simp

theorem conj_leftTranslate (y : G) (f : LieSchwartzFunction I H) :
    conj (leftTranslate y f) = leftTranslate y (conj f) :=
  ext fun g ↦ by simp

theorem conj_rightTranslate (y : G) (f : LieSchwartzFunction I H) :
    conj (rightTranslate y f) = rightTranslate y (conj f) :=
  ext fun g ↦ by simp

theorem conj_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (f : LieSchwartzFunction I H) :
    conj (changeHeight h f) = changeHeight h (conj f) :=
  ext fun g ↦ by simp

/-- Right differentiation commutes with complex conjugation. -/
theorem rightDeriv_conj (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    rightDeriv X (conj f) = conj (rightDeriv X f) :=
  toContMDiffMap_injective <| by
    simp only [toContMDiffMap_rightDeriv, toContMDiffMap_conj, smoothRightDeriv_conj]

variable [CompleteSpace E]

/-- Left differentiation commutes with complex conjugation. -/
theorem leftDeriv_conj (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    leftDeriv X (conj f) = conj (leftDeriv X f) :=
  toContMDiffMap_injective <| by
    simp only [toContMDiffMap_leftDeriv, toContMDiffMap_conj, smoothLeftDeriv_conj]

/-- **Inversion** `f ↦ f (·⁻¹)` of Schwartz functions, a continuous linear map. -/
def inversion : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (compSmooth (contMDiff_inv I ∞)) fun r w v ↦ by
    refine exists_continuous_seminorm_of_comp H.hasModerateGrowth_comp_inv
      (w' := v.map (-·)) (v' := w.map (-·)) (fun f g ↦ ?_) r
    rw [coe_compSmooth]
    exact congrFun (invariantDeriv_comp_inv f.contMDiff w v) g

@[simp]
theorem inversion_apply (f : LieSchwartzFunction I H) (g : G) : inversion f g = f g⁻¹ := by
  rw [inversion, coe_mkCLM, coe_compSmooth, comp_apply]

@[simp]
theorem inversion_inversion (f : LieSchwartzFunction I H) : inversion (inversion f) = f :=
  ext fun g ↦ by simp

theorem inversion_leftTranslate (y : G) (f : LieSchwartzFunction I H) :
    inversion (leftTranslate y f) = rightTranslate y (inversion f) :=
  ext fun g ↦ by simp

theorem inversion_rightTranslate (y : G) (f : LieSchwartzFunction I H) :
    inversion (rightTranslate y f) = leftTranslate y (inversion f) :=
  ext fun g ↦ by simp

theorem conj_inversion (f : LieSchwartzFunction I H) : conj (inversion f) = inversion (conj f) :=
  ext fun g ↦ by simp

theorem inversion_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (f : LieSchwartzFunction I H) :
    inversion (changeHeight h f) = changeHeight h (inversion f) :=
  ext fun g ↦ by simp

/-- **Inversion exchanges left and right differentiation**: `L_X (f (·⁻¹)) = -(R_X f) (·⁻¹)`. -/
theorem leftDeriv_inversion (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    leftDeriv X (inversion f) = -inversion (rightDeriv X f) := by
  have hX : rightDeriv (-X) f = -rightDeriv X f := by
    simpa using congrArg (· f) (rightDeriv_smul (H := H) (-1) X)
  rw [← map_neg, ← hX, ← DFunLike.coe_fn_eq, coe_leftDeriv, funext (inversion_apply f),
    funext (inversion_apply _), coe_rightDeriv]
  exact frameDeriv_comp (f.contMDiff.mdifferentiable (by simp))
    ((contMDiff_inv I ∞).mdifferentiable (by simp)) fun x ↦ by
      simp [GroupLieAlgebra.mfderiv_inv_mulRightInvariantVectorField, mulInvariantVectorField_neg]

/-- **Inversion exchanges right and left differentiation**: `R_X (f (·⁻¹)) = -(L_X f) (·⁻¹)`. -/
theorem rightDeriv_inversion (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    rightDeriv X (inversion f) = -inversion (leftDeriv X f) := by
  have h := congrArg inversion (leftDeriv_inversion X (inversion f))
  rw [inversion_inversion, map_neg, inversion_inversion] at h
  rw [h, neg_neg]

/-- **The involution** `f^* g = conj (f g⁻¹)` of Schwartz functions, a continuous conjugate-linear
map. -/
def involution : LieSchwartzFunction I H →L⋆[ℂ] LieSchwartzFunction I H :=
  conj.comp inversion

@[simp]
theorem involution_apply (f : LieSchwartzFunction I H) (g : G) :
    involution f g = starRingEnd ℂ (f g⁻¹) := by
  rw [involution, ContinuousLinearMap.comp_apply, conj_apply, inversion_apply]

theorem involution_eq_conj_inversion (f : LieSchwartzFunction I H) :
    involution f = conj (inversion f) :=
  (rfl)

@[simp]
theorem involution_involution (f : LieSchwartzFunction I H) : involution (involution f) = f :=
  ext fun g ↦ by simp

theorem involution_leftTranslate (y : G) (f : LieSchwartzFunction I H) :
    involution (leftTranslate y f) = rightTranslate y (involution f) :=
  ext fun g ↦ by simp

theorem involution_rightTranslate (y : G) (f : LieSchwartzFunction I H) :
    involution (rightTranslate y f) = leftTranslate y (involution f) :=
  ext fun g ↦ by simp

theorem involution_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (f : LieSchwartzFunction I H) :
    involution (changeHeight h f) = changeHeight h (involution f) :=
  ext fun g ↦ by simp

/-- **The involution exchanges left and right differentiation**: `L_X (f^*) = -(R_X f)^*`. -/
theorem leftDeriv_involution (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    leftDeriv X (involution f) = -involution (rightDeriv X f) := by
  rw [involution_eq_conj_inversion, involution_eq_conj_inversion, leftDeriv_conj,
    leftDeriv_inversion, map_neg]

/-- **The involution exchanges right and left differentiation**: `R_X (f^*) = -(L_X f)^*`. -/
theorem rightDeriv_involution (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    rightDeriv X (involution f) = -involution (leftDeriv X f) := by
  rw [involution_eq_conj_inversion, involution_eq_conj_inversion, rightDeriv_conj,
    rightDeriv_inversion, map_neg]

end LieSchwartzFunction

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.EnvelopingAlgebra.Complex
public import TauCeti.Geometry.Lie.SchwartzFunction.Basic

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

* `TauCeti.LieSchwartzFunction.ofPolyLE`: if `H'` is polynomially dominated by `H`, a Schwartz
  function relative to `H` is one relative to `H'`.
* `TauCeti.LieSchwartzFunction.congrHeight`: polynomially equivalent heights have the same Schwartz
  functions, with the same topology.
* `TauCeti.LieSchwartzFunction.leftDeriv`, `TauCeti.LieSchwartzFunction.rightDeriv`.
* `TauCeti.LieSchwartzFunction.leftTranslate`, `TauCeti.LieSchwartzFunction.rightTranslate`.
* `TauCeti.LieSchwartzFunction.inversion`, `TauCeti.LieSchwartzFunction.conj`,
  `TauCeti.LieSchwartzFunction.involution`.

## Main results

* `TauCeti.subset_schwartzSubmodule`: a set of smooth functions stable under left and right
  differentiation consists of Schwartz functions if each of them decreases faster than every power
  of the height.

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

/-! ### Independence of the height -/

/-- If the height `H'` is polynomially dominated by `H`, then a Schwartz function relative to `H`
is one relative to `H'`, and this inclusion is continuous. -/
def ofPolyLE (h : H'.PolyLE H) : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H' :=
  mkCLM (toContMDiffMap I H) fun r w v ↦ by
    obtain ⟨C, N, hC0, hC⟩ := h.exists_pos
    obtain ⟨q, hq, hle⟩ := exists_continuous_seminorm_ge (I := I) (H := H) (C ^ r) (N * r) w v
    refine ⟨q, hq, fun f g ↦ le_trans ?_ (hle f)⟩
    calc H' g ^ r * ‖invariantDeriv w v f g‖
        ≤ (C * H g ^ N) ^ r * ‖invariantDeriv w v f g‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H'.nonneg g) (hC g) r) (norm_nonneg _)
      _ = C ^ r * (H g ^ (N * r) * ‖invariantDeriv w v f g‖) := by
          rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ C ^ r * seminorm (N * r) w v f :=
          mul_le_mul_of_nonneg_left (le_seminorm _ w v f g) (pow_nonneg hC0.le r)

@[simp]
theorem ofPolyLE_apply (h : H'.PolyLE H) (f : LieSchwartzFunction I H) (g : G) :
    ofPolyLE h f g = f g := by
  rw [ofPolyLE, coe_mkCLM, coe_toContMDiffMap]

/-- **The space of Schwartz functions depends on the height only up to polynomial equivalence**:
for heights which dominate each other polynomially the Schwartz functions are the same, with the
same topology. -/
def congrHeight (h : H'.PolyLE H) (h' : H.PolyLE H') :
    LieSchwartzFunction I H ≃L[ℂ] LieSchwartzFunction I H' :=
  .ofContinuousLinearMap (ofPolyLE h) (ofPolyLE h')
    (ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp)
    (ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp)

@[simp]
theorem congrHeight_apply (h : H'.PolyLE H) (h' : H.PolyLE H') (f : LieSchwartzFunction I H)
    (g : G) : congrHeight h h' f g = f g :=
  ofPolyLE_apply h f g

@[simp]
theorem congrHeight_symm (h : H'.PolyLE H) (h' : H.PolyLE H') :
    (congrHeight (I := I) h h').symm = congrHeight h' h :=
  (rfl)

/-! ### Differentiation -/

/-- **Right differentiation** `R_X f (g) = d/dt|₀ f (g exp(tX))` of Schwartz functions, a continuous
linear map. -/
def rightDeriv (X : GroupLieAlgebra I G) : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (smoothRightDeriv X ∘ₗ toContMDiffMap I H) fun r w v ↦
    ⟨seminorm r w (v ++ [X]), continuous_seminorm _ _ _, fun f g ↦ by
      simpa [invariantDeriv_rightDeriv] using le_seminorm r w (v ++ [X]) f g⟩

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
  simp only [seminorm_apply, coe_rightDeriv, invariantDeriv_rightDeriv]

/-- **A criterion for Schwartz functions.** If a set `S` of smooth functions is stable under left
and right differentiation, and every function in `S` has bounded product with every power of the
height, then all functions in `S` are Schwartz functions. -/
theorem _root_.TauCeti.subset_schwartzSubmodule {S : Set C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hL : ∀ X, ∀ f ∈ S, smoothLeftDeriv X f ∈ S) (hR : ∀ X, ∀ f ∈ S, smoothRightDeriv X f ∈ S)
    (hb : ∀ f ∈ S, ∀ r : ℕ, ∃ C : ℝ, ∀ g, H g ^ r * ‖f g‖ ≤ C) :
    S ⊆ schwartzSubmodule I H := fun f hf ↦ by
  have hv (v : List (GroupLieAlgebra I G)) :
      ∃ f' ∈ S, ⇑f' = frameDerivWord I mulInvariantVectorField v f := by
    induction v with
    | nil => exact ⟨f, hf, by simp⟩
    | cons X v ih =>
      obtain ⟨f', hf', h⟩ := ih
      exact ⟨_, hR X f' hf', by rw [coe_smoothRightDeriv, h, frameDerivWord_cons]⟩
  have hwv (w v : List (GroupLieAlgebra I G)) : ∃ f' ∈ S, ⇑f' = invariantDeriv w v f := by
    induction w with
    | nil => simpa [invariantDeriv_def] using hv v
    | cons X w ih =>
      obtain ⟨f', hf', h⟩ := ih
      exact ⟨_, hL X f' hf', by rw [coe_smoothLeftDeriv, h, invariantDeriv_cons_left]⟩
  refine mem_schwartzSubmodule.2 fun r w v ↦ ?_
  obtain ⟨f', hf', h⟩ := hwv w v
  simpa only [← h] using hb f' hf' r

section LeftDeriv

variable [CompleteSpace E]

/-- **Left differentiation** `L_X f (g) = d/dt|₀ f (exp(tX) g)` of Schwartz functions, a continuous
linear map. -/
def leftDeriv (X : GroupLieAlgebra I G) : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (smoothLeftDeriv X ∘ₗ toContMDiffMap I H) fun r w v ↦
    ⟨seminorm r (w ++ [X]) v, continuous_seminorm _ _ _, fun f g ↦ by
      simpa [invariantDeriv_leftDeriv f.contMDiff] using le_seminorm r (w ++ [X]) v f g⟩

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
  simp only [seminorm_apply, coe_leftDeriv, invariantDeriv_leftDeriv f.contMDiff]

/-- Left and right differentiation of Schwartz functions commute. -/
theorem leftDeriv_rightDeriv (X Y : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    leftDeriv X (rightDeriv Y f) = rightDeriv Y (leftDeriv X f) :=
  DFunLike.coe_injective <| by
    simpa only [coe_leftDeriv, coe_rightDeriv] using
      frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm X Y f.contMDiff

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
    obtain ⟨C, hC0, hC⟩ := H.exists_mul_le
    let v' := v.map (adjointContinuousLinearMap (I := I) y⁻¹)
    obtain ⟨q, hq, hle⟩ :=
      exists_continuous_seminorm_ge (I := I) (H := H) ((C * H y⁻¹) ^ r) r w v'
    refine ⟨q, hq, fun f g ↦ le_trans ?_ (hle f)⟩
    have h := congrFun (invariantDeriv_comp_mul_right f.contMDiff w v y) g
    have hg : H g ≤ C * H y⁻¹ * H (g * y) := by
      simpa [mul_assoc, mul_comm (H y⁻¹)] using hC (g * y) y⁻¹
    rw [coe_compSmooth]
    calc H g ^ r * ‖invariantDeriv w v (fun x ↦ f (x * y)) g‖
        ≤ (C * H y⁻¹ * H (g * y)) ^ r * ‖invariantDeriv w v' f (g * y)‖ := by
          rw [h]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H.nonneg g) hg r) (norm_nonneg _)
      _ = (C * H y⁻¹) ^ r * (H (g * y) ^ r * ‖invariantDeriv w v' f (g * y)‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ (C * H y⁻¹) ^ r * seminorm r w v' f :=
          mul_le_mul_of_nonneg_left (le_seminorm r w v' f _)
            (pow_nonneg (mul_nonneg hC0.le (H.nonneg _)) r)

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
    obtain ⟨C, hC0, hC⟩ := H.exists_mul_le
    let w' := w.map (adjointContinuousLinearMap (I := I) y⁻¹)
    obtain ⟨q, hq, hle⟩ := exists_continuous_seminorm_ge (I := I) (H := H) ((C * H y) ^ r) r w' v
    refine ⟨q, hq, fun f g ↦ le_trans ?_ (hle f)⟩
    have h := congrFun (invariantDeriv_comp_mul_left f.contMDiff w v y⁻¹) g
    have hg : H g ≤ C * H y * H (y⁻¹ * g) := by
      simpa [mul_assoc] using hC y (y⁻¹ * g)
    rw [coe_compSmooth]
    calc H g ^ r * ‖invariantDeriv w v (fun x ↦ f (y⁻¹ * x)) g‖
        ≤ (C * H y * H (y⁻¹ * g)) ^ r * ‖invariantDeriv w' v f (y⁻¹ * g)‖ := by
          rw [h]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H.nonneg g) hg r) (norm_nonneg _)
      _ = (C * H y) ^ r * (H (y⁻¹ * g) ^ r * ‖invariantDeriv w' v f (y⁻¹ * g)‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ (C * H y) ^ r * seminorm r w' v f :=
          mul_le_mul_of_nonneg_left (le_seminorm r w' v f _)
            (pow_nonneg (mul_nonneg hC0.le (H.nonneg _)) r)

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
      have hf : ⇑(ContMDiffMap.conj (toContMDiffMap I H f)) =
          Complex.conjCLE.toContinuousLinearMap ∘ f := funext fun x ↦ by simp
      rw [LinearMap.coe_mk, AddHom.coe_mk, hf, h, comp_apply]
      simpa using le_seminorm r w v f g⟩

@[simp]
theorem conj_apply (f : LieSchwartzFunction I H) (g : G) : conj f g = starRingEnd ℂ (f g) := by
  rw [conj, coe_mkCLM]
  exact ContMDiffMap.conj_apply _ _

@[simp]
theorem conj_conj (f : LieSchwartzFunction I H) : conj (conj f) = f :=
  ext fun g ↦ by simp

variable [CompleteSpace E]

/-- **Inversion** `f ↦ f (·⁻¹)` of Schwartz functions, a continuous linear map. -/
def inversion : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (compSmooth (contMDiff_inv I ∞)) fun r w v ↦ by
    obtain ⟨C, N, hC0, hC⟩ := H.exists_inv_le
    let w' := v.map (-·)
    let v' := w.map (-·)
    obtain ⟨q, hq, hle⟩ := exists_continuous_seminorm_ge (I := I) (H := H) (C ^ r) (N * r) w' v'
    refine ⟨q, hq, fun f g ↦ le_trans ?_ (hle f)⟩
    have h := congrFun (invariantDeriv_comp_inv f.contMDiff w v) g
    have hg : H g ≤ C * H g⁻¹ ^ N := by simpa using hC g⁻¹
    rw [coe_compSmooth]
    calc H g ^ r * ‖invariantDeriv w v (fun x ↦ f x⁻¹) g‖
        ≤ (C * H g⁻¹ ^ N) ^ r * ‖invariantDeriv w' v' f g⁻¹‖ := by
          rw [h]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H.nonneg g) hg r) (norm_nonneg _)
      _ = C ^ r * (H g⁻¹ ^ (N * r) * ‖invariantDeriv w' v' f g⁻¹‖) := by
          rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ C ^ r * seminorm (N * r) w' v' f :=
          mul_le_mul_of_nonneg_left (le_seminorm _ w' v' f _) (pow_nonneg hC0.le r)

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

end LieSchwartzFunction

end TauCeti

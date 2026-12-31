/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TauCeti.RingTheory.Polynomial.SymmetricPower.Cons
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Adjoining a root in elementary-symmetric coordinates, analytically

Adjoining `a` to an unordered root tuple multiplies its monic polynomial by `X - C a`.
In lower-coefficient coordinates, this is an affine map from `n`-space to `(n + 1)`-space, with
linear part `TauCeti.consLinear a` (`Sym.coeffEquiv_cons_eq_consLinear_add`). It is therefore
analytic, and its derivative `TauCeti.consCLM 𝕜 a` is injective everywhere, including at tuples
already containing `a`. These are the model-space calculations for the basepoint divisor in the
symmetric power of a complex curve.

When the adjoined root moves as well, its velocity multiplies `Sym.consDeriv s`, the coefficient
vector of the negative of the monic polynomial of `s`.

## Main declarations

* `TauCeti.consCLM`: multiplication by `X - C a` in coefficients, as a continuous linear map.
* `Sym.analyticAt_coeffEquiv_cons_coeffEquiv_symm`: insertion is analytic in coefficients.
* `Sym.hasFDerivAt_coeffEquiv_cons_coeffEquiv_symm`: its differential is `TauCeti.consCLM 𝕜 a`.
* `Sym.fderiv_coeffEquiv_cons_coeffEquiv_symm_injective`: its differential is injective.
* `Sym.hasFDerivAt_coeffEquiv_cons`: the derivative when the adjoined root and the tuple both move.
* `Sym.differentiableOn_consDeriv`: `Sym.consDeriv` is differentiable along a differentiable map.
* `Sym.norm_consDeriv_sub_le`, `Sym.norm_eval_toMonic_sub_le`: `Sym.consDeriv` and the value of
  the monic polynomial at a point are Lipschitz in the coordinates.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (𝕜 : Type*) {K : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField K]
  [NormedAlgebra 𝕜 K] {n : ℕ}

/-- `TauCeti.consLinear q` as a continuous linear map over a smaller field `𝕜`. -/
def consCLM (q : K) : (Fin n → K) →L[𝕜] Fin (n + 1) → K :=
  ContinuousLinearMap.restrictScalars 𝕜 ⟨consLinear q, (consLinear q).continuous_on_pi⟩

/-- `TauCeti.consCLM` agrees with `TauCeti.consLinear`. -/
@[simp]
theorem consCLM_apply (q : K) (c : Fin n → K) : consCLM 𝕜 q c = consLinear q c := (rfl)

end TauCeti

namespace Sym

open TauCeti

section FixedRoot

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsAlgClosed 𝕜] {n : ℕ}

/-- Adjoining a fixed root, in elementary-symmetric coordinates, is `TauCeti.consCLM 𝕜 a` followed
by a translation. -/
private theorem coeffEquiv_cons_coeffEquiv_symm (a : 𝕜) :
    (fun c : Fin n → 𝕜 => coeffEquiv 𝕜 (n + 1) (Sym.cons a ((coeffEquiv 𝕜 n).symm c))) =
      fun c => consCLM 𝕜 a c + Pi.single (Fin.last n) (-a) := by
  funext c
  rw [coeffEquiv_cons_eq_consLinear_add, Equiv.apply_symm_apply, consCLM_apply]

/-- Adjoining a fixed root is analytic in elementary-symmetric coordinates, including at tuples
where the added point is already present: it is affine in the lower coefficients. -/
theorem analyticAt_coeffEquiv_cons_coeffEquiv_symm (a : 𝕜) (c₀ : Fin n → 𝕜) :
    AnalyticAt 𝕜 (fun c => coeffEquiv 𝕜 (n + 1) (Sym.cons a ((coeffEquiv 𝕜 n).symm c))) c₀ := by
  rw [coeffEquiv_cons_coeffEquiv_symm]
  exact ((consCLM 𝕜 a).analyticAt c₀).add analyticAt_const

/-- The derivative of fixed-root insertion in coefficient coordinates is multiplication by
`X - C a`. -/
theorem hasFDerivAt_coeffEquiv_cons_coeffEquiv_symm (a : 𝕜) (c₀ : Fin n → 𝕜) :
    HasFDerivAt (fun c => coeffEquiv 𝕜 (n + 1) (Sym.cons a ((coeffEquiv 𝕜 n).symm c)))
      (consCLM 𝕜 a) c₀ := by
  rw [coeffEquiv_cons_coeffEquiv_symm]
  exact (consCLM 𝕜 a).hasFDerivAt.add_const _

/-- The derivative of fixed-root insertion in coefficient coordinates is injective everywhere,
even at repeated roots. -/
theorem fderiv_coeffEquiv_cons_coeffEquiv_symm_injective (a : 𝕜) (c₀ : Fin n → 𝕜) :
    Function.Injective (fderiv 𝕜
      (fun c => coeffEquiv 𝕜 (n + 1) (Sym.cons a ((coeffEquiv 𝕜 n).symm c))) c₀) := by
  rw [(hasFDerivAt_coeffEquiv_cons_coeffEquiv_symm a c₀).fderiv]
  exact fun c d h ↦ consLinear_injective a (by simpa only [consCLM_apply] using h)

end FixedRoot

section MovingRoot

variable {𝕜 K : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField K] [IsAlgClosed K]
  [NormedAlgebra 𝕜 K] {n : ℕ}

/-- If the elementary symmetric coordinates of `w y` have derivative `w'` and `q y` has derivative
`q'`, those of `q y ::ₛ w y` have derivative
`u ↦ TauCeti.consLinear (q y) (w' u) + q' u • Sym.consDeriv (w y)`. -/
theorem hasFDerivAt_coeffEquiv_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {q : E → K} {q' : E →L[𝕜] K} {w : E → Sym K n} {w' : E →L[𝕜] Fin n → K} {y : E}
    (hq : HasFDerivAt q q' y) (hw : HasFDerivAt (fun y ↦ coeffEquiv K n (w y)) w' y) :
    HasFDerivAt (fun y ↦ coeffEquiv K (n + 1) (q y ::ₛ w y))
      ((consCLM 𝕜 (q y)).comp w' + q'.smulRight (consDeriv (w y))) y := by
  -- `consLinear q` is affine in `q`, with slope the difference of its values at `1` and `0`
  have key (a : K) (c : Fin n → K) :
      consLinear a c = consLinear 0 c + a • (consLinear 1 c - consLinear 0 c) := by
    simp only [consLinear_apply]
    module
  have hs (c : Fin n → K) (a b : K) : (Fin.snoc c (a + b) : Fin (n + 1) → K) =
      Fin.snoc c a + Pi.single (Fin.last n) b := by
    funext k
    cases k using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne]
  have hD (s : Sym K n) : consDeriv s = consLinear 1 (coeffEquiv K n s) -
      consLinear 0 (coeffEquiv K n s) - Pi.single (Fin.last n) 1 := by
    have h := hs (coeffEquiv K n s) 0 1
    rw [zero_add] at h
    rw [consDeriv_eq_neg_snoc, h]
    simp only [consLinear_apply]
    module
  have h₀ := (consCLM 𝕜 (0 : K)).hasFDerivAt.comp y hw
  have h₁ := (consCLM 𝕜 (1 : K)).hasFDerivAt.comp y hw
  have h := h₀.add (hq.smul ((h₁.sub h₀).sub_const (Pi.single (Fin.last n) (1 : K))))
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  · simp only [Pi.add_apply, Pi.smul_apply', Pi.sub_apply, Function.comp_apply, consCLM_apply, ← hD]
    rw [coeffEquiv_cons, consLinear_apply, zero_smul, sub_zero]
  · have hu := key (q y) (w' u)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, consCLM_apply,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      Pi.sub_apply, ← hD]
    rw [hu, add_assoc]

/-- Along a curve of unordered tuples, adjoining a fixed point `q` applies `TauCeti.consLinear q` to
the derivative of the elementary symmetric coordinates. -/
theorem hasDerivAt_coeffEquiv_cons_const (q : K) {w : 𝕜 → Sym K n} {d : Fin n → K} {z : 𝕜}
    (hw : HasDerivAt (fun z ↦ coeffEquiv K n (w z)) d z) :
    HasDerivAt (fun z ↦ coeffEquiv K (n + 1) (q ::ₛ w z)) (consLinear q d) z :=
  (hasFDerivAt_coeffEquiv_cons (hasFDerivAt_const q z) hw.hasFDerivAt).hasDerivAt.congr_deriv
    (by simp)

/-- `Sym.consDeriv` is differentiable along a map which is differentiable in elementary symmetric
coordinates. -/
theorem differentiableOn_consDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {w : E → Sym K n} {s : Set E} (hw : DifferentiableOn 𝕜 (fun y ↦ coeffEquiv K n (w y)) s) :
    DifferentiableOn 𝕜 (fun y ↦ consDeriv (w y)) s := by
  refine differentiableOn_pi.2 fun k ↦ ?_
  simp only [consDeriv_eq_neg_snoc]
  cases k using Fin.lastCases with
  | last => simp
  | cast i => simpa [-coeffEquiv_apply] using (differentiableOn_pi.1 hw i).neg

end MovingRoot

/-- `Sym.consDeriv` is Lipschitz in the elementary symmetric coordinates. -/
theorem norm_consDeriv_sub_le {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ} (s t : Sym K n) :
    ‖consDeriv s - consDeriv t‖ ≤ ‖coeffEquiv K n s - coeffEquiv K n t‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
  rw [consDeriv_eq_neg_snoc, consDeriv_eq_neg_snoc]
  cases k using Fin.lastCases with
  | last => simp
  | cast i =>
    have h := norm_le_pi_norm (coeffEquiv K n s - coeffEquiv K n t) i
    rw [Pi.sub_apply, norm_sub_rev] at h
    simpa [-coeffEquiv_apply, neg_add_eq_sub] using h

/-- The value at `q` of the monic polynomial of an unordered tuple is Lipschitz in the elementary
symmetric coordinates. -/
theorem norm_eval_toMonic_sub_le {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ} (q : K)
    (s t : Sym K n) :
    ‖(toMonic s : Polynomial K).eval q - (toMonic t : Polynomial K).eval q‖ ≤
      ‖coeffEquiv K n s - coeffEquiv K n t‖ * ∑ k : Fin (n + 1), ‖q‖ ^ (k : ℕ) := by
  rw [← norm_neg, neg_sub, sub_eq_neg_add, ← sub_neg_eq_add, ← sum_consDeriv_mul_pow,
    ← sum_consDeriv_mul_pow, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ ↦ ?_
  rw [← sub_mul, norm_mul, norm_pow]
  gcongr
  exact (norm_le_pi_norm (consDeriv s - consDeriv t) k).trans (norm_consDeriv_sub_le s t)

end Sym

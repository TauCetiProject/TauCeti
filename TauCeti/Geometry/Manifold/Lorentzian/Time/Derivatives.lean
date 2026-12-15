/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from `Physlib/SpaceAndTime/Time/Derivatives.lean`
(§§A.1–A.2, B–D only; the manifold §A.3, torsor §A.4, component §E and
`Space`-trajectory §F sections are not ported)
(original copyright (c) 2025 Joseph Tooby-Smith).
Authors: Nikolai Kashcheev, Zhi Kai Pong, Joseph Tooby-Smith, Eduardo Nava Hernandez
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Time.InnerProductSpace
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
/-!

# Time Derivatives

Derivatives of curves on `Time`: the definition, the bridge to `HasDerivAt` on `ℝ`
through the canonical equivalence, linearity, constants, and smoothness.

-/

@[expose] public section

namespace Time

variable {M : Type} {d : ℕ} {t : Time}

/-- Given a function `f : Time → M` the derivative of `f`. -/
noncomputable def deriv [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (f : Time → M) : Time → M :=
  (fun t => fderiv ℝ f t 1)

@[inherit_doc deriv]
scoped notation "∂ₜ" => deriv

lemma deriv_eq [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (f : Time → M) (t : Time) : Time.deriv f t = fderiv ℝ f t 1 := rfl

/-- The canonical equivalence `toRealCLE.symm : ℝ ≃L[ℝ] Time` sends `1 : ℝ` to `1 : Time`. -/
lemma toRealCLE_symm_one : toRealCLE.symm (1 : ℝ) = (1 : Time) := by
  simp [toRealCLE]

/-- Bridge from the time derivative to `HasDerivAt`: if `w : Time → M` is differentiable at
`toRealCLE.symm τ`, then the curve `τ ↦ w (toRealCLE.symm τ)` on `ℝ` has derivative
`∂ₜ w (toRealCLE.symm τ)` at `τ`. -/
lemma hasDerivAt_comp_toRealCLE_symm [NormedAddCommGroup M] [NormedSpace ℝ M]
    (w : Time → M) (τ : ℝ) (hw : DifferentiableAt ℝ w (toRealCLE.symm τ)) :
    HasDerivAt (fun τ : ℝ => w (toRealCLE.symm τ)) (∂ₜ w (toRealCLE.symm τ)) τ := by
  apply hw.hasFDerivAt.comp_hasDerivAt_of_eq τ _ rfl
  exact Time.toRealCLE_symm_one ▸ toRealCLE.symm.hasFDerivAt.hasDerivAt

/-- The converse of the bridge `hasDerivAt_comp_toRealCLE_symm`: if the curve `γ : ℝ → M` has
derivative `v` at `toRealCLE t`, then the curve `t ↦ γ (toRealCLE t)` on `Time` has time
derivative `v` at `t`. -/
lemma deriv_comp_toRealCLE_of_hasDerivAt [NormedAddCommGroup M] [NormedSpace ℝ M]
    (γ : ℝ → M) (t : Time) (v : M) (h : HasDerivAt γ v (toRealCLE t)) :
    ∂ₜ (fun s => γ (toRealCLE s)) t = v := by
  rw [Time.deriv_eq, fderiv_fun_comp _ h.differentiableAt toRealCLE.differentiableAt,
    toRealCLE.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    fderiv_eq_smul_deriv, h.deriv]
  exact Eq.trans (by rfl) (Time.one_val ▸ one_smul _ v)

/-- The time derivative of any `f : Time → ℝ` at `t` is the derivative at `t.val` of the curve
  `τ ↦ f ⟨τ⟩` on `ℝ`. -/
lemma deriv_eq_of_hasDerivAt {f : Time → ℝ} {t : Time} {v : ℝ}
    (h : HasDerivAt (fun τ : ℝ => f ⟨τ⟩) v t.val) : ∂ₜ f t = v :=
  deriv_comp_toRealCLE_of_hasDerivAt (fun τ : ℝ => f ⟨τ⟩) t v h

/-- A curve `f : Time → ℝ` differentiable at `t` gives the curve `σ ↦ f ⟨σ⟩` on `ℝ`,
  whose Mathlib derivative at `t.val` is the time derivative `∂ₜ f t`. -/
lemma hasDerivAt_mk_of_differentiableAt {f : Time → ℝ} {t : Time}
    (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun σ : ℝ => f ⟨σ⟩) (∂ₜ f t) t.val :=
  hasDerivAt_comp_toRealCLE_symm f t.val hf

set_option linter.style.multiGoal false in
lemma deriv_smul (f : Time → EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (hf : Differentiable ℝ f) :
    ∂ₜ (fun t => k • f t) t = k • ∂ₜ (fun t => f t) t := by
  rw [deriv, fderiv_fun_const_smul]
  rfl
  fun_prop

lemma deriv_neg [NormedAddCommGroup M] [NormedSpace ℝ M] (f : Time → M) :
    ∂ₜ (-f) t = -∂ₜ f t := by
  rw [deriv, fderiv_neg]
  rfl

lemma deriv_add [NormedAddCommGroup M] [NormedSpace ℝ M] (f g : Time → M)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    ∂ₜ (fun s => f s + g s) t = ∂ₜ f t + ∂ₜ g t := by
  simp only [Time.deriv_eq]
  rw [fderiv_fun_add hf hg, _root_.add_apply]

lemma deriv_fun_sum {ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (s : Finset ι) (a : ι → Time → M) (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) t) :
    ∂ₜ (fun x => ∑ i ∈ s, a i x) t = ∑ i ∈ s, ∂ₜ (a i) t := by
  simp only [Time.deriv_eq]
  rw [fderiv_fun_sum ha, _root_.sum_apply]

lemma deriv_mul_const (f : Time → ℝ) (c : ℝ) (hf : DifferentiableAt ℝ f t) :
    ∂ₜ (fun s => f s * c) t = ∂ₜ f t * c := by
  simp only [Time.deriv_eq]
  rw [fderiv_mul_const hf c, _root_.smul_apply, smul_eq_mul, mul_comm]

set_option linter.flexible false in
/-- Quotient rule for `Time.deriv` on real-valued functions: if `c` and `g` are
  differentiable at `t` and `g t ≠ 0`, then
  `∂ₜ (c / g) t = (∂ₜ c t * g t - c t * ∂ₜ g t) / (g t)^2`. -/
lemma deriv_div {c g : Time → ℝ}
    (hc : DifferentiableAt ℝ c t) (hg : DifferentiableAt ℝ g t) (hgz : g t ≠ 0) :
    ∂ₜ (fun s => c s / g s) t =
      (∂ₜ c t * g t - c t * ∂ₜ g t) / (g t) ^ 2 := by
  repeat rw [Time.deriv_eq]
  ring_nf
  simp [fderiv_fun_mul hc (DifferentiableAt.fun_inv (by fun_prop) hgz),
    fderiv_fun_comp t (differentiableAt_inv hgz) hg]
  field_simp
  ring

@[simp]
lemma deriv_const [NormedAddCommGroup M] [NormedSpace ℝ M] (m : M) :
    ∂ₜ (fun _ => m) t = 0 := by
  rw [deriv]
  simp

open MeasureTheory ContDiff InnerProductSpace Time

@[fun_prop]
lemma val_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n Time.val := by
  change ContDiff ℝ n toRealCLM
  fun_prop

@[fun_prop]
lemma deriv_differentiable_of_contDiff {M : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (f : Time → M) (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (∂ₜ f) := by
  unfold deriv
  change Differentiable ℝ ((fun x => x 1) ∘ (fun t => fderiv ℝ f t))
  apply Differentiable.comp
  · fun_prop
  · rw [contDiff_infty_iff_fderiv, contDiff_infty_iff_fderiv] at hf
    exact hf.2.1

@[fun_prop]
lemma deriv_contDiff_of_contDiff {M : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (f : Time → M) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (∂ₜ f) := by
  unfold deriv
  change ContDiff ℝ ∞ ((fun x => x 1) ∘ (fun t => fderiv ℝ f t))
  apply ContDiff.comp <;> fun_prop

/-- The time derivative of a `C^(n+1)` curve is `C^n`. -/
@[fun_prop]
lemma deriv_contDiff_of_contDiff_succ {M : Type} {n : WithTop ℕ∞}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (f : Time → M) (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (∂ₜ f) := by
  unfold deriv
  change ContDiff ℝ n ((fun x => x 1) ∘ (fun t => fderiv ℝ f t))
  exact ContDiff.comp (by fun_prop) (contDiff_succ_iff_fderiv.mp hf).2.2

/-- The time derivative of a `C²` curve is differentiable. -/
@[fun_prop]
lemma deriv_differentiable_of_contDiff_two {M : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (f : Time → M) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (∂ₜ f) :=
  (deriv_contDiff_of_contDiff_succ (n := 1) f (by rw [one_add_one_eq_two]; exact hf)).differentiable
    (by simp)

/-- The chain rule for the time derivative under the reversal of time: the derivative of
`t ↦ f (-t)` at `t` is minus the derivative of `f` at `-t`. -/
lemma deriv_comp_neg {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → M) (t : Time) (hf : DifferentiableAt ℝ f (-t)) :
    ∂ₜ (fun s => f (-s)) t = -∂ₜ f (-t) := by
  rw [Time.deriv_eq, Time.deriv_eq, fderiv_fun_comp _ hf (by fun_prop), fderiv_fun_neg]
  simp

/-- The second derivative is unchanged by the reversal of time: for a `C²` curve `f`, the second
derivative of `t ↦ f (-t)` at `t` is the second derivative of `f` at `-t`, the two changes of sign
cancelling. -/
lemma deriv_deriv_comp_neg {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → M) (hf : ContDiff ℝ 2 f) (t : Time) :
    ∂ₜ (∂ₜ (fun s => f (-s))) t = ∂ₜ (∂ₜ f) (-t) := by
  rw [← neg_neg (∂ₜ (∂ₜ f) (-t)),
    ← deriv_comp_neg _ _ ((deriv_differentiable_of_contDiff_two f hf) _), ← Time.deriv_neg]
  congr
  ext
  exact deriv_comp_neg f _ (hf.differentiable (by simp) _)

end Time

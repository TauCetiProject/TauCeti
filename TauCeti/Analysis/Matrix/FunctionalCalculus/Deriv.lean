/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# First-order differentiation of the Hermitian functional calculus

This module provides general entrywise remainder and transfer lemmas for differentiating
`t ↦ cfc f (M t)` within `s ⊆ ℝ` at `t₀ ∈ s` along a curve `M : ℝ → Matrix n n 𝕜` that is
Hermitian on `s` and entrywise differentiable within `s` at `t₀`:

* `Matrix.hasDerivWithinAt_cfc_of_eq_zero_of_entries`: if `t₀ ∈ s`, `M` is Hermitian on `s` and
  entrywise differentiable within `s` at `t₀`, and `g : ℝ → ℝ` vanishes to first order at every
  real eigenvalue of `M t₀`, then `t ↦ cfc g (M t)` has entrywise derivative `0` within `s` at
  `t₀`.
* `Matrix.hasDerivWithinAt_cfc_of_hasDerivWithinAt_aeval_of_entries`: if `t₀ ∈ s`, `M` is Hermitian
  on `s` and entrywise differentiable within `s` at `t₀`, `f` is differentiable at every real
  eigenvalue of `M t₀`, a real polynomial `p` agrees with `f` to first order at every real
  eigenvalue of `M t₀`, and entry `(a, b)` of `t ↦ aeval (M t) p` has derivative `d` within `s` at
  `t₀`, then entry `(a, b)` of `t ↦ cfc f (M t)` has derivative `d` within `s` at `t₀`.

These lemmas use Weyl's perturbation bound (`Matrix.isBigO_eigenvalues₀_sub_within`) and the
isometric continuous functional calculus for the `ℓ²` operator norm, and require only
differentiability of `f` at the eigenvalues of `M t₀`.
-/

public section

open Filter Asymptotics Polynomial
open scoped Topology Matrix.Norms.L2Operator

namespace Matrix

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- If `t₀ ∈ s`, `M` is Hermitian on `s` and entrywise differentiable within `s` at `t₀`, and
`g : ℝ → ℝ` vanishes to first order at every real eigenvalue of `M t₀`, then `t ↦ cfc g (M t)` has
entrywise derivative `0` within `s` at `t₀`. -/
theorem hasDerivWithinAt_cfc_of_eq_zero_of_entries {M : ℝ → Matrix n n 𝕜}
    {s : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hM : ∀ t ∈ s, (M t).IsHermitian)
    (hMd : ∀ a b, DifferentiableWithinAt ℝ (fun t ↦ M t a b) s t₀) {g : ℝ → ℝ}
    (hg0 : ∀ x ∈ spectrum ℝ (M t₀), g x = 0)
    (hg : ∀ x ∈ spectrum ℝ (M t₀), HasDerivAt g 0 x) (a b : n) :
    HasDerivWithinAt (fun t ↦ cfc g (M t) a b) 0 s t₀ := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let eig (t : ℝ) (k : n) : ℝ :=
    if ht : t ∈ s then (hM t ht).eigenvalues k else (hM t₀ ht₀).eigenvalues k
  have hO (k : n) : (fun t ↦ eig t k - eig t₀ k) =O[𝓝[s] t₀] fun t ↦ t - t₀ := by
    have h := isBigO_eigenvalues₀_sub_within ht₀ hM hMd
    refine (isBigO_pi.1 h (e.symm k)).congr_left fun t ↦ ?_
    simp only [Pi.sub_apply, eig, dite_eq_left ht₀]
    split_ifs with ht
    · rw [(hM t ht).eigenvalues₀_equivOfCardEq_symm k,
        (hM t₀ ht₀).eigenvalues₀_equivOfCardEq_symm k]
    · simp
  have ho (k : n) : (fun t ↦ g (eig t k)) =o[𝓝[s] t₀] fun t ↦ t - t₀ := by
    have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[s] t₀) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀))
    have hT := (((hO k).trans_tendsto hsub).add_const (eig t₀ k)).congr fun t ↦ sub_add_cancel _ _
    have hmem := (hM t₀ ht₀).eigenvalues_mem_spectrum_real k
    have hlo : g =o[𝓝 (eig t₀ k)] fun y ↦ y - eig t₀ k := by
      simpa [eig, dite_eq_left ht₀, hg0 _ hmem] using hasDerivAt_iff_isLittleO.1 (hg _ hmem)
    exact (hlo.comp_tendsto (by simpa only [zero_add] using hT)).trans_isBigO (hO k)
  have hcfc0 : cfc g (M t₀) = 0 := by
    rw [cfc_congr (g := 0) fun x hx ↦ hg0 x hx, cfc_zero]
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [hcfc0, Matrix.zero_apply, sub_zero, smul_zero]
  have hO_cfc : (fun t ↦ cfc g (M t) a b) =O[𝓝[s] t₀] fun t k ↦ g (eig t k) := by
    refine IsBigO.of_bound 1 (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    rw [one_mul]
    have hnorm := norm_cfc_le (𝕜 := ℝ) (A := Matrix n n 𝕜) (p := IsSelfAdjoint)
      (a := M t) (f := g) (c := ‖fun j ↦ g (eig t j)‖) (norm_nonneg _) fun x hx ↦ by
        obtain ⟨k, rfl⟩ := (hM t ht).spectrum_real_eq_range_eigenvalues ▸ hx
        simpa [eig, dite_eq_left ht] using norm_le_pi_norm (fun j ↦ g (eig t j)) k
    exact (Matrix.norm_apply_le_l2_opNorm (cfc g (M t)) a b).trans hnorm
  exact hO_cfc.trans_isLittleO (isLittleO_pi.2 ho)

/-- If `t₀ ∈ s`, `M` is Hermitian on `s` and entrywise differentiable within `s` at `t₀`, `f` is
differentiable at every real eigenvalue of `M t₀`, a real polynomial `p` agrees with `f` to first
order at every real eigenvalue of `M t₀`, and entry `(a, b)` of `t ↦ aeval (M t) p` has derivative
`d` within `s` at `t₀`, then entry `(a, b)` of `t ↦ cfc f (M t)` has derivative `d` within `s` at
`t₀`. -/
theorem hasDerivWithinAt_cfc_of_hasDerivWithinAt_aeval_of_entries
    {M : ℝ → Matrix n n 𝕜} {s : Set ℝ} {t₀ : ℝ} {f : ℝ → ℝ} {p : ℝ[X]}
    (ht₀ : t₀ ∈ s) (hM : ∀ t ∈ s, (M t).IsHermitian)
    (hMd : ∀ a b, DifferentiableWithinAt ℝ (fun t ↦ M t a b) s t₀)
    (hf : ∀ x ∈ spectrum ℝ (M t₀), DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ spectrum ℝ (M t₀),
      p.eval x = f x ∧ p.derivative.eval x = deriv f x)
    {a b : n} {d : 𝕜}
    (hD : HasDerivWithinAt (fun t ↦ aeval (M t) p a b) d s t₀) :
    HasDerivWithinAt (fun t ↦ cfc f (M t) a b) d s t₀ := by
  set g : ℝ → ℝ := fun x ↦ f x - p.eval x
  have hsplit (t : ℝ) (ht : t ∈ s) :
      cfc f (M t) a b = aeval (M t) p a b + cfc g (M t) a b := by
    have hfin := (M t).finite_real_spectrum
    have h := cfc_add (a := M t) (fun x ↦ p.eval x) g (hfin.continuousOn _) (hfin.continuousOn _)
    rw [cfc_polynomial p (M t) (hM t ht).isSelfAdjoint] at h
    have hfg : (fun x ↦ p.eval x + g x) = f := funext fun x ↦ by simp [g]
    rw [hfg] at h
    exact congrFun (congrFun h a) b
  have hrem := hasDerivWithinAt_cfc_of_eq_zero_of_entries ht₀ hM hMd (g := g)
    (fun x hx ↦ by simp [g, (hp x hx).1])
    (fun x hx ↦ by
      have h : HasDerivAt g (deriv f x - p.derivative.eval x) x :=
        (hf x hx).hasDerivAt.fun_sub (p.hasDerivAt x)
      rwa [(hp x hx).2, sub_self] at h) a b
  exact ((hD.fun_add hrem).congr_deriv (add_zero _)).congr (fun t ht ↦ hsplit t ht)
    (hsplit t₀ ht₀)

end Matrix

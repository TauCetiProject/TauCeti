/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.Analysis.Matrix.Exponential.Kolmogorov

/-!
# Linear differential equations for functionals that vanish on a subspace of finite codimension

Let `u` be an endomorphism of a vector space `M`, and let `φ s`, for `s ≥ 0`, be linear functionals
on `M` with `φ' = φ ∘ u`, where the derivative is taken at each vector of `M`. If all `φ s` vanish
on one subspace `N` of finite codimension, then their values at representatives of a basis of
`M ⧸ N` solve a linear system with constant coefficients. The system depends on `u` and `N`, but
not on `φ`. So `φ t m` is the value of `φ 0` at a vector that depends on `t` and `m`, but not
on `φ`. No topology on `M` is needed.

## Main statements

* `Submodule.CoFG.exists_forall_apply_eq_of_hasDerivWithinAt`: linear functionals `φ s` with
  `φ' = φ ∘ u` that vanish on a subspace of finite codimension satisfy `φ t m = φ 0 z`, for a vector
  `z` that does not depend on `φ`.
-/

public section

open NormedSpace Set

/-- **Linear functionals that solve a linear differential equation.** Let `N` be a subspace of
finite codimension in `M` and `u` an endomorphism of `M`. For `t ≥ 0` and `m : M` there is a vector
`z` such that `φ t m = φ 0 z` for all families of linear functionals `φ s` on `M` that vanish on `N`
and have derivative `φ s ∘ u` within `[0, ∞)`, at every time `s ≥ 0`. The same `z` serves for all
`φ`; it plays the role of `exp (t u) m`. The subspace `N` need not be stable under `u`. -/
theorem Submodule.CoFG.exists_forall_apply_eq_of_hasDerivWithinAt {𝕜 M : Type*} [RCLike 𝕜]
    [AddCommGroup M] [Module 𝕜 M] {N : Submodule 𝕜 M} (hN : N.CoFG) (u : Module.End 𝕜 M) {t : ℝ}
    (ht : 0 ≤ t) (m : M) :
    ∃ z : M, ∀ φ : ℝ → M →ₗ[𝕜] 𝕜, (∀ s, 0 ≤ s → ∀ a ∈ N, φ s a = 0) →
      (∀ s, 0 ≤ s → ∀ a, HasDerivWithinAt (fun s ↦ φ s a) (φ s (u a)) (Ici 0) s) →
        φ t m = φ 0 z := by
  -- The vectors `c i` represent a basis of `M ⧸ N`.
  let b := Module.finBasis 𝕜 (M ⧸ N)
  choose c hc using fun i ↦ N.mkQ_surjective (b i)
  let Q : Matrix _ _ 𝕜 := .of fun i ↦ b.repr (N.mkQ (u (c i)))
  refine ⟨∑ i, b.repr (N.mkQ m) i • ∑ k, exp (t • Q) i k • c k, fun φ hφ h ↦ ?_⟩
  have hφc {s : ℝ} (hs : 0 ≤ s) (a : M) : φ s a = ∑ i, b.repr (N.mkQ a) i * φ s (c i) := by
    have ha : a - ∑ i, b.repr (N.mkQ a) i • c i ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply]
      simp only [map_sub, map_sum, map_smul, hc, b.sum_repr, sub_self]
    simpa [sub_eq_zero] using hφ s hs _ ha
  -- The values at the vectors `c i` solve the linear system with matrix `Q`.
  have hexp := Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt (Q := Q) (v := fun s i ↦ φ s (c i))
    (fun s hs i ↦ (h s hs (c i)).congr_deriv (hφc hs _)) ht
  rw [hφc ht]
  simp [fun i ↦ congrFun hexp i, Matrix.mulVec, dotProduct]

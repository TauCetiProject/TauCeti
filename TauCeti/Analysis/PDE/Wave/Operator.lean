/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Prod

/-!
# The time derivative and the wave operator

For a function `u : ℝ → E → F` of time `t ∈ ℝ` and position `x ∈ E`, this file defines the time
derivative `∂ₜu(t, x)` and the wave operator `Pu = ∂ₜ²u - Δu`, with Mathlib's derivative `deriv`
in `t` and Mathlib's Laplacian `Δ` in `x`. Both are pointwise: they need no regularity of `u`,
and where a derivative does not exist, Mathlib's convention gives the value `0`.

## Main definitions

* `TauCeti.timeDeriv u t x`: the time derivative `∂ₜu(t, x)`, the derivative of `s ↦ u s x` at `t`.
* `TauCeti.waveOp u t x`: the wave operator `Pu(t, x) = ∂ₜ²u(t, x) - Δu(t, x)` on a
  finite-dimensional real inner product space `E`.

## Main statements

* `TauCeti.timeDeriv_def`, `TauCeti.waveOp_def`: the unfolding lemmas.
* `TauCeti.timeDeriv_comp_const_add`, `TauCeti.waveOp_comp_const_add`: both operators commute
  with translation in time, `u ↦ (t ↦ u (a + t))`.
* `TauCeti.waveOp_curry_eq_sub_sum`: for a function `φ` on `ℝ × E` of class `C²` at `p`, the
  wave operator at `p` is `∂²φ((1, 0), (1, 0)) - ∑ᵢ ∂²φ((0, bᵢ), (0, bᵢ))` in any orthonormal basis
  `b` of `E`.
* `ContDiff.waveOp_curry`, `HasCompactSupport.waveOp_curry`: the wave operator of a `C^(k+2)`
  function on `ℝ × E` is `C^k`, and that of a compactly supported function is compactly
  supported.
* `TauCeti.tsupport_waveOp_curry_subset`: the wave operator of a function on `ℝ × E` is supported
  in the support of that function.
* `ContDiff.iterate_waveOp_curry`, `HasCompactSupport.iterate_waveOp_curry`,
  `TauCeti.tsupport_iterate_waveOp_curry_subset`: the same for the powers `□ᵏ` of the wave
  operator.
-/

public section

noncomputable section

open Filter
open scoped Laplacian Topology

namespace TauCeti

section TimeDeriv

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative `∂ₜu(t, x)` of a function `u` of `(t, x) ∈ ℝ × E`: the derivative of
`s ↦ u s x` at `t`. -/
def timeDeriv (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (fun s ↦ u s x) t

/-- The time derivative unfolds to the derivative of the time section. -/
theorem timeDeriv_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t :=
  (rfl)

/-- The time derivative commutes with translation in time. -/
@[simp]
theorem timeDeriv_comp_const_add (u : ℝ → E → F) (a t : ℝ) (x : E) :
    timeDeriv (fun s ↦ u (a + s)) t x = timeDeriv u (a + t) x := by
  rw [timeDeriv_def, timeDeriv_def, deriv_comp_const_add (fun s ↦ u s x) a t]

end TimeDeriv

section WaveOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The wave operator `Pu = ∂ₜ²u - Δu` of a function `u` of `(t, x) ∈ ℝ × E`: the second
derivative of `s ↦ u s x` at `t` minus the Laplacian of `u t` at `x`. -/
def waveOp (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (deriv fun s ↦ u s x) t - Δ (u t) x

/-- The wave operator unfolds to `∂ₜ²u - Δu`. -/
theorem waveOp_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = deriv (deriv fun s ↦ u s x) t - Δ (u t) x :=
  (rfl)

/-- The wave operator commutes with translation in time. -/
@[simp]
theorem waveOp_comp_const_add (u : ℝ → E → F) (a t : ℝ) (x : E) :
    waveOp (fun s ↦ u (a + s)) t x = waveOp u (a + t) x := by
  have h : (deriv fun s ↦ u (a + s) x) = fun r ↦ deriv (fun s ↦ u s x) (a + r) :=
    funext (deriv_comp_const_add (fun s ↦ u s x) a)
  rw [waveOp_def, waveOp_def, h, deriv_comp_const_add]

/-- For a function `φ` on `ℝ × E` of class `C²` at `p`, the wave operator of `φ`, read as a
function of `t` and `x`, is `∂²φ((1, 0), (1, 0)) - ∑ᵢ ∂²φ((0, bᵢ), (0, bᵢ))` at `p` for any
orthonormal basis `b` of `E`, with `∂²φ` the second Fréchet derivative. -/
theorem waveOp_curry_eq_sub_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {φ : ℝ × E → F} {p : ℝ × E} (hφ : ContDiffAt ℝ 2 φ p) :
    waveOp (Function.curry φ) p.1 p.2 = fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) -
      ∑ i, fderiv ℝ (fderiv ℝ φ) p (0, b i) (0, b i) := by
  obtain ⟨t, x⟩ := p
  -- The time slice is `φ` along the line `s ↦ (0, x) + s • (1, 0) = (s, x)`.
  have hline (s : ℝ) : ((0 : ℝ), x) + s • ((1 : ℝ), (0 : E)) = (s, x) := by ext <;> simp
  have htt := (show ContDiffAt ℝ 2 φ ((0, x) + t • (1, 0)) by
    rwa [hline]).deriv_deriv_comp_add_smul
  simp only [hline] at htt
  have hx : Function.curry φ t = fun y ↦ φ (t, y) := funext (Function.curry_apply φ t)
  rw [waveOp_def, hx, hφ.laplacian_comp_prodMk_eq_sum b]
  simp only [Function.curry_apply, htt]

/-- The wave operator of a `C^(k+2)` function `φ` on `ℝ × E`, read as a function on `ℝ × E`, is
`C^k`. -/
theorem _root_.ContDiff.waveOp_curry {k : WithTop ℕ∞} {φ : ℝ × E → F}
    (hφ : ContDiff ℝ (k + 2) φ) :
    ContDiff ℝ k fun p : ℝ × E ↦ waveOp (Function.curry φ) p.1 p.2 := by
  let b := stdOrthonormalBasis ℝ E
  have hD1 : ContDiff ℝ (k + 1) (fderiv ℝ φ) :=
    hφ.fderiv_right (by rw [add_assoc, one_add_one_eq_two])
  have hD2 (v : ℝ × E) : ContDiff ℝ k fun p ↦ fderiv ℝ (fderiv ℝ φ) p v v :=
    ((hD1.fderiv_right le_rfl).clm_apply contDiff_const).clm_apply contDiff_const
  rw [funext fun p ↦ waveOp_curry_eq_sub_sum b ((hφ.of_le le_add_self).contDiffAt (x := p))]
  exact (hD2 _).sub (ContDiff.sum fun i _ ↦ hD2 _)

/-- The wave operator of a function `φ` on `ℝ × E`, read as a function on `ℝ × E`, is supported
in the support of `φ`: it vanishes wherever `φ` vanishes nearby. -/
theorem tsupport_waveOp_curry_subset (φ : ℝ × E → F) :
    tsupport (fun p : ℝ × E ↦ waveOp (Function.curry φ) p.1 p.2) ⊆ tsupport φ := by
  refine closure_minimal (fun p hp ↦ by_contra fun hpt ↦ hp ?_) (isClosed_tsupport φ)
  have h0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 hpt
  have ht : (fun s ↦ φ (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
    ((continuous_id.prodMk continuous_const).tendsto' p.1 p rfl).eventually h0
  have hx : Δ (Function.curry φ p.1) p.2 = 0 :=
    (laplacian_comp_prodMk_congr h0).trans (by simp)
  simp only [waveOp_def, Function.curry_apply, ht.deriv.deriv_eq, hx]
  simp

/-- The wave operator of a compactly supported function `φ` on `ℝ × E`, read as a function on
`ℝ × E`, has compact support. -/
theorem _root_.HasCompactSupport.waveOp_curry {φ : ℝ × E → F} (hc : HasCompactSupport φ) :
    HasCompactSupport fun p : ℝ × E ↦ waveOp (Function.curry φ) p.1 p.2 :=
  hc.mono' ((subset_tsupport _).trans (tsupport_waveOp_curry_subset φ))

/-- The `k`-th power `□ᵏφ` of the wave operator of a `C^(m+2k)` function `φ` on `ℝ × E`, each
application read as a function on `ℝ × E`, is `C^m`. -/
theorem _root_.ContDiff.iterate_waveOp_curry {m : WithTop ℕ∞} {k : ℕ} {φ : ℝ × E → F}
    (hφ : ContDiff ℝ (m + 2 * k) φ) :
    ContDiff ℝ m ((fun ψ : ℝ × E → F ↦ fun p ↦ waveOp (Function.curry ψ) p.1 p.2)^[k] φ) := by
  induction k generalizing m with
  | zero => simpa using hφ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (ih (m := m + 2) ?_).waveOp_curry
    rwa [show m + 2 + 2 * (k : WithTop ℕ∞) = m + 2 * ((k + 1 : ℕ) : WithTop ℕ∞) by
      push_cast; ring]

/-- The `k`-th power `□ᵏφ` of the wave operator of a function `φ` on `ℝ × E`, each application
read as a function on `ℝ × E`, is supported in the support of `φ`. -/
theorem tsupport_iterate_waveOp_curry_subset (φ : ℝ × E → F) (k : ℕ) :
    tsupport ((fun ψ : ℝ × E → F ↦ fun p ↦ waveOp (Function.curry ψ) p.1 p.2)^[k] φ) ⊆
      tsupport φ := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_waveOp_curry_subset _).trans ih

/-- The `k`-th power `□ᵏφ` of the wave operator of a compactly supported function `φ` on
`ℝ × E`, each application read as a function on `ℝ × E`, has compact support. -/
theorem _root_.HasCompactSupport.iterate_waveOp_curry {φ : ℝ × E → F} (hc : HasCompactSupport φ)
    (k : ℕ) :
    HasCompactSupport
      ((fun ψ : ℝ × E → F ↦ fun p ↦ waveOp (Function.curry ψ) p.1 p.2)^[k] φ) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_iterate_waveOp_curry_subset φ k))

end WaveOp

end TauCeti

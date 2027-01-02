/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Prod

/-!
# The time derivative and the wave operator

For a function `u : ℝ → E → F` of time `t ∈ ℝ` and position `x ∈ E`, this file defines the time
derivative `∂ₜu(t, x)` and the wave operator `Pu = ∂ₜ²u - Δu`, with Mathlib's derivative `deriv`
in `t` and Mathlib's Laplacian `Δ` in `x`. Both are pointwise: they need no regularity of `u`,
and where a derivative does not exist, Mathlib's convention gives the value `0`. The file also
proves the chain rule for the wave operator of a composite `g ∘ u`, and what it says when `g ∘ u` is
constant or equal to `u`.

## Main definitions

* `TauCeti.timeDeriv u t x`: the time derivative `∂ₜu(t, x)`, the derivative of `s ↦ u s x` at `t`.
* `TauCeti.waveOp u t x`: the wave operator `Pu(t, x) = ∂ₜ²u(t, x) - Δu(t, x)` on a
  finite-dimensional real inner product space `E`.
* `TauCeti.dAlembertian φ`: the d'Alembertian `□φ = ∂ₜ²φ - Δφ` of a function `φ` on `ℝ × E`, the
  wave operator read on `ℝ × E`.

## Main statements

* `TauCeti.timeDeriv_def`, `TauCeti.waveOp_def`: the unfolding lemmas.
* `TauCeti.fderiv_uncurry_apply_eq_timeDeriv_add_inner_gradient`: the joint differential of a real
  function `φ` of `(t, x)` in the direction `(s, y)` is `s ∂ₜφ + ⟪∇φ, y⟫`.
* `DifferentiableAt.timeDeriv_sub`, `ContDiffAt.waveOp_sub`: subtraction laws for the time
  derivative and the wave operator.
* `TauCeti.timeDeriv_comp_const_add`, `TauCeti.waveOp_comp_const_add`: both operators commute
  with translation in time, `u ↦ (t ↦ u (a + t))`.
* `TauCeti.waveOp_comp_neg`: the wave operator commutes with time reversal, `u ↦ (t ↦ u (-t))`.
* `TauCeti.dAlembertian_comp_neg_fst`: the d'Alembertian commutes with `(t, x) ↦ (-t, x)`.
* `TauCeti.dAlembertian_eq_sub_sum`: for a function `φ` on `ℝ × E` of class `C²` at `p`, the
  d'Alembertian at `p` is `∂²φ((1, 0), (1, 0)) - ∑ᵢ ∂²φ((0, bᵢ), (0, bᵢ))` in any orthonormal basis
  `b` of `E`.
* `ContDiff.dAlembertian`, `HasCompactSupport.dAlembertian`: the d'Alembertian of a `C^(k+2)`
  function on `ℝ × E` is `C^k`, and that of a compactly supported function is compactly
  supported.
* `TauCeti.tsupport_dAlembertian_subset`: the d'Alembertian of a function on `ℝ × E` is supported
  in the support of that function.
* `ContDiff.iterate_dAlembertian'`, `ContDiff.iterate_dAlembertian`,
  `HasCompactSupport.iterate_dAlembertian`, `TauCeti.tsupport_iterate_dAlembertian_subset`: the
  same for the powers `□ᵏ` of the d'Alembertian.
* `ContDiffAt.waveOp_fun_comp`: the chain rule
  `P(g ∘ u) = Dg(u)(Pu) + D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu)`, with `∂ᵢ` the derivatives along
  any orthonormal basis of `E`.
* `ContDiffAt.fderiv_apply_waveOp_of_comp_eq`: if `g ∘ u` is constant, then
  `Dg(u)(Pu) = -(D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu))`.
* `Set.EqOn.waveOp_eq_fderiv_apply_waveOp_add`: if `r` fixes every point of a set in which `u`
  takes its values, then `Pu = Dr(u)(Pu) + D²r(u)(∂ₜu, ∂ₜu) - Σᵢ D²r(u)(∂ᵢu, ∂ᵢu)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped ContDiff Laplacian RealInnerProductSpace Topology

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

/-- The time derivative of a difference `u - v` at `(t, x)` is the difference of the time
derivatives, when both time sections through `x` are differentiable at `t`. -/
@[simp]
theorem _root_.DifferentiableAt.timeDeriv_sub {u v : ℝ → E → F} {t : ℝ} {x : E}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) (hv : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    timeDeriv (u - v) t x = timeDeriv u t x - timeDeriv v t x :=
  deriv_fun_sub hu hv

/-- The time derivative commutes with translation in time. -/
@[simp]
theorem timeDeriv_comp_const_add (u : ℝ → E → F) (a t : ℝ) (x : E) :
    timeDeriv (fun s ↦ u (a + s)) t x = timeDeriv u (a + t) x := by
  rw [timeDeriv_def, timeDeriv_def, deriv_comp_const_add (fun s ↦ u s x) a t]

/-- The differential of a real function of `(t, x)`, jointly differentiable there, in the direction
`(s, y)` is `s ∂ₜφ + ⟪∇φ, y⟫`. -/
theorem fderiv_uncurry_apply_eq_timeDeriv_add_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x)) (p : ℝ × E) :
    fderiv ℝ (Function.uncurry φ) (t, x) p =
      p.1 * timeDeriv φ t x + ⟪gradient (φ t) x, p.2⟫ := by
  rw [fderiv_uncurry_apply hφ, smul_eq_mul, inner_gradient_left, timeDeriv_def]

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

/-- The wave operator of a difference `u - v` at `(t, x)` is the difference of the wave
operators, when the time sections through `x` are `C²` at `t` and the space sections at time
`t` are `C²` at `x`. -/
@[simp]
theorem _root_.ContDiffAt.waveOp_sub {u v : ℝ → E → F} {t : ℝ} {x : E}
    (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t) (hvt : ContDiffAt ℝ 2 (fun s ↦ v s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) (hvx : ContDiffAt ℝ 2 (v t) x) :
    waveOp (u - v) t x = waveOp u t x - waveOp v t x := by
  simp only [waveOp_def, Pi.sub_apply]
  rw [deriv_deriv_fun_sub hut hvt, hux.laplacian_sub hvx]
  abel

/-- The wave operator commutes with translation in time. -/
@[simp]
theorem waveOp_comp_const_add (u : ℝ → E → F) (a t : ℝ) (x : E) :
    waveOp (fun s ↦ u (a + s)) t x = waveOp u (a + t) x := by
  have h : (deriv fun s ↦ u (a + s) x) = fun r ↦ deriv (fun s ↦ u s x) (a + r) :=
    funext (deriv_comp_const_add (fun s ↦ u s x) a)
  rw [waveOp_def, waveOp_def, h, deriv_comp_const_add]

/-- The wave operator commutes with time reversal: the two sign changes of `∂ₜ²` cancel. -/
@[simp]
theorem waveOp_comp_neg (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp (fun s ↦ u (-s)) t x = waveOp u (-t) x := by
  have h := iteratedDeriv_comp_neg 2 (fun s ↦ u s x) t
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, neg_one_sq, one_smul] at h
  rw [waveOp_def, waveOp_def, h]

/-- The *d'Alembertian* `□φ = ∂ₜ²φ - Δφ` of a function `φ` on Minkowski space `ℝ × E`: the wave
operator `TauCeti.waveOp` of `φ` read as a function of `t` and `x`, read back as a function on
`ℝ × E`. Its powers `□ᵏφ` are the iterates `dAlembertian^[k] φ`. -/
def dAlembertian (φ : ℝ × E → F) : ℝ × E → F :=
  fun p ↦ waveOp (Function.curry φ) p.1 p.2

/-- The d'Alembertian is the wave operator of the curried function. -/
theorem dAlembertian_apply (φ : ℝ × E → F) (p : ℝ × E) :
    dAlembertian φ p = waveOp (Function.curry φ) p.1 p.2 :=
  (rfl)

/-- The d'Alembertian commutes with the time reversal `(t, x) ↦ (-t, x)`. -/
@[simp]
theorem dAlembertian_comp_neg_fst (φ : ℝ × E → F) (p : ℝ × E) :
    dAlembertian (fun q ↦ φ (-q.1, q.2)) p = dAlembertian φ (-p.1, p.2) := by
  have h : Function.curry (fun q : ℝ × E ↦ φ (-q.1, q.2)) = fun s ↦ Function.curry φ (-s) := by
    funext s x
    simp only [Function.curry_apply]
  rw [dAlembertian_apply, dAlembertian_apply, h, waveOp_comp_neg]

/-- For a function `φ` on `ℝ × E` of class `C²` at `p`, the d'Alembertian `□φ` at `p` is
`∂²φ((1, 0), (1, 0)) - ∑ᵢ ∂²φ((0, bᵢ), (0, bᵢ))` for any orthonormal basis `b` of `E`, with `∂²φ`
the second Fréchet derivative. -/
theorem dAlembertian_eq_sub_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {φ : ℝ × E → F} {p : ℝ × E} (hφ : ContDiffAt ℝ 2 φ p) :
    dAlembertian φ p = fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) -
      ∑ i, fderiv ℝ (fderiv ℝ φ) p (0, b i) (0, b i) := by
  obtain ⟨t, x⟩ := p
  -- The time slice is `φ` along the line `s ↦ (0, x) + s • (1, 0) = (s, x)`.
  have hline (s : ℝ) : ((0 : ℝ), x) + s • ((1 : ℝ), (0 : E)) = (s, x) := by ext <;> simp
  have htt := (show ContDiffAt ℝ 2 φ ((0, x) + t • (1, 0)) by
    rwa [hline]).deriv_deriv_comp_add_smul
  simp only [hline] at htt
  have hx : Function.curry φ t = fun y ↦ φ (t, y) := funext (Function.curry_apply φ t)
  rw [dAlembertian_apply, waveOp_def, hx, hφ.laplacian_comp_prodMk_eq_sum b]
  simp only [Function.curry_apply, htt]

/-- The d'Alembertian of a `C^(k+2)` function `φ` on `ℝ × E` is `C^k`. -/
theorem _root_.ContDiff.dAlembertian {k : WithTop ℕ∞} {φ : ℝ × E → F}
    (hφ : ContDiff ℝ (k + 2) φ) : ContDiff ℝ k (TauCeti.dAlembertian φ) := by
  let b := stdOrthonormalBasis ℝ E
  have hD1 : ContDiff ℝ (k + 1) (fderiv ℝ φ) :=
    hφ.fderiv_right (by rw [add_assoc, one_add_one_eq_two])
  have hD2 (v : ℝ × E) : ContDiff ℝ k fun p ↦ fderiv ℝ (fderiv ℝ φ) p v v :=
    ((hD1.fderiv_right le_rfl).clm_apply contDiff_const).clm_apply contDiff_const
  have h : TauCeti.dAlembertian φ = fun p ↦ fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) -
      ∑ i, fderiv ℝ (fderiv ℝ φ) p (0, b i) (0, b i) :=
    funext fun _ ↦ dAlembertian_eq_sub_sum b (hφ.of_le le_add_self).contDiffAt
  rw [h]
  exact (hD2 _).sub (ContDiff.sum fun i _ ↦ hD2 _)

/-- The d'Alembertian of a function `φ` on `ℝ × E` is supported in the support of `φ`: it
vanishes wherever `φ` vanishes nearby. -/
theorem tsupport_dAlembertian_subset (φ : ℝ × E → F) : tsupport (dAlembertian φ) ⊆ tsupport φ := by
  refine closure_minimal (fun p hp ↦ by_contra fun hpt ↦ hp ?_) (isClosed_tsupport φ)
  have h0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 hpt
  have ht : (fun s ↦ φ (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
    ((continuous_id.prodMk continuous_const).tendsto' p.1 p rfl).eventually h0
  have hx : Δ (Function.curry φ p.1) p.2 = 0 :=
    (laplacian_comp_prodMk_congr h0).trans (by simp)
  simp only [dAlembertian_apply, waveOp_def, Function.curry_apply, ht.deriv.deriv_eq, hx]
  simp

/-- The d'Alembertian of a compactly supported function `φ` on `ℝ × E` has compact support. -/
theorem _root_.HasCompactSupport.dAlembertian {φ : ℝ × E → F} (hc : HasCompactSupport φ) :
    HasCompactSupport (TauCeti.dAlembertian φ) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_dAlembertian_subset φ))

/-- The `k`-th power `□ᵏφ` of the d'Alembertian of a `C^(m+2k)` function `φ` on `ℝ × E` is
`C^m`. For smooth `φ`, see `ContDiff.iterate_dAlembertian`. -/
theorem _root_.ContDiff.iterate_dAlembertian' {m : WithTop ℕ∞} {k : ℕ} {φ : ℝ × E → F}
    (hφ : ContDiff ℝ (m + 2 * k) φ) : ContDiff ℝ m (TauCeti.dAlembertian^[k] φ) := by
  induction k generalizing m with
  | zero => simpa using hφ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (ih (m := m + 2) ?_).dAlembertian
    rwa [show m + 2 + 2 * (k : WithTop ℕ∞) = m + 2 * ((k + 1 : ℕ) : WithTop ℕ∞) by
      push_cast; ring]

/-- The powers `□ᵏφ` of the d'Alembertian of a smooth function `φ` on `ℝ × E` are smooth. -/
theorem _root_.ContDiff.iterate_dAlembertian {φ : ℝ × E → F} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    ContDiff ℝ ∞ (TauCeti.dAlembertian^[k] φ) :=
  contDiff_infty.2 fun m ↦ ContDiff.iterate_dAlembertian'
    (by exact_mod_cast contDiff_infty.1 hφ (m + 2 * k))

/-- The `k`-th power `□ᵏφ` of the d'Alembertian of a function `φ` on `ℝ × E` is supported in the
support of `φ`. -/
theorem tsupport_iterate_dAlembertian_subset (φ : ℝ × E → F) (k : ℕ) :
    tsupport (dAlembertian^[k] φ) ⊆ tsupport φ := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_dAlembertian_subset _).trans ih

/-- The `k`-th power `□ᵏφ` of the d'Alembertian of a compactly supported function `φ` on `ℝ × E`
has compact support. -/
theorem _root_.HasCompactSupport.iterate_dAlembertian {φ : ℝ × E → F} (hc : HasCompactSupport φ)
    (k : ℕ) : HasCompactSupport (TauCeti.dAlembertian^[k] φ) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_iterate_dAlembertian_subset φ k))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : ℝ → E → F} {t : ℝ} {x : E}

/-- **The chain rule for the wave operator.** If `g` is `C²` at `u(t, x)` and the time and space
sections of `u` through `(t, x)` are `C²`, then
`P(g ∘ u) = Dg(u)(Pu) + D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu)` at `(t, x)`, where `∂ᵢ` is the
derivative along the `i`-th vector of an orthonormal basis `b` of `E`. -/
theorem _root_.ContDiffAt.waveOp_fun_comp {g : F → G} (hg : ContDiffAt ℝ 2 g (u t x))
    (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t) (hux : ContDiffAt ℝ 2 (u t) x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    waveOp (fun s y ↦ g (u s y)) t x = fderiv ℝ g (u t x) (waveOp u t x) +
      (fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (b i)) (fderiv ℝ (u t) x (b i))) := by
  have hT := iteratedDeriv_two_comp (γ := fun s ↦ u s x) hg hut
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at hT
  simp only [waveOp_def, hT, hg.laplacian_fun_comp hux b, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, timeDeriv_def, map_sub]
  abel

/-- If `g` is `C²` at `u(t, x)`, the time and space sections of `u` through `(t, x)` are `C²`, and
`g ∘ u` is constant along them near `t` and near `x`, then
`Dg(u)(Pu) = -(D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu))` at `(t, x)`, where `∂ᵢ` is the derivative
along the `i`-th vector of an orthonormal basis `b` of `E`. -/
theorem _root_.ContDiffAt.fderiv_apply_waveOp_of_comp_eq {g : F → G} {c : G}
    (hg : ContDiffAt ℝ 2 g (u t x)) (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) (hct : ∀ᶠ s in 𝓝 t, g (u s x) = c)
    (hcx : ∀ᶠ y in 𝓝 x, g (u t y) = c) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    fderiv ℝ g (u t x) (waveOp u t x) =
      -(fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (b i))
          (fderiv ℝ (u t) x (b i))) := by
  -- `g ∘ u` is constant near the time section and near the space section, so `P(g ∘ u) = 0`
  have hT : (fun s ↦ g (u s x)) =ᶠ[𝓝 t] fun _ ↦ c := hct
  have hX : (fun y ↦ g (u t y)) =ᶠ[𝓝 x] fun _ ↦ c := hcx
  have hP : waveOp (fun s y ↦ g (u s y)) t x = 0 := by
    rw [waveOp_def, hT.deriv.deriv_eq, (laplacian_congr_nhds hX).self_of_nhds]
    simp
  rw [eq_neg_iff_add_eq_zero, ← hP, hg.waveOp_fun_comp hut hux b]

/-- **The wave operator of a map into a retract.** Let `r` fix every point of `N` and be `C²` at
`u(t, x)`. If the time and space sections of `u` through `(t, x)` are `C²` and take values in `N`
near `t` and near `x`, then `Pu = Dr(u)(Pu) + D²r(u)(∂ₜu, ∂ₜu) - Σᵢ D²r(u)(∂ᵢu, ∂ᵢu)` at
`(t, x)`, where `∂ᵢ` is the derivative along the `i`-th vector of an orthonormal basis `b` of
`E`. -/
theorem _root_.Set.EqOn.waveOp_eq_fderiv_apply_waveOp_add {N : Set F} {r : F → F}
    (hrN : EqOn r id N) (hr : ContDiffAt ℝ 2 r (u t x)) (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) (hNt : ∀ᶠ s in 𝓝 t, u s x ∈ N) (hNx : ∀ᶠ y in 𝓝 x, u t y ∈ N)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    waveOp u t x = fderiv ℝ r (u t x) (waveOp u t x) +
      (fderiv ℝ (fderiv ℝ r) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ r) (u t x) (fderiv ℝ (u t) x (b i)) (fderiv ℝ (u t) x (b i))) := by
  -- `r ∘ u = u` near the time section and near the space section, so `P(r ∘ u) = Pu`
  have hT : (fun s ↦ r (u s x)) =ᶠ[𝓝 t] fun s ↦ u s x := hNt.mono fun _ h ↦ hrN h
  have hX : (fun y ↦ r (u t y)) =ᶠ[𝓝 x] u t := hNx.mono fun _ h ↦ hrN h
  have hP : waveOp (fun s y ↦ r (u s y)) t x = waveOp u t x := by
    rw [waveOp_def, waveOp_def, hT.deriv.deriv_eq, (laplacian_congr_nhds hX).self_of_nhds]
  exact hP.symm.trans (hr.waveOp_fun_comp hut hux b)

end WaveOp

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.MellinTransform.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The Mellin derivative

The Mellin derivative with weight `c` is the operator `Θ_c f(x) = x f'(x) + c f(x)`. It is the
infinitesimal generator of the Mellin translations `f ↦ h ^ c f(h x)`. In the variable `u = log x`
it is conjugate to the ordinary derivative by the weight `e ^ (c u)`:
`(e ^ (c u) f(e ^ u))' = e ^ (c u) (Θ_c f)(e ^ u)`
(`DifferentiableAt.hasDerivAt_exp_smul_comp_exp`). The Mellin transform turns it into
multiplication by `c - s`.

The derivative is Mathlib's `deriv`, so `Θ_c f(x) = c f(x)` at a point where `f` is not
differentiable.

## Main definitions

* `TauCeti.mellinDeriv`: the operator `Θ_c`, that is `eulerDeriv f + c • f`.

## Main results

* `TauCeti.mellinDeriv_eq_add_sub_smul`: `Θ_{c'} f = Θ_c f + (c' - c) f`.
* `TauCeti.iteratedDeriv_mellinDeriv`: `(Θ_c f)⁽ᵐ⁾ = Θ_{c + m} f⁽ᵐ⁾`, and
  `ContDiffOn.iteratedDeriv_mellinDeriv_ae_eq` almost everywhere on `(0, ∞)`, in finite dimension.
* `ContDiffOn.iterate_mellinDeriv_add_ae_eq`: iterated Mellin derivatives are additive almost
  everywhere on `(0, ∞)`, in finite dimension.
* `ContDiffOn.mellinDeriv`, `ContDiffOn.locallyAbsolutelyContinuousOn_iterate_mellinDeriv`:
  regularity of the Mellin derivatives.
* `DifferentiableAt.hasDerivAt_exp_smul_comp_exp`: the Mellin derivative in logarithmic coordinates,
  and `TauCeti.LocallyAbsolutelyContinuousOn.integral_exp_smul_mellinDeriv_comp_exp` its integrated
  form.
* `MellinConvergent.hasMellin_mellinDeriv_of_ae_differentiableAt`: if `f`, with values in a complex
  normed space, is locally absolutely continuous on `(0, ∞)` and differentiable almost everywhere
  there, and the Mellin transforms of `f` and `x f'(x)` converge absolutely at `s`, then so does
  that of `Θ_c f`, and `𝓜(Θ_c f)(s) = (c - s) 𝓜f(s)`.
* `MellinConvergent.hasMellin_mellinDeriv`: the same rule for values in a finite-dimensional complex
  space, where differentiability almost everywhere is automatic.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Definition 3.19, p. 61.

The operator was formalized earlier by B. Braams in `lean-SFIT`,
`SFIT/Mellin/Basic/MellinDeriv.lean` (<https://github.com/bjbraams/lean-SFIT>).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TauCeti

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f g : ℝ → E} {x : ℝ}

/-- The Mellin derivative `Θ_c f(x) = x f'(x) + c f(x)` with weight `c`. -/
noncomputable def mellinDeriv (c : ℝ) (f : ℝ → E) : ℝ → E := eulerDeriv f + c • f

/-- The Mellin derivative with weight `c` is the Euler derivative plus `c` times the identity. -/
theorem mellinDeriv_def (c : ℝ) (f : ℝ → E) : mellinDeriv c f = eulerDeriv f + c • f := (rfl)

/-- Evaluation of the Mellin derivative. -/
theorem mellinDeriv_apply (c : ℝ) (f : ℝ → E) (x : ℝ) :
    mellinDeriv c f x = x • deriv f x + c • f x := by
  rw [mellinDeriv_def, Pi.add_apply, eulerDeriv_apply, Pi.smul_apply]

/-- The Mellin derivative with weight `0` is the Euler derivative. -/
@[simp]
theorem mellinDeriv_zero_left (f : ℝ → E) : mellinDeriv 0 f = eulerDeriv f := by
  simp [mellinDeriv_def]

/-- Two Mellin derivatives differ by a multiple of the identity:
`Θ_{c'} f = Θ_c f + (c' - c) f`. -/
theorem mellinDeriv_eq_add_sub_smul (c c' : ℝ) (f : ℝ → E) :
    mellinDeriv c' f = mellinDeriv c f + (c' - c) • f := by
  simp only [mellinDeriv_def]
  module

/-- The Mellin derivative depends only on the germ of the function. -/
theorem _root_.Filter.EventuallyEq.mellinDeriv (h : f =ᶠ[𝓝 x] g) (c : ℝ) :
    mellinDeriv c f =ᶠ[𝓝 x] mellinDeriv c g :=
  h.eulerDeriv.add (h.const_smul c)

/-- Functions that agree on an open set have the same iterated Mellin derivatives there. -/
theorem _root_.Set.EqOn.iterate_mellinDeriv {s : Set ℝ} (h : EqOn f g s) (hs : IsOpen s) (c : ℝ)
    (n : ℕ) : EqOn ((TauCeti.mellinDeriv c)^[n] f) ((TauCeti.mellinDeriv c)^[n] g) s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply']
    exact ((ih.eventuallyEq_of_mem (hs.mem_nhds hx)).mellinDeriv c).eq_of_nhds

end Module

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {x : ℝ}

/-- The Mellin derivative of the zero function vanishes. -/
@[simp]
theorem mellinDeriv_zero_right (c : ℝ) : mellinDeriv c (0 : ℝ → E) = 0 := by
  simp [mellinDeriv_def]

/-- The Mellin derivative is additive at points of differentiability. -/
theorem mellinDeriv_add (c : ℝ) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    mellinDeriv c (f + g) x = mellinDeriv c f x + mellinDeriv c g x := by
  simp only [mellinDeriv_def, Pi.add_apply, Pi.smul_apply, eulerDeriv_add hf hg]
  module

/-- The Mellin derivative commutes with multiplication by a constant. -/
@[simp]
theorem mellinDeriv_const_smul {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : ℝ) (a : 𝕜) (f : ℝ → E) :
    mellinDeriv c (a • f) = a • mellinDeriv c f := by
  funext x
  simp only [mellinDeriv_apply, Pi.smul_apply, deriv_const_smul_field, smul_add, smul_comm _ a]

/-- Iterated Mellin derivatives commute with multiplication by a constant. -/
@[simp]
theorem iterate_mellinDeriv_const_smul {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : ℝ) (a : 𝕜) (f : ℝ → E) (n : ℕ) :
    (mellinDeriv c)^[n] (a • f) = a • (mellinDeriv c)^[n] f :=
  (Function.Commute.iterate_left (g := (a • ·)) (mellinDeriv_const_smul c a) n).eq f

/-- The derivative of `Θ_c f` is `Θ_{c + 1} f'`. -/
theorem deriv_mellinDeriv (c : ℝ) (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    deriv (mellinDeriv c f) x = mellinDeriv (c + 1) (deriv f) x := by
  have h := ((hasDerivAt_id' x).fun_smul hf'.hasDerivAt).fun_add (hf.hasDerivAt.fun_const_smul c)
  rw [funext (mellinDeriv_apply c f), HasDerivAt.deriv h, mellinDeriv_apply]
  module

/-- The derivative of order `m` of `Θ_c f` is `Θ_{c + m} f⁽ᵐ⁾`. -/
theorem iteratedDeriv_mellinDeriv (c : ℝ) {m : ℕ} (hf : ContDiffAt ℝ m f x)
    (hf' : DifferentiableAt ℝ (iteratedDeriv m f) x) :
    iteratedDeriv m (mellinDeriv c f) x = mellinDeriv (c + m) (iteratedDeriv m f) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hd {y : ℝ} (hy : ContDiffAt ℝ (m + 1 : ℕ) f y) :
        DifferentiableAt ℝ (iteratedDeriv m f) y := by
      simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
        (contDiffWithinAt_univ.mpr hy).differentiableWithinAt_iteratedDerivWithin
          (by exact_mod_cast m.lt_succ_self) (by simp)
    have he : iteratedDeriv m (mellinDeriv c f) =ᶠ[𝓝 x]
        mellinDeriv (c + m) (iteratedDeriv m f) := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact ih (hy.of_le (by exact_mod_cast m.le_succ)) (hd hy)
    rw [iteratedDeriv_succ] at hf' ⊢
    rw [he.deriv_eq, deriv_mellinDeriv _ (hd hf) hf', iteratedDeriv_succ]
    push_cast
    rw [add_assoc]

/-- The Mellin derivative lowers the order of differentiability on an open set by one. -/
theorem _root_.ContDiffOn.mellinDeriv {s : Set ℝ} {m n : ℕ∞ω} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (c : ℝ) (hmn : m + 1 ≤ n := by simp) :
    ContDiffOn ℝ m (TauCeti.mellinDeriv c f) s := by
  rw [mellinDeriv_def, eulerDeriv_def]
  exact (contDiffOn_id.smul (hf.deriv_of_isOpen hs hmn)).add
    ((hf.of_le (le_self_add.trans hmn)).const_smul c)

/-- If `f` is `C^(m + 1)` on an open set and `f⁽ᵐ⁺¹⁾` is locally absolutely continuous there, then
so is `(Θ_c f)⁽ᵐ⁾`. -/
theorem _root_.ContDiffOn.locallyAbsolutelyContinuousOn_iteratedDeriv_mellinDeriv {s : Set ℝ}
    {m : ℕ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f s) (hs : IsOpen s)
    (hac : LocallyAbsolutelyContinuousOn (iteratedDeriv (m + 1) f) s) (c : ℝ) :
    LocallyAbsolutelyContinuousOn (iteratedDeriv m (TauCeti.mellinDeriv c f)) s := by
  have hm := hf.locallyAbsolutelyContinuousOn_iteratedDeriv hs hac m.le_succ
  have hid : LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ x) s :=
    contDiffOn_id.locallyAbsolutelyContinuousOn
  refine ((hid.smul hac).add (hm.const_smul (c + m))).congr fun x hx ↦ ?_
  have hd : DifferentiableAt ℝ (iteratedDeriv m f) x :=
    (hf.differentiableOn_iteratedDeriv (by exact_mod_cast m.lt_succ_self) hs).differentiableAt
      (hs.mem_nhds hx)
  rw [iteratedDeriv_mellinDeriv c
    ((hf.of_le (by exact_mod_cast m.le_succ)).contDiffAt (hs.mem_nhds hx)) hd,
    mellinDeriv_apply, ← iteratedDeriv_succ, Pi.add_apply, Pi.smul_apply', Pi.smul_apply]

/-- If `f` is `C^m` on an open set and `f⁽ᵐ⁾` is locally absolutely continuous there, then so is
`Θ_c^k f` for `k ≤ m`. -/
theorem _root_.ContDiffOn.locallyAbsolutelyContinuousOn_iterate_mellinDeriv {s : Set ℝ} {m k : ℕ}
    (hf : ContDiffOn ℝ m f s) (hs : IsOpen s)
    (hac : LocallyAbsolutelyContinuousOn (iteratedDeriv m f) s) (hk : k ≤ m) (c : ℝ) :
    LocallyAbsolutelyContinuousOn ((TauCeti.mellinDeriv c)^[k] f) s := by
  induction k generalizing m f with
  | zero =>
    simpa using hf.locallyAbsolutelyContinuousOn_iteratedDeriv hs hac m.zero_le
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Function.iterate_succ_apply]
    exact ih (hf.mellinDeriv hs c)
      (hf.locallyAbsolutelyContinuousOn_iteratedDeriv_mellinDeriv hs hac c) (by omega)

/-- In logarithmic coordinates the Mellin derivative is the ordinary derivative: the derivative of
`u ↦ e ^ (c u) f(e ^ u)` is `u ↦ e ^ (c u) (Θ_c f)(e ^ u)`. -/
theorem _root_.DifferentiableAt.hasDerivAt_exp_smul_comp_exp (c : ℝ) {u : ℝ}
    (hf : DifferentiableAt ℝ f (Real.exp u)) :
    HasDerivAt (fun t ↦ Real.exp (c * t) • f (Real.exp t))
      (Real.exp (c * u) • mellinDeriv c f (Real.exp u)) u := by
  have h := ((hasDerivAt_id' u).const_mul c).exp.fun_smul
    (hf.hasDerivAt.scomp u (Real.hasDerivAt_exp u))
  refine h.congr_deriv ?_
  rw [mellinDeriv_apply, Function.comp_apply]
  module

end Real

/-! ### Mellin derivatives almost everywhere, in finite dimension -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℝ → E}

/-- A locally absolutely continuous function on `(0, ∞)` with values in a finite-dimensional complex
space is differentiable almost everywhere. -/
private theorem ae_differentiableAt [FiniteDimensional ℂ E]
    (hf : LocallyAbsolutelyContinuousOn f (Ioi 0)) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), DifferentiableAt ℝ f x :=
  have := FiniteDimensional.trans ℝ ℂ E
  (ae_restrict_iff' measurableSet_Ioi).2 (hf.ae_differentiableAt_of_mem isOpen_Ioi)

/-- If `f` is `C^m` on `(0, ∞)` with `f⁽ᵐ⁾` locally absolutely continuous, then
`(Θ_c f)⁽ᵏ⁾ = Θ_{c + k} f⁽ᵏ⁾` almost everywhere for `k ≤ m`. -/
theorem _root_.ContDiffOn.iteratedDeriv_mellinDeriv_ae_eq [FiniteDimensional ℂ E] {m k : ℕ}
    (hf : ContDiffOn ℝ m f (Ioi 0))
    (hac : LocallyAbsolutelyContinuousOn (iteratedDeriv m f) (Ioi 0)) (hk : k ≤ m) (c : ℝ) :
    iteratedDeriv k (mellinDeriv c f) =ᵐ[volume.restrict (Ioi 0)]
      mellinDeriv (c + k) (iteratedDeriv k f) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_differentiableAt
    (hf.locallyAbsolutelyContinuousOn_iteratedDeriv isOpen_Ioi hac hk)] with x hx hd
  exact iteratedDeriv_mellinDeriv c
    ((hf.of_le (by exact_mod_cast hk)).contDiffAt (Ioi_mem_nhds hx)) hd

/-- If `f` and `g` are `C^m` on `(0, ∞)` with locally absolutely continuous derivatives of order
`m`, then `Θ_c^(m + 1) (f + g) = Θ_c^(m + 1) f + Θ_c^(m + 1) g` almost everywhere. -/
theorem _root_.ContDiffOn.iterate_mellinDeriv_add_ae_eq [FiniteDimensional ℂ E] {m : ℕ}
    (hf : ContDiffOn ℝ m f (Ioi 0))
    (hf' : LocallyAbsolutelyContinuousOn (iteratedDeriv m f) (Ioi 0))
    (hg : ContDiffOn ℝ m g (Ioi 0))
    (hg' : LocallyAbsolutelyContinuousOn (iteratedDeriv m g) (Ioi 0)) (c : ℝ) :
    (mellinDeriv c)^[m + 1] (f + g) =ᵐ[volume.restrict (Ioi 0)]
      (mellinDeriv c)^[m + 1] f + (mellinDeriv c)^[m + 1] g := by
  induction m generalizing f g with
  | zero =>
    rw [iteratedDeriv_zero] at hf' hg'
    filter_upwards [ae_differentiableAt hf', ae_differentiableAt hg'] with x hx hx'
    exact mellinDeriv_add c hx hx'
  | succ m ih =>
    have hd {u : ℝ → E} (hu : ContDiffOn ℝ (m + 1 : ℕ) u (Ioi 0)) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
        DifferentiableAt ℝ u x :=
      (hu.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)
    have he : EqOn (mellinDeriv c (f + g)) (mellinDeriv c f + mellinDeriv c g) (Ioi 0) :=
      fun x hx ↦ mellinDeriv_add c (hd hf hx) (hd hg hx)
    simp only [Function.iterate_succ_apply _ (m + 1)]
    exact ((he.iterate_mellinDeriv isOpen_Ioi c (m + 1)).eventuallyEq_of_mem
      (ae_restrict_mem measurableSet_Ioi)).trans
      (ih (hf.mellinDeriv isOpen_Ioi c)
        (hf.locallyAbsolutelyContinuousOn_iteratedDeriv_mellinDeriv isOpen_Ioi hf' c)
        (hg.mellinDeriv isOpen_Ioi c)
        (hg.locallyAbsolutelyContinuousOn_iteratedDeriv_mellinDeriv isOpen_Ioi hg' c))

/-- For a locally absolutely continuous `f` on `(0, ∞)`, the function `u ↦ e ^ (c u) f(e ^ u)` is a
primitive of `u ↦ e ^ (c u) (Θ_c f)(e ^ u)`. -/
theorem LocallyAbsolutelyContinuousOn.integral_exp_smul_mellinDeriv_comp_exp [FiniteDimensional ℂ E]
    (hf : LocallyAbsolutelyContinuousOn f (Ioi 0)) (c a b : ℝ) :
    ∫ u in a..b, Real.exp (c * u) • mellinDeriv c f (Real.exp u) =
      Real.exp (c * b) • f (Real.exp b) - Real.exp (c * a) • f (Real.exp a) := by
  have := FiniteDimensional.trans ℝ ℂ E
  have := FiniteDimensional.completeSpace ℝ E
  have hcomp : LocallyAbsolutelyContinuousOn (f ∘ Real.exp) univ :=
    hf.comp_monotoneOn Real.contDiff_exp.contDiffOn.locallyAbsolutelyContinuousOn
      (Real.exp_monotone.monotoneOn _) fun u _ ↦ Real.exp_pos u
  have hw : LocallyAbsolutelyContinuousOn (fun u ↦ Real.exp (c * u)) univ :=
    (by fun_prop : ContDiff ℝ 1 fun u : ℝ ↦ Real.exp (c * u)).contDiffOn
      |>.locallyAbsolutelyContinuousOn
  refine ((hw.smul hcomp).on_uIcc (subset_univ (uIcc a b))).integral_eq_sub_of_ae_hasDerivAt ?_
  filter_upwards [hcomp.ae_differentiableAt_of_mem isOpen_univ] with u hu _
  exact DifferentiableAt.hasDerivAt_exp_smul_comp_exp c
    (differentiableAt_comp_exp_iff.1 (hu (mem_univ u)))

end FiniteDimensional

/-! ### The Mellin transform of the Mellin derivative -/

section Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {s : ℂ}

/-- The Mellin transform of `x f'(x)` converges at `s` exactly when that of `f'` converges at
`s + 1`. -/
theorem mellinConvergent_eulerDeriv_iff :
    MellinConvergent (eulerDeriv f) s ↔ MellinConvergent (deriv f) (s + 1) := by
  rw [← MellinConvergent.cpow_smul]
  simp only [Complex.cpow_one, Complex.coe_smul, eulerDeriv_def]

/-- If the Mellin transform of `f` converges at `s`, then that of `Θ_c f` converges at `s` exactly
when that of `x f'(x)` does. In particular, this does not depend on `c`. -/
theorem _root_.MellinConvergent.mellinDeriv_iff (hf : MellinConvergent f s) (c : ℝ) :
    MellinConvergent (mellinDeriv c f) s ↔ MellinConvergent (eulerDeriv f) s := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasMellin_add h (hf.const_smul c)).1⟩
  simpa only [mellinDeriv_def, Pi.add_apply, Pi.smul_apply, add_sub_cancel_right] using
    (hasMellin_sub h (hf.const_smul c)).1

/-- **Mellin transform of the Mellin derivative** in a complex normed space. If `f` is locally
absolutely continuous on `(0, ∞)` and differentiable at almost every `x > 0`, and the Mellin
transforms of `f` and of `x f'(x)` converge absolutely at `s`, then that of `Θ_c f` converges
absolutely at `s`, and `𝓜(Θ_c f)(s) = (c - s) 𝓜f(s)` for every real `c`. -/
theorem _root_.MellinConvergent.hasMellin_mellinDeriv_of_ae_differentiableAt
    (hf : MellinConvergent f s) (hf' : MellinConvergent (eulerDeriv f) s)
    (hac : LocallyAbsolutelyContinuousOn f (Ioi 0))
    (hd : ∀ᵐ x, 0 < x → DifferentiableAt ℝ f x) (c : ℝ) :
    HasMellin (mellinDeriv c f) s ((c - s) • mellin f s) := by
  have hfun : eulerDeriv f = fun x : ℝ ↦ (x : ℂ) • deriv f x := by
    simp only [Complex.coe_smul, eulerDeriv_def]
  have hm : mellin (eulerDeriv f) s = -s • mellin f s := by
    rw [hfun] at hf' ⊢
    exact hf.mellin_smul_of_ae_hasDerivAt hf' (locallyAbsolutelyContinuousOn_Ioi_iff.mp hac)
      (hd.mono fun _ hx hx₀ ↦ (hx hx₀).hasDerivAt)
  have h := hasMellin_add hf' (hf.const_smul c)
  rw [hm, mellin_const_smul, ← Complex.coe_smul, ← add_smul, neg_add_eq_sub] at h
  exact h

/-- **Mellin transform of the Mellin derivative** in finite dimension. If `f`, with values in a
finite-dimensional complex space, is locally absolutely continuous on `(0, ∞)`, and the Mellin
transforms of `f` and of `x f'(x)` converge absolutely at `s`, then that of `Θ_c f` converges
absolutely at `s`, and `𝓜(Θ_c f)(s) = (c - s) 𝓜f(s)` for every real `c`. -/
theorem _root_.MellinConvergent.hasMellin_mellinDeriv [FiniteDimensional ℂ E]
    (hf : MellinConvergent f s) (hf' : MellinConvergent (eulerDeriv f) s)
    (hac : LocallyAbsolutelyContinuousOn f (Ioi 0)) (c : ℝ) :
    HasMellin (mellinDeriv c f) s ((c - s) • mellin f s) :=
  hf.hasMellin_mellinDeriv_of_ae_differentiableAt hf' hac
    ((ae_restrict_iff' measurableSet_Ioi).1 (ae_differentiableAt hac)) c

end Mellin

end TauCeti

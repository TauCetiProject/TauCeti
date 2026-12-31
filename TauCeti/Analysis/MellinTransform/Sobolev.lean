/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.MellinDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Tower

/-!
# Mellin–Sobolev spaces

The Mellin–Sobolev space `W^{r,1}_c` consists of the functions `g` on `(0, ∞)` that are `C^(r - 1)`
with `g⁽ʳ⁻¹⁾` locally absolutely continuous, and for which the Mellin transforms of `g` and of
`Θ_c^r g` converge absolutely on the line `Re s = c`, where `Θ_c g(x) = x g'(x) + c g(x)` is the
Mellin derivative `TauCeti.mellinDeriv`. This is the class of the regular representatives of the
Mellin–Sobolev space of Bardaro, Butzer, Mantellini and Schmeisser.

Nothing is assumed about the iterates `Θ_c^k g` with `0 < k < r`. Their Mellin transforms converge
as well: in the variable `u = log x` they become the derivatives of `u ↦ e ^ (c u) g(e ^ u)`, and
the intermediate derivatives of an integrable function with integrable derivative of order `r` are
integrable (`TauCeti.integrable_of_forall_integral_eq_sub`). It follows that every Mellin
derivative `Θ_{c'}`, also with `c' ≠ c`, acts on the line `Re s = c` as multiplication of the
transform by `c' - s`.

For `r = 0` the exponent `r - 1` is truncated to `0`, so that `g` itself is required to be locally
absolutely continuous.

The values lie in a finite-dimensional complex space in the main results, since a locally absolutely
continuous function with values in an infinite-dimensional space need not be differentiable
anywhere.

## Main definitions

* `TauCeti.MemMellinSobolev r c g`: the function `g` belongs to `W^{r,1}_c`.

## Main results

* `TauCeti.MemMellinSobolev.hasMellin_iterate_mellinDeriv`: for `g ∈ W^{r,1}_c`, `k ≤ r`,
  `Re s = c` and every real `c'`, `𝓜(Θ_{c'}^k g)(s) = (c' - s)^k 𝓜g(s)`, with absolute convergence.
* `TauCeti.MemMellinSobolev.mellin_iterate_mellinDeriv`: the memberships of `Θ_c^k g`, `k ≤ r`,
  with the multipliers `(-τ i)^r` of `Θ_c^r` and `(c' - c - τ i)^r` of `Θ_{c'}^r` at `s = c + τ i`.
* `TauCeti.MemMellinSobolev.add`, `TauCeti.MemMellinSobolev.const_smul`,
  `TauCeti.MemMellinSobolev.of_le`, `TauCeti.MemMellinSobolev.mellinDeriv`: `W^{r,1}_c` is a vector
  space, decreasing in `r`, and `Θ_{c'}` maps `W^{r+2,1}_c` into `W^{r+1,1}_c`.
* `TauCeti.memMellinSobolev_iff_iteratedDeriv`: membership in terms of the ordinary derivatives,
  whose transforms are required to converge at `c + k`.
* `TauCeti.memMellinSobolev_exp_neg`: `e ^ (-x)` belongs to `W^{r,1}_c` for all `r` and `c > 0`.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Definition 3.23, p. 65, Theorem 6.14, p. 132, and Theorem 6.15,
  p. 133.

The definition was formalized earlier by B. Braams in `lean-SFIT`,
`SFIT/Mellin/Basic/MellinDeriv.lean` (<https://github.com/bjbraams/lean-SFIT>).
-/

public section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℝ → E} {c : ℝ} {r : ℕ}

/-- The Mellin–Sobolev class `W^{r,1}_c`: `g` is `C^(r - 1)` on `(0, ∞)` with `g⁽ʳ⁻¹⁾` locally
absolutely continuous, and the Mellin transforms of `g` and `Θ_c^r g` converge absolutely at `c`. -/
structure MemMellinSobolev (r : ℕ) (c : ℝ) (g : ℝ → E) : Prop where
  /-- The function is `C^(r - 1)` on `(0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ (r - 1 : ℕ) g (Ioi 0)
  /-- The derivative of order `r - 1` is locally absolutely continuous on `(0, ∞)`. -/
  locallyAbsolutelyContinuousOn :
    LocallyAbsolutelyContinuousOn (iteratedDeriv (r - 1) g) (Ioi 0)
  /-- The Mellin transform of the function converges absolutely on the line `Re s = c`. -/
  mellinConvergent : MellinConvergent g c
  /-- The Mellin transform of `Θ_c^r g` converges absolutely on the line `Re s = c`. -/
  mellinConvergent_iterate : MellinConvergent ((mellinDeriv c)^[r] g) c

/-! ### Regularity of Mellin derivatives -/

/-- A locally absolutely continuous function on `(0, ∞)` with values in a finite-dimensional complex
space is differentiable almost everywhere. -/
private theorem ae_differentiableAt [FiniteDimensional ℂ E]
    (hf : LocallyAbsolutelyContinuousOn f (Ioi 0)) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), DifferentiableAt ℝ f x :=
  have := FiniteDimensional.trans ℝ ℂ E
  (ae_restrict_iff' measurableSet_Ioi).2 (hf.ae_differentiableAt_of_mem isOpen_Ioi)

/-- If `f` is `C^m` on `(0, ∞)` with `f⁽ᵐ⁾` locally absolutely continuous, then
`(Θ_c f)⁽ᵏ⁾ = Θ_{c + k} f⁽ᵏ⁾` almost everywhere for `k ≤ m`. -/
private theorem iteratedDeriv_mellinDeriv_ae_eq [FiniteDimensional ℂ E] {m k : ℕ}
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
private theorem iterate_mellinDeriv_add_ae_eq [FiniteDimensional ℂ E] {m : ℕ}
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

/-! ### Convergence of the intermediate Mellin derivatives -/

/-- For a locally absolutely continuous `f` on `(0, ∞)`, the function `u ↦ e ^ (c u) f(e ^ u)` is a
primitive of `u ↦ e ^ (c u) (Θ_c f)(e ^ u)`. -/
private theorem integral_exp_smul_mellinDeriv_comp_exp [FiniteDimensional ℂ E]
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
  refine DifferentiableAt.hasDerivAt_exp_smul_comp_exp c ?_
  -- `f` agrees with `(f ∘ exp) ∘ log` near `e ^ u`.
  have hlog : DifferentiableAt ℝ ((f ∘ Real.exp) ∘ Real.log) (Real.exp u) :=
    DifferentiableAt.comp _ (by simpa using hu (mem_univ u))
      (Real.differentiableAt_log (Real.exp_ne_zero u))
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (Real.exp_pos u)] with x hx
  simp [Real.exp_log hx]

namespace MemMellinSobolev

/-- For `g ∈ W^{r,1}_c` and `k < r`, the iterate `Θ_c^k g` is locally absolutely continuous on
`(0, ∞)`. -/
theorem locallyAbsolutelyContinuousOn_iterate (hg : MemMellinSobolev r c g) {k : ℕ} (hk : k < r)
    (c' : ℝ) : LocallyAbsolutelyContinuousOn ((TauCeti.mellinDeriv c')^[k] g) (Ioi 0) :=
  hg.contDiffOn.locallyAbsolutelyContinuousOn_iterate_mellinDeriv isOpen_Ioi
    hg.locallyAbsolutelyContinuousOn (Nat.le_sub_one_of_lt hk) c'

/-- For `g ∈ W^{r,1}_c` and `k ≤ r`, the Mellin transform of `Θ_c^k g` converges absolutely on the
line `Re s = c`. -/
private theorem mellinConvergent_iterate_of_le [FiniteDimensional ℂ E]
    (hg : MemMellinSobolev r c g) {k : ℕ} (hk : k ≤ r) :
    MellinConvergent ((TauCeti.mellinDeriv c)^[k] g) c := by
  have := FiniteDimensional.completeSpace ℂ E
  rw [mellinConvergent_ofReal_iff_integrable_exp_smul_comp_exp]
  refine integrable_of_forall_integral_eq_sub
    (h := fun k u ↦ Real.exp (c * u) • (TauCeti.mellinDeriv c)^[k] g (Real.exp u))
    (fun k hk a b ↦ ?_)
    ((mellinConvergent_ofReal_iff_integrable_exp_smul_comp_exp g c).1 hg.mellinConvergent)
    ((mellinConvergent_ofReal_iff_integrable_exp_smul_comp_exp _ c).1
      hg.mellinConvergent_iterate) hk
  simp only [Function.iterate_succ_apply']
  exact integral_exp_smul_mellinDeriv_comp_exp (hg.locallyAbsolutelyContinuousOn_iterate hk c) c a b

/-! ### Closure properties -/

/-- Membership in `W^{r,1}_c` only depends on the values on `(0, ∞)`. -/
theorem congr (hf : MemMellinSobolev r c f) (h : EqOn f g (Ioi 0)) : MemMellinSobolev r c g where
  contDiffOn := hf.contDiffOn.congr h.symm
  locallyAbsolutelyContinuousOn := hf.locallyAbsolutelyContinuousOn.congr fun _ hx ↦
    (h.eventuallyEq_of_mem (Ioi_mem_nhds hx)).iteratedDeriv_eq _
  mellinConvergent := (mellinConvergent_congr_ae
    (h.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioi))).1 hf.mellinConvergent
  mellinConvergent_iterate := (mellinConvergent_congr_ae
    ((h.iterate_mellinDeriv isOpen_Ioi c r).eventuallyEq_of_mem
      (ae_restrict_mem measurableSet_Ioi))).1 hf.mellinConvergent_iterate

/-- The zero function belongs to `W^{r,1}_c`. -/
protected theorem zero (r : ℕ) (c : ℝ) : MemMellinSobolev r c (0 : ℝ → E) where
  contDiffOn := contDiffOn_const
  locallyAbsolutelyContinuousOn := by
    refine (contDiffOn_const (c := (0 : E))).locallyAbsolutelyContinuousOn.congr fun x _ ↦ ?_
    simp
  mellinConvergent := by simp [MellinConvergent]
  mellinConvergent_iterate := by
    simp [Function.iterate_fixed (mellinDeriv_zero_right c), MellinConvergent]

/-- `W^{r,1}_c` is closed under multiplication by constants. -/
theorem const_smul (hg : MemMellinSobolev r c g) (a : ℂ) : MemMellinSobolev r c (a • g) where
  contDiffOn := hg.contDiffOn.const_smul a
  locallyAbsolutelyContinuousOn :=
    (hg.locallyAbsolutelyContinuousOn.const_smul a).congr fun _ _ ↦
      (iteratedDeriv_const_smul_field a g).symm
  mellinConvergent := hg.mellinConvergent.const_smul a
  mellinConvergent_iterate := by
    rw [iterate_mellinDeriv_const_smul]
    exact hg.mellinConvergent_iterate.const_smul a

variable [FiniteDimensional ℂ E]

/-- `W^{r,1}_c` is closed under addition. -/
theorem add (hf : MemMellinSobolev r c f) (hg : MemMellinSobolev r c g) :
    MemMellinSobolev r c (f + g) where
  contDiffOn := hf.contDiffOn.add hg.contDiffOn
  locallyAbsolutelyContinuousOn :=
    (hf.locallyAbsolutelyContinuousOn.add hg.locallyAbsolutelyContinuousOn).congr fun _ hx ↦
      (iteratedDeriv_add (hf.contDiffOn.contDiffAt (Ioi_mem_nhds hx))
        (hg.contDiffOn.contDiffAt (Ioi_mem_nhds hx))).symm
  mellinConvergent := (hasMellin_add hf.mellinConvergent hg.mellinConvergent).1
  mellinConvergent_iterate := by
    have h := (hasMellin_add hf.mellinConvergent_iterate hg.mellinConvergent_iterate).1
    obtain _ | r := r
    · exact h
    · exact (mellinConvergent_congr_ae (iterate_mellinDeriv_add_ae_eq hf.contDiffOn
        hf.locallyAbsolutelyContinuousOn hg.contDiffOn hg.locallyAbsolutelyContinuousOn c)).2 h

/-- The spaces `W^{r,1}_c` decrease in `r`. -/
theorem of_le (hg : MemMellinSobolev r c g) {m : ℕ} (hm : m ≤ r) : MemMellinSobolev m c g where
  contDiffOn := hg.contDiffOn.of_le (by exact_mod_cast Nat.sub_le_sub_right hm 1)
  locallyAbsolutelyContinuousOn := hg.contDiffOn.locallyAbsolutelyContinuousOn_iteratedDeriv
    isOpen_Ioi hg.locallyAbsolutelyContinuousOn (Nat.sub_le_sub_right hm 1)
  mellinConvergent := hg.mellinConvergent
  mellinConvergent_iterate := hg.mellinConvergent_iterate_of_le hm

/-- The Mellin derivative `Θ_{c'}`, with any weight `c'`, maps `W^{r+2,1}_c` into `W^{r+1,1}_c`. -/
theorem mellinDeriv (hg : MemMellinSobolev (r + 2) c g) (c' : ℝ) :
    MemMellinSobolev (r + 1) c (TauCeti.mellinDeriv c' g) := by
  have h : MemMellinSobolev (r + 1) c (TauCeti.mellinDeriv c g) :=
    { contDiffOn := hg.contDiffOn.mellinDeriv isOpen_Ioi c
      locallyAbsolutelyContinuousOn :=
        hg.contDiffOn.locallyAbsolutelyContinuousOn_iteratedDeriv_mellinDeriv isOpen_Ioi
          hg.locallyAbsolutelyContinuousOn c
      mellinConvergent := hg.mellinConvergent_iterate_of_le (k := 1) (by omega)
      mellinConvergent_iterate := by
        simpa only [Function.iterate_succ_apply _ (r + 1)] using hg.mellinConvergent_iterate }
  have h' := h.add ((hg.of_le (Nat.le_succ (r + 1))).const_smul ((c' - c : ℝ) : ℂ))
  have he : ((c' - c : ℝ) : ℂ) • g = (c' - c) • g := funext fun x ↦ Complex.coe_smul _ (g x)
  rwa [he, ← mellinDeriv_eq_add_sub_smul] at h'

/-! ### The Mellin transform on Mellin–Sobolev spaces -/

/-- **Mellin transform of iterated Mellin derivatives.** For `g ∈ W^{r,1}_c`, `k ≤ r`, `Re s = c`
and any real weight `c'`, the Mellin transform of `Θ_{c'}^k g` converges absolutely at `s`, and
`𝓜(Θ_{c'}^k g)(s) = (c' - s)^k 𝓜g(s)`. -/
theorem hasMellin_iterate_mellinDeriv (hg : MemMellinSobolev r c g) {k : ℕ} (hk : k ≤ r) (c' : ℝ)
    {s : ℂ} (hs : s.re = c) :
    HasMellin ((TauCeti.mellinDeriv c')^[k] g) s ((c' - s) ^ k • mellin g s) := by
  have hre : s.re = (c : ℂ).re := by simpa using hs
  induction k generalizing r g with
  | zero => simpa using ⟨hg.mellinConvergent.of_re_eq hre, rfl⟩
  | succ k ih =>
    have h1 : HasMellin (TauCeti.mellinDeriv c' g) s ((c' - s) • mellin g s) := by
      have hc := hg.mellinConvergent.of_re_eq hre
      have hc' : MellinConvergent (TauCeti.mellinDeriv c g) s :=
        (hg.mellinConvergent_iterate_of_le (k := 1) (by omega)).of_re_eq hre
      exact hc.hasMellin_mellinDeriv ((hc.mellinDeriv_iff c).1 hc')
        (hg.locallyAbsolutelyContinuousOn_iterate (k := 0) (by omega) c) c'
    obtain _ | k := k
    · simpa using h1
    · obtain ⟨r, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      have h := ih (hg.mellinDeriv c') (by omega)
      rwa [h1.2, smul_smul, ← pow_succ, ← Function.iterate_succ_apply] at h

/-- **The Mellin derivative on Mellin–Sobolev spaces.** Let `g ∈ W^{r,1}_c`. Then the Mellin
transform of `Θ_c^k g` converges absolutely on the line `Re s = c` for every `k ≤ r`; on this line
`𝓜(Θ_c^r g)(c + τ i) = (-τ i)^r 𝓜g(c + τ i)`, and for every real `c'`
`𝓜(Θ_{c'}^r g)(c + τ i) = (c' - c - τ i)^r 𝓜g(c + τ i)`. -/
theorem mellin_iterate_mellinDeriv (hg : MemMellinSobolev r c g) :
    (∀ k ≤ r, MellinConvergent ((TauCeti.mellinDeriv c)^[k] g) c) ∧
      (∀ τ : ℝ, mellin ((TauCeti.mellinDeriv c)^[r] g) (c + τ * I) =
        (-(τ * I)) ^ r • mellin g (c + τ * I)) ∧
      ∀ c' τ : ℝ, mellin ((TauCeti.mellinDeriv c')^[r] g) (c + τ * I) =
        ((c' : ℂ) - c - τ * I) ^ r • mellin g (c + τ * I) := by
  have h (c' τ : ℝ) := (hg.hasMellin_iterate_mellinDeriv le_rfl c' (s := c + τ * I) (by simp)).2
  refine ⟨fun k hk ↦ hg.mellinConvergent_iterate_of_le hk, fun τ ↦ ?_, fun c' τ ↦ ?_⟩
  · rw [h, sub_add_cancel_left]
  · rw [h, sub_sub]

end MemMellinSobolev

/-! ### Membership in terms of ordinary derivatives -/

/-- For a function in `W^{r,1}_c`, the Mellin transform of the derivative of order `k ≤ r` converges
absolutely at `c + k`. -/
theorem MemMellinSobolev.mellinConvergent_iteratedDeriv [FiniteDimensional ℂ E]
    (hg : MemMellinSobolev r c g) {k : ℕ} (hk : k ≤ r) :
    MellinConvergent (iteratedDeriv k g) (c + k) := by
  induction k generalizing r g with
  | zero => simpa using hg.mellinConvergent
  | succ k ih =>
    have hk' := ih hg (by omega)
    have hΘ : MellinConvergent (TauCeti.mellinDeriv (c + k) (iteratedDeriv k g)) (c + k) := by
      obtain _ | k := k
      · simpa using hg.mellinConvergent_iterate_of_le (k := 1) (by omega)
      · obtain ⟨r, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
        exact (mellinConvergent_congr_ae (iteratedDeriv_mellinDeriv_ae_eq hg.contDiffOn
          hg.locallyAbsolutelyContinuousOn (by omega) c)).1 (ih (hg.mellinDeriv c) (by omega))
    rw [iteratedDeriv_succ, Nat.cast_succ, ← add_assoc]
    exact mellinConvergent_eulerDeriv_iff.1 ((hk'.mellinDeriv_iff _).1 hΘ)

/-- **Mellin–Sobolev spaces through ordinary derivatives.** A function `g` belongs to `W^{r,1}_c`
exactly when it is `C^(r - 1)` on `(0, ∞)`, its derivative of order `r - 1` is locally absolutely
continuous, and the Mellin transform of `g⁽ᵏ⁾` converges absolutely at `c + k` for every `k ≤ r`. -/
theorem memMellinSobolev_iff_iteratedDeriv [FiniteDimensional ℂ E] :
    MemMellinSobolev r c g ↔ ContDiffOn ℝ (r - 1 : ℕ) g (Ioi 0) ∧
      LocallyAbsolutelyContinuousOn (iteratedDeriv (r - 1) g) (Ioi 0) ∧
      ∀ k ≤ r, MellinConvergent (iteratedDeriv k g) (c + k) := by
  refine ⟨fun h ↦ ⟨h.contDiffOn, h.locallyAbsolutelyContinuousOn,
    fun k hk ↦ h.mellinConvergent_iteratedDeriv hk⟩, ?_⟩
  rintro ⟨hd, hac, hc⟩
  refine ⟨hd, hac, by simpa using hc 0 r.zero_le, ?_⟩
  induction r generalizing g with
  | zero => simpa using hc 0 le_rfl
  | succ r ih =>
    have hΘ (k : ℕ) (hk : k ≤ r) :
        MellinConvergent (mellinDeriv (c + k) (iteratedDeriv k g)) (c + k) := by
      refine ((hc k (by omega)).mellinDeriv_iff _).2 (mellinConvergent_eulerDeriv_iff.2 ?_)
      simpa only [iteratedDeriv_succ, Nat.cast_succ, add_assoc] using hc (k + 1) (by omega)
    obtain _ | r := r
    · simpa using hΘ 0 le_rfl
    · rw [Function.iterate_succ_apply]
      exact ih (hd.mellinDeriv isOpen_Ioi c)
        (hd.locallyAbsolutelyContinuousOn_iteratedDeriv_mellinDeriv isOpen_Ioi hac c) fun k hk ↦
        (mellinConvergent_congr_ae (iteratedDeriv_mellinDeriv_ae_eq hd hac hk c)).2 (hΘ k hk)

/-- The function `e ^ (-x)` belongs to `W^{r,1}_c` for every `r` and every `c > 0`. -/
theorem memMellinSobolev_exp_neg (r : ℕ) (hc : 0 < c) :
    MemMellinSobolev r c fun x : ℝ ↦ (Real.exp (-x) : ℂ) := by
  have hd (k : ℕ) (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (-1 : ℂ) ^ k • (Real.exp (-t) : ℂ))
      ((-1 : ℂ) ^ (k + 1) • (Real.exp (-x) : ℂ)) x := by
    refine ((hasDerivAt_neg x).exp.ofReal_comp.fun_const_smul ((-1 : ℂ) ^ k)).congr_deriv ?_
    simp [pow_succ]
  have hi (k : ℕ) : iteratedDeriv k (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) =
      fun x : ℝ ↦ (-1 : ℂ) ^ k • (Real.exp (-x) : ℂ) := by
    simpa using iteratedDeriv_eq_of_derivative_tower hd k
  have hcd (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k fun x : ℝ ↦ (Real.exp (-x) : ℂ)) := by
    rw [hi]
    exact (ofRealCLM.contDiff.comp contDiff_neg.exp).const_smul _
  refine memMellinSobolev_iff_iteratedDeriv.2 ⟨?_, ?_, fun k _ ↦ ?_⟩
  · simpa using ((hcd 0).of_le (by simp)).contDiffOn
  · exact ((hcd _).of_le (by simp)).contDiffOn.locallyAbsolutelyContinuousOn
  · rw [hi]
    exact (hasMellin_exp_neg (by rw [add_re, ofReal_re, natCast_re]; positivity)).1.const_smul _

end TauCeti

/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.LieDeriv.Within
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Data.ENat.Monoid

/-!
# Transverse derivatives along a hypersurface

Let `C` be a subset of a region `s` of a real normed space, for instance a hypersurface in `s` or in
its boundary, and let `u` be a vector field on `s` transverse to `C`. The iterated Lie derivatives
`L_u^k g` on `C` are the transverse derivatives of `g`. This file computes the first
transverse derivatives that can be nonzero when `g` *vanishes to order `k`* at a point `x`, that is,
when `L_u^j g = 0` at `x` for all `j < k`. Then, at `x`,

* `L_u^k (A g) = A (L_u^k g)` and `L_u^(k+1) (A g) = A (L_u^(k+1) g) + (k+1) (L_u A) (L_u^k g)`.

If `g` and `h` have the same transverse derivatives of order less than `k` at `x` and `k ≥ 1`, then

* `L_u^k (f ∘ g) - L_u^k (f ∘ h) = f' (L_u^k g - L_u^k h)`.

These rules concern a single point, and hold over every nontrivially normed field.

The tangent space of `C` at a point is described by a covector: `ζ x` has value `1` on `u x`, and
the tangent vectors of `C` at `x` span `ker (ζ x)`. Then a map which vanishes on `C` has derivative
`ζ x ⊗ L_u g x` at `x`. For maps vanishing to order `k` on `C`,

* `L_u^k (D g) = D (L_u^k g) - k (ζ ∘ D u) ⊗ L_u^k g`

at the points of `C`.

## Main declarations

* `TauCeti.iteratedLieDerivWithin_clm_apply_of_vanish`,
  `TauCeti.iteratedLieDerivWithin_clm_apply_of_vanish_left`,
  `TauCeti.iteratedLieDerivWithin_succ_clm_apply_of_vanish`: the Leibniz rule.
* `TauCeti.iteratedLieDerivWithin_comp_sub_comp`,
  `TauCeti.iteratedLieDerivWithin_comp_sub_comp_eq_zero`,
  `TauCeti.iteratedLieDerivWithin_comp_sub_comp_clm_apply`: the chain rule.
* `TauCeti.IsTransverseConormal`: the relation between `C`, `u` and `ζ`.
* `TauCeti.IsTransverseConormal.fderivWithin_eq_smulRight`,
  `TauCeti.IsTransverseConormal.fderivWithin_sub_eq_smulRight`: derivatives of maps vanishing on
  `C`, and differences of derivatives of maps which agree on `C`.
* `TauCeti.IsTransverseConormal.iteratedLieDerivWithin_fderivWithin_of_vanish`: the commutation rule
  with the derivative.
-/

public section

open Set
open scoped ContDiff

universe v w

namespace TauCeti

section Pointwise

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {s : Set E} {u : E → E} {g h : E → F} {k : ℕ}
  {n : ℕ∞ω} {x : E}

/-! ### The Leibniz rule -/

/-- If `g` and `h` have the same iterated Lie derivatives of order less than `k` at `x`, then
`g - h` vanishes to order `k` at `x`. -/
theorem iteratedLieDerivWithin_sub_eq_zero (hs : UniqueDiffOn 𝕜 s) (hg : ContDiffOn 𝕜 k g s)
    (hh : ContDiffOn 𝕜 k h s) (hu : ContDiffOn 𝕜 n u s) (hn : k ≤ n + 1) (hx : x ∈ s)
    (h₀ : ∀ j < k, iteratedLieDerivWithin 𝕜 j g u s x = iteratedLieDerivWithin 𝕜 j h u s x)
    (j : ℕ) (hj : j < k) : iteratedLieDerivWithin 𝕜 j (fun y ↦ g y - h y) u s x = 0 := by
  have hjk : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj.le
  rw [iteratedLieDerivWithin_sub (hg.of_le hjk) (hh.of_le hjk) hu hs (hjk.trans hn) hx, h₀ j hj,
    sub_self]

/-- One step of the Leibniz rule: `L_u^(k+1) (A g) = L_u^k (A (L_u g)) + L_u^k ((L_u A) g)`. -/
private theorem iteratedLieDerivWithin_succ_clm_apply (hs : UniqueDiffOn 𝕜 s)
    {A : E → F →L[𝕜] G} (hA : ContDiffOn 𝕜 (k + 1 : ℕ) A s) (hg : ContDiffOn 𝕜 (k + 1 : ℕ) g s)
    (hu : ContDiffOn 𝕜 k u s) (hx : x ∈ s) :
    iteratedLieDerivWithin 𝕜 (k + 1) (fun y ↦ A y (g y)) u s x =
      iteratedLieDerivWithin 𝕜 k (fun y ↦ A y (lieDerivWithin 𝕜 g u s y)) u s x +
        iteratedLieDerivWithin 𝕜 k (fun y ↦ lieDerivWithin 𝕜 A u s y (g y)) u s x := by
  have hk : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
  have hk' : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
  have h1 : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hsum : EqOn (lieDerivWithin 𝕜 (fun y ↦ A y (g y)) u s)
      (fun y ↦ A y (lieDerivWithin 𝕜 g u s y) + lieDerivWithin 𝕜 A u s y (g y)) s :=
    fun y hy ↦ lieDerivWithin_clm_apply (hs y hy) (hA.differentiableOn h1 y hy)
      (hg.differentiableOn h1 y hy)
  rw [iteratedLieDerivWithin_succ', iteratedLieDerivWithin_congr hsum k hx]
  exact iteratedLieDerivWithin_add
    ((hA.of_le hk').clm_apply (contDiffOn_lieDerivWithin hg hu hs hk))
    ((contDiffOn_lieDerivWithin hA hu hs hk).clm_apply (hg.of_le hk')) hu hs le_self_add hx

/-- **The Leibniz rule at the order of vanishing.** If `g` vanishes to order `k` at `x`, then
`L_u^k (A g) = A (L_u^k g)` at `x`. -/
theorem iteratedLieDerivWithin_clm_apply_of_vanish (hs : UniqueDiffOn 𝕜 s)
    {A : E → F →L[𝕜] G} (hA : ContDiffOn 𝕜 k A s) (hg : ContDiffOn 𝕜 k g s)
    (hu : ContDiffOn 𝕜 n u s) (hn : k ≤ n + 1)
    (h₀ : ∀ j < k, iteratedLieDerivWithin 𝕜 j g u s x = 0) (hx : x ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun y ↦ A y (g y)) u s x =
      A x (iteratedLieDerivWithin 𝕜 k g u s x) := by
  induction k generalizing A g with
  | zero => simp only [iteratedLieDerivWithin_zero]
  | succ k ih =>
    have hk : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
    have hk' : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
    have hkn : (k : ℕ∞ω) ≤ n := ENat.withTop_add_one_le_add_one_iff.1 (hk.trans hn)
    have hu' : ContDiffOn 𝕜 k u s := hu.of_le hkn
    rw [iteratedLieDerivWithin_succ_clm_apply hs hA hg hu' hx,
      ih (hA.of_le hk') (contDiffOn_lieDerivWithin hg hu' hs hk) (hk'.trans hn) fun j hj ↦ by
        rw [← iteratedLieDerivWithin_succ']
        exact h₀ (j + 1) (by omega),
      ih (contDiffOn_lieDerivWithin hA hu' hs hk) (hg.of_le hk') (hk'.trans hn)
        fun j hj ↦ h₀ j (by omega),
      h₀ k k.lt_succ_self, map_zero, add_zero, iteratedLieDerivWithin_succ']

/-- **The Leibniz rule at the order of vanishing of the operator.** If `A` vanishes to order `k` at
`x`, then `L_u^k (A g) = (L_u^k A) g` at `x`. -/
theorem iteratedLieDerivWithin_clm_apply_of_vanish_left (hs : UniqueDiffOn 𝕜 s)
    {A : E → F →L[𝕜] G} (hA : ContDiffOn 𝕜 k A s) (hg : ContDiffOn 𝕜 k g s)
    (hu : ContDiffOn 𝕜 n u s) (hn : k ≤ n + 1)
    (h₀ : ∀ j < k, iteratedLieDerivWithin 𝕜 j A u s x = 0) (hx : x ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun y ↦ A y (g y)) u s x =
      iteratedLieDerivWithin 𝕜 k A u s x (g x) := by
  have hev : ContDiffOn 𝕜 k (fun y ↦ ContinuousLinearMap.apply 𝕜 G (g y)) s :=
    contDiffOn_const.clm_apply hg
  simpa only [ContinuousLinearMap.apply_apply] using
    iteratedLieDerivWithin_clm_apply_of_vanish hs hev hA hu hn h₀ hx

/-- **The Leibniz rule one order above the order of vanishing.** If `g` vanishes to order `k` at
`x`, then `L_u^(k+1) (A g) = A (L_u^(k+1) g) + (k+1) (L_u A) (L_u^k g)` at `x`. -/
theorem iteratedLieDerivWithin_succ_clm_apply_of_vanish (hs : UniqueDiffOn 𝕜 s)
    {A : E → F →L[𝕜] G} (hA : ContDiffOn 𝕜 (k + 1 : ℕ) A s) (hg : ContDiffOn 𝕜 (k + 1 : ℕ) g s)
    (hu : ContDiffOn 𝕜 k u s) (h₀ : ∀ j < k, iteratedLieDerivWithin 𝕜 j g u s x = 0)
    (hx : x ∈ s) :
    iteratedLieDerivWithin 𝕜 (k + 1) (fun y ↦ A y (g y)) u s x =
      A x (iteratedLieDerivWithin 𝕜 (k + 1) g u s x) +
        ((k + 1 : ℕ) : 𝕜) • lieDerivWithin 𝕜 A u s x (iteratedLieDerivWithin 𝕜 k g u s x) := by
  induction k generalizing g with
  | zero =>
    have h1 : ((0 + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
    simp only [zero_add, iteratedLieDerivWithin_one, iteratedLieDerivWithin_zero, Nat.cast_one,
      one_smul]
    exact lieDerivWithin_clm_apply (hs x hx) (hA.differentiableOn h1 x hx)
      (hg.differentiableOn h1 x hx)
  | succ k ih =>
    have hk : (((k + 1 : ℕ) : ℕ∞ω) + 1) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
    have hk' : ((k + 1 : ℕ) : ℕ∞ω) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (k + 1).le_succ
    rw [iteratedLieDerivWithin_succ_clm_apply hs hA hg hu hx,
      ih (hA.of_le hk') (contDiffOn_lieDerivWithin hg hu hs hk)
        (hu.of_le (by exact_mod_cast k.le_succ)) fun j hj ↦ by
          rw [← iteratedLieDerivWithin_succ']
          exact h₀ (j + 1) (by omega),
      iteratedLieDerivWithin_clm_apply_of_vanish hs (contDiffOn_lieDerivWithin hA hu hs hk)
        (hg.of_le hk') hu le_self_add h₀ hx,
      ← iteratedLieDerivWithin_succ', ← iteratedLieDerivWithin_succ', add_assoc]
    congr 1
    rw [Nat.cast_succ (k + 1), add_smul, one_smul]

/-! ### The chain rule -/

/-- The chain rule `iteratedLieDerivWithin_comp_sub_comp` for a space `G` whose universe contains
that of `F`. The induction on `k` replaces `f` by its derivative, and `G` by `F →L[𝕜] G`. -/
private theorem iteratedLieDerivWithin_comp_sub_comp_aux {F : Type v} {G : Type (max v w)}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g h : E → F}
    (hs : UniqueDiffOn 𝕜 s) {O : Set F} (hO : IsOpen O) {f : F → G}
    (hf : ContDiffOn 𝕜 k f O) (hg : ContDiffOn 𝕜 k g s) (hh : ContDiffOn 𝕜 k h s)
    (hu : ContDiffOn 𝕜 n u s) (hn : k ≤ n + 1) (hgO : MapsTo g s O) (hhO : MapsTo h s O)
    (hk : k ≠ 0)
    (h₀ : ∀ j < k, iteratedLieDerivWithin 𝕜 j g u s x = iteratedLieDerivWithin 𝕜 j h u s x)
    (hx : x ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun y ↦ f (g y) - f (h y)) u s x =
      fderiv 𝕜 f (h x) (iteratedLieDerivWithin 𝕜 k g u s x -
        iteratedLieDerivWithin 𝕜 k h u s x) := by
  induction k using Nat.strong_induction_on generalizing G with
  | _ k ih =>
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hk₀ : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
  have hk₁ : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
  have h1 : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hgh : g x = h x := by simpa only [iteratedLieDerivWithin_zero] using h₀ 0 k.succ_pos
  have hf' : ContDiffOn 𝕜 k (fderiv 𝕜 f) O := hf.fderiv_of_isOpen hO hk₀
  have hu' : ContDiffOn 𝕜 k u s :=
    hu.of_le (ENat.withTop_add_one_le_add_one_iff.1 (hk₀.trans hn))
  have hLg := contDiffOn_lieDerivWithin hg hu' hs hk₀
  have hLh := contDiffOn_lieDerivWithin hh hu' hs hk₀
  have hfg : ContDiffOn 𝕜 k (fun y ↦ fderiv 𝕜 f (g y)) s := hf'.comp (hg.of_le hk₁) hgO
  have hfh : ContDiffOn 𝕜 k (fun y ↦ fderiv 𝕜 f (h y)) s := hf'.comp (hh.of_le hk₁) hhO
  have hdiff (v : E → F) (hv : ContDiffOn 𝕜 (k + 1 : ℕ) v s) (hvO : MapsTo v s O) (y : E)
      (hy : y ∈ s) : DifferentiableAt 𝕜 f (v y) ∧ DifferentiableWithinAt 𝕜 v s y :=
    ⟨(hf.contDiffAt (hO.mem_nhds (hvO hy))).differentiableAt h1, hv.differentiableOn h1 y hy⟩
  -- The first Lie derivative is `f' (g) (L_u g - L_u h) + (f' (g) - f' (h)) (L_u h)`.
  have hfirst : EqOn (lieDerivWithin 𝕜 (fun y ↦ f (g y) - f (h y)) u s)
      (fun y ↦ fderiv 𝕜 f (g y) (lieDerivWithin 𝕜 g u s y - lieDerivWithin 𝕜 h u s y) +
        (fderiv 𝕜 f (g y) - fderiv 𝕜 f (h y)) (lieDerivWithin 𝕜 h u s y)) s := fun y hy ↦ by
    obtain ⟨⟨hfgy, hgy⟩, hfhy, hhy⟩ := And.intro (hdiff g hg hgO y hy) (hdiff h hh hhO y hy)
    rw [lieDerivWithin_sub (g := fun z ↦ f (g z)) (h := fun z ↦ f (h z)) (hs y hy)
      (hfgy.comp_differentiableWithinAt y hgy) (hfhy.comp_differentiableWithinAt y hhy),
      lieDerivWithin_comp (hs y hy) hfgy hgy, lieDerivWithin_comp (hs y hy) hfhy hhy]
    simp only [sub_apply, map_sub]
    abel
  have hsub (j : ℕ) (hj : j ≤ k) :
      iteratedLieDerivWithin 𝕜 j (fun y ↦ lieDerivWithin 𝕜 g u s y - lieDerivWithin 𝕜 h u s y) u s x
        = iteratedLieDerivWithin 𝕜 (j + 1) g u s x - iteratedLieDerivWithin 𝕜 (j + 1) h u s x := by
    have hjk : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
    rw [iteratedLieDerivWithin_sub (hLg.of_le hjk) (hLh.of_le hjk) hu' hs
        (hjk.trans le_self_add) hx,
      iteratedLieDerivWithin_succ', iteratedLieDerivWithin_succ']
  have hzero (j : ℕ) (hj : j ≤ k) :
      iteratedLieDerivWithin 𝕜 j (fun y ↦ fderiv 𝕜 f (g y) - fderiv 𝕜 f (h y)) u s x = 0 := by
    rcases eq_or_ne j 0 with rfl | hj₀
    · simp only [iteratedLieDerivWithin_zero, hgh, sub_self]
    · have hjk : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
      rw [ih j (Nat.lt_succ_of_le hj) (hf'.of_le hjk) (hg.of_le (hjk.trans hk₁))
        (hh.of_le (hjk.trans hk₁)) ((hjk.trans hk₁).trans hn) hj₀
        (fun i hi ↦ h₀ i (by omega)), h₀ j (Nat.lt_succ_of_le hj), sub_self, map_zero]
  rw [iteratedLieDerivWithin_succ', iteratedLieDerivWithin_congr hfirst k hx,
    iteratedLieDerivWithin_add (hfg.clm_apply (hLg.sub hLh)) ((hfg.sub hfh).clm_apply hLh)
      hu' hs le_self_add hx,
    iteratedLieDerivWithin_clm_apply_of_vanish hs hfg (hLg.sub hLh) hu' le_self_add
      (fun j hj ↦ by rw [hsub j hj.le, h₀ (j + 1) (by omega), sub_self]) hx,
    iteratedLieDerivWithin_clm_apply_of_vanish_left hs (hfg.sub hfh) hLh hu' le_self_add
      (fun j hj ↦ hzero j hj.le) hx,
    hsub k le_rfl, hzero k le_rfl, zero_apply, add_zero, hgh]

/-- **Transverse derivatives of a composition.** If `g` and `h` have the same transverse derivatives
of order less than `k` at `x`, with `k ≥ 1`, then
`L_u^k (f ∘ g) - L_u^k (f ∘ h) = f' (L_u^k g - L_u^k h)` at `x`. -/
theorem iteratedLieDerivWithin_comp_sub_comp {F : Type v} {G : Type w} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g h : E → F}
    (hs : UniqueDiffOn 𝕜 s) {O : Set F} (hO : IsOpen O) {f : F → G}
    (hf : ContDiffOn 𝕜 k f O) (hg : ContDiffOn 𝕜 k g s) (hh : ContDiffOn 𝕜 k h s)
    (hu : ContDiffOn 𝕜 n u s) (hn : k ≤ n + 1) (hgO : MapsTo g s O) (hhO : MapsTo h s O)
    (hk : k ≠ 0)
    (h₀ : ∀ j < k, iteratedLieDerivWithin 𝕜 j g u s x = iteratedLieDerivWithin 𝕜 j h u s x)
    (hx : x ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun y ↦ f (g y) - f (h y)) u s x =
      fderiv 𝕜 f (h x) (iteratedLieDerivWithin 𝕜 k g u s x -
        iteratedLieDerivWithin 𝕜 k h u s x) := by
  -- Lift `G` to the larger universe.
  let e : G ≃L[𝕜] ULift.{v} G := ContinuousLinearEquiv.ulift.symm
  have haux := iteratedLieDerivWithin_comp_sub_comp_aux.{v, w} hs hO (f := e ∘ f)
    (e.contDiff.comp_contDiffOn hf) hg hh hu hn hgO hhO hk h₀ hx
  have hsub : (fun y ↦ (e ∘ f) (g y) - (e ∘ f) (h y)) =
      fun y ↦ (e : G →L[𝕜] ULift.{v} G) (f (g y) - f (h y)) := by
    funext y
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]
  have hfg : ContDiffOn 𝕜 k (fun y ↦ f (g y)) s := hf.comp hg hgO
  have hfh : ContDiffOn 𝕜 k (fun y ↦ f (h y)) s := hf.comp hh hhO
  rw [hsub, iteratedLieDerivWithin_clm_comp _ (hfg.sub hfh) hu hs hn hx,
    e.comp_fderiv, ContinuousLinearMap.comp_apply] at haux
  exact e.injective haux

/-- If `g` and `h` have the same transverse derivatives of order at most `k` at `x`, then the `k`-th
transverse derivative of `f ∘ g - f ∘ h` vanishes at `x`. -/
theorem iteratedLieDerivWithin_comp_sub_comp_eq_zero (hs : UniqueDiffOn 𝕜 s)
    {O : Set F} (hO : IsOpen O) {f : F → G} (hf : ContDiffOn 𝕜 k f O) (hg : ContDiffOn 𝕜 k g s)
    (hh : ContDiffOn 𝕜 k h s) (hu : ContDiffOn 𝕜 n u s) (hn : k ≤ n + 1)
    (hgO : MapsTo g s O) (hhO : MapsTo h s O)
    (h₀ : ∀ j ≤ k, iteratedLieDerivWithin 𝕜 j g u s x = iteratedLieDerivWithin 𝕜 j h u s x)
    (hx : x ∈ s) : iteratedLieDerivWithin 𝕜 k (fun y ↦ f (g y) - f (h y)) u s x = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hgh := h₀ 0 le_rfl
    simp only [iteratedLieDerivWithin_zero] at hgh ⊢
    rw [hgh, sub_self]
  · rw [iteratedLieDerivWithin_comp_sub_comp hs hO hf hg hh hu hn hgO hhO hk
      (fun j hj ↦ h₀ j hj.le) hx, h₀ k le_rfl, sub_self, map_zero]

/-- **Transverse derivatives of a difference of coefficients.** If `g` and `h` have the same
transverse derivatives of order less than `k` at `x`, with `k ≥ 1`, then
`L_u^k ((f ∘ g - f ∘ h) A) = (f' (L_u^k g - L_u^k h)) A` at `x` for every family `A` of vectors. -/
theorem iteratedLieDerivWithin_comp_sub_comp_clm_apply {H : Type*} [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] {A : E → H} (hs : UniqueDiffOn 𝕜 s) {O : Set F}
    (hO : IsOpen O) {f : F → H →L[𝕜] G} (hf : ContDiffOn 𝕜 k f O) (hg : ContDiffOn 𝕜 k g s)
    (hh : ContDiffOn 𝕜 k h s) (hA : ContDiffOn 𝕜 k A s) (hu : ContDiffOn 𝕜 n u s)
    (hn : k ≤ n + 1) (hgO : MapsTo g s O) (hhO : MapsTo h s O) (hk : k ≠ 0)
    (h₀ : ∀ j < k, iteratedLieDerivWithin 𝕜 j g u s x = iteratedLieDerivWithin 𝕜 j h u s x)
    (hx : x ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun y ↦ (f (g y) - f (h y)) (A y)) u s x =
      fderiv 𝕜 f (h x) (iteratedLieDerivWithin 𝕜 k g u s x -
        iteratedLieDerivWithin 𝕜 k h u s x) (A x) := by
  have hfg : ContDiffOn 𝕜 k (fun y ↦ f (g y)) s := hf.comp hg hgO
  have hfh : ContDiffOn 𝕜 k (fun y ↦ f (h y)) s := hf.comp hh hhO
  rw [iteratedLieDerivWithin_clm_apply_of_vanish_left hs (hfg.sub hfh) hA hu hn
      (fun j hj ↦ ?_) hx,
    iteratedLieDerivWithin_comp_sub_comp hs hO hf hg hh hu hn hgO hhO hk h₀ hx]
  have hjk : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj.le
  exact iteratedLieDerivWithin_comp_sub_comp_eq_zero hs hO (hf.of_le hjk) (hg.of_le hjk)
    (hh.of_le hjk) hu (hjk.trans hn) hgO hhO (fun i hi ↦ h₀ i (by omega)) hx

end Pointwise

/-! ### Conormals of a hypersurface -/

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C s : Set E} {u : E → E} {ζ : E → E →L[ℝ] ℝ} {g h : E → F} {k : ℕ} {x : E}

/-- The covectors `ζ x`, for `x ∈ C`, are conormal to `C` and normalized by the transverse field
`u`: the value of `ζ x` on `u x` is `1`, and the kernel of `ζ x` is the span of the tangent vectors
of `C` at `x`. In particular `ζ x` annihilates the tangent vectors, and `u x` is not in their
span. -/
structure IsTransverseConormal (C : Set E) (u : E → E) (ζ : E → E →L[ℝ] ℝ) : Prop where
  /-- The covector has value `1` on the transverse field. -/
  apply_eq_one : ∀ x ∈ C, ζ x (u x) = 1
  /-- The tangent vectors span the kernel of the covector. -/
  span_tangentConeAt : ∀ x ∈ C, Submodule.span ℝ (tangentConeAt ℝ C x) = (ζ x).ker

namespace IsTransverseConormal

/-- The derivative within `s ⊇ C` of a map which vanishes on `C` is zero on the kernel of the
conormal. -/
theorem fderivWithin_apply_eq_zero (hζ : IsTransverseConormal C u ζ) (hC : C ⊆ s)
    (hg : ∀ y ∈ C, g y = 0) (hx : x ∈ C) (hd : DifferentiableWithinAt ℝ g s x) {w : E}
    (hw : ζ x w = 0) : fderivWithin ℝ g s x w = 0 := by
  have h₁ : HasFDerivWithinAt g (fderivWithin ℝ g s x) C x := hd.hasFDerivWithinAt.mono hC
  have h₂ : HasFDerivWithinAt g (0 : E →L[ℝ] F) C x :=
    (hasFDerivWithinAt_const (0 : F) x C).congr hg (hg x hx)
  have hle : Submodule.span ℝ (tangentConeAt ℝ C x) ≤ (fderivWithin ℝ g s x).ker :=
    Submodule.span_le.2 fun v hv ↦ LinearMap.mem_ker.2 (h₁.unique_on h₂ hv)
  exact LinearMap.mem_ker.1 (hle ((hζ.span_tangentConeAt x hx).ge hw))

/-- **The derivative of a map which vanishes on `C`** is `ζ x ⊗ L_u g x`. -/
theorem fderivWithin_eq_smulRight (hζ : IsTransverseConormal C u ζ) (hC : C ⊆ s)
    (hg : ∀ y ∈ C, g y = 0) (hx : x ∈ C) (hd : DifferentiableWithinAt ℝ g s x) :
    fderivWithin ℝ g s x = (ζ x).smulRight (lieDerivWithin ℝ g u s x) := by
  ext w
  have h := hζ.fderivWithin_apply_eq_zero hC hg hx hd (w := w - ζ x w • u x)
    (by rw [map_sub, map_smul, hζ.apply_eq_one x hx, smul_eq_mul, mul_one, sub_self])
  rw [map_sub, map_smul, sub_eq_zero] at h
  rw [h, ContinuousLinearMap.smulRight_apply, lieDerivWithin_apply]

/-- **The derivatives of two maps which agree on `C`** differ by `ζ x ⊗ (L_u g x - L_u h x)`. -/
theorem fderivWithin_sub_eq_smulRight (hζ : IsTransverseConormal C u ζ) (hC : C ⊆ s)
    (hs : UniqueDiffWithinAt ℝ s x) (hgh : EqOn g h C) (hx : x ∈ C)
    (hg : DifferentiableWithinAt ℝ g s x) (hh : DifferentiableWithinAt ℝ h s x) :
    fderivWithin ℝ g s x - fderivWithin ℝ h s x =
      (ζ x).smulRight (lieDerivWithin ℝ g u s x - lieDerivWithin ℝ h u s x) := by
  rw [← fderivWithin_fun_sub hs hg hh, ← lieDerivWithin_sub hs hg hh]
  exact hζ.fderivWithin_eq_smulRight hC (fun y hy ↦ sub_eq_zero.2 (hgh hy)) hx (hg.sub hh)

/-- Two maps which agree on `C` and have the same Lie derivative at a point of `C` have the same
derivative there. -/
theorem fderivWithin_congr (hζ : IsTransverseConormal C u ζ) (hC : C ⊆ s)
    (hs : UniqueDiffWithinAt ℝ s x) (hgh : EqOn g h C) (hx : x ∈ C)
    (hg : DifferentiableWithinAt ℝ g s x) (hh : DifferentiableWithinAt ℝ h s x)
    (hL : lieDerivWithin ℝ g u s x = lieDerivWithin ℝ h u s x) :
    fderivWithin ℝ g s x = fderivWithin ℝ h s x := by
  rw [← sub_eq_zero, hζ.fderivWithin_sub_eq_smulRight hC hs hgh hx hg hh, hL, sub_self,
    ContinuousLinearMap.smulRight_zero]

end IsTransverseConormal


/-! ### The commutation rule -/

/-- The commutation of one Lie derivative with `D`, on the region. -/
private theorem lieDerivWithin_fderivWithin_eqOn (hs : UniqueDiffOn ℝ s)
    (hsi : s ⊆ closure (interior s)) (hg : ContDiffOn ℝ 2 g s) (hu : DifferentiableOn ℝ u s) :
    EqOn (lieDerivWithin ℝ (fderivWithin ℝ g s) u s)
      (fun y ↦ fderivWithin ℝ (lieDerivWithin ℝ g u s) s y -
        (ContinuousLinearMap.compL ℝ E E F).flip (fderivWithin ℝ u s y) (fderivWithin ℝ g s y)) s :=
  fun y hy ↦ by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using
      lieDerivWithin_fderivWithin (hs y hy)
        ((hg.fderivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero y hy) (hu y hy)
        ((hg y hy).isSymmSndFDerivWithinAt (by simp) hs (hsi hy) hy)

/-- **Transverse derivatives of a derivative.** If `g` vanishes to order `k` on `C`, then
`L_u^k (D g) = D (L_u^k g) - k (ζ ∘ D u) ⊗ L_u^k g` on `C`. The points of the region `s` are limits
of interior points, so that second derivatives within `s` are symmetric. -/
theorem IsTransverseConormal.iteratedLieDerivWithin_fderivWithin_of_vanish
    (hζ : IsTransverseConormal C u ζ) (hs : UniqueDiffOn ℝ s) (hsi : s ⊆ closure (interior s))
    (hC : C ⊆ s) (hg : ContDiffOn ℝ (k + 1 : ℕ) g s) (hu : ContDiffOn ℝ k u s)
    (h₀ : ∀ j < k, ∀ y ∈ C, iteratedLieDerivWithin ℝ j g u s y = 0) (hx : x ∈ C) :
    iteratedLieDerivWithin ℝ k (fderivWithin ℝ g s) u s x =
      fderivWithin ℝ (iteratedLieDerivWithin ℝ k g u s) s x -
        (k : ℝ) • ((ζ x).comp (fderivWithin ℝ u s x)).smulRight
          (iteratedLieDerivWithin ℝ k g u s x) := by
  induction k using Nat.strong_induction_on generalizing g x with
  | _ k ih =>
  cases k with
  | zero => simp
  | succ k =>
    have hk : (((k + 1 : ℕ) : ℕ∞ω) + 1) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
    have hk₀ : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
    have hk₁ : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
    have h1 : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have h2 : (2 : ℕ∞ω) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
    have hDg := hg.fderivWithin hs hk
    have hDu := hu.fderivWithin hs hk₀
    have hLg := contDiffOn_lieDerivWithin hg hu hs hk
    -- The transverse derivatives of `D g` at the orders `j ≤ k`.
    have hlow (j : ℕ) (hj : j < k + 1) (y : E) (hy : y ∈ C) :
        iteratedLieDerivWithin ℝ j (fderivWithin ℝ g s) u s y =
          (ζ y).smulRight (iteratedLieDerivWithin ℝ (j + 1) g u s y) := by
      have hjk : (1 : ℕ∞ω) + j ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by
        exact_mod_cast (by omega : 1 + j ≤ k + 1 + 1)
      rw [ih j hj (hg.of_le (by exact_mod_cast (by omega : j + 1 ≤ k + 1 + 1)))
        (hu.of_le (by exact_mod_cast hj.le)) (fun i hi ↦ h₀ i (hi.trans hj)) hy, h₀ j hj y hy,
        ContinuousLinearMap.smulRight_zero, smul_zero, sub_zero, iteratedLieDerivWithin_succ]
      exact hζ.fderivWithin_eq_smulRight hC (h₀ j hj) hy
        ((contDiffOn_iteratedLieDerivWithin (hg.of_le hjk) hu hs
          (by exact_mod_cast hjk)).differentiableOn one_ne_zero y (hC hy))
    -- Commute one Lie derivative with `D`.
    have hcomm := lieDerivWithin_fderivWithin_eqOn hs hsi (hg.of_le h2) (hu.differentiableOn h1)
    have hpre : ContDiffOn ℝ k
        (fun y ↦ (ContinuousLinearMap.compL ℝ E E F).flip (fderivWithin ℝ u s y)) s :=
      ContDiff.comp_contDiffOn (g := (ContinuousLinearMap.compL ℝ E E F).flip)
        (ContinuousLinearMap.contDiff _) hDu
    have hDLg := hLg.fderivWithin hs hk₀
    rw [iteratedLieDerivWithin_succ', iteratedLieDerivWithin_congr hcomm k (hC hx),
      iteratedLieDerivWithin_sub hDLg (hpre.clm_apply (hDg.of_le hk₁)) (hu.of_le hk₁) hs
        le_self_add (hC hx),
      ih k k.lt_succ_self hLg (hu.of_le hk₁) (fun j hj y hy ↦ by
        rw [← iteratedLieDerivWithin_succ']
        exact h₀ (j + 1) (by omega) y hy) hx,
      iteratedLieDerivWithin_clm_apply_of_vanish hs hpre (hDg.of_le hk₁) hu
        (hk₁.trans le_self_add) (fun j hj ↦ by
          rw [hlow j (by omega) x hx, h₀ (j + 1) (by omega) x hx,
            ContinuousLinearMap.smulRight_zero]) (hC hx),
      hlow k k.lt_succ_self x hx, ← iteratedLieDerivWithin_succ']
    ext w
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, Nat.cast_succ]
    module

/-- If `g` vanishes to order `k + 1` on `C`, then `L_u^k (D g) = ζ ⊗ L_u^(k+1) g` on `C`. -/
theorem IsTransverseConormal.iteratedLieDerivWithin_fderivWithin_eq_smulRight
    (hζ : IsTransverseConormal C u ζ) (hs : UniqueDiffOn ℝ s) (hsi : s ⊆ closure (interior s))
    (hC : C ⊆ s) (hg : ContDiffOn ℝ (k + 1 : ℕ) g s) (hu : ContDiffOn ℝ k u s)
    (h₀ : ∀ j < k + 1, ∀ y ∈ C, iteratedLieDerivWithin ℝ j g u s y = 0) (hx : x ∈ C) :
    iteratedLieDerivWithin ℝ k (fderivWithin ℝ g s) u s x =
      (ζ x).smulRight (iteratedLieDerivWithin ℝ (k + 1) g u s x) := by
  rw [hζ.iteratedLieDerivWithin_fderivWithin_of_vanish hs hsi hC hg hu
      (fun j hj ↦ h₀ j (by omega)) hx, h₀ k k.lt_succ_self x hx, ContinuousLinearMap.smulRight_zero,
    smul_zero, sub_zero, iteratedLieDerivWithin_succ]
  have hk : (1 : ℕ∞ω) + k ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (add_comm 1 k).le
  exact hζ.fderivWithin_eq_smulRight hC (h₀ k k.lt_succ_self) hx
    ((contDiffOn_iteratedLieDerivWithin (hg.of_le hk) hu hs
      (add_comm _ _).le).differentiableOn one_ne_zero x (hC hx))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic

/-!
# Derivatives of iterated derivatives within a set

At a point `x` with `s ∈ 𝓝 x`, the `k`-th iterated derivative within `s` of a function that is
`C^n` with `k < n` has an ordinary derivative at `x`, namely the `(k+1)`-th iterated derivative
within `s`. This upgrades
Mathlib's `ContDiffWithinAt.differentiableWithinAt_iteratedDerivWithin` to a `HasDerivAt`
statement with an explicit derivative. For a function smooth on an open set `s`, iterated
derivatives within a smaller uniquely differentiable set agree with those within `s`, and the same
holds for a function smooth on any uniquely differentiable set.

For a `NormedAlgebra 𝕜 𝕜'` and a `C^n` function `f : 𝕜' → E` on a set `s` with unique
`𝕜'`-derivatives (possibly with boundary, such as a closed vertical strip in `ℂ`), this file also
computes the `𝕜`-derivatives along affine lines `t ↦ z₀ + t • d` mapped into `s`, and shows that a
continuous `𝕜`-linear map vanishing on `f (z₀ + t • d)` for `t ∈ I` vanishes on every
`d ^ k • iteratedDerivWithin k f s (z₀ + x • d)` (`k ≤ n`, `x ∈ I`).

## Main declarations

* `ContDiffWithinAt.hasDerivAt_iteratedDerivWithin`: the pointwise statement.
* `ContDiffOn.hasDerivAt_iteratedDerivWithin`: the same, from smoothness on all of `s`.
* `ContDiffOn.hasDerivAt_iteratedDeriv_of_isOpen`: the same for the ordinary iterated derivatives of
  a function smooth on an open set.
* `ContDiffOn.iteratedDerivWithin_eq_of_isOpen`: for a function smooth on an open set `s`, the
  iterated derivatives within any uniquely differentiable set `t` agree with those within `s` on
  `s ∩ t`.
* `ContDiffOn.iteratedDerivWithin_eq_of_subset`: for a function smooth on a uniquely
  differentiable set `t`, the iterated derivatives within a uniquely differentiable subset `s ⊆ t`
  agree with those within `t` on `s`.
* `IsOpen.eqOn_iteratedDerivWithin_of_hasDerivAt`, `IsOpen.contDiffOn_infty_of_hasDerivAt`: on an
  open set, the first member of a family of successive derivatives is `C^∞`, and the family consists
  of its iterated derivatives.
* `UniqueDiffOn.iteratedDeriv_eq_of_eqOn`: functions that are `C^k` at a point of a uniquely
  differentiable set and agree on the set have the same `k`-th derivative at that point.
* `ContDiffOn.hasDerivWithinAt_pow_smul_iteratedDerivWithin_add_smul`: one-step `𝕜`-derivative of
  `t ↦ d ^ k • iteratedDerivWithin k f s (z₀ + t • d)` along a line inside `s`.
* `ContDiffOn.iteratedDerivWithin_comp_add_smul` and `ContDiffOn.iteratedDeriv_comp_add_smul`:
  `k`-th `𝕜`-iterated derivative of `t ↦ f (z₀ + t • d)` along a line inside `s`.
* `ContDiffOn.map_pow_smul_iteratedDerivWithin_eq_zero`: vanishing of a continuous `𝕜`-linear map
  on `f` along a line propagates to all `d ^ k • iteratedDerivWithin k f s` (`k ≤ n`).
* `Filter.EventuallyEq.iteratedDerivWithin_eq_zero`: the iterated derivatives within any set of a
  function vanishing near `x` vanish at `x`; `TauCeti.iteratedDerivWithin_eq_zero_of_lt` and
  `TauCeti.derivWithin_eq_zero_of_lt` specialise it to real functions vanishing to the right of
  some `M`.
* `TauCeti.iteratedDerivWithin_succ_of_not_accPt`: at a point that is not an accumulation point of
  the set, all derivatives within it of positive order vanish; `TauCeti.derivWithin_singleton` and
  `TauCeti.iteratedDerivWithin_succ_singleton` are the case of a set with one point.
* `TauCeti.contDiffOnSubmodule 𝕜 F n s`: the functions `E → F` of class `C^n` on `s`, as a
  submodule, with `TauCeti.mem_contDiffOnSubmodule`.
* `TauCeti.iteratedDerivWithinₗ`: on a set `s` with unique derivatives, the `k`-th derivative within
  `s` at `t ∈ s`, `f ↦ iteratedDerivWithin k f s t`, as a linear functional on
  `contDiffOnSubmodule 𝕜 F n s` for `k ≤ n`, with `TauCeti.iteratedDerivWithinₗ_apply`; linear
  algebra then applies to boundary data such as the values of `f'` and `f''` at the end points of
  an interval.

For the plain fundamental-theorem identity on a compact interval use Mathlib's
`intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc` together with
`iteratedDerivWithin_one`.
-/

public section

open Set
open scoped ContDiff Filter Topology

section Interior

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : 𝕜 → E} {s : Set 𝕜} {x : 𝕜} {n : ℕ∞ω} {k : ℕ}

/-- If `g` is `C^n` within `s` at a point `x` with `s ∈ 𝓝 x`, then for `k < n` the `k`-th
iterated derivative within `s` has derivative at `x` equal to the `(k+1)`-th iterated derivative
within `s`. -/
theorem ContDiffWithinAt.hasDerivAt_iteratedDerivWithin (hg : ContDiffWithinAt 𝕜 n g s x)
    (hk : k < n) (hx : s ∈ 𝓝 x) :
    HasDerivAt (iteratedDerivWithin k g s) (iteratedDerivWithin (k + 1) g s x) x := by
  -- Near `x` the set `s` agrees with its interior, which is open and so uniquely differentiable.
  have hu : interior s ∈ 𝓝 x := interior_mem_nhds.2 hx
  have hev (j : ℕ) : iteratedDerivWithin j g s =ᶠ[𝓝 x] iteratedDerivWithin j g (interior s) := by
    have hset : s =ᶠ[𝓝 x] interior s := by
      filter_upwards [hu] with y hy
      exact ⟨fun _ => hy, fun _ => interior_subset hy⟩
    filter_upwards [iteratedFDerivWithin_eventually_congr_set (𝕜 := 𝕜) (f := g) hset j] with y hy
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, hy]
  have h : HasDerivAt (iteratedDerivWithin k g (interior s))
      (iteratedDerivWithin (k + 1) g (interior s) x) x := by
    rw [iteratedDerivWithin_succ]
    exact ((hg.mono interior_subset).differentiableWithinAt_iteratedDerivWithin hk
      (by
        rw [insert_eq_of_mem (mem_of_mem_nhds hu)]
        exact isOpen_interior.uniqueDiffOn)
      ).hasDerivWithinAt.hasDerivAt hu
  rw [(hev (k + 1)).eq_of_nhds]
  exact h.congr_of_eventuallyEq (hev k)

/-- If `g` is `C^n` on `s` and `s ∈ 𝓝 x`, then for `k < n` the `k`-th iterated derivative within
`s` has derivative at `x` equal to the `(k+1)`-th iterated derivative within `s`. -/
theorem ContDiffOn.hasDerivAt_iteratedDerivWithin (hg : ContDiffOn 𝕜 n g s) (hk : k < n)
    (hx : s ∈ 𝓝 x) :
    HasDerivAt (iteratedDerivWithin k g s) (iteratedDerivWithin (k + 1) g s x) x :=
  (hg x (mem_of_mem_nhds hx)).hasDerivAt_iteratedDerivWithin hk hx

/-- If `g` is `C^n` on an open set `s`, then for `k < n` the `k`-th iterated derivative of `g` has
derivative at `x ∈ s` equal to the `(k+1)`-th iterated derivative. -/
theorem ContDiffOn.hasDerivAt_iteratedDeriv_of_isOpen (hg : ContDiffOn 𝕜 n g s) (hk : k < n)
    (hs : IsOpen s) (hx : x ∈ s) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
  rw [iteratedDeriv_succ]
  exact ((hg.differentiableOn_iteratedDeriv hk hs).differentiableAt (hs.mem_nhds hx)).hasDerivAt

/-- If `g` is `C^n` on an open set `s` and `k ≤ n`, then at a point `x ∈ s` the `k`-th iterated
derivative within any uniquely differentiable set `t ∋ x` agrees with that within `s`: both are the
ordinary `k`-th derivative at `x`. -/
theorem ContDiffOn.iteratedDerivWithin_eq_of_isOpen (hg : ContDiffOn 𝕜 n g s) (hk : k ≤ n)
    (hs : IsOpen s) {t : Set 𝕜} (ht : UniqueDiffOn 𝕜 t) (hxs : x ∈ s) (hxt : x ∈ t) :
    iteratedDerivWithin k g t x = iteratedDerivWithin k g s x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv ht ((hg.contDiffAt (hs.mem_nhds hxs)).of_le hk) hxt,
    iteratedDerivWithin_of_isOpen hs hxs]

/-- Two functions that are `C^k` at a point `x` of a uniquely differentiable set `s` and agree on
`s` have the same `k`-th derivative at `x`, also if `x` is a boundary point of `s`. -/
theorem UniqueDiffOn.iteratedDeriv_eq_of_eqOn {f : 𝕜 → E} (hs : UniqueDiffOn 𝕜 s)
    (hf : ContDiffAt 𝕜 k f x) (hg : ContDiffAt 𝕜 k g x) (h : EqOn f g s) (hx : x ∈ s) :
    iteratedDeriv k f x = iteratedDeriv k g x := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs hf hx, iteratedDerivWithin_congr h hx,
    iteratedDerivWithin_eq_iteratedDeriv hs hg hx]

/-- If `G (k + 1)` is the derivative of `G k` on an open set `s` for every `k`, then `G k` is the
`k`-th iterated derivative of `G 0` within `s`. -/
theorem IsOpen.eqOn_iteratedDerivWithin_of_hasDerivAt {G : ℕ → 𝕜 → E} (hs : IsOpen s)
    (hG : ∀ k, ∀ x ∈ s, HasDerivAt (G k) (G (k + 1) x) x) (k : ℕ) :
    EqOn (iteratedDerivWithin k (G 0) s) (G k) s := fun _ hx =>
  (iteratedDerivWithin_of_isOpen hs hx).trans
    (TauCeti.iteratedDeriv_eqOn_of_derivative_tower hs (fun j _ => hG j) hx)

/-- If `G (k + 1)` is the derivative of `G k` on an open set `s` for every `k`, then `G 0` is `C^∞`
on `s`. -/
theorem IsOpen.contDiffOn_infty_of_hasDerivAt {G : ℕ → 𝕜 → E} (hs : IsOpen s)
    (hG : ∀ k, ∀ x ∈ s, HasDerivAt (G k) (G (k + 1) x) x) : ContDiffOn 𝕜 ∞ (G 0) s :=
  contDiffOn_of_differentiableOn_deriv fun m _ x hx =>
    ((hG m x hx).differentiableAt.differentiableWithinAt).congr
      (fun _ hy => hs.eqOn_iteratedDerivWithin_of_hasDerivAt hG m hy)
      (hs.eqOn_iteratedDerivWithin_of_hasDerivAt hG m hx)

end Interior

section Subset

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : 𝕜 → E} {s t : Set 𝕜} {x : 𝕜} {n : ℕ∞ω} {k : ℕ}

/-- If `g` is `C^n` on a uniquely differentiable set `t` and `k ≤ n`, then at a point `x` of a
uniquely differentiable subset `s ⊆ t` the `k`-th iterated derivatives within `s` and within `t`
agree. This is the one-variable form of Mathlib's `iteratedFDerivWithin_subset`. -/
theorem ContDiffOn.iteratedDerivWithin_eq_of_subset (hg : ContDiffOn 𝕜 n g t) (hk : k ≤ n)
    (hst : s ⊆ t) (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t) (hx : x ∈ s) :
    iteratedDerivWithin k g s x = iteratedDerivWithin k g t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hst hs ht (hg.of_le hk) hx]

end Subset

section NormedAlgebra

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Along an affine line `t ↦ z₀ + t • d` mapping `I : Set 𝕜` into a uniquely `𝕜'`-differentiable
set `s : Set 𝕜'`, differentiating `t ↦ d ^ k • iteratedDerivWithin k f s (z₀ + t • d)` within `I`
yields `d ^ (k + 1) • iteratedDerivWithin (k + 1) f s (z₀ + x • d)` for any `k < n`. -/
theorem ContDiffOn.hasDerivWithinAt_pow_smul_iteratedDerivWithin_add_smul {f : 𝕜' → E}
    {s : Set 𝕜'} {I : Set 𝕜} {z₀ d : 𝕜'} {n : ℕ∞ω} {k : ℕ} {x : 𝕜}
    (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s) (hk : (k : ℕ∞ω) < n)
    (hmaps : MapsTo (fun t : 𝕜 => z₀ + t • d) I s) (hx : x ∈ I) :
    HasDerivWithinAt (fun t : 𝕜 => d ^ k • iteratedDerivWithin k f s (z₀ + t • d))
      (d ^ (k + 1) • iteratedDerivWithin (k + 1) f s (z₀ + x • d)) I x := by
  have h1 : HasDerivWithinAt (iteratedDerivWithin k f s)
      (iteratedDerivWithin (k + 1) f s (z₀ + x • d)) s (z₀ + x • d) := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin hk hs (z₀ + x • d) (hmaps hx)).hasDerivWithinAt
  have hline : HasDerivWithinAt (fun t : 𝕜 => z₀ + t • d) d I x := by
    simpa only [one_smul] using (((hasDerivAt_id' x).smul_const d).const_add z₀).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun t : 𝕜 => iteratedDerivWithin k f s (z₀ + t • d))
      (d • iteratedDerivWithin (k + 1) f s (z₀ + x • d)) I x := by
    simpa only [Function.comp_def] using h1.scomp x hline hmaps
  have hsmul : HasDerivWithinAt (fun t : 𝕜 => d ^ k • iteratedDerivWithin k f s (z₀ + t • d))
      (d ^ k • (d • iteratedDerivWithin (k + 1) f s (z₀ + x • d))) I x :=
    ContinuousLinearMap.lsmul 𝕜' 𝕜' (E := E) (d ^ k) |>.restrictScalars 𝕜
      |>.hasFDerivAt.comp_hasDerivWithinAt x hcomp
  simpa only [smul_smul, ← pow_succ] using hsmul

/-- Formula for the `k`-th iterated derivative within `I` of `t ↦ f (z₀ + t • d)` along a line
mapped into a uniquely `𝕜'`-differentiable set `s`. -/
theorem ContDiffOn.iteratedDerivWithin_comp_add_smul {f : 𝕜' → E} {s : Set 𝕜'} {I : Set 𝕜}
    {z₀ d : 𝕜'} {n : ℕ∞ω} (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s)
    (hI : UniqueDiffOn 𝕜 I) (hmaps : MapsTo (fun t : 𝕜 => z₀ + t • d) I s) :
    ∀ {k : ℕ}, (k : ℕ∞ω) ≤ n → ∀ {x : 𝕜}, x ∈ I →
      iteratedDerivWithin k (fun t : 𝕜 => f (z₀ + t • d)) I x =
        d ^ k • iteratedDerivWithin k f s (z₀ + x • d)
  | 0, _, _, _ => by simp
  | k + 1, hk, x, hx => by
    have hk_lt : (k : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
    have ih : EqOn (iteratedDerivWithin k (fun t : 𝕜 => f (z₀ + t • d)) I)
        (fun t : 𝕜 => d ^ k • iteratedDerivWithin k f s (z₀ + t • d)) I :=
      fun _ ht => hf.iteratedDerivWithin_comp_add_smul hs hI hmaps hk_lt.le ht
    rw [iteratedDerivWithin_succ]
    exact ((hf.hasDerivWithinAt_pow_smul_iteratedDerivWithin_add_smul hs hk_lt hmaps
      hx).congr ih (ih hx)).derivWithin (hI x hx)

/-- Formula for the `k`-th ordinary iterated derivative of `t ↦ f (z₀ + t • d)` along a line
contained in a uniquely `𝕜'`-differentiable set `s`. -/
theorem ContDiffOn.iteratedDeriv_comp_add_smul {f : 𝕜' → E} {s : Set 𝕜'} {z₀ d : 𝕜'} {n : ℕ∞ω}
    (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s) (hmem : ∀ t : 𝕜, z₀ + t • d ∈ s)
    {k : ℕ} (hk : (k : ℕ∞ω) ≤ n) (x : 𝕜) :
    iteratedDeriv k (fun t : 𝕜 => f (z₀ + t • d)) x =
      d ^ k • iteratedDerivWithin k f s (z₀ + x • d) := by
  rw [← iteratedDerivWithin_univ]
  exact hf.iteratedDerivWithin_comp_add_smul hs uniqueDiffOn_univ (fun t _ => hmem t) hk
    (mem_univ x)

/-- If a continuous `𝕜`-linear map `L : E →L[𝕜] F` vanishes on `f (z₀ + t • d)` for all `t ∈ I`,
where `I` has unique `𝕜`-derivatives and maps into a uniquely `𝕜'`-differentiable set `s` on which
`f` is `C^n`, then `L` vanishes on every `d ^ k • iteratedDerivWithin k f s (z₀ + x • d)` for
`k ≤ n` and `x ∈ I`. -/
theorem ContDiffOn.map_pow_smul_iteratedDerivWithin_eq_zero {f : 𝕜' → E} {s : Set 𝕜'} {I : Set 𝕜}
    {z₀ d : 𝕜'} {n : ℕ∞ω} (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s)
    (hI : UniqueDiffOn 𝕜 I) (hmaps : MapsTo (fun t : 𝕜 => z₀ + t • d) I s) (L : E →L[𝕜] F)
    (hzero : ∀ x ∈ I, L (f (z₀ + x • d)) = 0) :
    ∀ {k : ℕ}, (k : ℕ∞ω) ≤ n → ∀ {x : 𝕜}, x ∈ I →
      L (d ^ k • iteratedDerivWithin k f s (z₀ + x • d)) = 0
  | k, hk, x, hx => by
    have hfline : ContDiffOn 𝕜 n (fun t : 𝕜 => f (z₀ + t • d)) I :=
      (hf.restrict_scalars 𝕜).comp (by fun_prop) hmaps
    rw [← hf.iteratedDerivWithin_comp_add_smul hs hI hmaps hk hx]
    have hcomm : L (iteratedDerivWithin k (fun t : 𝕜 => f (z₀ + t • d)) I x) =
        iteratedDerivWithin k (fun t : 𝕜 => L (f (z₀ + t • d))) I x := by
      simpa only [iteratedDerivWithin_eq_iteratedFDerivWithin,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        Function.comp_def] using
        congrArg (fun M => M fun _ => (1 : 𝕜))
          (L.iteratedFDerivWithin_comp_left (hfline x hx) hI hx hk).symm
    rw [hcomm, iteratedDerivWithin_congr (fun t ht => hzero t ht) hx,
      iteratedDerivWithin_fun_const_zero]

end NormedAlgebra

section EventuallyZero

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : 𝕜 → E} {x : 𝕜}

/-- Every iterated derivative, within any set, of a function vanishing near `x` vanishes at
`x`. -/
theorem Filter.EventuallyEq.iteratedDerivWithin_eq_zero (h : g =ᶠ[𝓝 x] 0) (n : ℕ) (s : Set 𝕜) :
    iteratedDerivWithin n g s x = 0 := by
  rw [Filter.EventuallyEq.iteratedDerivWithin_eq (nhdsWithin_le_nhds h) h.self_of_nhds,
    iteratedDerivWithin_const_zero]

end EventuallyZero

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {M w : ℝ}

/-- An iterated derivative within any set of a function vanishing to the right of `M` vanishes
to the right of `M`. -/
theorem iteratedDerivWithin_eq_zero_of_lt (hgM : ∀ w, M < w → g w = 0) (n : ℕ) (s : Set ℝ)
    (hw : M < w) : iteratedDerivWithin n g s w = 0 :=
  Filter.EventuallyEq.iteratedDerivWithin_eq_zero
    ((eventually_gt_nhds hw).mono fun x hx ↦ hgM x hx) n s

/-- The derivative within any set of a function vanishing to the right of `M` vanishes to the
right of `M`. -/
theorem derivWithin_eq_zero_of_lt (hgM : ∀ w, M < w → g w = 0) (s : Set ℝ) (hw : M < w) :
    derivWithin g s w = 0 := by
  simpa using iteratedDerivWithin_eq_zero_of_lt hgM 1 s hw

/-- At a point that is not an accumulation point of `s`, all derivatives within `s` of positive
order vanish. This extends Mathlib's `derivWithin_zero_of_not_accPt` to higher orders. -/
theorem iteratedDerivWithin_succ_of_not_accPt {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ) (f : 𝕜 → F) {s : Set 𝕜} {x : 𝕜}
    (h : ¬AccPt x (𝓟 s)) : iteratedDerivWithin (n + 1) f s x = 0 := by
  rw [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt h]

/-- Within a point the derivative vanishes. -/
@[simp]
theorem derivWithin_singleton {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : 𝕜 → F) (x : 𝕜) : derivWithin f {x} x = 0 :=
  derivWithin_zero_of_not_accPt (by
    simp [accPt_principal_iff_nhdsWithin, -Filter.principal_singleton])

/-- Within a point all derivatives of positive order vanish. -/
@[simp]
theorem iteratedDerivWithin_succ_singleton {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ) (f : 𝕜 → F) (x : 𝕜) :
    iteratedDerivWithin (n + 1) f {x} x = 0 := by
  rw [iteratedDerivWithin_succ, derivWithin_singleton]

end TauCeti

/-! ### Iterated derivatives within a set as linear functionals -/

namespace TauCeti

noncomputable section LinearFunctional

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The functions `E → F` of class `C^n` on the set `s`, as a submodule. -/
def contDiffOnSubmodule (n : WithTop ℕ∞) (s : Set E) : Submodule 𝕜 (E → F) where
  carrier := {f | ContDiffOn 𝕜 n f s}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := contDiffOn_const
  smul_mem' c _ h := h.const_smul c

variable {𝕜 F}

/-- Membership in `contDiffOnSubmodule` is smoothness on the set. -/
@[simp]
theorem mem_contDiffOnSubmodule {n : WithTop ℕ∞} {s : Set E} {f : E → F} :
    f ∈ contDiffOnSubmodule 𝕜 F n s ↔ ContDiffOn 𝕜 n f s :=
  (Iff.rfl)

/-- The `k`-th derivative within `s` at `t ∈ s`, as a linear functional on the functions of class
`C^n` on `s`, for `k ≤ n` and `s` with unique derivatives. -/
def iteratedDerivWithinₗ {n : WithTop ℕ∞} {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s) {k : ℕ}
    (hk : k ≤ n) {t : 𝕜} (ht : t ∈ s) : contDiffOnSubmodule 𝕜 F n s →ₗ[𝕜] F where
  toFun f := iteratedDerivWithin k f s t
  map_add' f g := iteratedDerivWithin_add ht hs
    ((mem_contDiffOnSubmodule.1 f.property t ht).of_le hk)
    ((mem_contDiffOnSubmodule.1 g.property t ht).of_le hk)
  map_smul' c _ := iteratedDerivWithin_const_smul_field c _

/-- The value of `iteratedDerivWithinₗ` at `f` is `iteratedDerivWithin k f s t`. -/
@[simp]
theorem iteratedDerivWithinₗ_apply {n : WithTop ℕ∞} {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s) {k : ℕ}
    (hk : k ≤ n) {t : 𝕜} (ht : t ∈ s) (f : contDiffOnSubmodule 𝕜 F n s) :
    iteratedDerivWithinₗ hs hk ht f = iteratedDerivWithin k (f : 𝕜 → F) s t :=
  (rfl)

end LinearFunctional

end TauCeti

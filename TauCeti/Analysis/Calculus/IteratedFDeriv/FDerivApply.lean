/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Topology.MetricSpace.Holder

/-!
# Iterated derivatives of a directional derivative

For a sufficiently smooth map `f`, the `i`-th iterated derivative of the directional derivative
`y ↦ Df(y) v` is the derivative of the `i`-th iterated derivative of `f` in the direction `v`:

`Dⁱ (y ↦ Df(y) v) (x) = D(Dⁱ f)(x) v`.

The two sides place the direction `v` in the last and in the first slot of `D^{i+1} f`
respectively, so the identity is a consequence of the symmetry of second derivatives. It is the
form in which a fixed directional derivative commutes with all higher derivatives.

As an application, every derivative of the first-order Taylor remainder
`z ↦ f (z - h) - f z + Df(z) h` of a compactly supported `C^{i+1}` map is `o(‖h‖)` uniformly on the
whole space. This controls every derivative of the difference quotients of translates of a
compactly supported smooth function at once. The same holds for the first-order Taylor remainder
`x ↦ g (p + h, x) - g (p, x) - Dg(p, x) (h, 0)` of a compactly supported map `g` on a product in
its first variable, with derivatives taken in the second: this controls the difference quotients
of a smooth family of compactly supported functions with respect to a parameter.

## Main declarations

* `ContDiff.iteratedFDeriv_fderiv_apply`: `Dⁱ (y ↦ Df(y) v) = D(Dⁱ f)(·) v`.
* `ContDiff.norm_iteratedFDeriv_fderiv_apply_le`: `‖Dⁱ (y ↦ Df(y) v)‖ ≤ ‖D^{i+1} f‖ ‖v‖`.
* `ContDiff.norm_iteratedFDeriv_fderiv_apply_le_of_forall_le`: a bound on the derivatives of `f`
  up to order `k + 1` bounds those of `y ↦ Df(y) v` up to order `k`.
* `ContDiff.exists_bound_iteratedFDeriv_fderiv_apply`: the same with a separate bound for each
  order.
* `ContDiff.norm_iteratedFDeriv_clm_fderiv_apply_le`,
  `ContDiff.norm_iteratedFDeriv_clm_fderiv_comp_apply_le`: bounds on the derivatives of
  `y ↦ A (Df(y) v)` and, by Faà di Bruno's formula, of `x ↦ A (Df(φ x) v)`, from bounds on the
  derivatives of positive order of `f` and `φ`.
* `ContDiff.ofReal_fderiv_apply`, `ContDiff.norm_iteratedFDeriv_ofReal_fderiv_apply_le`: the
  directional derivative `y ↦ DΦ(y) v` of a real function `Φ`, viewed as a complex function, is
  smooth, with derivatives bounded by those of `Φ`.
* `ContDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc`: the pointwise form
  `Dⁱ (y ↦ Df(y) v) (x) m = D^{i+1} f (x) (m, v)`, with `v` in the last slot.
* `ContDiffWithinAt.iteratedFDerivWithin_fderivWithin_apply_eq_iteratedFDerivWithin_snoc`: the same
  for derivatives within a set with unique derivatives.
* `ContDiff.holderWith_iteratedFDeriv_fderiv_apply`: if `D^{k+1} f` is `r`-Hölder with constant
  `H`, then `D^k (y ↦ Df(y) v)` is `r`-Hölder with constant `H ‖v‖`.
* `TauCeti.tsupport_sub_sub_add_fderiv_subset`: the support of the first-order Taylor remainder.
* `HasCompactSupport.exists_norm_iteratedFDeriv_sub_sub_add_fderiv_le`: the uniform estimate on
  the derivatives of the first-order Taylor remainder.
* `HasCompactSupport.exists_norm_iteratedFDeriv_prod_right_sub_sub_le`: the same estimate for the
  Taylor remainder in a parameter.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Iterated derivatives commute with a directional derivative.** For a map which is
`C^{minSmoothness 𝕜 (i + 1)}` (so `C^{i+1}` over `ℝ` or `ℂ`), the `i`-th iterated derivative of
`y ↦ Df(y) v` is the derivative of `Dⁱ f` in the direction `v`. -/
theorem ContDiff.iteratedFDeriv_fderiv_apply {n : WithTop ℕ∞} {f : E → F} (hf : ContDiff 𝕜 n f)
    {i : ℕ} (hi : minSmoothness 𝕜 (i + 1) ≤ n) (v x : E) :
    iteratedFDeriv 𝕜 i (fun y ↦ fderiv 𝕜 f y v) x = fderiv 𝕜 (iteratedFDeriv 𝕜 i f) x v := by
  induction i generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ i ih =>
    have hi' : minSmoothness 𝕜 (i + 1) ≤ n :=
      (minSmoothness_monotone (by norm_cast; omega)).trans hi
    -- The `i`-th derivative of `f` is `C^{minSmoothness 𝕜 2}`, hence has symmetric second
    -- derivatives and a differentiable first derivative.
    have hg : ContDiff 𝕜 (minSmoothness 𝕜 2) (iteratedFDeriv 𝕜 i f) := by
      refine hf.iteratedFDeriv_right ?_
      rw [← minSmoothness_add]
      exact le_of_eq_of_le (by push_cast; ring_nf) hi
    have hD : DifferentiableAt 𝕜 (fderiv 𝕜 (iteratedFDeriv 𝕜 i f)) x :=
      ((hg.fderiv_right (m := 1) (le_minSmoothness.trans' (by norm_num))).differentiable
        one_ne_zero) x
    have hfun : iteratedFDeriv 𝕜 i (fun y ↦ fderiv 𝕜 f y v) =
        fun y ↦ fderiv 𝕜 (iteratedFDeriv 𝕜 i f) y v :=
      funext (ih hi')
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      hfun]
    -- The isometry must be given explicitly: its normed-group instances are found through a
    -- different path from the one `LinearIsometryEquiv.comp_fderiv` unifies with.
    have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := 𝕜)
      (iso := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i + 1) => E) F).symm)
      (f := fderiv 𝕜 (iteratedFDeriv 𝕜 i f)) (x := x)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    ext w : 1
    rw [TauCeti.fderiv_clm_apply_const_apply hD]
    exact (hg.contDiffAt (x := x)).isSymmSndFDerivAt le_rfl w v

/-- The `i`-th iterated derivative of a directional derivative `y ↦ Df(y) v` is bounded by the
`(i + 1)`-th iterated derivative of `f`: `‖Dⁱ (y ↦ Df(y) v) (x)‖ ≤ ‖D^{i+1} f (x)‖ ‖v‖`. -/
theorem ContDiff.norm_iteratedFDeriv_fderiv_apply_le {n : WithTop ℕ∞} {f : E → F}
    (hf : ContDiff 𝕜 n f) {i : ℕ} (hi : minSmoothness 𝕜 (i + 1) ≤ n) (v x : E) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ fderiv 𝕜 f y v) x‖ ≤ ‖iteratedFDeriv 𝕜 (i + 1) f x‖ * ‖v‖ :=
  ((hf.of_le (le_minSmoothness.trans hi)).contDiffOn.norm_iteratedFDeriv_fderiv_apply_le
    isOpen_univ v le_rfl (Set.mem_univ x)).trans_eq (mul_comm _ _)

/-- A uniform bound `C` on the iterated derivatives of `f` up to order `k + 1` bounds those of a
directional derivative `y ↦ Df(y) v` up to order `k` by `C ‖v‖`. -/
theorem ContDiff.norm_iteratedFDeriv_fderiv_apply_le_of_forall_le {n : WithTop ℕ∞} {f : E → F}
    (hf : ContDiff 𝕜 n f) {k : ℕ} (hk : minSmoothness 𝕜 (k + 1) ≤ n) {C : ℝ}
    (hC : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) (v : E) :
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv 𝕜 i (fun y ↦ fderiv 𝕜 f y v) x‖ ≤ C * ‖v‖ := fun i hi x ↦
  (hf.norm_iteratedFDeriv_fderiv_apply_le ((minSmoothness_monotone (by gcongr)).trans hk) v x).trans
    (mul_le_mul_of_nonneg_right (hC (i + 1) (by omega) x) (norm_nonneg v))

/-- Bounds on the iterated derivatives of `f` up to order `k + 1`, one for each order, give bounds
on those of a directional derivative `y ↦ Df(y) v` up to order `k`. -/
theorem ContDiff.exists_bound_iteratedFDeriv_fderiv_apply {n : WithTop ℕ∞} {f : E → F}
    (hf : ContDiff 𝕜 n f) {k : ℕ} (hk : minSmoothness 𝕜 (k + 1) ≤ n)
    (hbd : ∀ i ≤ k + 1, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) (v : E) :
    ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 i (fun y ↦ fderiv 𝕜 f y v) x‖ ≤ C := by
  intro i hi
  obtain ⟨C, hC⟩ := hbd (i + 1) (by omega)
  exact ⟨C * ‖v‖, fun x ↦ (hf.norm_iteratedFDeriv_fderiv_apply_le
    ((minSmoothness_monotone (by gcongr)).trans hk) v x).trans (by gcongr; exact hC x)⟩

/-- A uniform bound `L` on the iterated derivatives of `f` of orders `1` to `k + 1` bounds those of
`y ↦ A (Df(y) v)` up to order `k` by `‖A‖ L ‖v‖`, for a continuous linear map `A`. -/
theorem ContDiff.norm_iteratedFDeriv_clm_fderiv_apply_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {n : WithTop ℕ∞} {f : E → F} (hf : ContDiff 𝕜 n f) {k : ℕ}
    (hk : minSmoothness 𝕜 (k + 1) ≤ n) (A : F →L[𝕜] G) {L : ℝ}
    (hL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ L) (v : E) :
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv 𝕜 i (fun y ↦ A (fderiv 𝕜 f y v)) x‖ ≤ ‖A‖ * (L * ‖v‖) := by
  intro i hi x
  have hd : ContDiff 𝕜 k (fun y ↦ fderiv 𝕜 f y v) :=
    (hf.fderiv_right (le_minSmoothness.trans hk)).clm_apply contDiff_const
  refine (A.norm_iteratedFDeriv_comp_left hd.contDiffAt (mod_cast hi)).trans ?_
  gcongr
  exact (hf.norm_iteratedFDeriv_fderiv_apply_le ((minSmoothness_monotone (by gcongr)).trans hk)
    v x).trans (mul_le_mul_of_nonneg_right (hL (i + 1) (by omega) (by omega) x) (norm_nonneg v))

/-- **Faà di Bruno's bound for a directional derivative along a map.** Uniform bounds `K` on the
iterated derivatives of `φ` of orders `1` to `k` and `L` on those of `f` of orders `1` to `k + 1`
bound those of `x ↦ A (Df(φ x) v)` up to order `k` by `k! ‖A‖ L ‖v‖ max(1, K)ᵏ`, for a continuous
linear map `A`. -/
theorem ContDiff.norm_iteratedFDeriv_clm_fderiv_comp_apply_le {D G : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : WithTop ℕ∞} {f : E → F} {φ : D → E} (hf : ContDiff 𝕜 n f) (hφ : ContDiff 𝕜 n φ) {k : ℕ}
    (hk : minSmoothness 𝕜 (k + 1) ≤ n) (A : F →L[𝕜] G) {K L : ℝ}
    (hφK : ∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv 𝕜 i φ x‖ ≤ K)
    (hfL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ L) (v : E) :
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv 𝕜 i (fun x ↦ A (fderiv 𝕜 f (φ x) v)) x‖ ≤
      k.factorial * (‖A‖ * (L * ‖v‖)) * max 1 K ^ k := by
  intro i hi x
  have hk' : (k + 1 : WithTop ℕ∞) ≤ n := le_minSmoothness.trans hk
  have hg : ContDiff 𝕜 k (fun y ↦ A (fderiv 𝕜 f y v)) :=
    A.contDiff.comp ((hf.fderiv_right hk').clm_apply contDiff_const)
  refine (norm_iteratedFDeriv_comp_le (g := fun y ↦ A (fderiv 𝕜 f y v)) hg
    (hφ.of_le (le_trans (by norm_cast; omega) hk')) (mod_cast hi) x
    (fun j hj ↦ hf.norm_iteratedFDeriv_clm_fderiv_apply_le hk A hfL v j (hj.trans hi) (φ x))
    (fun j hj₁ hj₂ ↦ ((hφK j hj₁ (hj₂.trans hi) x).trans (le_max_right 1 K)).trans
      (le_self_pow₀ (le_max_left 1 K) (by omega)))).trans ?_
  have hC : 0 ≤ ‖A‖ * (L * ‖v‖) :=
    (norm_nonneg _).trans (hf.norm_iteratedFDeriv_clm_fderiv_apply_le hk A hfL v 0 (by omega) (φ x))
  gcongr
  exact le_max_left 1 K

section OfReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : WithTop ℕ∞} {Φ : E → ℝ}

/-- The directional derivative `y ↦ DΦ(y) v` of a `C^n` real function `Φ`, viewed as a complex
function, is `C^m` for `m + 1 ≤ n`. -/
theorem ContDiff.ofReal_fderiv_apply (hΦ : ContDiff ℝ n Φ) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m fun y ↦ ((fderiv ℝ Φ y v : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp ((hΦ.fderiv_right hmn).clm_apply contDiff_const)

/-- The derivatives of the directional derivative `y ↦ DΦ(y) v` of a real function `Φ`, viewed as
a complex function, are bounded by those of `Φ`: `‖Dⁱ (y ↦ DΦ(y) v) (x)‖ ≤ ‖D^{i+1} Φ (x)‖ ‖v‖`. -/
theorem ContDiff.norm_iteratedFDeriv_ofReal_fderiv_apply_le (hΦ : ContDiff ℝ n Φ) {i : ℕ}
    (hi : i + 1 ≤ n) (v x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ ((fderiv ℝ Φ y v : ℝ) : ℂ)) x‖ ≤
      ‖iteratedFDeriv ℝ (i + 1) Φ x‖ * ‖v‖ := by
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (i := i)
    ((hΦ.fderiv_right hi).clm_apply (contDiff_const (c := v))).contDiffAt (x := x) le_rfl
  rw [show (Complex.ofRealLI : ℝ →ₗᵢ[ℝ] ℂ) ∘ (fun y ↦ fderiv ℝ Φ y v) =
      fun y ↦ ((fderiv ℝ Φ y v : ℝ) : ℂ) from funext fun _ ↦ Complex.ofRealLI_apply _] at h
  rw [h]
  exact hΦ.norm_iteratedFDeriv_fderiv_apply_le (by rwa [minSmoothness_of_isRCLikeNormedField]) v x

end OfReal

/-- At a point where a bilinear-map family is `C^{k+1}`, evaluating its directional derivative
on fixed vectors costs the product of the three vector norms. -/
theorem ContDiffAt.norm_iteratedFDeriv_fderiv_apply_apply_apply_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {f : E → X →L[𝕜] Y →L[𝕜] F} {x : E} {k : ℕ}
    (hf : ContDiffAt 𝕜 (k + 1) f x) (u : E) (v : X) (w : Y) :
    ‖iteratedFDeriv 𝕜 k (fun y ↦ fderiv 𝕜 f y u v w) x‖ ≤
      ‖iteratedFDeriv 𝕜 (k + 1) f x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hD := hf.fderiv_right_succ
  have h₁ := norm_iteratedFDeriv_clm_apply_const (c := u) hD (n := k) le_rfl
  have hDu := hD.clm_apply (contDiffAt_const (c := u))
  have h₂ := norm_iteratedFDeriv_clm_apply_const (c := v) hDu (n := k) le_rfl
  have h₃ := norm_iteratedFDeriv_clm_apply_const (c := w)
    (hDu.clm_apply (contDiffAt_const (c := v))) (n := k) le_rfl
  rw [norm_iteratedFDeriv_fderiv] at h₁
  calc
    _ ≤ ‖w‖ * (‖v‖ * (‖u‖ * ‖iteratedFDeriv 𝕜 (k + 1) f x‖)) :=
      h₃.trans (mul_le_mul_of_nonneg_left (h₂.trans
        (mul_le_mul_of_nonneg_left h₁ (norm_nonneg v))) (norm_nonneg w))
    _ = _ := by ring

/-- **The innermost derivative of an iterated derivative, within a set.** If `f` is `C^{k+1}` at
`x` within a set `s` with unique derivatives, `x ∈ s`, the `k`-th iterated derivative within `s` of
the directional derivative `y ↦ Df(y) v` at `x` is the `(k + 1)`-th iterated derivative of `f`
within `s` at `x` with `v` in the last slot. -/
theorem ContDiffWithinAt.iteratedFDerivWithin_fderivWithin_apply_eq_iteratedFDerivWithin_snoc
    {f : E → F} {s : Set E} {x : E} {k : ℕ} (hf : ContDiffWithinAt 𝕜 (k + 1) f s x)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) (v : E) (m : Fin k → E) :
    iteratedFDerivWithin 𝕜 k (fun y ↦ fderivWithin 𝕜 f s y v) s x m =
      iteratedFDerivWithin 𝕜 (k + 1) f s x (Fin.snoc m v) := by
  have hv : (fun y ↦ fderivWithin 𝕜 f s y v) =
      ContinuousLinearMap.apply 𝕜 F v ∘ fderivWithin 𝕜 f s := by
    ext
    simp
  rw [iteratedFDerivWithin_succ_apply_right hs hx, Fin.init_snoc, Fin.snoc_last, hv,
    (ContinuousLinearMap.apply 𝕜 F v).iteratedFDerivWithin_comp_left
      (hf.fderivWithin_right hs le_rfl hx) hs hx le_rfl]
  simp

/-- **The innermost derivative of an iterated derivative.** If `f` is `C^{k+1}` at `x`, the `k`-th
iterated derivative of the directional derivative `y ↦ Df(y) v` at `x` is the `(k + 1)`-th
iterated derivative of `f` at `x` with `v` in the last slot. Unlike
`ContDiff.iteratedFDeriv_fderiv_apply`, this needs smoothness only at `x` and no symmetry of
derivatives. -/
theorem ContDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc {f : E → F} {x : E}
    {k : ℕ} (hf : ContDiffAt 𝕜 (k + 1) f x) (v : E) (m : Fin k → E) :
    iteratedFDeriv 𝕜 k (fun y ↦ fderiv 𝕜 f y v) x m =
      iteratedFDeriv 𝕜 (k + 1) f x (Fin.snoc m v) := by
  simpa only [fderivWithin_univ, iteratedFDerivWithin_univ] using
    hf.contDiffWithinAt.iteratedFDerivWithin_fderivWithin_apply_eq_iteratedFDerivWithin_snoc
      uniqueDiffOn_univ (Set.mem_univ x) v m

open scoped NNReal in
/-- **Hölder continuity passes to a directional derivative.** If `f` is `C^{k+1}` and its
`(k + 1)`-th iterated derivative is `r`-Hölder with constant `H`, then the `k`-th iterated
derivative of `y ↦ Df(y) v` is `r`-Hölder with constant `H ‖v‖₊`. -/
theorem ContDiff.holderWith_iteratedFDeriv_fderiv_apply {f : E → F} {k : ℕ}
    (hf : ContDiff 𝕜 (k + 1) f) {H r : ℝ≥0} (hH : HolderWith H r (iteratedFDeriv 𝕜 (k + 1) f))
    (v : E) : HolderWith (H * ‖v‖₊) r (iteratedFDeriv 𝕜 k fun y ↦ fderiv 𝕜 f y v) := by
  set D := iteratedFDeriv 𝕜 (k + 1) f
  set Dv := iteratedFDeriv 𝕜 k fun y ↦ fderiv 𝕜 f y v
  -- The `k`-th derivative of `y ↦ Df(y) v` is `D^{k+1} f` with `v` in the last slot.
  have hD (z : E) (m : Fin k → E) : Dv z m = D z (Fin.snoc m v) :=
    hf.contDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc v m
  have hdist (x y : E) : dist (Dv x) (Dv y) ≤ (H * ‖v‖₊ : ℝ≥0) * dist x y ^ (r : ℝ) := by
    have hop : ‖Dv x - Dv y‖ ≤ ‖D x - D y‖ * ‖v‖ :=
      ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ by
        rw [sub_apply, hD, hD, ← sub_apply]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
    rw [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_right_comm]
    refine hop.trans ?_
    gcongr
    simpa [dist_eq_norm] using hH.dist_le x y
  exact holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ hdist x y)

namespace TauCeti

/-- The first-order Taylor remainder `z ↦ f (z - h) - f z + Df(z) h` is supported in every closed
`δ`-thickening of the support of `f` with `‖h‖ ≤ δ`. -/
theorem tsupport_sub_sub_add_fderiv_subset (f : E → F) {h : E} {δ : ℝ} (hh : ‖h‖ ≤ δ) :
    (tsupport fun z ↦ f (z - h) - f z + fderiv 𝕜 f z h) ⊆ Metric.cthickening δ (tsupport f) := by
  refine closure_minimal (Function.support_subset_iff'.2 fun z hz ↦ ?_) Metric.isClosed_cthickening
  have hz₀ : z ∉ tsupport f := fun h' ↦ hz (Metric.self_subset_cthickening _ h')
  have hzh : z - h ∉ tsupport f := fun h' ↦ hz (Metric.mem_cthickening_of_dist_le z (z - h) δ _ h'
    (by rwa [dist_eq_norm, sub_sub_cancel]))
  rw [image_eq_zero_of_notMem_tsupport hz₀, image_eq_zero_of_notMem_tsupport hzh,
    Function.notMem_support.1 fun h' ↦ hz₀ (support_fderiv_subset 𝕜 h')]
  simp

end TauCeti

/-- **Uniform first-order Taylor estimate for all derivatives.** If `f` is `C^{i+1}` with compact
support, then the `i`-th derivative of the first-order Taylor remainder
`z ↦ f (z - h) - f z + Df(z) h` is `o(‖h‖)` as `h → 0`, uniformly on the whole space. -/
theorem HasCompactSupport.exists_norm_iteratedFDeriv_sub_sub_add_fderiv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : E → F} (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ n f) {i : ℕ} (hi : i + 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ∀ y,
      ‖iteratedFDeriv ℝ i (fun z ↦ f (z - h) - f z + fderiv ℝ f z h) y‖ ≤ ε * ‖h‖ := by
  set g := iteratedFDeriv ℝ i f
  have hg : ContDiff ℝ 1 g := hf.iteratedFDeriv_right (by rwa [add_comm])
  have hgu : UniformContinuous (fderiv ℝ g) :=
    ((hfc.iteratedFDeriv (𝕜 := ℝ) i).fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous
      (hg.continuous_fderiv one_ne_zero)
  obtain ⟨δ, hδ, hδε⟩ :=
    (Metric.uniformContinuous_iff (X := E) (Y := E →L[ℝ] E [×i]→L[ℝ] F)).1 hgu ε hε
  refine ⟨δ, hδ, fun h hh y => ?_⟩
  have hin : (i : WithTop ℕ∞) ≤ n := le_trans (by norm_cast; omega) hi
  have hsub : ContDiff ℝ n fun z ↦ f (z - h) := hf.comp (contDiff_id.sub contDiff_const)
  have hder : ContDiff ℝ i fun z ↦ fderiv ℝ f z h :=
    (hf.fderiv_right hi).clm_apply contDiff_const
  rw [fun_iteratedFDeriv_add_apply (((hsub.sub hf).of_le hin).contDiffAt) hder.contDiffAt,
    fun_iteratedFDeriv_sub_apply ((hsub.of_le hin).contDiffAt) ((hf.of_le hin).contDiffAt),
    iteratedFDeriv_comp_sub, hf.iteratedFDeriv_fderiv_apply (by simpa using hi)]
  have hmv := (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le' (f := g)
    (φ := fderiv ℝ g y) (C := ε) (fun z _ ↦ hg.differentiable one_ne_zero z)
    (fun z hz ↦ by
      rw [← dist_eq_norm]
      exact (hδε (Metric.mem_ball.1 hz)).le)
    (Metric.mem_ball_self hδ)
    (by rwa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg])
  simpa only [sub_sub_cancel_left, map_neg, sub_neg_eq_add, norm_neg] using hmv

/-- **Uniform first-order Taylor estimate in a parameter.** If `g : P × E → F` is `C^{i+1}` with
compact support, then the `i`-th derivative in the second variable of the first-order Taylor
remainder `x ↦ g (p + h, x) - g (p, x) - Dg(p, x) (h, 0)` in the first variable is `o(‖h‖)` as
`h → 0`, uniformly on the whole space. -/
theorem HasCompactSupport.exists_norm_iteratedFDeriv_prod_right_sub_sub_le
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {g : P × E → F} (hgc : HasCompactSupport g) (hg : ContDiff ℝ n g) {i : ℕ} (hi : i + 1 ≤ n)
    (p : P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : P, ‖h‖ < δ → ∀ y,
      ‖iteratedFDeriv ℝ i (fun x ↦ g (p + h, x) - g (p, x) - fderiv ℝ g (p, x) (h, 0)) y‖ ≤
        ε * ‖h‖ := by
  obtain ⟨δ, hδ, hrem⟩ := hgc.exists_norm_iteratedFDeriv_sub_sub_add_fderiv_le hg hi hε
  refine ⟨δ, hδ, fun h hh y ↦ ?_⟩
  have hw : ‖((-h, 0) : P × E)‖ = ‖h‖ := by simp
  -- The remainder in `p` is the slice at `p` of the Taylor remainder of `g` on the product with
  -- displacement `(-h, 0)`, whose derivatives in the second variable are its total derivatives
  -- restricted to the second factor.
  set R := fun q : P × E ↦ g (q - (-h, 0)) - g q + fderiv ℝ g q (-h, 0)
  have hin : (i : WithTop ℕ∞) ≤ n := le_trans (by norm_cast; omega) hi
  have hR : ContDiff ℝ i R :=
    (((hg.comp (contDiff_id.sub contDiff_const)).sub hg).of_le hin).add
      ((hg.fderiv_right hi).clm_apply contDiff_const)
  have hslice : (fun x ↦ g (p + h, x) - g (p, x) - fderiv ℝ g (p, x) (h, 0)) =
      fun x ↦ R (p, x) := by
    funext x
    have hn : ((-h, 0) : P × E) = -(h, 0) := by simp
    simp only [R, hn, sub_neg_eq_add, Prod.mk_add_mk, add_zero, map_neg, ← sub_eq_add_neg]
  rw [hslice, hR.contDiffAt.iteratedFDeriv_prod_right i le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _ : Fin i, ‖ContinuousLinearMap.inr ℝ P E‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)
  calc _ ≤ ‖iteratedFDeriv ℝ i R (p, y)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ ε * ‖h‖ := by rw [mul_one, ← hw]; exact hrem _ (hw ▸ hh) _

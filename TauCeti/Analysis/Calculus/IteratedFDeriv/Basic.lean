/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Topology.MetricSpace.Holder

/-!
# Iterated derivatives of iterated derivatives and basic properties

The `i`-th iterated derivative of the `m`-th iterated derivative of a function has the same norm
and difference norms as its `(i + m)`-th iterated derivative
(`TauCeti.norm_iteratedFDeriv_iteratedFDeriv_sub`, `TauCeti.norm_iteratedFDeriv_iteratedFDeriv`),
extending Mathlib's `norm_iteratedFDeriv_fderiv` and transferring Hölder bounds between the two
forms (`TauCeti.holderOnWith_iteratedFDeriv_iteratedFDeriv_iff`). Currying the first iterated
derivative gives the Fréchet derivative, and uncurrying the latter gives back the former
(`TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one`,
`TauCeti.continuousMultilinearCurryFin1_symm_fderiv`,
`TauCeti.fderiv_eq_continuousMultilinearCurryFin1_comp`); uncurrying the last variable of the `n`-th
iterated derivative of the Fréchet derivative gives the `(n + 1)`-st iterated derivative
(`TauCeti.iteratedFDeriv_succ_eq_comp_right'`); currying the second iterated derivative gives
`fderiv 𝕜 (fderiv 𝕜 f)`, and uncurrying the latter gives back the former
(`TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two`,
`TauCeti.continuousMultilinearCurryFin2_symm_fderiv_fderiv`, `TauCeti.norm_fderiv_fderiv`,
`TauCeti.norm_fderiv_fderiv_sub`,
`TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two`); and the third iterated derivative
evaluates to the three-times curried Fréchet derivative (`TauCeti.iteratedFDeriv_three_apply`).
Where the field `D^m f` is differentiable at `x`, its derivative at `x` is `D^(m + 1) f x` with its
first variable separated (`DifferentiableAt.hasFDerivAt_iteratedFDeriv`), and the derivative at `x`
of its evaluation on fixed directions is an evaluation of `D^(m + 1) f x`
(`TauCeti.fderiv_iteratedFDeriv_apply`). For `f` of class `C^n` and `m ≤ n`, the evaluation of
`D^m f` on fixed directions is continuous (`ContDiff.continuous_iteratedFDeriv_apply`); for `f` of
compact support, it has compact support (`HasCompactSupport.iteratedFDeriv_apply`).

The file also collects elementary algebraic and special-function properties of `iteratedFDeriv`:
invariance of distances under adding a constant (`TauCeti.dist_iteratedFDeriv_add_const`),
scalar multiples without differentiability assumptions
(`TauCeti.iteratedFDeriv_fun_const_smul_apply`), norms under negation
(`TauCeti.norm_iteratedFDeriv_fun_neg`), vanishing and norm bounds for functions with discrete
range (`IsDiscrete.iteratedFDeriv_eq_zero`, `IsDiscrete.norm_iteratedFDeriv_le`) and constants
(`TauCeti.norm_iteratedFDeriv_const_le`), derivative bounds for the identity and right
translations (`TauCeti.norm_iteratedFDeriv_id_le_one`, `TauCeti.norm_iteratedFDeriv_addRight_le`),
and constancy of the positive-order derivatives of a continuous linear map
(`ContinuousLinearMap.iteratedFDeriv_succ_eq`). Adding a continuous linear map `L` to a function
that is differentiable near a point adds the positive-order derivatives of `L` there, and so
preserves the Hölder bounds of those derivatives
(`ContinuousLinearMap.iteratedFDeriv_succ_add_apply`,
`ContinuousLinearMap.holderOnWith_iteratedFDeriv_succ_add_left_iff`).

Further sections record common bounds for finitely many derivative orders
(`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_exists`,
`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_one_le`,
`TauCeti.nonneg_and_norm_le_of_norm_iteratedFDeriv_le`,
`TauCeti.norm_iteratedFDeriv_le_max_of_norm_le`), the chain rule and asymptotic `O`-bounds
(`TauCeti.fderiv_iteratedFDeriv_comp`, `TauCeti.norm_iteratedFDeriv_iteratedFDeriv_zero_comp`,
`TauCeti.isBigO_iteratedFDeriv_zero_iff`, `ContDiffAt.isBigO_iteratedFDeriv_one`,
`Filter.Eventually.isBigO_iteratedFDeriv_succ_iff_of_eventuallyEq`,
`Filter.Eventually.isBigO_iteratedFDeriv_succ_rpow_of_eventuallyEq`), and locality results for
Hölder bounds, unit cutoffs, support, local affine equivalences, and restricted domains
(`HolderOnWith.iteratedFDeriv_congr`, `Filter.EventuallyEq.iteratedFDeriv_mul_eq`,
`HolderOnWith.iteratedFDeriv_of_mul_of_subset_interior`,
`ContinuousAt.iteratedFDeriv_eq_zero_of_eventually_of_notMem_closure`,
`ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually`,
`TauCeti.iteratedFDerivWithin_inter_congr_set_of_mem_nhdsWithin`).
-/

public section

open scoped NNReal Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-! ### Currying and iterated derivatives -/

/-- Currying the first iterated derivative gives the Fréchet derivative. -/
@[simp]
theorem continuousMultilinearCurryFin1_iteratedFDeriv_one (f : E → F) (x : E) :
    continuousMultilinearCurryFin1 𝕜 E F (iteratedFDeriv 𝕜 1 f x) = fderiv 𝕜 f x := by
  ext v
  simp [iteratedFDeriv_one_apply]

/-- Uncurrying the Fréchet derivative gives the first iterated derivative. -/
@[simp]
theorem continuousMultilinearCurryFin1_symm_fderiv (f : E → F) (x : E) :
    (continuousMultilinearCurryFin1 𝕜 E F).symm (fderiv 𝕜 f x) = iteratedFDeriv 𝕜 1 f x := by
  rw [LinearIsometryEquiv.symm_apply_eq, continuousMultilinearCurryFin1_iteratedFDeriv_one]

/-- The Fréchet derivative is the first iterated derivative, curried, including at points where
these derivatives are junk-valued. -/
theorem fderiv_eq_continuousMultilinearCurryFin1_comp (f : E → F) :
    fderiv 𝕜 f = continuousMultilinearCurryFin1 𝕜 E F ∘ iteratedFDeriv 𝕜 1 f :=
  funext fun x ↦ (continuousMultilinearCurryFin1_iteratedFDeriv_one f x).symm

/-- The `(n + 1)`-st iterated derivative of `f` is the `n`-th iterated derivative of `Df` with its
last variable joined to the others: the function-level form of Mathlib's pointwise
`iteratedFDeriv_succ_eq_comp_right`, including at points where these derivatives are
junk-valued. -/
theorem iteratedFDeriv_succ_eq_comp_right' (f : E → F) {n : ℕ} :
    iteratedFDeriv 𝕜 (n + 1) f = (continuousMultilinearCurryRightEquiv' 𝕜 n E F).symm ∘
      iteratedFDeriv 𝕜 n (fderiv 𝕜 f) :=
  funext fun _ ↦ iteratedFDeriv_succ_eq_comp_right

/-- Currying the second iterated derivative gives the Fréchet derivative of the first
Fréchet derivative, including at points where these derivatives are junk-valued. -/
@[simp]
theorem continuousMultilinearCurryFin2_iteratedFDeriv_two (f : E → F) (x : E) :
    continuousMultilinearCurryFin2 𝕜 E F (iteratedFDeriv 𝕜 2 f x) =
      fderiv 𝕜 (fderiv 𝕜 f) x := by
  ext v w
  simp only [continuousMultilinearCurryFin2_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Uncurrying the Fréchet derivative of the first Fréchet derivative gives the second iterated
derivative, including at points where these derivatives are junk-valued. -/
@[simp]
theorem continuousMultilinearCurryFin2_symm_fderiv_fderiv (f : E → F) (x : E) :
    (continuousMultilinearCurryFin2 𝕜 E F).symm (fderiv 𝕜 (fderiv 𝕜 f) x) =
      iteratedFDeriv 𝕜 2 f x := by
  rw [LinearIsometryEquiv.symm_apply_eq, continuousMultilinearCurryFin2_iteratedFDeriv_two]

/-- Evaluating the third iterated derivative on three directions gives the three-times curried
Fréchet derivative, including at points where these derivatives are junk-valued. -/
theorem iteratedFDeriv_three_apply (f : E → F) (x : E) (m : Fin 3 → E) :
    iteratedFDeriv 𝕜 3 f x m = fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) x (m 0) (m 1) (m 2) := by
  simp [iteratedFDeriv_succ_apply_right, Fin.init]

/-- The curried second derivative and the multilinear second derivative have exactly the same
norm, without differentiability assumptions. -/
theorem norm_fderiv_fderiv (f : E → F) (x : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ = ‖iteratedFDeriv 𝕜 2 f x‖ := by
  rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]

/-- Differences of curried second derivatives and multilinear second derivatives have
exactly the same norm, without differentiability assumptions. -/
theorem norm_fderiv_fderiv_sub (f g : E → F) (x y : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 f) x - fderiv 𝕜 (fderiv 𝕜 g) y‖ =
      ‖iteratedFDeriv 𝕜 2 f x - iteratedFDeriv 𝕜 2 g y‖ := by
  rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
    ← continuousMultilinearCurryFin2_iteratedFDeriv_two g y, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map]

/-- The curried second Fréchet derivative is `r`-Hölder with constant `C` on a set exactly when
the second iterated derivative is, without differentiability assumptions. -/
theorem holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two {C r : ℝ≥0} {s : Set E} (f : E → F) :
    HolderOnWith C r (fderiv 𝕜 (fderiv 𝕜 f)) s ↔ HolderOnWith C r (iteratedFDeriv 𝕜 2 f) s := by
  simp only [HolderOnWith, ← continuousMultilinearCurryFin2_iteratedFDeriv_two,
    LinearIsometryEquiv.edist_map]

/-- Postcomposition with a linear isometric equivalence preserves the norm of differences of
iterated derivatives, without differentiability assumptions. Mathlib's
`LinearIsometryEquiv.norm_iteratedFDeriv_comp_left` is the case of a single derivative, and the
proof follows that of `LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left`. -/
theorem _root_.LinearIsometryEquiv.norm_iteratedFDeriv_comp_left_sub {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (e : F ≃ₗᵢ[𝕜] G) (f g : E → F) (i : ℕ) (x y : E) :
    ‖iteratedFDeriv 𝕜 i (e ∘ f) x - iteratedFDeriv 𝕜 i (e ∘ g) y‖ =
      ‖iteratedFDeriv 𝕜 i f x - iteratedFDeriv 𝕜 i g y‖ := by
  have h (u : E → F) (z : E) : iteratedFDeriv 𝕜 i (e ∘ u) z =
      ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin i ↦ E) F G
        e.toLinearIsometry.toContinuousLinearMap (iteratedFDeriv 𝕜 i u z) :=
    e.toContinuousLinearEquiv.iteratedFDeriv_comp_left
  rw [h, h, ← map_sub]
  exact e.toLinearIsometry.norm_compContinuousMultilinearMap _

/-- Differences of the `i`-th iterated derivatives of the `m`-th iterated derivatives of `f` and
`g` have the same norm as differences of their `(i + m)`-th iterated derivatives, without
differentiability assumptions. -/
theorem norm_iteratedFDeriv_iteratedFDeriv_sub (f g : E → F) (i m : ℕ) (x y : E) :
    ‖iteratedFDeriv 𝕜 i (iteratedFDeriv 𝕜 m f) x -
        iteratedFDeriv 𝕜 i (iteratedFDeriv 𝕜 m g) y‖ =
      ‖iteratedFDeriv 𝕜 (i + m) f x - iteratedFDeriv 𝕜 (i + m) g y‖ := by
  induction m generalizing i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left_sub, Nat.add_zero]
  | succ m ih =>
    have hL (u : E → F) : iteratedFDeriv 𝕜 (m + 1) u =
        (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F).symm ∘
          fderiv 𝕜 (iteratedFDeriv 𝕜 m u) :=
      iteratedFDeriv_succ_eq_comp_left
    have hR (u : E → F) (z : E) :
        iteratedFDeriv 𝕜 (i + 1) (iteratedFDeriv 𝕜 m u) z =
          (continuousMultilinearCurryRightEquiv' 𝕜 i E (E [×m]→L[𝕜] F)).symm
            (iteratedFDeriv 𝕜 i (fderiv 𝕜 (iteratedFDeriv 𝕜 m u)) z) :=
      iteratedFDeriv_succ_eq_comp_right
    have he := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left_sub (𝕜 := 𝕜) (E := E)
      (F := E →L[𝕜] E [×m]→L[𝕜] F) (G := E [×m + 1]→L[𝕜] F)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F).symm
      (fderiv 𝕜 (iteratedFDeriv 𝕜 m f)) (fderiv 𝕜 (iteratedFDeriv 𝕜 m g)) i x y
    calc
      _ = ‖iteratedFDeriv 𝕜 i (fderiv 𝕜 (iteratedFDeriv 𝕜 m f)) x -
            iteratedFDeriv 𝕜 i (fderiv 𝕜 (iteratedFDeriv 𝕜 m g)) y‖ := by
        rw [hL f, hL g, he]
      _ = ‖iteratedFDeriv 𝕜 (i + 1) (iteratedFDeriv 𝕜 m f) x -
            iteratedFDeriv 𝕜 (i + 1) (iteratedFDeriv 𝕜 m g) y‖ := by
        rw [← (continuousMultilinearCurryRightEquiv' 𝕜 i E (E [×m]→L[𝕜] F)).symm.norm_map,
          LinearIsometryEquiv.map_sub, ← hR f x, ← hR g y]
      _ = _ := by
        rw [ih (i + 1), show i + 1 + m = i + (m + 1) by omega]

/-- The `i`-th iterated derivative of the `m`-th iterated derivative of `f` has the same norm as
the `(i + m)`-th iterated derivative of `f`. -/
theorem norm_iteratedFDeriv_iteratedFDeriv (f : E → F) (i m : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 i (iteratedFDeriv 𝕜 m f) x‖ = ‖iteratedFDeriv 𝕜 (i + m) f x‖ := by
  simpa only [iteratedFDeriv_zero, Pi.zero_apply, sub_zero] using
    norm_iteratedFDeriv_iteratedFDeriv_sub (𝕜 := 𝕜) f (0 : E → F) i m x x

/-- The `i`-th iterated derivative of the `m`-th iterated derivative of `f` is `r`-Hölder with
constant `C` on a set exactly when the `(i + m)`-th iterated derivative of `f` is. -/
theorem holderOnWith_iteratedFDeriv_iteratedFDeriv_iff {C r : ℝ≥0} {s : Set E} (f : E → F)
    (i m : ℕ) :
    HolderOnWith C r (iteratedFDeriv 𝕜 i (iteratedFDeriv 𝕜 m f)) s ↔
      HolderOnWith C r (iteratedFDeriv 𝕜 (i + m) f) s := by
  simp only [HolderOnWith, edist_dist, dist_eq_norm, norm_iteratedFDeriv_iteratedFDeriv_sub]

/-- Where the `n`-th iterated derivative of `f` is differentiable, the derivative in the direction
`v` of that iterated derivative evaluated on fixed directions `m` is the next iterated derivative
evaluated on `v` followed by `m`. -/
theorem fderiv_iteratedFDeriv_apply {f : E → F} {n : ℕ} {x : E}
    (hf : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 n f) x) (m : Fin n → E) (v : E) :
    fderiv 𝕜 (fun y ↦ iteratedFDeriv 𝕜 n f y m) x v =
      iteratedFDeriv 𝕜 (n + 1) f x (Fin.cons v m) := by
  rw [fderiv_continuousMultilinear_apply_const_apply hf, iteratedFDeriv_succ_apply_left]
  simp

/-- Where the `m`-th iterated derivative of `f` is differentiable, its derivative is the
`(m + 1)`-st iterated derivative, curried on the left. For `f` of class `C^n` at `x` and `m < n`,
the hypothesis is `ContDiffAt.differentiableAt_iteratedFDeriv`. -/
theorem _root_.DifferentiableAt.hasFDerivAt_iteratedFDeriv {f : E → F} {m : ℕ} {x : E}
    (hf : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 m f) x) :
    HasFDerivAt (iteratedFDeriv 𝕜 m f) (iteratedFDeriv 𝕜 (m + 1) f x).curryLeft x := by
  simpa only [fderiv_iteratedFDeriv, Function.comp_apply,
    continuousMultilinearCurryLeftEquiv_eq_curryLeft] using hf.hasFDerivAt

/-- For a `C^n` map `f` and `m ≤ n`, the `m`-th iterated derivative evaluated on fixed directions
`v` is continuous. -/
theorem _root_.ContDiff.continuous_iteratedFDeriv_apply {n : WithTop ℕ∞} {m : ℕ} {f : E → F}
    (hm : m ≤ n) (hf : ContDiff 𝕜 n f) (v : Fin m → E) :
    Continuous fun x ↦ iteratedFDeriv 𝕜 m f x v :=
  (continuous_eval_const v).comp (hf.continuous_iteratedFDeriv hm)

/-- The iterated derivative of a compactly supported function, evaluated on fixed directions `v`,
is compactly supported. -/
protected theorem _root_.HasCompactSupport.iteratedFDeriv_apply {f : E → F}
    (hf : HasCompactSupport f) {n : ℕ} (v : Fin n → E) :
    HasCompactSupport fun x ↦ iteratedFDeriv 𝕜 n f x v :=
  (hf.iteratedFDeriv (𝕜 := 𝕜) n).mono fun x hx h0 ↦ hx (by simp [h0])

/-! ### Algebraic operations and special functions -/

/-- Adding the same constant to two functions leaves the distance between their iterated
derivatives unchanged, at every order and at any pair of points. -/
theorem dist_iteratedFDeriv_add_const (n : ℕ) (f g : E → F) (c : F) (x y : E) :
    dist (iteratedFDeriv 𝕜 n (fun z ↦ f z + c) x) (iteratedFDeriv 𝕜 n (fun z ↦ g z + c) y) =
      dist (iteratedFDeriv 𝕜 n f x) (iteratedFDeriv 𝕜 n g y) := by
  rcases n with _ | n
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map,
      dist_add_right]
  · rw [iteratedFDeriv_add_const (Nat.succ_pos n), iteratedFDeriv_add_const (Nat.succ_pos n)]

/-- Multiplying a function by a scalar multiplies every iterated derivative by that scalar.
Unlike Mathlib's `iteratedFDeriv_const_smul_apply'`, no differentiability is needed. -/
theorem iteratedFDeriv_fun_const_smul_apply (f : E → F) (a : 𝕜) (x : E) (i : ℕ) :
    iteratedFDeriv 𝕜 i (fun y ↦ a • f y) x = a • iteratedFDeriv 𝕜 i f x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h := (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : F ≃L[𝕜] F)
      |>.iteratedFDeriv_comp_left (f := f) (x := x) (i := i)
    ext v
    simpa [Function.comp_def] using congrArg (fun L ↦ L v) h

/-- Negating a function does not change the norms of its iterated derivatives. -/
@[simp]
theorem norm_iteratedFDeriv_fun_neg (f : E → F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ -f y) x‖ = ‖iteratedFDeriv 𝕜 n f x‖ := by
  rw [← Pi.neg_def, iteratedFDeriv_neg_apply, norm_neg]

/-- A function with discrete range has vanishing iterated derivatives of positive order. -/
theorem _root_.IsDiscrete.iteratedFDeriv_eq_zero {g : E → F} (hg : IsDiscrete (Set.range g))
    {n : ℕ} (hn : 1 ≤ n) : iteratedFDeriv 𝕜 n g = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedFDeriv_succ_eq_comp_right', hg.fderiv_eq_zero]
  ext1 x
  simp only [Function.comp_apply, iteratedFDeriv_zero, Pi.zero_apply,
    LinearIsometryEquiv.map_zero]

/-- A function with discrete range has all its iterated derivatives bounded in norm by its norm
at the point. -/
theorem _root_.IsDiscrete.norm_iteratedFDeriv_le {g : E → F} (hg : IsDiscrete (Set.range g))
    (n : ℕ) (x : E) : ‖iteratedFDeriv 𝕜 n g x‖ ≤ ‖g x‖ := by
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]
  · rw [hg.iteratedFDeriv_eq_zero (Nat.succ_pos n), Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- The iterated derivatives of a constant function `c` have norm at most `‖c‖`. -/
theorem norm_iteratedFDeriv_const_le (n : ℕ) (c : F) (x : E) :
    ‖iteratedFDeriv 𝕜 n (fun _ : E ↦ c) x‖ ≤ ‖c‖ :=
  ((Set.finite_singleton c).subset Set.range_const_subset).isDiscrete.norm_iteratedFDeriv_le n x

/-- The iterated derivatives of positive order of the identity have norm at most one. -/
theorem norm_iteratedFDeriv_id_le_one {n : ℕ} (hn : 1 ≤ n) (x : E) :
    ‖iteratedFDeriv 𝕜 n (id : E → E) x‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hD : fderiv 𝕜 (id : E → E) = fun _ ↦ ContinuousLinearMap.id 𝕜 E := funext fun _ ↦ fderiv_id
  rw [← norm_iteratedFDeriv_fderiv, hD]
  rcases n with _ | n
  · simpa using ContinuousLinearMap.norm_id_le
  · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

/-- Right translation `Equiv.addRight a` has iterated derivatives of every positive order of norm
at most one. -/
theorem norm_iteratedFDeriv_addRight_le (a : E) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    ‖iteratedFDeriv 𝕜 n (Equiv.addRight a) x‖ ≤ 1 := by
  rw [Equiv.coe_addRight, iteratedFDeriv_add_const hn]
  exact norm_iteratedFDeriv_id_le_one hn x

/-- The iterated derivatives of positive order of a continuous linear map are constant. -/
theorem _root_.ContinuousLinearMap.iteratedFDeriv_succ_eq (L : E →L[𝕜] F) (n : ℕ) (x y : E) :
    iteratedFDeriv 𝕜 (n + 1) L x = iteratedFDeriv 𝕜 (n + 1) L y := by
  have hL : fderiv 𝕜 L = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    Function.comp_apply, hL]
  rcases n with _ | n
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  · simp only [iteratedFDeriv_succ_const, Pi.zero_apply]

/-- Where `f` is differentiable near `x`, the iterated derivatives of positive order of
`y ↦ L y + f y`, for a continuous linear map `L`, are those of `L` plus those of `f`. -/
theorem _root_.ContinuousLinearMap.iteratedFDeriv_succ_add_apply (L : E →L[𝕜] F) {f : E → F}
    {x : E} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) (n : ℕ) :
    iteratedFDeriv 𝕜 (n + 1) (fun y ↦ L y + f y) x =
      iteratedFDeriv 𝕜 (n + 1) L x + iteratedFDeriv 𝕜 (n + 1) f x := by
  have hD : fderiv 𝕜 (fun y ↦ L y + f y) =ᶠ[𝓝 x] fun y ↦ fderiv 𝕜 f y + L :=
    hf.mono fun y hy ↦ by rw [fderiv_fun_add L.differentiableAt hy, L.fderiv, add_comm]
  have hL : fderiv 𝕜 L = fun _ ↦ L := funext fun _ ↦ L.fderiv
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    (hD.iteratedFDeriv 𝕜 n).eq_of_nhds, hL]
  rcases n with _ | n
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, map_add, add_comm]
  · rw [iteratedFDeriv_add_const (Nat.succ_pos n), iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, LinearIsometryEquiv.map_zero, zero_add]

/-- Adding a continuous linear map `L` to a function `f` that is differentiable near every point
of `s` does not change the Hölder constants on `s` of its derivatives of positive order. -/
theorem _root_.ContinuousLinearMap.holderOnWith_iteratedFDeriv_succ_add_left_iff {n : ℕ}
    (L : E →L[𝕜] F) {f : E → F} {C r : ℝ≥0} {s : Set E}
    (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) :
    HolderOnWith C r (iteratedFDeriv 𝕜 (n + 1) (fun y ↦ L y + f y)) s ↔
      HolderOnWith C r (iteratedFDeriv 𝕜 (n + 1) f) s := by
  unfold HolderOnWith
  refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  rw [L.iteratedFDeriv_succ_add_apply (hf x hx), L.iteratedFDeriv_succ_add_apply (hf y hy),
    L.iteratedFDeriv_succ_eq n y x, edist_add_left]

/-! ### Common bounds -/

/-- Bounded derivatives up to order `N` have a common bound. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_forall_exists {f : E → F} {N : ℕ}
    (hbd : ∀ n ≤ N, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C) :
    ∃ G, ∀ n ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ G := by
  choose C hC using fun n ↦ (em (n ≤ N)).elim (fun hn ↦ (hbd n hn).imp fun _ h _ ↦ h)
    fun hn ↦ ⟨0, fun h ↦ absurd h hn⟩
  exact ⟨∑ n ∈ Finset.range (N + 1), max (C n) 0, fun n hn x ↦ (hC n hn x).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (f := fun n ↦ max (C n) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (by omega))))⟩

/-- Bounded derivatives of positive orders up to `N` have a common bound. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_forall_one_le {f : E → F} {N : ℕ}
    (hbd : ∀ n, 1 ≤ n → n ≤ N → ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C) :
    ∃ L, ∀ n, 1 ≤ n → n ≤ N → ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ L := by
  rcases N with _ | N
  · exact ⟨0, fun _ h₁ h₂ _ ↦ by omega⟩
  · obtain ⟨L, hL⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_exists (𝕜 := 𝕜)
      (f := fderiv 𝕜 f) (N := N) fun n hn ↦ by
        simpa only [norm_iteratedFDeriv_fderiv] using hbd (n + 1) (by omega) (by omega)
    refine ⟨L, fun n h₁ h₂ x ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h₁
    simpa only [norm_iteratedFDeriv_fderiv] using hL n (by omega) x

/-- A bound `G` on the derivatives of `f` of order at most `N` is nonnegative and bounds `f`. -/
theorem nonneg_and_norm_le_of_norm_iteratedFDeriv_le {f : E → F} {N : ℕ} {G : ℝ}
    (hfG : ∀ n ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ G) :
    0 ≤ G ∧ ∀ x, ‖f x‖ ≤ G :=
  have hf (x : E) : ‖f x‖ ≤ G := by simpa using hfG 0 (Nat.zero_le _) x
  ⟨(norm_nonneg _).trans (hf 0), hf⟩

/-- If `‖f x‖ ≤ C` and the derivatives of `f` of orders `1` to `n` at `x` are at most `B`, then
every derivative of order at most `n` at `x` is at most `max B C`. -/
theorem norm_iteratedFDeriv_le_max_of_norm_le {f : E → F} {x : E} {B C : ℝ} {n : ℕ}
    (h₀ : ‖f x‖ ≤ C) (hB : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv 𝕜 j f x‖ ≤ B) {j : ℕ}
    (hj : j ≤ n) : ‖iteratedFDeriv 𝕜 j f x‖ ≤ max B C := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact h₀.trans (le_max_right _ _)
  · exact (hB j (Nat.one_le_iff_ne_zero.2 hj0) hj).trans (le_max_left _ _)

/-! ### Chain rule and asymptotics -/

/-- The chain rule for `(D^j g) ∘ f` at `y`, where `D^j g` is differentiable at `f y` and `f` at
`y`: the derivative is the bilinear expression `(D^{j+1} g ∘ f) ∘ Df`, read through the currying of
the first variable. -/
theorem fderiv_iteratedFDeriv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E → F} {g : F → G} {j : ℕ} {y : E} (hg : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 j g) (f y))
    (hf : DifferentiableAt 𝕜 f y) :
    fderiv 𝕜 (fun z ↦ iteratedFDeriv 𝕜 j g (f z)) y =
      (ContinuousLinearMap.compL 𝕜 E F (ContinuousMultilinearMap 𝕜 (fun _ : Fin j ↦ F) G)).comp
        (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ F)
          G).toContinuousLinearEquiv.toContinuousLinearMap
        (iteratedFDeriv 𝕜 (j + 1) g (f y)) (fderiv 𝕜 f y) := by
  rw [fderiv_fun_comp y hg hf]
  simp [iteratedFDeriv_succ_eq_comp_left]

/-- The derivatives of `(D^0 g) ∘ f` have the same norms as those of `g ∘ f`. -/
@[simp]
theorem norm_iteratedFDeriv_iteratedFDeriv_zero_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (g : F → G) (f : E → F) (i : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ iteratedFDeriv 𝕜 0 g (f y)) x‖ =
      ‖iteratedFDeriv 𝕜 i (fun y ↦ g (f y)) x‖ := by
  have heq : (fun y ↦ iteratedFDeriv 𝕜 0 g (f y)) =
      (continuousMultilinearCurryFin0 𝕜 F G).symm ∘ fun y ↦ g (f y) := by
    funext y
    simp [iteratedFDeriv_zero_eq_comp]
  rw [heq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

open Asymptotics in
/-- The zeroth derivative of `f` is `O(ρ)` along a filter exactly when `f` is. -/
@[simp]
theorem isBigO_iteratedFDeriv_zero_iff {l : Filter E} {f : E → F} {R : Type*} [Norm R]
    {ρ : E → R} : iteratedFDeriv 𝕜 0 f =O[l] ρ ↔ f =O[l] ρ := by
  rw [← isBigO_norm_left, ← isBigO_norm_left (f' := f)]
  simp only [norm_iteratedFDeriv_zero]

open Asymptotics in
/-- The `n`-th derivative of a map `Cⁿ` at `x` is `O(1)`, that is bounded, near `x`. The `one` in
the name is this bound, not the order of the derivative. -/
theorem _root_.ContDiffAt.isBigO_iteratedFDeriv_one {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f x) : iteratedFDeriv 𝕜 n f =O[𝓝 x] fun _ ↦ (1 : ℝ) :=
  (hf.continuousAt_iteratedFDeriv le_rfl).tendsto.isBigO_one ℝ

open Asymptotics in
/-- If `fderiv 𝕜 f` agrees near every point of a set in the filter `l` with a map `g`, then
`iteratedFDeriv 𝕜 (n + 1) f` is `O(ρ)` along `l` if and only if `iteratedFDeriv 𝕜 n g` is. -/
theorem _root_.Filter.Eventually.isBigO_iteratedFDeriv_succ_iff_of_eventuallyEq {l : Filter E}
    {f : E → F} {g : E → E →L[𝕜] F} {R : Type*} [Norm R] {ρ : E → R} {n : ℕ}
    (hf : ∀ᶠ x in l, fderiv 𝕜 f =ᶠ[𝓝 x] g) :
    iteratedFDeriv 𝕜 (n + 1) f =O[l] ρ ↔ iteratedFDeriv 𝕜 n g =O[l] ρ := by
  rw [← isBigO_norm_left, ← isBigO_norm_left (f' := iteratedFDeriv 𝕜 n g)]
  refine isBigO_congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [hf] with x hx
  rw [← norm_iteratedFDeriv_fderiv, (hx.iteratedFDeriv 𝕜 n).eq_of_nhds]

open Asymptotics in
/-- **The inductive step of power bounds on derivatives.** If `fderiv 𝕜 f` agrees near every point
of a set of `l` with a map `g` whose `n`-th derivative is `O(‖x‖ ^ (a - n))` along `l`, then the
`(n + 1)`-th derivative of `f` is `O(‖x‖ ^ (b - (n + 1)))` along `l`, for `b = a + 1`. -/
theorem _root_.Filter.Eventually.isBigO_iteratedFDeriv_succ_rpow_of_eventuallyEq {l : Filter E}
    {f : E → F} {g : E → E →L[𝕜] F} {a b : ℝ} {n : ℕ}
    (hf : ∀ᶠ x in l, fderiv 𝕜 f =ᶠ[𝓝 x] g)
    (hg : iteratedFDeriv 𝕜 n g =O[l] fun x ↦ ‖x‖ ^ (a - n)) (hab : a + 1 = b) :
    iteratedFDeriv 𝕜 (n + 1) f =O[l] fun x ↦ ‖x‖ ^ (b - (n + 1 : ℕ)) := by
  rw [show b - (n + 1 : ℕ) = a - n by push_cast; linarith]
  exact hf.isBigO_iteratedFDeriv_succ_iff_of_eventuallyEq.2 hg

/-! ### Locality and support -/

/-- A Hölder bound for an iterated derivative transfers between functions that agree on a
neighbourhood of the set. -/
theorem _root_.HolderOnWith.iteratedFDeriv_congr {f g : E → F} {s : Set E} {K α : ℝ≥0} {k : ℕ}
    (hf : HolderOnWith K α (iteratedFDeriv 𝕜 k f) s) (hfg : f =ᶠ[𝓝ˢ s] g) :
    HolderOnWith K α (iteratedFDeriv 𝕜 k g) s :=
  hf.congr fun x hx ↦
    (Filter.EventuallyEq.iteratedFDeriv 𝕜 (eventually_nhdsSet_iff_forall.1 hfg x hx) k).eq_of_nhds

/-- Where a function `ζ` equals one on a neighbourhood of `x`, every iterated derivative of `ζ * u`
at `x` is that of `u`. Of the multiplication only the left unit law `hone` is used; in a
`MulOneClass` it is `one_mul`. -/
theorem _root_.Filter.EventuallyEq.iteratedFDeriv_mul_eq [One F] [Mul F] {k : ℕ}
    {ζ u : E → F} {x : E} (hζ : ζ =ᶠ[𝓝 x] 1) (hone : ∀ a : F, 1 * a = a) :
    iteratedFDeriv 𝕜 k (ζ * u) x = iteratedFDeriv 𝕜 k u x := by
  have hu : 1 * u = u := funext fun y ↦ hone (u y)
  have hev : ζ * u =ᶠ[𝓝 x] u := by simpa only [hu] using hζ.mul_right (f₃ := u)
  exact (hev.iteratedFDeriv 𝕜 k).eq_of_nhds

/-- Where a function `ζ` equals one on a neighbourhood of every point of `s`, Hölder continuity of
an iterated derivative of `ζ * u` on `s` gives that of `u` on `s`, with the same constant. Of the
multiplication only the left unit law `hone` is used; in a `MulOneClass` it is `one_mul`. -/
theorem _root_.HolderOnWith.iteratedFDeriv_of_mul_of_subset_interior [One F] [Mul F] {k : ℕ}
    {ζ u : E → F} {s : Set E} {C r : ℝ≥0}
    (h : HolderOnWith C r (iteratedFDeriv 𝕜 k (ζ * u)) s) (hone : ∀ a : F, 1 * a = a)
    (hs : s ⊆ interior (ζ ⁻¹' {1})) :
    HolderOnWith C r (iteratedFDeriv 𝕜 k u) s := by
  have hζ : ζ =ᶠ[𝓝ˢ s] 1 := subset_interior_iff_mem_nhdsSet.1 hs
  have hu : 1 * u = u := funext fun y ↦ hone (u y)
  exact h.iteratedFDeriv_congr (by simpa only [hu] using hζ.mul_right (f₃ := u))

/-- **Derivatives vanish outside the closure of a coordinate set.** If `f y' = 0` for all `y'` near
`y` with `b y' ∉ T`, and `b` is continuous at `y` with `b y ∉ closure T`, then every iterated
derivative of `f` vanishes at `y`. -/
theorem _root_.ContinuousAt.iteratedFDeriv_eq_zero_of_eventually_of_notMem_closure {Y : Type*}
    [TopologicalSpace Y] {b : E → Y} {y : E} (hb : ContinuousAt b y) {T : Set Y} {f : E → F}
    (hf : ∀ᶠ y' in 𝓝 y, b y' ∉ T → f y' = 0) (j : ℕ) (hy : b y ∉ closure T) :
    iteratedFDeriv 𝕜 j f y = 0 := by
  have h : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [hf, hb (isClosed_closure.isOpen_compl.mem_nhds hy)] with y' hfy' hy'
    exact hfy' fun hT ↦ hy' (subset_closure hT)
  rw [(h.iteratedFDeriv 𝕜 j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- If a translate `g (· + c)` agrees near `x` with `T ∘ f` for a continuous linear equivalence
`T`, the iterated derivatives of `g` at `x + c` are those of `f` at `x` followed by `T`. No
differentiability of `f` or `g` is needed. -/
theorem _root_.ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (T : F ≃L[𝕜] G) {f : E → F} {g : E → G} {x c : E}
    (h : ∀ᶠ y in 𝓝 x, g (y + c) = T (f y)) (n : ℕ) :
    iteratedFDeriv 𝕜 n g (x + c) =
      (T : F →L[𝕜] G).compContinuousMultilinearMap (iteratedFDeriv 𝕜 n f x) := by
  have h' : (fun y ↦ g (y + c)) =ᶠ[𝓝 x] T ∘ f :=
    h.mono fun y hy ↦ by simp only [Function.comp_apply, hy]
  rw [← iteratedFDeriv_comp_add_right, (h'.iteratedFDeriv 𝕜 n).eq_of_nhds,
    T.iteratedFDeriv_comp_left]

/-- If `s` and `t` agree on a neighbourhood `u` of `x` within `t`, then derivatives within `s ∩ u`
at `x` are derivatives within `t`. -/
theorem iteratedFDerivWithin_inter_congr_set_of_mem_nhdsWithin
    {f : E → F} {s t u : Set E} {x : E} (hts : t ∩ u ⊆ s) (hst : s ∩ u ⊆ t)
    (hu : u ∈ 𝓝[t] x) (n : ℕ) :
    iteratedFDerivWithin 𝕜 n f (s ∩ u) x = iteratedFDerivWithin 𝕜 n f t x := by
  rw [Set.inter_eq_inter_iff_right.2 ⟨hts, hst⟩, iteratedFDerivWithin_inter' hu]

end TauCeti

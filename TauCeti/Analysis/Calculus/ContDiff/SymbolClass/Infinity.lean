/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Calculus.MeanValue.Infinity
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Symbol classes at infinity

A map `f` from a real normed space `E` is a **symbol of order `ℓ` and regularity `k` at
infinity** (`TauCeti.IsSymbolAtInfinity k ℓ f`) when it is `Cᵏ` outside a bounded set and, for
every `j ≤ k`, its `j`-th derivative is `O(‖x‖ ^ (ℓ - j))` as `x → ∞`: a symbol of order `ℓ` and
regularity `k` along the cobounded filter in the sense of `TauCeti.IsSymbolAlong`. For
`ℓ = -t < 0` this is the class `O_k(‖x‖ ^ (-t))` of asymptotically Euclidean geometry: the
coefficients `g_ij - δ_ij` of an asymptotically Euclidean end of order `t` are
`O₂(‖x‖ ^ (-t))`, and so are the coefficients of the inverse metric and the volume density,
which differ from their Euclidean values by smooth functions of `g_ij - δ_ij`.

These classes form a graded calculus, the bookkeeping by which decay rates are propagated
through algebraic and analytic operations on the metric coefficients. Sums, linear images,
constants, products (which add orders), lower regularity and differentiation (which lowers the
order and the regularity by one) are the filter-independent rules of `TauCeti.IsSymbolAlong`
(`IsSymbolAlong.add`, `IsSymbolAlong.sum`, `IsSymbolAlong.continuousLinearMap_comp`,
`TauCeti.isSymbolAlong_const`, `IsSymbolAlong.bilinear`, `IsSymbolAlong.of_le`,
`TauCeti.isSymbolAlong_add_one_iff`, …). This file adds the rules particular to infinity:

* passage to larger orders (`IsSymbolAtInfinity.mono`), limits of maps of negative order
  (`IsSymbolAtInfinity.tendsto_zero`, `IsSymbolAtInfinity.tendsto_of_sub`), and differentiation
  with the regularity counted in `ℕ` (`IsSymbolAtInfinity.fderiv`, its form
  `IsSymbolAtInfinity.fderiv_of_sub` for `f - c`, and its converse
  `TauCeti.isSymbolAtInfinity_add_one_iff`), and differentiability near infinity
  (`IsSymbolAtInfinity.eventually_differentiableAt`);
* on a proper space, global bounds by powers of `1 + ‖x‖` on the derivatives of a symbol that is
  `Cᵏ` everywhere (`IsSymbolAtInfinity.exists_norm_iteratedFDeriv_le`);
* on a proper space, maps `Cᵏ` away from `0` and positively homogeneous of degree `ℓ`, such as
  `x ↦ ‖x‖⁻¹ • x` of degree `0` (`TauCeti.isSymbolAtInfinity_norm_inv_smul`), are symbols of
  order `ℓ` (`TauCeti.isSymbolAtInfinity_of_homogeneous`);
* **composition with a map smooth at the limit**: if `f - c` has negative order `ℓ` and `G` is
  `Cᵏ` at `c`, then `G ∘ f` has order `0` (`IsSymbolAtInfinity.comp_of_contDiffAt`), and if `G`
  is moreover `C^(max k 1)` at `c`, then `G ∘ f - G c` has order `ℓ`
  (`IsSymbolAtInfinity.comp_sub`);
* **composition with a map close to the identity**: if `f` has order `ℓ` and regularity one and
  `ψ x - x = O(‖x‖ ^ σ)` with `σ < 1`, as for a change of asymptotically Euclidean coordinates
  after its rigid motion is removed, then `f ∘ ψ - f = O(‖x‖ ^ (ℓ - 1 + σ))`
  (`IsSymbolAtInfinity.isBigO_comp_sub_self`); if moreover `f` has regularity two and `ψ - id` is
  a symbol of order `σ` and regularity one, then `f ∘ ψ - f` is a symbol of order `ℓ - 1 + σ`
  (`IsSymbolAtInfinity.comp_sub_self`) and `f ∘ ψ` one of the order `ℓ` of `f`
  (`IsSymbolAtInfinity.comp_of_isSymbolAtInfinity_sub`), both with regularity one: `ψ x` stays
  within `o(‖x‖)` of `x`, where the derivative of `f` is `O(‖x‖ ^ (ℓ - 1))`;
* **inversion**: in a complete normed algebra, if `a - 1` has negative order `ℓ`, then so does
  `Ring.inverse a - 1` (`IsSymbolAtInfinity.ringInverse_sub_one`).

The bounds are only asked for along the cobounded filter: they concern large `‖x‖` and say nothing
about a bounded region. The order `ℓ` is any real number, and the regularity `k` is finite, as
for the `C²` coefficients of an asymptotically Euclidean end; the punctured analogue at a point,
with all derivatives, is `TauCeti.IsPuncturedSymbol`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §8 and §9
  (the classes `O_k(r ^ (-t))` of asymptotically flat metrics).
* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §1 (weighted `Cᵏ` spaces).
-/

public section

open Set Filter Asymptotics Bornology
open scoped Topology ContDiff

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- A map `f` is a **symbol of order `ℓ` and regularity `k` at infinity** if it is `Cᵏ` near
infinity and, for every `j ≤ k`, its `j`-th derivative is `O(‖x‖ ^ (ℓ - j))` as `x → ∞`: a symbol
of order `ℓ` and regularity `k` along the cobounded filter. For `ℓ = -t` this is the class
`O_k(‖x‖ ^ (-t))` of maps decaying at rate `t` together with their derivatives up to order `k`,
each derivative gaining a further factor `‖x‖⁻¹`. -/
abbrev IsSymbolAtInfinity (k : ℕ) (ℓ : ℝ) (f : E → F) : Prop :=
  IsSymbolAlong (cobounded E) k ℓ f

/-- The defining properties of a symbol at infinity: `Cᵏ` regularity near infinity and the
bounds `D^j f = O(‖x‖ ^ (ℓ - j))` for `j ≤ k`. -/
theorem isSymbolAtInfinity_iff {k : ℕ} {ℓ : ℝ} {f : E → F} :
    IsSymbolAtInfinity k ℓ f ↔ (∀ᶠ x in cobounded E, ContDiffAt ℝ k f x) ∧
      ∀ j ≤ k, iteratedFDeriv ℝ j f =O[cobounded E] fun x ↦ ‖x‖ ^ (ℓ - j) :=
  isSymbolAlong_iff.trans (and_congr (by norm_cast) (forall_congr' fun _ ↦ by norm_cast))

/-- **Differentiation rule at infinity.** A map is a symbol of order `ℓ` and regularity `k + 1` at
infinity exactly when it is `C^(k + 1)` near infinity, `O(‖x‖ ^ ℓ)`, and its derivative is a symbol
of order `ℓ - 1` and regularity `k`. -/
theorem isSymbolAtInfinity_add_one_iff {k : ℕ} {ℓ : ℝ} {f : E → F} :
    IsSymbolAtInfinity (k + 1) ℓ f ↔ (∀ᶠ x in cobounded E, ContDiffAt ℝ (k + 1) f x) ∧
      (f =O[cobounded E] fun x ↦ ‖x‖ ^ ℓ) ∧ IsSymbolAtInfinity k (ℓ - 1) (fderiv ℝ f) := by
  have h := isSymbolAlong_add_one_iff (l := cobounded E) (n := (k : ℕ∞)) (ℓ := ℓ) (f := f)
  push_cast at h ⊢
  exact h

/-! ### Basic properties -/

namespace IsSymbolAtInfinity

variable {k : ℕ} {ℓ m : ℝ} {f f₁ : E → F}

/-- A symbol of regularity `k` at infinity is `Cᵏ` near infinity. -/
theorem eventually_contDiffAt (hf : IsSymbolAtInfinity k ℓ f) :
    ∀ᶠ x in cobounded E, ContDiffAt ℝ k f x :=
  (isSymbolAtInfinity_iff.1 hf).1

/-- The `j`-th derivative of a symbol of order `ℓ` at infinity is `O(‖x‖ ^ (ℓ - j))`, for `j` at
most the regularity. -/
theorem isBigO_iteratedFDeriv (hf : IsSymbolAtInfinity k ℓ f) {j : ℕ} (hj : j ≤ k) :
    iteratedFDeriv ℝ j f =O[cobounded E] fun x ↦ ‖x‖ ^ (ℓ - j) :=
  (isSymbolAtInfinity_iff.1 hf).2 j hj

/-- A symbol of negative order tends to `0` at infinity. -/
theorem tendsto_zero (hf : IsSymbolAtInfinity k ℓ f) (hℓ : ℓ < 0) :
    Tendsto f (cobounded E) (𝓝 0) := by
  refine hf.isBigO.trans_tendsto ?_
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 hℓ)).comp (tendsto_norm_cobounded_atTop (E := E))
  simp only [neg_neg] at h
  exact h

/-- If `f - c` is a symbol of negative order at infinity, then `f` tends to `c` at infinity. -/
theorem tendsto_of_sub {c : F} (hf : IsSymbolAtInfinity k ℓ fun x ↦ f x - c) (hℓ : ℓ < 0) :
    Tendsto f (cobounded E) (𝓝 c) := by
  simpa using (hf.tendsto_zero hℓ).add_const c

/-- Being a symbol at infinity only depends on the map near infinity. -/
theorem congr (hf : IsSymbolAtInfinity k ℓ f) (h : f =ᶠ[cobounded E] f₁) :
    IsSymbolAtInfinity k ℓ f₁ :=
  hf.congr_of_eventually_nhds (Metric.eventually_cobounded_eventually_nhds.2 h)

/-- A symbol of order `ℓ` at infinity has every larger order. -/
theorem mono (hf : IsSymbolAtInfinity k ℓ f) (h : ℓ ≤ m) : IsSymbolAtInfinity k m f :=
  isSymbolAlong_iff.2 ⟨IsSymbolAlong.eventually_contDiffAt hf, fun _ hj ↦
    (IsSymbolAlong.isBigO_iteratedFDeriv hf hj).trans
      (isBigO_norm_rpow_norm_rpow_cobounded (by linarith))⟩

/-- Differentiation lowers the order of a symbol at infinity by one, and its regularity by
one. -/
protected theorem fderiv (hf : IsSymbolAtInfinity (k + 1) ℓ f) :
    IsSymbolAtInfinity k (ℓ - 1) (fderiv ℝ f) :=
  IsSymbolAlong.fderiv (by exact_mod_cast hf)

/-- If `f - c` is a symbol of order `ℓ` and regularity `k + 1` at infinity, then the derivative of
`f` is a symbol of order `ℓ - 1` and regularity `k`. -/
theorem fderiv_of_sub {c : F} (hf : IsSymbolAtInfinity (k + 1) ℓ fun x ↦ f x - c) :
    IsSymbolAtInfinity k (ℓ - 1) (fderiv ℝ f) := by
  simpa only [fderiv_sub_const_fun] using hf.fderiv

/-- A symbol of regularity at least one at infinity is differentiable near infinity. -/
theorem eventually_differentiableAt (hf : IsSymbolAtInfinity k ℓ f) (hk : 1 ≤ k) :
    ∀ᶠ x in cobounded E, DifferentiableAt ℝ f x :=
  hf.eventually_contDiffAt.mono fun _ hx ↦
    hx.differentiableAt (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hk)

/-- **Global bounds on a symbol at infinity.** On a proper space, the derivatives of a symbol of
order `ℓ` at infinity that is `Cᵏ` everywhere satisfy `‖D^j f(x)‖ ≤ C (1 + ‖x‖) ^ (ℓ - j)` at every
point, including the bounded region on which being a symbol imposes no bound. -/
theorem exists_norm_iteratedFDeriv_le [ProperSpace E] (hf : IsSymbolAtInfinity k ℓ f)
    (hfc : ContDiff ℝ k f) {j : ℕ} (hj : j ≤ k) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C * (1 + ‖x‖) ^ (ℓ - j) := by
  have hpos : ∀ x : E, 0 < 1 + ‖x‖ := fun x ↦ by positivity
  -- The normalized derivative is continuous and `O(1)` at infinity, hence bounded.
  let g : E → E [×j]→L[ℝ] F := fun x ↦ (1 + ‖x‖) ^ (-(ℓ - j)) • iteratedFDeriv ℝ j f x
  have hg : Continuous g :=
    ((continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (hpos x).ne').smul
      (hfc.continuous_iteratedFDeriv (by exact_mod_cast hj))
  have hgO : g =O[cocompact E] (1 : E → ℝ) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hΘ : (fun x : E ↦ 1 + ‖x‖) =Θ[cobounded E] fun x ↦ ‖x‖ :=
      ⟨IsBigO.of_bound 2 ((eventually_cobounded_le_norm 1).mono fun x hx ↦ by
          rw [norm_norm, Real.norm_of_nonneg (hpos x).le]
          linarith),
        IsBigO.of_norm_le fun x ↦ by
          rw [norm_norm]
          linarith⟩
    refine (((hΘ.rpow (r := -(ℓ - j)) (.of_forall fun x ↦ (hpos x).le)
      (.of_forall fun x ↦ norm_nonneg x)).isBigO).smul
        (hf.isBigO_iteratedFDeriv hj)).trans_eventuallyEq ?_
    filter_upwards [eventually_cobounded_le_norm 1] with x hx
    rw [smul_eq_mul, ← Real.rpow_add (one_pos.trans_le hx), neg_add_cancel, Real.rpow_zero,
      Pi.one_apply]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hg.isBounded_range_iff_isBigO.2 hgO)
  refine ⟨C, fun x ↦ ?_⟩
  have h := hC _ (mem_range_self x)
  rw [norm_smul, Real.norm_of_nonneg (by have := hpos x; positivity),
    Real.rpow_neg (hpos x).le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (hpos x) _)] at h
  rwa [mul_comm]

end IsSymbolAtInfinity

/-! ### Homogeneous maps -/

/-- **Homogeneous maps.** On a proper space, a map which is `Cᵏ` away from `0` and positively
homogeneous of degree `ℓ` away from `0` is a symbol of order `ℓ` and regularity `k` at infinity:
its `j`-th derivative at `x` is `‖x‖ ^ (ℓ - j)` times its value at `x / ‖x‖`, which is bounded on
the unit sphere. -/
theorem isSymbolAtInfinity_of_homogeneous [ProperSpace E] {k : ℕ} {ℓ : ℝ} {f : E → F}
    (hf : ContDiffOn ℝ k f {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ ℓ • f x) :
    IsSymbolAtInfinity k ℓ f := by
  classical
  -- `update f 0 0` agrees with `f` away from `0` and is positively homogeneous everywhere.
  have hhom' (t : ℝ) (ht : 0 < t) (x : E) :
      Function.update f 0 0 (t • x) = t ^ ℓ • Function.update f 0 0 x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Function.update_of_ne (smul_ne_zero ht.ne' hx), Function.update_of_ne hx,
        hhom t ht x hx]
  have hf' : ContDiffOn ℝ k (Function.update f 0 0) {0}ᶜ :=
    hf.congr fun x hx ↦ Function.update_of_ne hx _ _
  have hne : ∀ᶠ x in cobounded E, x ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm 1] with x hx
    exact norm_pos_iff.1 (one_pos.trans_le hx)
  refine IsSymbolAtInfinity.congr (isSymbolAtInfinity_iff.2 ⟨hne.mono fun x hx ↦
    hf'.contDiffAt (isOpen_compl_singleton.mem_nhds hx), fun j hj ↦ ?_⟩)
    (hne.mono fun x hx ↦ Function.update_of_ne hx _ _)
  -- The derivative is bounded on the unit sphere, and homogeneity scales it from there.
  obtain ⟨M, -, hM⟩ := hf'.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_compl_singleton
    (isCompact_sphere (0 : E) 1) fun x hx ↦ Metric.ne_of_mem_sphere hx one_ne_zero
  refine IsBigO.of_bound M (hne.mono fun z hz ↦ ?_)
  have hρ : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hu : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ.ne']
  have hscale := norm_iteratedFDeriv_smul_of_homogeneous hhom' hρ (x := ‖z‖⁻¹ • z) (j := j)
  rw [smul_inv_smul₀ hρ.ne'] at hscale
  rw [hscale, Real.norm_of_nonneg (by positivity), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM j hj _ hu) (by positivity)

/-- On a proper real inner product space, the radial unit vector `x ↦ ‖x‖⁻¹ • x` is homogeneous of
degree `0`, hence a symbol of order `0` and any regularity at infinity. -/
theorem isSymbolAtInfinity_norm_inv_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] (k : ℕ) :
    IsSymbolAtInfinity k 0 fun x : E ↦ ‖x‖⁻¹ • x :=
  isSymbolAtInfinity_of_homogeneous (fun x hx ↦ (((contDiffAt_norm ℝ hx).inv
    (norm_ne_zero_iff.2 hx)).smul contDiffAt_id).contDiffWithinAt) fun t ht x _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg ht.le, Real.rpow_zero, one_smul, smul_smul, mul_inv_rev,
        mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-! ### Composition with a map smooth at the limit -/

section Composition

variable {k : ℕ} {ℓ : ℝ} {f : E → F} {c : F} {g : F → G}

/-- The regularity facts behind the composition rule: near infinity, `g` is `Cᵏ` at `f x` and
`f` is `Cᵏ` at `x`. -/
private theorem eventually_contDiffAt_comp (hf : IsSymbolAtInfinity k ℓ fun x ↦ f x - c)
    (hℓ : ℓ < 0) (hg : ContDiffAt ℝ k g c) :
    ∀ᶠ x in cobounded E, ContDiffAt ℝ k g (f x) ∧ ContDiffAt ℝ k f x := by
  filter_upwards [(hf.tendsto_of_sub hℓ).eventually (hg.eventually (by simp)),
    hf.eventually_contDiffAt] with x hgx hfx
  exact ⟨hgx, by simpa using hfx.add (contDiffAt_const (c := c))⟩

/-- The derivative bounds of `(D^j g) ∘ f` at order `n + 1`: the derivative of `(D^j g) ∘ f` is
the bilinear expression `(D^{j+1} g ∘ f) ∘ Df`, and `Df` has order `ℓ - 1`, so if the derivatives
of `D^{j+1} g ∘ f` of order `i ≤ n` are `O(‖x‖ ^ (-i))`, then the derivative of `(D^j g) ∘ f` of
order `n + 1` is `O(‖x‖ ^ (ℓ - (n + 1)))`. -/
private theorem isBigO_iteratedFDeriv_comp_succ (hf : IsSymbolAtInfinity k ℓ fun x ↦ f x - c)
    (hℓ : ℓ < 0) (hg : ContDiffAt ℝ k g c) {j n : ℕ} (hjn : n + j + 1 ≤ k)
    (hlow : ∀ i ≤ n, iteratedFDeriv ℝ i (fun x ↦ iteratedFDeriv ℝ (j + 1) g (f x))
      =O[cobounded E] fun x ↦ ‖x‖ ^ (-(i : ℝ))) :
    iteratedFDeriv ℝ (n + 1) (fun x ↦ iteratedFDeriv ℝ j g (f x)) =O[cobounded E]
      fun x ↦ ‖x‖ ^ (ℓ - (n + 1 : ℕ)) := by
  have hs := eventually_contDiffAt_comp hf hℓ hg
  -- `Df` has order `ℓ - 1`: it is the derivative of `f - c`.
  have hDf : IsSymbolAtInfinity n (ℓ - 1) (fderiv ℝ f) := by
    have h := IsSymbolAtInfinity.fderiv
      (hf.of_le (n' := (n + 1 : ℕ)) (by exact_mod_cast (by omega : n + 1 ≤ k)))
    have hd : fderiv ℝ (fun x ↦ f x - c) = fderiv ℝ f := funext fun _ ↦ fderiv_sub_const c
    rwa [hd] at h
  refine isBigO_iteratedFDeriv_succ_rpow_of_eventuallyEq ?_
    (ContinuousLinearMap.isBigO_iteratedFDeriv_of_bilinear_rpow (ℓ := 0) (m := ℓ - 1)
      ((ContinuousLinearMap.compL ℝ E F (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ F) G)).comp
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ F)
          G).toContinuousLinearEquiv.toContinuousLinearMap) ?_ hDf.eventually_contDiffAt le_rfl
      (fun i hi ↦ by simpa using hlow i hi) fun i hi ↦ hDf.isBigO_iteratedFDeriv hi) (by ring)
  · filter_upwards [Metric.eventually_cobounded_eventually_nhds.2 hs] with x hx
    filter_upwards [hx] with y hy
    exact fderiv_iteratedFDeriv_comp
      ((hy.1.iteratedFDeriv_right (m := 1) (i := j)
        (by exact_mod_cast (by omega : 1 + j ≤ k))).differentiableAt one_ne_zero)
      (hy.2.differentiableAt (by exact_mod_cast (by omega : k ≠ 0)))
  · filter_upwards [hs] with x hx
    exact (hx.1.iteratedFDeriv_right (m := n) (i := j + 1)
      (by exact_mod_cast (by omega : n + (j + 1) ≤ k))).comp x
      (hx.2.of_le (by exact_mod_cast (by omega : n ≤ k)))

/-- The derivative bounds of `(D^j g) ∘ f` at order `0`, for all `j` at once, by induction on the
derivative order: the derivatives of order `i` with `i + j ≤ k` are `O(‖x‖ ^ (-i))`. -/
private theorem isBigO_iteratedFDeriv_comp (hf : IsSymbolAtInfinity k ℓ fun x ↦ f x - c)
    (hℓ : ℓ < 0) (hg : ContDiffAt ℝ k g c) (n : ℕ) :
    ∀ j i : ℕ, i ≤ n → i + j ≤ k → iteratedFDeriv ℝ i (fun x ↦ iteratedFDeriv ℝ j g (f x))
      =O[cobounded E] fun x ↦ ‖x‖ ^ (-(i : ℝ)) := by
  have hfc := hf.tendsto_of_sub hℓ
  induction n with
  | zero =>
    intro j i hi hij
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    -- `D^j g` is continuous at `c`, so `D^j g ∘ f` tends to `D^j g c` and is bounded.
    have hc : ContinuousAt (iteratedFDeriv ℝ j g) c :=
      (hg.iteratedFDeriv_right (m := 0) (i := j)
        (by exact_mod_cast (by omega : 0 + j ≤ k))).continuousAt
    exact isBigO_iteratedFDeriv_zero_iff.2 (((hc.tendsto.comp hfc).isBigO_one ℝ).congr'
      EventuallyEq.rfl (Eventually.of_forall fun x ↦ by simp))
  | succ n ih =>
    intro j i hi hij
    cases i with
    | zero => exact ih j 0 (Nat.zero_le _) hij
    | succ i =>
      refine (isBigO_iteratedFDeriv_comp_succ hf hℓ hg (by omega)
        fun i' hi' ↦ ih (j + 1) i' (by omega) (by omega)).trans
          (isBigO_norm_rpow_norm_rpow_cobounded ?_)
      push_cast
      linarith

namespace IsSymbolAtInfinity

/-- **Composition with a map smooth at the limit.** If `f - c` is a symbol of negative order at
infinity and regularity `k`, and `g` is `Cᵏ` at `c`, then `g ∘ f` is a symbol of order `0` and
regularity `k`: it is bounded near infinity, and its derivative of order `j ≤ k` is
`O(‖x‖ ^ (-j))`. -/
theorem comp_of_contDiffAt (hf : IsSymbolAtInfinity k ℓ fun x ↦ f x - c) (hℓ : ℓ < 0)
    (hg : ContDiffAt ℝ k g c) : IsSymbolAtInfinity k 0 fun x ↦ g (f x) := by
  refine isSymbolAtInfinity_iff.2 ⟨(eventually_contDiffAt_comp hf hℓ hg).mono
    fun x hx ↦ hx.1.comp x hx.2, fun j hj ↦ ?_⟩
  have h := (isBigO_iteratedFDeriv_comp hf hℓ hg j 0 j le_rfl (by omega)).norm_left
  simp_rw [norm_iteratedFDeriv_iteratedFDeriv_zero_comp] at h
  exact h.of_norm_left.congr' EventuallyEq.rfl (Eventually.of_forall fun x ↦ by simp)

/-- **Composition with a map smooth at the limit, with decay.** If `f - c` is a symbol of
negative order `ℓ` at infinity and regularity `k`, and `g` is `C^(max k 1)` at `c` (so at least
`C¹`), then `g ∘ f - g c` is a symbol of order `ℓ` and regularity `k`. -/
theorem comp_sub (hf : IsSymbolAtInfinity k ℓ fun x ↦ f x - c) (hℓ : ℓ < 0)
    (hg : ContDiffAt ℝ (max k 1 : ℕ) g c) : IsSymbolAtInfinity k ℓ fun x ↦ g (f x) - g c := by
  have hgk : ContDiffAt ℝ k g c := hg.of_le (by exact_mod_cast le_max_left k 1)
  have hs := eventually_contDiffAt_comp hf hℓ hgk
  refine isSymbolAtInfinity_iff.2 ⟨hs.mono fun x hx ↦ (hx.1.comp x hx.2).sub contDiffAt_const,
    fun j hj ↦ ?_⟩
  cases j with
  | zero =>
    -- `g` is differentiable at `c`, so `g ∘ f - g c = O(f - c) = O(‖x‖ ^ ℓ)`.
    have hd : DifferentiableAt ℝ g c := hg.differentiableAt (by exact_mod_cast (by omega))
    have h := (hd.hasFDerivAt.isBigO_sub.comp_tendsto (hf.tendsto_of_sub hℓ)).trans hf.isBigO
    exact isBigO_iteratedFDeriv_zero_iff.2 (by simpa [Function.comp_def] using h)
  | succ j =>
    have h := (isBigO_iteratedFDeriv_comp_succ hf hℓ hgk (j := 0) (by omega)
      fun i hi ↦ isBigO_iteratedFDeriv_comp hf hℓ hgk j 1 i hi (by omega)).norm_left
    simp_rw [norm_iteratedFDeriv_iteratedFDeriv_zero_comp] at h
    refine h.of_norm_left.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    simp_rw [sub_eq_add_neg, iteratedFDeriv_succ_add_const]

end IsSymbolAtInfinity

end Composition

/-! ### Composition with a map close to the identity -/

section NearIdentity

variable {ℓ σ : ℝ} {f : E → F} {ψ : E → E}

namespace IsSymbolAtInfinity

/-- **Mean value estimate for a change of variables close to the identity.** If `f` is a symbol of
order `ℓ` and regularity one at infinity and `ψ x - x = O(‖x‖ ^ σ)` with `σ < 1`, then
`f (ψ x) - f x = O(‖x‖ ^ (ℓ - 1 + σ))`. -/
theorem isBigO_comp_sub_self (hf : IsSymbolAtInfinity 1 ℓ f) (hσ : σ < 1)
    (hψ : (fun x ↦ ψ x - x) =O[cobounded E] fun x ↦ ‖x‖ ^ σ) :
    (fun x ↦ f (ψ x) - f x) =O[cobounded E] fun x ↦ ‖x‖ ^ (ℓ - 1 + σ) := by
  obtain ⟨R, hR0, C, hC0, hRC⟩ := exists_forall_norm_fderiv_le_of_isBigO
    (hf.eventually_differentiableAt le_rfl) (hf.fderiv (k := 0)).isBigO
  obtain ⟨D, -, hD⟩ := hψ.exists_nonneg
  -- For large `x`, `ψ x` lies in the ball of radius `‖x‖ / 2` about `x`, on which the derivative
  -- of `f` is `O(‖x‖ ^ (ℓ - 1))`; the mean value inequality then bounds `f (ψ x) - f x`.
  refine IsBigO.of_bound (C * 2 ^ |ℓ - 1| * D) ?_
  filter_upwards [(isLittleO_norm_of_isBigO_norm_rpow hσ hψ).def (c := 1 / 2) (by norm_num),
    hD.bound, eventually_cobounded_le_norm (2 * R + 1)] with x hsm hDx hxR
  rw [norm_norm] at hsm
  have hx0 : 0 < ‖x‖ := by linarith
  -- On the ball of radius `‖x‖ / 2` about `x`, the norm is comparable to `‖x‖`.
  have hball : ∀ z ∈ Metric.closedBall x (1 / 2 * ‖x‖), 1 / 2 * ‖x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * ‖x‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    constructor
    · linarith [norm_sub_norm_le x z, norm_sub_rev x z]
    · linarith [norm_le_insert' z x]
  have hdiff : ∀ z ∈ Metric.closedBall x (1 / 2 * ‖x‖), DifferentiableAt ℝ f z := fun z hz ↦
    (hRC z (by linarith [(hball z hz).1])).1
  have hbound : ∀ z ∈ Metric.closedBall x (1 / 2 * ‖x‖),
      ‖fderiv ℝ f z‖ ≤ C * 2 ^ |ℓ - 1| * ‖x‖ ^ (ℓ - 1) := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := hball z hz
    have hz0 : 0 < ‖z‖ := by linarith
    calc ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (ℓ - 1) := (hRC z (by linarith)).2
      _ ≤ C * (2 ^ |ℓ - 1| * ‖x‖ ^ (ℓ - 1)) := by
        gcongr
        exact Real.rpow_le_rpow_abs_mul_rpow hz0 hx0 h₂ (by linarith) _
      _ = C * 2 ^ |ℓ - 1| * ‖x‖ ^ (ℓ - 1) := by ring
  have hmv := (convex_closedBall x (1 / 2 * ‖x‖)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (Metric.mem_closedBall_self (by positivity)) (by rwa [Metric.mem_closedBall, dist_eq_norm])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_add hx0]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hDx
  calc ‖f (ψ x) - f x‖ ≤ C * 2 ^ |ℓ - 1| * ‖x‖ ^ (ℓ - 1) * ‖ψ x - x‖ := hmv
    _ ≤ C * 2 ^ |ℓ - 1| * ‖x‖ ^ (ℓ - 1) * (D * ‖x‖ ^ σ) := by gcongr
    _ = C * 2 ^ |ℓ - 1| * D * (‖x‖ ^ (ℓ - 1) * ‖x‖ ^ σ) := by ring

/-- **Change of variables close to the identity.** If `f` is a symbol of order `ℓ` and regularity
two at infinity and `ψ - id` is a symbol of order `σ < 1` and regularity one, then `f ∘ ψ - f` is
a symbol of order `ℓ - 1 + σ` and regularity one. -/
theorem comp_sub_self (hf : IsSymbolAtInfinity 2 ℓ f) (hσ : σ < 1)
    (hψ : IsSymbolAtInfinity 1 σ fun x ↦ ψ x - x) :
    IsSymbolAtInfinity 1 (ℓ - 1 + σ) fun x ↦ f (ψ x) - f x := by
  have hf1 : IsSymbolAtInfinity 1 ℓ f := hf.of_le (by norm_num)
  have hDf : IsSymbolAtInfinity 1 (ℓ - 1) (fderiv ℝ f) := hf.fderiv
  -- `ψ` is `C¹` near infinity and goes off to infinity.
  have hψd : ∀ᶠ x in cobounded E, ContDiffAt ℝ 1 ψ x :=
    hψ.eventually_contDiffAt.mono fun x hx ↦ by simpa using hx.add contDiffAt_id
  have hψt : Tendsto ψ (cobounded E) (cobounded E) :=
    tendsto_cobounded_of_isLittleO_sub (isLittleO_norm_of_isBigO_norm_rpow hσ hψ.isBigO)
  have hreg : ∀ᶠ x in cobounded E, ContDiffAt ℝ 1 (fun y ↦ f (ψ y) - f y) x := by
    filter_upwards [hψt.eventually hf.eventually_contDiffAt, hψd, hf1.eventually_contDiffAt]
      with x hfx hψx hfx'
    exact ((hfx.of_le (by norm_num)).comp x hψx).sub hfx'
  -- `D (f ∘ ψ - f) = (Df ∘ ψ - Df) + (Df ∘ ψ) ∘ D(ψ - id)`, of order `ℓ - 2 + σ`.
  have hA := isBigO_comp_sub_self hDf hσ hψ.isBigO
  have hB : (fun x ↦ fderiv ℝ f (ψ x)) =O[cobounded E] fun x ↦ ‖x‖ ^ (ℓ - 1) :=
    (hDf.isBigO.add (hA.trans (isBigO_norm_rpow_norm_rpow_cobounded (by linarith)))).congr_left
      fun x ↦ by simp
  have hC : fderiv ℝ (fun x ↦ ψ x - x) =O[cobounded E] fun x ↦ ‖x‖ ^ (σ - 1) :=
    (hψ.fderiv (k := 0)).isBigO
  have hBC : (fun x ↦ (fderiv ℝ f (ψ x)).comp (fderiv ℝ (fun y ↦ ψ y - y) x)) =O[cobounded E]
      fun x ↦ ‖x‖ ^ (ℓ - 1 + σ - 1) := by
    refine ((isBigO_of_le _ fun x ↦ ?_).trans (hB.norm_left.mul hC.norm_left)).trans_eventuallyEq
      ?_
    · rw [norm_mul, norm_norm, norm_norm]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    · filter_upwards [eventually_cobounded_le_norm 1] with x hx
      rw [← Real.rpow_add (by linarith)]
      ring_nf
  refine (isSymbolAtInfinity_add_one_iff (k := 0)).2
    ⟨by simpa using hreg, isBigO_comp_sub_self hf1 hσ hψ.isBigO, ?_⟩
  refine isSymbolAtInfinity_iff.2 ⟨hreg.mono fun x hx ↦ hx.fderiv_right (m := 0) le_rfl,
    fun j hj ↦ ?_⟩
  obtain rfl : j = 0 := by omega
  refine isBigO_iteratedFDeriv_zero_iff.2 (((hA.trans (isBigO_norm_rpow_norm_rpow_cobounded
    (le_of_eq (by ring)))).add hBC).congr' ?_ (by simp))
  filter_upwards [hψt.eventually (hf1.eventually_differentiableAt le_rfl),
    hψ.eventually_differentiableAt le_rfl, hf1.eventually_differentiableAt le_rfl]
    with x hfx hηx hfx'
  have hψx : HasFDerivAt ψ (fderiv ℝ (fun y ↦ ψ y - y) x + ContinuousLinearMap.id ℝ E) x :=
    (hηx.hasFDerivAt.add (hasFDerivAt_id x)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp)
  have hd : HasFDerivAt (fun y ↦ f (ψ y) - f y) ((fderiv ℝ f (ψ x)).comp
      (fderiv ℝ (fun y ↦ ψ y - y) x + ContinuousLinearMap.id ℝ E) - fderiv ℝ f x) x :=
    (hfx.hasFDerivAt.comp x hψx).sub hfx'.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]
  abel

/-- **Composition with a map close to the identity.** If `f` is a symbol of order `ℓ` and
regularity two at infinity and `ψ - id` is a symbol of order `σ < 1` and regularity one, then
`f ∘ ψ` is a symbol of order `ℓ` and regularity one. -/
theorem comp_of_isSymbolAtInfinity_sub (hf : IsSymbolAtInfinity 2 ℓ f) (hσ : σ < 1)
    (hψ : IsSymbolAtInfinity 1 σ fun x ↦ ψ x - x) :
    IsSymbolAtInfinity 1 ℓ fun x ↦ f (ψ x) := by
  have h := (hf.of_le (n' := (1 : ℕ)) (by norm_num)).add
    ((hf.comp_sub_self hσ hψ).mono (by linarith))
  exact IsSymbolAtInfinity.congr h (.of_forall fun x ↦ add_sub_cancel _ _)

end IsSymbolAtInfinity

end NearIdentity

/-! ### Inversion -/

/-- **Inversion of symbols at infinity.** In a complete normed algebra, if `a - 1` is a symbol of
negative order `ℓ` at infinity, then so is `Ring.inverse a - 1`. Since `a x` tends to `1`, it is
a unit near infinity, where `Ring.inverse (a x)` is its inverse. -/
theorem IsSymbolAtInfinity.ringInverse_sub_one {k : ℕ} {ℓ : ℝ} {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {a : E → A} (ha : IsSymbolAtInfinity k ℓ fun x ↦ a x - 1)
    (hℓ : ℓ < 0) : IsSymbolAtInfinity k ℓ fun x ↦ Ring.inverse (a x) - 1 := by
  have h := ha.comp_sub hℓ (g := Ring.inverse) (by simpa using contDiffAt_ringInverse ℝ (1 : Aˣ))
  rwa [Ring.inverse_one] at h

end TauCeti

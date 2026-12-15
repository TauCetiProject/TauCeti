/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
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
* **composition with a map smooth at the limit**: if `f - c` has negative order `ℓ` and `G` is
  `Cᵏ` at `c`, then `G ∘ f` has order `0` (`IsSymbolAtInfinity.comp_of_contDiffAt`), and if `G`
  is moreover `C^(max k 1)` at `c`, then `G ∘ f - G c` has order `ℓ`
  (`IsSymbolAtInfinity.comp_sub`);
* **inversion**: in a complete normed algebra, if `a - 1` has negative order `ℓ`, then so does
  `Ring.inverse a - 1` (`IsSymbolAtInfinity.ringInverse_sub_one`);
* **rigid motions**: precomposition with a translation (`IsSymbolAtInfinity.comp_add_right`) or a
  linear isometric equivalence (`IsSymbolAtInfinity.comp_linearIsometryEquiv`) preserves regularity
  and order;
* **directional derivatives**: applying `fderiv` to a fixed direction lowers order and regularity by
  one (`IsSymbolAtInfinity.fderiv_apply`);
* **perturbations of the identity**: for `e = O_k(‖x‖ ^ σ)` with `σ < 1`, `e = o(id)`
  (`IsSymbolAtInfinity.isLittleO_id`), `‖e x‖ ≤ ‖x‖ / 2` near infinity
  (`IsSymbolAtInfinity.eventually_norm_le_half`), `‖x + e x‖ =Θ ‖x‖`
  (`IsSymbolAtInfinity.isTheta_norm_id_add`), `x ↦ x + e x` tends to `cobounded`
  (`IsSymbolAtInfinity.tendsto_id_add_cobounded`), and for `f - c = O₂(‖x‖ ^ ℓ)` both
  `fderiv ℝ f (x + e x) - fderiv ℝ f x` (`IsSymbolAtInfinity.isBigO_fderiv_id_add_sub_fderiv`) and
  `fderiv ℝ (fun y ↦ f (y + e y)) x - fderiv ℝ f x`
  (`IsSymbolAtInfinity.isBigO_fderiv_comp_id_add_sub`) are `O(‖x‖ ^ (σ + ℓ - 2))`;
* **product derivative bounds**: for differentiable real functions `u = O(‖x‖ ^ α)` and
  `v = O(‖x‖ ^ β)` with matching derivative bounds, `fderiv ℝ (u * v) = O(‖x‖ ^ (α + β - 1))`
  (`TauCeti.isBigO_fderiv_mul_rpow`).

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

/-- If `f - c` is a symbol of regularity `k` at infinity, then `f` is `Cᵏ` near infinity. -/
theorem eventually_contDiffAt_of_sub {c : F} (hf : IsSymbolAtInfinity k ℓ fun x ↦ f x - c) :
    ∀ᶠ x in cobounded E, ContDiffAt ℝ k f x :=
  hf.eventually_contDiffAt.mono fun _ hx ↦ by simpa using hx.add (contDiffAt_const (c := c))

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

/-! ### Inversion -/

/-- **Inversion of symbols at infinity.** In a complete normed algebra, if `a - 1` is a symbol of
negative order `ℓ` at infinity, then so is `Ring.inverse a - 1`. Since `a x` tends to `1`, it is
a unit near infinity, where `Ring.inverse (a x)` is its inverse. -/
theorem IsSymbolAtInfinity.ringInverse_sub_one {k : ℕ} {ℓ : ℝ} {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {a : E → A} (ha : IsSymbolAtInfinity k ℓ fun x ↦ a x - 1)
    (hℓ : ℓ < 0) : IsSymbolAtInfinity k ℓ fun x ↦ Ring.inverse (a x) - 1 := by
  have h := ha.comp_sub hℓ (g := Ring.inverse) (by simpa using contDiffAt_ringInverse ℝ (1 : Aˣ))
  rwa [Ring.inverse_one] at h

/-! ### Rigid motions at infinity -/

/-- Translating the argument of a symbol at infinity preserves its regularity and order. -/
theorem IsSymbolAtInfinity.comp_add_right {k : ℕ} {ℓ : ℝ} {f : E → F}
    (hf : IsSymbolAtInfinity k ℓ f) (c : E) :
    IsSymbolAtInfinity k ℓ fun x ↦ f (x + c) := by
  have hΘ : (fun x : E ↦ ‖x + c‖) =Θ[cobounded E] fun x ↦ ‖x‖ :=
    (isLittleO_const_id_cobounded c).right_isTheta_add'.symm.norm_left.norm_right
  have hlim : Tendsto (fun x : E ↦ x + c) (cobounded E) (cobounded E) :=
    tendsto_cobounded_of_isBigO_id hΘ.2.of_norm_left.of_norm_right
  refine isSymbolAtInfinity_iff.2 ⟨(hlim.eventually hf.eventually_contDiffAt).mono fun x hx ↦
    hx.comp x (contDiffAt_id.add contDiffAt_const), fun j hj ↦ ?_⟩
  have h1 := ((hf.isBigO_iteratedFDeriv hj).comp_tendsto hlim).trans
    (hΘ.rpow (r := ℓ - j) (.of_forall fun _ ↦ norm_nonneg _)
      (.of_forall fun _ ↦ norm_nonneg _)).isBigO
  exact h1.congr_left fun x ↦ (iteratedFDeriv_comp_add_right j c x).symm

/-- Precomposing a symbol at infinity with a linear isometric equivalence preserves its regularity
and order. -/
theorem IsSymbolAtInfinity.comp_linearIsometryEquiv {k : ℕ} {ℓ : ℝ} {f : E → F}
    (hf : IsSymbolAtInfinity k ℓ f) (A : G ≃ₗᵢ[ℝ] E) :
    IsSymbolAtInfinity k ℓ fun x ↦ f (A x) := by
  have hlim : Tendsto A (cobounded G) (cobounded E) :=
    A.isometry.antilipschitzWith.tendsto_cobounded
  refine isSymbolAtInfinity_iff.2 ⟨(hlim.eventually hf.eventually_contDiffAt).mono fun x hx ↦
    hx.comp x A.toContinuousLinearEquiv.contDiff.contDiffAt, fun j hj ↦ ?_⟩
  have h1 := ((hf.isBigO_iteratedFDeriv hj).comp_tendsto hlim).norm_left
  refine (h1.congr' (Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)).of_norm_left
  · exact (A.norm_iteratedFDeriv_comp_right f x j).symm
  · simp [A.norm_map]

/-! ### Directional derivatives, perturbations, and product derivative bounds -/

/-- Directional derivatives of a symbol of order `ℓ` and regularity `k + 1` at infinity are symbols
of order `ℓ - 1` and regularity `k`. -/
theorem IsSymbolAtInfinity.fderiv_apply {k : ℕ} {ℓ : ℝ} {f : E → F}
    (hf : IsSymbolAtInfinity (k + 1 : ℕ) ℓ f) (v : E) :
    IsSymbolAtInfinity k (ℓ - 1) fun x ↦ fderiv ℝ f x v :=
  hf.fderiv.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ F v)

/-- A symbol of order `σ < 1` at infinity is `o(x)` as `x → ∞`. -/
theorem IsSymbolAtInfinity.isLittleO_id {k : ℕ} {σ : ℝ} {e : E → F}
    (he : IsSymbolAtInfinity k σ e) (hσ1 : σ < 1) :
    e =o[cobounded E] fun x : E ↦ x :=
  he.isBigO.trans_isLittleO
    (((isLittleO_norm_rpow_norm_rpow_cobounded (E := E) hσ1).congr_right
      fun x ↦ Real.rpow_one ‖x‖).of_norm_right)

/-- If `e` is a symbol of order `σ < 1` at infinity, then `‖e x‖ ≤ ‖x‖ / 2` near infinity. -/
theorem IsSymbolAtInfinity.eventually_norm_le_half {k : ℕ} {σ : ℝ} {e : E → F}
    (he : IsSymbolAtInfinity k σ e) (hσ1 : σ < 1) :
    ∀ᶠ x in cobounded E, ‖e x‖ ≤ ‖x‖ / 2 := by
  simpa [div_eq_inv_mul] using (he.isLittleO_id hσ1).def (c := (2 : ℝ)⁻¹) (by positivity)

/-- If `e` is a symbol of order `σ < 1` at infinity, then `‖x + e x‖ =Θ ‖x‖` as `x → ∞`. -/
theorem IsSymbolAtInfinity.isTheta_norm_id_add {k : ℕ} {σ : ℝ} {e : E → E}
    (he : IsSymbolAtInfinity k σ e) (hσ1 : σ < 1) :
    (fun x ↦ ‖x + e x‖) =Θ[cobounded E] fun x ↦ ‖x‖ :=
  (he.isLittleO_id hσ1).right_isTheta_add'.symm.norm_left.norm_right

/-- If `e` is a symbol of order `σ < 1` at infinity, then `x ↦ x + e x` tends to `cobounded`. -/
theorem IsSymbolAtInfinity.tendsto_id_add_cobounded {k : ℕ} {σ : ℝ} {e : E → E}
    (he : IsSymbolAtInfinity k σ e) (hσ1 : σ < 1) :
    Tendsto (fun x ↦ x + e x) (cobounded E) (cobounded E) :=
  tendsto_cobounded_of_isBigO_id (he.isTheta_norm_id_add hσ1).2.of_norm_left.of_norm_right

/-- Power bound on `[a / 2, 3 / 2 * a]` for `0 < a` and any real exponent `p`. -/
private lemma rpow_le_max_mul_rpow {a b p : ℝ} (ha : 0 < a) (hlo : a / 2 ≤ b)
    (hhi : b ≤ 3 / 2 * a) :
    b ^ p ≤ max ((1 / 2 : ℝ) ^ p) ((3 / 2 : ℝ) ^ p) * a ^ p := by
  have hb : 0 < b := by linarith
  rcases le_total p 0 with hle | hge
  · calc b ^ p ≤ (1 / 2 * a) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hle
      _ = (1 / 2 : ℝ) ^ p * a ^ p := Real.mul_rpow (by positivity) ha.le
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc b ^ p ≤ (3 / 2 * a) ^ p := Real.rpow_le_rpow hb.le hhi hge
      _ = (3 / 2 : ℝ) ^ p * a ^ p := Real.mul_rpow (by positivity) ha.le
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Mean-value bound on `fderiv ℝ f (x + e x) - fderiv ℝ f x` for a symbol `f - c = O₂(‖x‖ ^ ℓ)`
and a perturbation `e = O_k(‖x‖ ^ σ)` with `σ < 1`. -/
theorem IsSymbolAtInfinity.isBigO_fderiv_id_add_sub_fderiv {k : ℕ} {ℓ σ : ℝ} {c : F} {f : E → F}
    {e : E → E} (hf : IsSymbolAtInfinity 2 ℓ fun x ↦ f x - c)
    (he : IsSymbolAtInfinity k σ e) (hσ1 : σ < 1) :
    (fun x ↦ fderiv ℝ f (x + e x) - fderiv ℝ f x) =O[cobounded E]
      fun x ↦ ‖x‖ ^ (σ + ℓ - 2) := by
  have hDf : IsSymbolAtInfinity 1 (ℓ - 1) (fderiv ℝ f) := hf.fderiv_of_sub
  have hD2f : fderiv ℝ (fderiv ℝ f) =O[cobounded E] fun x ↦ ‖x‖ ^ (ℓ - 2) := by
    simpa [sub_sub, one_add_one_eq_two] using hDf.fderiv.isBigO
  obtain ⟨C₂, hC₂⟩ := hD2f.bound
  obtain ⟨Ce, hCe⟩ := he.isBigO.bound
  obtain ⟨R₀, -, hR₀⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).mem_iff.1
      ((hDf.eventually_differentiableAt le_rfl).and hC₂)
  set K : ℝ := max ((1 / 2 : ℝ) ^ (ℓ - 2)) ((3 / 2 : ℝ) ^ (ℓ - 2))
  refine IsBigO.of_bound (|C₂| * K * Ce) ?_
  filter_upwards [he.eventually_norm_le_half hσ1, hCe,
    eventually_cobounded_le_norm (E := E) (max (2 * R₀ + 1) 1)] with x hxh hxe hxR
  have hx0 : 0 < ‖x‖ := by linarith [le_max_right (2 * R₀ + 1) 1]
  have hseg : ∀ y ∈ segment ℝ x (x + e x),
      y ∈ (Metric.closedBall (0 : E) R₀)ᶜ ∧ ‖x‖ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 2 * ‖x‖ := fun y hy ↦ by
    have hdist : ‖y - x‖ ≤ ‖e x‖ := by
      simpa [dist_eq_norm, add_sub_cancel_left] using
        Metric.mem_closedBall.mp (segment_subset_closedBall_left x (x + e x) hy)
    exact ⟨by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
              linarith [norm_sub_norm_le x y, norm_sub_rev x y, le_max_left (2 * R₀ + 1) 1],
      by linarith [norm_sub_norm_le x y, norm_sub_rev x y], by linarith [norm_sub_norm_le y x]⟩
  have hmvt := (convex_segment x (x + e x)).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ f) (C := |C₂| * K * ‖x‖ ^ (ℓ - 2))
    (fun y hy ↦ (hR₀ (hseg y hy).1).1) (fun y hy ↦ ?_)
    (left_mem_segment ℝ x (x + e x)) (right_mem_segment ℝ x (x + e x))
  · rw [add_sub_cancel_left] at hmvt
    have hpow : ‖x‖ ^ (ℓ - 2) * ‖x‖ ^ σ = ‖x‖ ^ (σ + ℓ - 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hxe ⊢
    calc ‖fderiv ℝ f (x + e x) - fderiv ℝ f x‖
        ≤ |C₂| * K * ‖x‖ ^ (ℓ - 2) * ‖e x‖ := hmvt
      _ ≤ |C₂| * K * ‖x‖ ^ (ℓ - 2) * (Ce * ‖x‖ ^ σ) := by gcongr
      _ = |C₂| * K * Ce * ‖x‖ ^ (σ + ℓ - 2) := by rw [← hpow]; ring
  · obtain ⟨hymem, hylow, hyhi⟩ := hseg y hy
    have hbd := (hR₀ hymem).2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)] at hbd
    calc ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C₂ * ‖y‖ ^ (ℓ - 2) := hbd
      _ ≤ |C₂| * (K * ‖x‖ ^ (ℓ - 2)) := mul_le_mul (le_abs_self C₂)
          (rpow_le_max_mul_rpow hx0 hylow hyhi) (Real.rpow_nonneg (norm_nonneg y) _)
          (abs_nonneg C₂)
      _ = |C₂| * K * ‖x‖ ^ (ℓ - 2) := by ring

/-- For a symbol `f - c = O₂(‖x‖ ^ ℓ)` and a perturbation `e = O_{k+1}(‖x‖ ^ σ)` with `σ < 1`, the
derivative of `y ↦ f (y + e y)` differs from that of `f` by `O(‖x‖ ^ (σ + ℓ - 2))`. -/
theorem IsSymbolAtInfinity.isBigO_fderiv_comp_id_add_sub {k : ℕ} {ℓ σ : ℝ} {c : F} {f : E → F}
    {e : E → E} (hf : IsSymbolAtInfinity 2 ℓ fun x ↦ f x - c)
    (he : IsSymbolAtInfinity (k + 1) σ e) (hσ1 : σ < 1) :
    (fun x ↦ fderiv ℝ (fun y ↦ f (y + e y)) x - fderiv ℝ f x) =O[cobounded E]
      fun x ↦ ‖x‖ ^ (σ + ℓ - 2) := by
  have hΘ := he.isTheta_norm_id_add hσ1
  have hlim := he.tendsto_id_add_cobounded hσ1
  have h1 : (fun x ↦ fderiv ℝ f (x + e x)) =O[cobounded E] fun x ↦ ‖x‖ ^ (ℓ - 1) :=
    (hf.fderiv_of_sub.isBigO.comp_tendsto hlim).trans
      (hΘ.rpow (r := ℓ - 1) (.of_forall fun _ ↦ norm_nonneg _)
        (.of_forall fun _ ↦ norm_nonneg _)).isBigO
  have hterm2 : (fun x ↦ (fderiv ℝ f (x + e x)).comp (fderiv ℝ e x)) =O[cobounded E]
      fun x ↦ ‖x‖ ^ (σ + ℓ - 2) :=
    (isBoundedBilinearMap_comp.isBigO_comp.trans
      (h1.norm_left.mul he.fderiv.isBigO.norm_left)).trans_eventuallyEq <|
        (norm_rpow_mul_eventuallyEq_cobounded (ℓ - 1) (σ - 1)).mono fun _ hx ↦ by
          dsimp only at hx ⊢
          rw [hx]; congr 1; ring
  refine ((hf.isBigO_fderiv_id_add_sub_fderiv he hσ1).add hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hlim.eventually (hf.eventually_differentiableAt one_le_two),
    he.eventually_differentiableAt (Nat.succ_le_succ (Nat.zero_le k))] with x hfx hex
  have hfx' : DifferentiableAt ℝ f (x + e x) := by simpa using hfx.add_const c
  have hcomp : HasFDerivAt (fun y ↦ f (y + e y))
      ((fderiv ℝ f (x + e x)).comp (ContinuousLinearMap.id ℝ _ + fderiv ℝ e x)) x :=
    hfx'.hasFDerivAt.comp x ((hasFDerivAt_id x).add hex.hasFDerivAt)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]
  abel

/-- Product-rule derivative estimate at infinity for two real-valued functions. -/
theorem isBigO_fderiv_mul_rpow {u v : E → ℝ} {α β : ℝ}
    (hud : ∀ᶠ x in cobounded E, DifferentiableAt ℝ u x)
    (hvd : ∀ᶠ x in cobounded E, DifferentiableAt ℝ v x)
    (hu0 : u =O[cobounded E] fun x ↦ ‖x‖ ^ α)
    (hu1 : fderiv ℝ u =O[cobounded E] fun x ↦ ‖x‖ ^ (α - 1))
    (hv0 : v =O[cobounded E] fun x ↦ ‖x‖ ^ β)
    (hv1 : fderiv ℝ v =O[cobounded E] fun x ↦ ‖x‖ ^ (β - 1)) :
    fderiv ℝ (fun x ↦ u x * v x) =O[cobounded E] fun x ↦ ‖x‖ ^ (α + β - 1) := by
  have h1 : (fun x ↦ u x • fderiv ℝ v x) =O[cobounded E] fun x ↦ ‖x‖ ^ (α + β - 1) :=
    (hu0.smul hv1).trans_eventuallyEq <|
      (norm_rpow_mul_eventuallyEq_cobounded α (β - 1)).mono fun _ hx ↦ by
        dsimp only at hx ⊢
        rw [smul_eq_mul, hx]; congr 1; ring
  have h2 : (fun x ↦ v x • fderiv ℝ u x) =O[cobounded E] fun x ↦ ‖x‖ ^ (α + β - 1) :=
    (hv0.smul hu1).trans_eventuallyEq <|
      (norm_rpow_mul_eventuallyEq_cobounded β (α - 1)).mono fun _ hx ↦ by
        dsimp only at hx ⊢
        rw [smul_eq_mul, hx]; congr 1; ring
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hud, hvd] with x hu hv
  exact (fderiv_fun_mul hu hv).symm

end TauCeti

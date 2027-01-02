/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Data.Set.Card.Multiplicity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import TauCeti.Topology.Algebra.Module.LocalFactorization

/-!
# The analytic order of products, power maps and derivatives

Extensions of Mathlib's analytic-order calculus: `analyticOrderNatAt` respects eventual equality,
the order is additive over finite products of analytic functions, a product of linear factors with
distinct roots has order `1` at each root, composing with `q ↦ q ^ N` at `0` for `N > 0` multiplies
the order of a function analytic at `0` by `N`, and the power map `w ↦ w ^ m` recentred at `0` has
order `m` there for `m ≠ 0`. For `f` analytic at `x`, the recentred function `f · - f x` has order
`1` at `x` exactly when `deriv f x ≠ 0`. Among functions analytic at `z₀`, the order is monotone
under domination (`=O`), hence invariant under equivalence up to constant factors (`=Θ`) and
characterized by comparison with the powers `(z - z₀) ^ n`. For `f` analytic at a zero `a`, the
divided difference `dslope f a` has order one less than `f`. The order is finite at a point with a
punctured neighbourhood free of zeros, in particular wherever the zeros nearby are confined to a
finite set, and, over a connected, locally connected field, at every point of an open set on
which the function is analytic with compact zero set. If `σ` is analytic at `z` of finite
order `n` and `Φ` is a scalar factor continuous and nonzero at `z`, then `Φ • σ` factors near `z`
as `(w - z) ^ n • v w` with `v` continuous and nonzero at `z`, and `n` is the only exponent of
such a factorization off `z`, even among integer exponents
(`ContinuousAt.eq_of_frequently_sub_zpow_smul_eq`). The finiteness of the zero set itself on a
compact is `AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact`, provided by
`TauCeti.Analysis.Analytic.IsolatedZeros`, which mentions no order.

Composing with an analytic map or applying an analytic family of continuous linear maps
cannot decrease the analytic order.

## Main declarations

* `TauCeti.exists_analyticOrderAt_monomial_sub_eq_min`: outside at most two scalar
  coefficients, subtraction of a scalar monomial has the minimum of the two orders.
* `TauCeti.analyticOrderNatAt_congr`: eventual equality preserves the natural analytic order.
* `AnalyticAt.analyticOrderAt_le_comp`: analytic reparametrization cannot decrease the order.
* `AnalyticAt.analyticOrderAt_le_clm_apply`: an analytic family of continuous linear maps
  cannot decrease the order of a vector-valued germ.
* `TauCeti.analyticOrderAt_prod`: for functions `F i` analytic at `z₀`, the order of `∏ i ∈ s, F i`
  is the sum over `i ∈ s` of the orders.
* `TauCeti.analyticOrderAt_sub_pow_smul`: for `f` analytic at `z₀`, multiplication by
  `(· - z₀) ^ n` adds `n` to the order.
* `TauCeti.analyticOrderAt_prod_sub_pow`: the polynomial `∏ a ∈ s, (z - a) ^ m a` has order `m z`
  at each `z ∈ s` and order `0` elsewhere.
* `TauCeti.analyticOrderAt_prod_sub_of_injOn`: a product of linear factors `∏ i ∈ s, (z - r i)`
  with distinct roots has order `1` at each root.
* `TauCeti.analyticOrderAt_comp_pow_zero`: for `f` analytic at `0` and `N > 0`, the order of
  `q ↦ f (q ^ N)` at `0` is `N` times the order of `f` at `0`.
* `TauCeti.analyticOrderAt_pow_sub_zero_pow`: the order of `w ↦ w ^ m - 0 ^ m` at `0` is `m`
  for `m ≠ 0`.
* `AnalyticAt.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero`: for `f` analytic at `x`,
  `f · - f x` has order `1` at `x` exactly when `deriv f x ≠ 0`, the `iff` form of Mathlib's
  `AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`.
* `TauCeti.analyticOrderAt_eq_one_iff`: a simple zero is a zero at which the function is
  analytic and its derivative is nonzero.
* `AnalyticAt.analyticOrderAt_le_of_isBigO` and `AnalyticAt.analyticOrderAt_eq_of_isTheta`: an
  analytic function dominated by `f` vanishes to at least the order of `f`, so analytic functions
  equivalent up to constant factors have the same order.
* `AnalyticAt.natCast_le_analyticOrderAt_of_eventually_eq_pow_smul`: for `g` analytic at `z₀`,
  a factorization `g z = (z - z₀) ^ n • u z` with `u` continuous at `z₀` forces order at least `n`.
* `AnalyticAt.natCast_le_analyticOrderAt_iff_isBigO`,
  `AnalyticAt.analyticOrderAt_eq_natCast_iff_isTheta`, and
  `AnalyticAt.analyticOrderAt_eq_top_iff_forall_isBigO`: an analytic function has order at least `n`
  exactly when it is `O((z - z₀) ^ n)`, order `n` exactly when it is comparable to `(z - z₀) ^ n`,
  and infinite order exactly when it is `O((z - z₀) ^ n)` for every `n`.
* `AnalyticAt.isBigO_pow_succ_of_isLittleO_pow`: an analytic function that is `o((z - z₀) ^ m)` is
  `O((z - z₀) ^ (m + 1))`.
* `TauCeti.isLittleO_sub_pow_sub_one_of_le_analyticOrderAt`: a function of analytic order at least
  `T ≥ 1` at `z₀` satisfies `g w - g z₀ = o(‖w - z₀‖ ^ (T - 1))`.
* `TauCeti.isTheta_pow_sub_pow_sub_iff`: powers of `z - z₀` of different exponents are not
  comparable near `z₀`.
* `AnalyticAt.analyticOrderAt_fun_smul_of_ne_zero` and
  `AnalyticAt.analyticOrderAt_fun_mul_of_ne_zero`: scaling or multiplying by an analytic unit
  preserves extended analytic order.
* `AnalyticAt.analyticOrderAt_dslope_add_one`: for `f` analytic at a zero `a`, the divided
  difference `dslope f a` has order one less than `f` at `a`.
* `TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero`: a function with no zero in a punctured
  ball has finite order at its centre.
* `TauCeti.analyticOrderAt_ne_top_of_zeros_subset`: if the zeros in an open set `U` lie in a
  finite set, the order is finite at every point of `U`.
* `AnalyticOnNhd.analyticOrderAt_ne_top_of_isCompact`,
  `AnalyticOnNhd.one_le_analyticOrderNatAt_of_isCompact`: over a connected, locally connected
  field, an analytic function on an open set with compact zero set has finite order at every
  point, and positive finite order at each of its zeros.
* `AnalyticOnNhd.analyticOrderAt_ne_top_of_exists_ne_zero`: an analytic function on a preconnected
  set that is nonzero at some point of the set has finite order at every point of it.
* `TauCeti.exists_analyticOrderAt_eq_encard`: the zeros of a function in a set can be listed with
  multiplicity.
* `ContinuousAt.exists_eventually_smul_eq_sub_pow_smul`,
  `ContinuousAt.eq_of_eventually_smul_eq_sub_zpow_smul`: for `Φ` continuous and nonzero at `z` and
  `σ` analytic at `z` of finite order `n`, `Φ • σ` factors with exponent `n` and a factor
  continuous and nonzero at `z`, and every such factorization off `z` has exponent `n`.

## References

* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft from which this file ports the eventual-equality,
  product, power-map and derivative lemmas onto the current Mathlib pin.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {z₀ : 𝕜}

/-- Functions that agree near a point have the same natural analytic order there. -/
theorem analyticOrderNatAt_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f g : 𝕜 → E} (hfg : f =ᶠ[𝓝 z₀] g) :
    analyticOrderNatAt f z₀ = analyticOrderNatAt g z₀ := by
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hfg]

section LinearMaps

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pullback by an analytic function cannot decrease the vanishing order of a germ. -/
theorem _root_.AnalyticAt.analyticOrderAt_le_comp {a : 𝕜} {g : 𝕜 → 𝕜}
    (hg : AnalyticAt 𝕜 g a) (f : 𝕜 → F) :
    analyticOrderAt f (g a) ≤ analyticOrderAt (f ∘ g) a := by
  by_cases hf : AnalyticAt 𝕜 f (g a)
  · rw [hf.analyticOrderAt_comp hg]
    apply le_mul_of_one_le_right'
    exact Order.one_le_iff_pos.mpr <| pos_iff_ne_zero.mpr <|
      (hg.sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _)
  · rw [analyticOrderAt_of_not_analyticAt hf]
    exact zero_le

/-- Applying an analytic family of continuous linear maps cannot decrease the vanishing
order of a vector-valued germ. -/
theorem _root_.AnalyticAt.analyticOrderAt_le_clm_apply {a : 𝕜} {B : 𝕜 → F →L[𝕜] G}
    (hB : AnalyticAt 𝕜 B a) (f : 𝕜 → F) :
    analyticOrderAt f a ≤ analyticOrderAt (fun z ↦ B z (f z)) a := by
  by_cases hf : AnalyticAt 𝕜 f a
  · refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
    obtain ⟨u, hu, he⟩ := (natCast_le_analyticOrderAt hf).mp hn
    refine (natCast_le_analyticOrderAt (hB.clm_apply hf)).mpr ⟨_, hB.clm_apply hu, ?_⟩
    filter_upwards [he] with z hz using by rw [hz, map_smul]
  · rw [analyticOrderAt_of_not_analyticAt hf]
    exact zero_le

end LinearMaps

/-- The order is additive when taking a finite product of analytic functions. -/
theorem analyticOrderAt_prod {ι : Type*} {s : Finset ι} {F : ι → 𝕜 → 𝕜}
    (hF : ∀ i ∈ s, AnalyticAt 𝕜 (F i) z₀) :
    analyticOrderAt (∏ i ∈ s, F i) z₀ = ∑ i ∈ s, analyticOrderAt (F i) z₀ := by
  induction s using Finset.cons_induction with
  | empty => simp [analyticOrderAt_eq_zero]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      analyticOrderAt_mul (hF a (Finset.mem_cons_self a s))
        (Finset.analyticAt_prod _ fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)]

/-- Multiplication by a centered monomial adds its degree to the order of an analytic germ,
including when the germ vanishes identically. -/
theorem analyticOrderAt_sub_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {z₀ : 𝕜} (n : ℕ) {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f z₀) :
    analyticOrderAt (𝕜 := 𝕜) ((· - z₀) ^ n • f) z₀ = ↑n + analyticOrderAt f z₀ := by
  rw [analyticOrderAt_smul (by fun_prop) hf, analyticOrderAt_centeredMonomial]

/-- The analytic order of the polynomial `∏ a ∈ s, (z - a) ^ m a` at `z` is `m z` if `z ∈ s`, and
`0` otherwise. -/
theorem analyticOrderAt_prod_sub_pow [DecidableEq 𝕜] (s : Finset 𝕜) (m : 𝕜 → ℕ) (z : 𝕜) :
    analyticOrderAt (∏ a ∈ s, (· - a) ^ m a) z = if z ∈ s then (m z : ℕ∞) else 0 := by
  rw [analyticOrderAt_prod fun a _ ↦ by fun_prop]
  have hterm (a : 𝕜) : analyticOrderAt ((· - a) ^ m a) z = if z = a then (m a : ℕ∞) else 0 := by
    rw [analyticOrderAt_pow (by fun_prop)]
    split_ifs with h
    · subst h
      simp
    · simp [analyticOrderAt_id_sub_const_of_ne h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]

/-- A product of linear factors `∏ i ∈ s, (z - r i)` with distinct roots `r i` vanishes to order
exactly `1` at each of its roots. -/
theorem analyticOrderAt_prod_sub_of_injOn {ι : Type*} {s : Finset ι} {r : ι → 𝕜}
    (hr : Set.InjOn r s) {j : ι} (hj : j ∈ s) :
    analyticOrderAt (fun z ↦ ∏ i ∈ s, (z - r i)) (r j) = 1 := by
  classical
  have hP : AnalyticAt 𝕜 (fun z ↦ ∏ i ∈ s, (z - r i)) (r j) := by fun_prop
  refine (hP.analyticOrderAt_eq_natCast (n := 1)).2
    ⟨fun z ↦ ∏ i ∈ s.erase j, (z - r i), by fun_prop, ?_, .of_forall fun z ↦ ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun i hi ↦ sub_ne_zero.2 fun h ↦ ?_
    exact Finset.ne_of_mem_erase hi (hr (Finset.mem_of_mem_erase hi) hj h.symm)
  · rw [← Finset.mul_prod_erase _ _ hj, pow_one, smul_eq_mul]

/-- For `f` analytic at `0` and `N > 0`, the analytic order of `q ↦ f (q ^ N)` at `0` is `N` times
the analytic order of `f` at `0`. For `N = 0` this fails when `f 1 = 0` and `f 0 ≠ 0`, since the
composite is then zero, of order `⊤`. -/
lemma analyticOrderAt_comp_pow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) {N : ℕ} (hN : 0 < N) :
    analyticOrderAt (fun q : 𝕜 ↦ f (q ^ N)) 0 = analyticOrderAt f 0 * N := by
  set g : 𝕜 → 𝕜 := fun q ↦ q ^ N with hg_def
  have hzero : g 0 = 0 := zero_pow hN.ne'
  have h_sub_eq : (fun x : 𝕜 ↦ g x - 0) = (id : 𝕜 → 𝕜) ^ N := funext fun x ↦ by simp [hg_def]
  -- The composite is definitionally the power lambda; `show … from rfl` records the
  -- identification once so the composition rule applies.
  rw [show (fun q : 𝕜 ↦ f (q ^ N)) = f ∘ g from rfl,
    AnalyticAt.analyticOrderAt_comp (hzero.symm ▸ hf) (analyticAt_id.pow N), hzero, h_sub_eq,
    analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]
  simp

/-- The power map `w ↦ w ^ m`, recentred at `0`, has analytic order `m` at `0` when `m ≠ 0`. -/
theorem analyticOrderAt_pow_sub_zero_pow {m : ℕ} (hm : m ≠ 0) :
    analyticOrderAt (fun w : 𝕜 ↦ w ^ m - 0 ^ m) 0 = m := by
  have hpow : (fun w : 𝕜 ↦ w ^ m - 0 ^ m) = (· - 0) ^ m := funext fun w ↦ by simp [zero_pow hm]
  rw [hpow, analyticOrderAt_centeredMonomial]

/-- A function analytic at `x` has a simple zero of `f · - f x` at `x` exactly when its
derivative at `x` does not vanish: the `iff` form of Mathlib's
`AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`. -/
theorem _root_.AnalyticAt.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (hf : AnalyticAt 𝕜 f x) :
    analyticOrderAt (f · - f x) x = 1 ↔ deriv f x ≠ 0 := by
  refine ⟨fun h => ?_, hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero⟩
  obtain ⟨g, hg, hgx, hfg⟩ := (AnalyticAt.analyticOrderAt_eq_natCast (hf.sub analyticAt_const)).1
    (h.trans Nat.cast_one.symm)
  have hd : HasDerivAt f (g x) x := by
    have h1 := (HasDerivAt.fun_smul ((hasDerivAt_id x).sub_const x)
      hg.differentiableAt.hasDerivAt).add_const (f x)
    simp only [id_eq, sub_self, zero_smul, zero_add, one_smul] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hfg] with z hz
    simp only [pow_one, Pi.sub_apply] at hz
    simp [← hz]
  rwa [hd.deriv]

/-- A function has analytic order one at `x` exactly when it is analytic at `x`, vanishes
there and has nonzero derivative there. -/
theorem analyticOrderAt_eq_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {x : 𝕜} :
    analyticOrderAt f x = 1 ↔ AnalyticAt 𝕜 f x ∧ f x = 0 ∧ deriv f x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨hf, h0⟩ := analyticOrderAt_ne_zero.1 (h.trans_ne one_ne_zero)
    exact ⟨hf, h0, hf.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.1 (by simpa [h0] using h)⟩
  · rintro ⟨hf, h0, hd⟩
    exact hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd

/-- A function analytic at `z₀` and dominated there by `f` vanishes to at least the order of `f`
at `z₀`. No analyticity of `f` is needed: a non-analytic `f` has order `0`. -/
theorem _root_.AnalyticAt.analyticOrderAt_le_of_isBigO {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → E} {g : 𝕜 → F}
    (hg : AnalyticAt 𝕜 g z₀) (hgf : g =O[𝓝 z₀] f) :
    analyticOrderAt f z₀ ≤ analyticOrderAt g z₀ := by
  by_cases hf : AnalyticAt 𝕜 f z₀
  swap
  · simp [analyticOrderAt_of_not_analyticAt hf]
  by_cases hftop : analyticOrderAt f z₀ = ⊤
  · -- a function dominated by one vanishing near `z₀` vanishes near `z₀`
    rw [hftop, top_le_iff, analyticOrderAt_eq_top]
    exact Asymptotics.isBigO_zero_right_iff.1
      (hgf.trans_eventuallyEq (analyticOrderAt_eq_top.1 hftop))
  by_cases hgtop : analyticOrderAt g z₀ = ⊤
  · simp [hgtop]
  rw [← Nat.cast_analyticOrderNatAt hftop, ← Nat.cast_analyticOrderNatAt hgtop, Nat.cast_le]
  by_contra! hlt
  -- otherwise `(z - z₀) ^ b`, for `b` the order of `g`, would be negligible compared to itself
  have hpow : (fun z => (z - z₀) ^ analyticOrderNatAt f z₀) =o[𝓝 z₀]
      fun z => (z - z₀) ^ analyticOrderNatAt g z₀ :=
    Asymptotics.isLittleO_norm_norm.1 <| by
      simpa only [norm_pow] using Asymptotics.isLittleO_pow_sub_pow_sub z₀ hlt
  refine Asymptotics.isLittleO_irrefl' ?_ <|
    ((hg.isTheta_pow_sub hgtop).symm.isBigO.trans hgf).trans_isLittleO
      ((hf.isTheta_pow_sub hftop).isBigO.trans_isLittleO hpow)
  exact ((eventually_nhdsWithin_of_forall (s := {z₀}ᶜ) fun z hz =>
    norm_ne_zero_iff.2 (pow_ne_zero _ (sub_ne_zero.2 hz))).frequently).filter_mono
      nhdsWithin_le_nhds

/-- A function analytic at `z₀` that factors near `z₀` as `(z - z₀) ^ n • u z`, with `u` only
continuous at `z₀`, vanishes to order at least `n` there. Mathlib's `natCast_le_analyticOrderAt`
characterizes the order by such factorizations with an analytic factor `u`. -/
theorem _root_.AnalyticAt.natCast_le_analyticOrderAt_of_eventually_eq_pow_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g u : 𝕜 → E} {n : ℕ} (hg : AnalyticAt 𝕜 g z₀)
    (hu : ContinuousAt u z₀) (h : ∀ᶠ z in 𝓝 z₀, g z = (z - z₀) ^ n • u z) :
    (n : ℕ∞) ≤ analyticOrderAt g z₀ := by
  have hO : g =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n :=
    Asymptotics.IsBigO.congr' (by
      simpa only [smul_eq_mul, mul_one] using
        (Asymptotics.isBigO_refl (fun z ↦ (z - z₀) ^ n) (𝓝 z₀)).smul
          (hu.norm.isBoundedUnder_le.isBigO_one 𝕜 (f := u)))
      (h.mono fun z hz ↦ hz.symm) EventuallyEq.rfl
  have hle := hg.analyticOrderAt_le_of_isBigO hO
  rwa [← Pi.pow_def, analyticOrderAt_centeredMonomial] at hle

/-- Two functions analytic at `z₀` that are equivalent up to constant factors near `z₀` vanish to
the same order there. -/
theorem _root_.AnalyticAt.analyticOrderAt_eq_of_isTheta {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → E} {g : 𝕜 → F}
    (hf : AnalyticAt 𝕜 f z₀) (hg : AnalyticAt 𝕜 g z₀) (hfg : f =Θ[𝓝 z₀] g) :
    analyticOrderAt f z₀ = analyticOrderAt g z₀ :=
  le_antisymm (hg.analyticOrderAt_le_of_isBigO hfg.2) (hf.analyticOrderAt_le_of_isBigO hfg.isBigO)

/-- A function analytic at `z₀` vanishes to order at least `n` there exactly when it is
`O(‖z - z₀‖ⁿ)` near `z₀`. -/
theorem _root_.AnalyticAt.natCast_le_analyticOrderAt_iff_isBigO {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f z₀) {n : ℕ} :
    (n : ℕ∞) ≤ analyticOrderAt f z₀ ↔ f =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).1 h
    refine Asymptotics.IsBigO.congr' ?_ (hfg.mono fun _ hz ↦ hz.symm) EventuallyEq.rfl
    simpa only [smul_eq_mul, mul_one] using
      (Asymptotics.isBigO_refl (fun z ↦ (z - z₀) ^ n) (𝓝 z₀)).smul
        (hg.continuousAt.norm.isBoundedUnder_le.isBigO_one 𝕜)
  · have hn : analyticOrderAt (fun z ↦ (z - z₀) ^ n) z₀ = n := analyticOrderAt_centeredMonomial
    exact hn ▸ hf.analyticOrderAt_le_of_isBigO h

/-- A function analytic at `z₀` has order `n` there exactly when its size is comparable to
`‖z - z₀‖ ^ n` near `z₀`. -/
theorem _root_.AnalyticAt.analyticOrderAt_eq_natCast_iff_isTheta {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f z₀) {n : ℕ} :
    analyticOrderAt f z₀ = n ↔ f =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htop : analyticOrderAt f z₀ ≠ ⊤ := by simp [h]
    have hn : analyticOrderNatAt f z₀ = n := by
      exact_mod_cast (Nat.cast_analyticOrderNatAt htop).trans h
    simpa [hn] using hf.isTheta_pow_sub htop
  · rw [hf.analyticOrderAt_eq_of_isTheta (by fun_prop) h]
    exact analyticOrderAt_centeredMonomial

/-- A function analytic at `z₀` that is `o((z - z₀) ^ m)` near `z₀` is `O((z - z₀) ^ (m + 1))`. -/
theorem _root_.AnalyticAt.isBigO_pow_succ_of_isLittleO_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f z₀) {m : ℕ}
    (h : f =o[𝓝 z₀] fun z ↦ (z - z₀) ^ m) : f =O[𝓝 z₀] fun z ↦ (z - z₀) ^ (m + 1) := by
  have h1 := hf.natCast_le_analyticOrderAt_iff_isBigO.2 h.isBigO
  -- The order is not `m`: otherwise `(z - z₀) ^ m` would be negligible compared to itself.
  have h2 : analyticOrderAt f z₀ ≠ m := fun hm ↦ by
    have hΘ := hf.analyticOrderAt_eq_natCast_iff_isTheta.1 hm
    refine Asymptotics.isLittleO_irrefl' ?_ (hΘ.symm.isBigO.trans_isLittleO h)
    exact ((eventually_nhdsWithin_of_forall (s := {z₀}ᶜ) fun z hz ↦
      norm_ne_zero_iff.2 (pow_ne_zero m (sub_ne_zero.2 hz))).frequently).filter_mono
        nhdsWithin_le_nhds
  refine hf.natCast_le_analyticOrderAt_iff_isBigO.1 ?_
  exact_mod_cast Order.add_one_le_of_lt (lt_of_le_of_ne h1 h2.symm)

/-- A function analytic at `z₀` vanishes identically near `z₀` exactly when it is `O(‖z - z₀‖ⁿ)`
near `z₀` for every `n`. -/
theorem _root_.AnalyticAt.analyticOrderAt_eq_top_iff_forall_isBigO {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f z₀) :
    analyticOrderAt f z₀ = ⊤ ↔ ∀ n : ℕ, f =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · have h0 : ∀ᶠ z in 𝓝 z₀, f z = 0 := analyticOrderAt_eq_top.1 h
    exact (Asymptotics.isBigO_zero _ _).congr' (h0.mono fun z hz ↦ hz.symm) EventuallyEq.rfl
  · refine ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_
    have hn : analyticOrderAt (fun z ↦ (z - z₀) ^ n) z₀ = n := analyticOrderAt_centeredMonomial
    exact hn ▸ hf.analyticOrderAt_le_of_isBigO (h n)

/-- Powers of `z - z₀` of different exponents are not comparable near `z₀`. -/
theorem isTheta_pow_sub_pow_sub_iff {m n : ℕ} :
    ((fun z ↦ (z - z₀) ^ m) =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n) ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Asymptotics.isTheta_refl _ _⟩
  exact_mod_cast ((analyticAt_id.sub analyticAt_const).pow m).analyticOrderAt_eq_natCast_iff_isTheta
    |>.2 h |>.symm.trans analyticOrderAt_centeredMonomial |>.symm

/-- Scaling by an analytic function nonzero at the centre preserves extended analytic order.
This also respects the convention that a nonanalytic germ has order zero. -/
theorem _root_.AnalyticAt.analyticOrderAt_fun_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {a : 𝕜 → 𝕜} (ha : AnalyticAt 𝕜 a z₀) (ha₀ : a z₀ ≠ 0) (f : 𝕜 → E) :
    analyticOrderAt (fun z ↦ a z • f z) z₀ = analyticOrderAt f z₀ := by
  by_cases hf : AnalyticAt 𝕜 f z₀
  · rw [analyticOrderAt_fun_smul ha hf, ha.analyticOrderAt_eq_zero.2 ha₀, zero_add]
  · have hprod : ¬ AnalyticAt 𝕜 (fun z ↦ a z • f z) z₀ := by
      intro h
      apply hf
      refine ((ha.inv ha₀).fun_smul h).congr ?_
      filter_upwards [ha.continuousAt.eventually_ne ha₀] with z hz
      exact inv_smul_smul₀ hz _
    rw [analyticOrderAt_of_not_analyticAt hprod, analyticOrderAt_of_not_analyticAt hf]

/-- Multiplying by an analytic function nonzero at the centre preserves extended analytic
order. This is the scalar case of `AnalyticAt.analyticOrderAt_fun_smul_of_ne_zero`. -/
theorem _root_.AnalyticAt.analyticOrderAt_fun_mul_of_ne_zero {a : 𝕜 → 𝕜}
    (ha : AnalyticAt 𝕜 a z₀) (ha₀ : a z₀ ≠ 0) (f : 𝕜 → 𝕜) :
    analyticOrderAt (fun z ↦ a z * f z) z₀ = analyticOrderAt f z₀ :=
  ha.analyticOrderAt_fun_smul_of_ne_zero ha₀ f

/-- At a zero `a` of an analytic function `f`, the divided difference `dslope f a` vanishes to
order one less than `f` at `a`. -/
theorem _root_.AnalyticAt.analyticOrderAt_dslope_add_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : 𝕜} (hf : AnalyticAt 𝕜 f a) (ha : f a = 0) :
    analyticOrderAt (dslope f a) a + 1 = analyticOrderAt f a := by
  have hfa : ((· - a) • dslope f a) = f := funext fun z ↦ sub_smul_dslope_of_zero ha z
  calc analyticOrderAt (dslope f a) a + 1
      = analyticOrderAt ((· - a) • dslope f a) a := by
        rw [analyticOrderAt_smul (by fun_prop) (hf.dslope a), analyticOrderAt_id_sub_const_self,
          add_comm]
    _ = analyticOrderAt f a := by rw [hfa]

/-- **A function with no zero off the centre does not vanish identically there.** If `f` is
nonzero at every point of an open ball of positive radius other than its centre `z₀`, then `f`
has finite analytic order at `z₀`.

Nothing is assumed about `f z₀`, which may or may not be zero, nor about analyticity of `f`. -/
theorem analyticOrderAt_ne_top_of_forall_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hzf : ∀ z ∈ Metric.ball z₀ ρ, z ≠ z₀ → f z ≠ 0) : analyticOrderAt f z₀ ≠ ⊤ := fun h ↦
  have hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 :=
    eventually_nhdsWithin_iff.mpr <| mem_of_superset (Metric.ball_mem_nhds z₀ hρ) fun z hz ↦
      hzf z hz
  (hne.and (nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp h))).exists.elim fun _ h ↦ h.1 h.2

/-- **A function whose zeros are confined to a finite set has finite order.** If every zero of `f`
in an open set `U` lies in a finite set `S`, then `f` does not vanish identically near any point
of `U`, so `analyticOrderAt f z₀ ≠ ⊤` there.

The point `z₀` itself is allowed to be a zero, indeed to lie in `S`. This is the finite-set form
of `TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero`. -/
theorem analyticOrderAt_ne_top_of_zeros_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜} {S : Finset 𝕜} (hU : IsOpen U) (hz : z₀ ∈ U)
    (hzeros : ∀ w ∈ U, f w = 0 → w ∈ S) : analyticOrderAt f z₀ ≠ ⊤ := by
  -- Deleting `z₀`, the finite set `S` is closed and misses `z₀`, so `U` minus it is an open
  -- neighbourhood of `z₀`; any ball inside it has no zero of `f` off its centre.
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp
    (hU.inter (S.finite_toSet.sdiff (t := {z₀})).isClosed.isOpen_compl) z₀ ⟨hz, by simp⟩
  exact analyticOrderAt_ne_top_of_forall_ne_zero hρ fun w hw hwz hw0 ↦
    (hball hw).2 ⟨hzeros w (hball hw).1 hw0, hwz⟩

/-- **A function with a compact zero set has finite order.** If `f` is analytic on an open set
`U` of a connected, locally connected field and its zero set `{z ∈ U | f z = 0}` is compact, then
`f` has finite order at every point of `U`: otherwise `f` would vanish on the component of `U`
through that point, which would then be a compact open subset of the field. -/
theorem _root_.AnalyticOnNhd.analyticOrderAt_ne_top_of_isCompact [PreconnectedSpace 𝕜]
    [LocallyConnectedSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hK : IsCompact {z ∈ U | f z = 0}) : analyticOrderAt f z₀ ≠ ⊤ := by
  intro htop
  set C := connectedComponentIn U z₀
  have hCU : C ⊆ U := connectedComponentIn_subset U z₀
  have hCK : C ⊆ {z ∈ U | f z = 0} := fun z hz ↦ by
    have : analyticOrderAt f z = ⊤ := by
      by_contra h
      exact (hf.mono hCU).analyticOrderAt_ne_top_of_isPreconnected
        isPreconnected_connectedComponentIn hz (mem_connectedComponentIn hz₀) h htop
    exact ⟨hCU hz, (analyticOrderAt_eq_top.1 this).self_of_nhds⟩
  have hclosed : IsClosed C := by
    refine closure_subset_iff_isClosed.1 ?_
    refine isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hz₀)) ?_
    exact (closure_minimal hCK hK.isClosed).trans fun z hz ↦ hz.1
  have hCuniv : C = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hU.connectedComponentIn⟩ ⟨z₀, mem_connectedComponentIn hz₀⟩
  exact noncompact_univ 𝕜 (hK.of_isClosed_subset isClosed_univ (hCuniv ▸ hCK))

/-- **A zero with a compact zero set has positive finite order.** If `f` is analytic on an open
set `U` of a connected, locally connected field, vanishes at `z₀ ∈ U`, and its zero set
`{z ∈ U | f z = 0}` is compact, then `f` vanishes to a positive natural order at `z₀`. -/
theorem _root_.AnalyticOnNhd.one_le_analyticOrderNatAt_of_isCompact [PreconnectedSpace 𝕜]
    [LocallyConnectedSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf₀ : f z₀ = 0)
    (hK : IsCompact {z ∈ U | f z = 0}) : 1 ≤ analyticOrderNatAt f z₀ := by
  have hnetop := hf.analyticOrderAt_ne_top_of_isCompact hU hz₀ hK
  have : (analyticOrderNatAt f z₀ : ℕ∞) ≠ 0 := by
    rw [Nat.cast_analyticOrderNatAt hnetop]
    exact analyticOrderAt_ne_zero.2 ⟨hf z₀ hz₀, hf₀⟩
  exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this)

/-- An analytic function on a preconnected set has finite order at every point of the set if it is
nonzero at some point of the set. -/
theorem _root_.AnalyticOnNhd.analyticOrderAt_ne_top_of_exists_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜} {z : 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) (h0 : ∃ w ∈ U, f w ≠ 0) (hz : z ∈ U) :
    analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw, hw0⟩ := h0
  refine hf.analyticOrderAt_ne_top_of_isPreconnected hU hw hz ?_
  rw [(hf w hw).analyticOrderAt_eq_zero.2 hw0]
  exact ENat.zero_ne_top

/-- **The zeros of a function with multiplicity**: there is a family `(aᵢ)` of points of `U` in
which each `z ∈ U` occurs exactly `analyticOrderAt f z` times, so infinitely often if the order is
`⊤`. -/
theorem exists_analyticOrderAt_eq_encard.{u} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (U : Set 𝕜) :
    ∃ (ι : Type u) (a : ι → 𝕜), (∀ i, a i ∈ U) ∧
      ∀ z ∈ U, analyticOrderAt f z = {i | a i = z}.encard := by
  simpa only [eq_comm] using U.exists_encard_fiber_eq (analyticOrderAt f)

/-- If `Φ` is continuous and nonzero at `z` and `σ` is analytic at `z` of finite analytic order
`n`, then `Φ • σ` factors near `z` as `(w - z) ^ n • v w` with `v` continuous and nonzero at
`z`. -/
theorem _root_.ContinuousAt.exists_eventually_smul_eq_sub_pow_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : 𝕜 → 𝕜} {σ : 𝕜 → E} {z : 𝕜} {n : ℕ}
    (hΦ : ContinuousAt Φ z) (hΦ₀ : Φ z ≠ 0) (hσ : AnalyticAt 𝕜 σ z)
    (hn : analyticOrderAt σ z = n) :
    ∃ v : 𝕜 → E, ContinuousAt v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, Φ w • σ w = (w - z) ^ n • v w := by
  obtain ⟨g, hg, hg₀, hgσ⟩ := hσ.analyticOrderAt_eq_natCast.mp hn
  refine ⟨fun w ↦ Φ w • g w, hΦ.smul hg.continuousAt, smul_ne_zero hΦ₀ hg₀, ?_⟩
  filter_upwards [hgσ] with w hw
  rw [hw, smul_comm]

/-- Scaling by `Φ` keeps the analytic order of `σ` as the exponent of every local factorization:
for `Φ` continuous and nonzero at `z` and `σ` analytic at `z` of finite analytic order `n`, every
factorization `Φ w • σ w = (w - z) ^ m • v w` off `z`, with `m : ℤ` and `v` continuous and nonzero
at `z`, has `m = n`. -/
theorem _root_.ContinuousAt.eq_of_eventually_smul_eq_sub_zpow_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : 𝕜 → 𝕜} {σ v : 𝕜 → E} {z : 𝕜} {m : ℤ} {n : ℕ}
    (hΦ : ContinuousAt Φ z) (hΦ₀ : Φ z ≠ 0) (hσ : AnalyticAt 𝕜 σ z)
    (hn : analyticOrderAt σ z = n) (hv : ContinuousAt v z) (hv₀ : v z ≠ 0)
    (h : ∀ᶠ w in 𝓝[≠] z, Φ w • σ w = (w - z) ^ m • v w) : m = n := by
  obtain ⟨u, hu, hu₀, hσu⟩ := hΦ.exists_eventually_smul_eq_sub_pow_smul hΦ₀ hσ hn
  refine hv.eq_of_frequently_sub_zpow_smul_eq hv₀ hu hu₀ (Eventually.frequently ?_)
  filter_upwards [h, nhdsWithin_le_nhds hσu] with w hw hw'
  rw [← hw, hw', zpow_natCast]

end TauCeti

/-- A function with analytic order at least `T ≥ 1` at `z₀` satisfies
`g w - g z₀ = o(‖w - z₀‖ ^ (T - 1))` near `z₀`. No analyticity assumption is needed because a
positive `analyticOrderAt` already forces `g` to be analytic and vanish at `z₀`. -/
theorem TauCeti.isLittleO_sub_pow_sub_one_of_le_analyticOrderAt {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : 𝕜 → E}
    {z₀ : 𝕜} {T : ℕ} (hT : 1 ≤ T) (h : (T : ℕ∞) ≤ analyticOrderAt g z₀) :
    Asymptotics.IsLittleO (𝓝 z₀) (fun w ↦ g w - g z₀) (fun w ↦ ‖w - z₀‖ ^ (T - 1)) := by
  have hne : analyticOrderAt g z₀ ≠ 0 := ((Nat.cast_pos.2 hT).trans_le h).ne'
  obtain ⟨hg, hg₀⟩ := analyticOrderAt_ne_zero.1 hne
  have hO : (fun w ↦ g w - g z₀) =O[𝓝 z₀] fun w ↦ ‖w - z₀‖ ^ T := by
    simpa only [hg₀, sub_zero, norm_pow] using
      (hg.natCast_le_analyticOrderAt_iff_isBigO.1 h).norm_right
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_pow_sub z₀ (Nat.sub_lt hT zero_lt_one))

/-- Outside zero and at most one additional scalar, subtracting a function from
a scalar multiple of a monomial has order equal to the minimum of their orders. The
exceptional scalar accounts for cancellation when the two orders coincide. If `f` is not analytic
at `0` the difference is not either, and both orders are `0` by convention. -/
theorem TauCeti.exists_analyticOrderAt_monomial_sub_eq_min {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] (f : 𝕜 → 𝕜) (N : ℕ) :
    ∃ b : 𝕜, ∀ c : 𝕜, c ≠ 0 → c ≠ b →
      analyticOrderAt (fun t ↦ c * t ^ N - f t) 0 = min (N : ℕ∞) (analyticOrderAt f 0) := by
  by_cases hf : AnalyticAt 𝕜 f 0
  swap
  · refine ⟨0, fun c _ _ ↦ ?_⟩
    have hd : ¬ AnalyticAt 𝕜 (fun t ↦ c * t ^ N - f t) 0 := fun h ↦ hf <|
      (((analyticAt_const (v := c)).mul (analyticAt_id.pow N)).sub h).congr
        (.of_forall fun t ↦ by simp)
    rw [analyticOrderAt_of_not_analyticAt hd, analyticOrderAt_of_not_analyticAt hf]
    simp
  have hmono (c : 𝕜) (hc : c ≠ 0) :
      analyticOrderAt (fun t : 𝕜 ↦ c * t ^ N) 0 = N := by
    apply (analyticAt_const.mul (analyticAt_id.pow N)).analyticOrderAt_eq_natCast.2
    exact ⟨fun _ ↦ c, analyticAt_const, hc, .of_forall fun t ↦ by
      simp [smul_eq_mul, mul_comm]⟩
  by_cases heq : analyticOrderAt f 0 = N
  · obtain ⟨g, hg, -, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 heq
    refine ⟨g 0, fun c _ hcb ↦ ?_⟩
    rw [heq, min_self]
    apply ((analyticAt_const.mul (analyticAt_id.pow N)).sub hf).analyticOrderAt_eq_natCast.2
    refine ⟨fun t ↦ c - g t, analyticAt_const.sub hg, sub_ne_zero.2 hcb, ?_⟩
    filter_upwards [hfg] with t ht
    simp only [sub_zero, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] at ht ⊢
    rw [ht]
    ring
  · refine ⟨0, fun c hc _ ↦ ?_⟩
    have hne : analyticOrderAt (fun t : 𝕜 ↦ c * t ^ N) 0 ≠ analyticOrderAt (-f) 0 := by
      simpa [hmono c hc] using Ne.symm heq
    have hsum := analyticOrderAt_add_of_ne hne
    rw [analyticOrderAt_neg, hmono c hc] at hsum
    simpa only [Pi.add_def, Pi.neg_def, sub_eq_add_neg] using hsum

end

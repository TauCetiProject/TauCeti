/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Meromorphic order from limits, bounds and connected sets

A nonzero limit of `(z - c) • f z` at `c` detects an exact simple pole of `f`.
A function bounded on a punctured neighbourhood has nonnegative meromorphic order.
An analytic function on a connected set that is nonzero somewhere has finite meromorphic
order throughout the set. Changing one value of a function preserves its order everywhere,
and translating a periodic function by a period preserves its order.

On a nonempty closed disc `closedBall c R` over `ℝ` or `ℂ` (`RCLike 𝕜`), the boundary point
`c + R` lies on `sphere c R` and `closedBall c R` is convex, hence preconnected. Consequently,
if a meromorphic function on `closedBall c R` has finite meromorphic order at every point of
`sphere c R` — in particular, if an analytic function on `closedBall c R` does not vanish on
`sphere c R` — then `MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected` propagates finite
meromorphic order to every point of `closedBall c R`.

## Main results

* `TauCeti.meromorphicOrderAt_update`: changing a function at one point preserves its order
  at every point.
* `Function.Periodic.meromorphicOrderAt_add`: the order of a periodic function is invariant under
  translation by a period.

* `MeromorphicAt.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul`: a nonzero residue limit
  forces meromorphic order exactly `-1`, and
  `MeromorphicAt.meromorphicOrderAt_lt_zero_iff_of_tendsto_sub_smul`: if the residue limit exists,
  there is a pole if and only if it is nonzero.
* `Filter.BoundedAtFilter.meromorphicOrderAt_nonneg`: boundedness on a punctured neighbourhood
  forces nonnegative meromorphic order.
* `exists_meromorphicOrderAt_eq_neg_succ_of_lt_zero`: a negative meromorphic order is `-(m + 1)`
  for some `m : ℕ`.
* `TauCeti.not_analyticAt_of_meromorphicOrderAt_neg`: a function is not analytic at a pole.
* `TauCeti.eventuallyEq_zero_of_deriv_eventuallyEq_zero_of_meromorphicOrderAt_ne_zero`: in
  characteristic zero, a function of nonzero order whose derivative vanishes near the point vanishes
  near the point.
* `AnalyticOnNhd.meromorphicOrderAt_ne_top_of_exists_ne_zero`: a nonzero value on a connected
  set rules out infinite order throughout the set.
* `AnalyticAt.meromorphicOrderAt_pos_iff_eq_zero`: an analytic function at `x` has positive
  meromorphic order at `x` if and only if `f x = 0`.
* `MeromorphicAt.meromorphicOrderAt_eq_sub_of_lt`: subtracting a function meromorphic at `x` of
  larger order than the difference leaves the order at `x` unchanged.
* `AnalyticAt.meromorphicOrderAt_eq_sub_of_neg`: subtracting a function analytic at `x` leaves a
  negative order at `x` unchanged.
* `MeromorphicOn.meromorphicOrderAt_ne_top_of_forall_mem_sphere`: finite meromorphic order on the
  bounding sphere propagates throughout the closed disc.
* `AnalyticOnNhd.meromorphicOrderAt_ne_top_of_forall_mem_sphere_ne_zero`: an analytic function on
  a closed disc that does not vanish on the bounding sphere has finite meromorphic order throughout
  the closed disc.
* `DifferentiableOn.neg_one_le_meromorphicOrderAt`: for a function differentiable off a closed
  exceptional set, an order bound at a point need only be checked if the point is exceptional.
* `AnalyticAt.meromorphicOrderAt_nonpos_iff`: at a point of analyticity the order is at most `0`
  exactly when the value is nonzero.
* `AnalyticAt.meromorphicOrderAt_fun_sub_nonneg_iff`: subtracting `F` from a function analytic at
  `x` leaves `x` a pole exactly when it is a pole of `F`.
* `MeromorphicAt.meromorphicAt_smul_iff_of_meromorphicOrderAt_ne_top`: a meromorphic scalar factor
  that does not vanish identically does not change whether a function is meromorphic.
* `MeromorphicAt.meromorphicOrderAt_smul_nonpos`,
  `MeromorphicAt.meromorphicOrderAt_smul_nonpos_iff`: when `g • f` has order at most `0`, in terms
  of `g` and `f`.
* `MeromorphicAt.meromorphicOrderAt_smul_of_meromorphicOrderAt_eq_zero`: a meromorphic scalar
  factor of order `0` does not change the order.
* `MeromorphicAt.meromorphicAt_mul_iff_of_meromorphicOrderAt_ne_top`,
  `MeromorphicAt.meromorphicOrderAt_mul_nonpos`, `MeromorphicAt.meromorphicOrderAt_mul_nonpos_iff`,
  `MeromorphicAt.meromorphicOrderAt_mul_of_meromorphicOrderAt_eq_zero`: the same for a product of
  scalar functions.
* `MeromorphicAt.meromorphicOrderAt_smul_nonneg`, `AnalyticAt.meromorphicOrderAt_mul_nonneg_of_le`:
  a product of factors whose orders have a nonnegative sum has nonnegative order; for instance a
  function of order at least `-m` times an analytic function vanishing to order at least `m`.
* `MeromorphicAt.meromorphicOrderAt_nonpos_of_mul_eventuallyEq`: `f` has no zero at `x` when,
  for some `g` analytic at `x`, the product `f * g` agrees near `x` with a function analytic and
  nonzero at `x`.
* `le_meromorphicOrderAt_sum`: a common lower bound on the orders of finitely many meromorphic
  summands bounds the order of their sum.
* `MeromorphicAt.exists_lt_meromorphicOrderAt_sub_mul`: subtracting a suitable multiple of a
  function `g` of finite order at most that of `f` raises the order of `f` above that of `g`.
* `TauCeti.exists_meromorphicOrderAt_sub_sum_mul_nonneg` and
  `TauCeti.eq_zero_of_meromorphicOrderAt_sum_mul_nonneg`: given functions `g j` with a pole of
  order exactly `j + 1` at `x`, the principal part at `x` of a function of order at least `-n` is
  that of a combination `∑_{j < n} c j * g j`, whose coefficients it determines.
-/

public section

/-- Changing a function at one point preserves its meromorphic order at every point. -/
@[simp]
theorem TauCeti.meromorphicOrderAt_update
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [DecidableEq 𝕜] (f : 𝕜 → E) (c : 𝕜) (v : E) (x : 𝕜) :
    meromorphicOrderAt (Function.update f c v) x = meromorphicOrderAt f x :=
  meromorphicOrderAt_congr (Function.update_eventuallyEq_nhdsNE f c x v)

/-- The meromorphic order of a `c`-periodic function agrees at `x + c` and at `x`. -/
theorem Function.Periodic.meromorphicOrderAt_add
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {c : 𝕜} (h : Function.Periodic f c) (x : 𝕜) :
    meromorphicOrderAt f (x + c) = meromorphicOrderAt f x := by
  rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  exact congrArg (meromorphicOrderAt · x) (funext h)

/-- An analytic function on a connected set has finite meromorphic order everywhere
on that set if it is nonzero at some point of the set. -/
theorem AnalyticOnNhd.meromorphicOrderAt_ne_top_of_exists_ne_zero
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {U : Set 𝕜} {f : 𝕜 → E} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsConnected U)
    (h0 : ∃ z ∈ U, f z ≠ 0) {z : 𝕜} (hz : z ∈ U) : meromorphicOrderAt f z ≠ ⊤ := by
  have hfin := (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hU).mp
  have hex : ∃ z : U, meromorphicOrderAt f z ≠ ⊤ := by
    obtain ⟨z, hz, hzero⟩ := h0
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [(hf z hz).meromorphicOrderAt_eq, (hf z hz).analyticOrderAt_eq_zero.mpr hzero]
    simp
  exact hfin hex ⟨z, hz⟩

/-- An analytic function at `x` has positive meromorphic order at `x` if and only if it vanishes
at `x` (including when it vanishes identically near `x`, where the order is `⊤`). -/
@[simp]
theorem AnalyticAt.meromorphicOrderAt_pos_iff_eq_zero
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) :
    0 < meromorphicOrderAt f x ↔ f x = 0 := by
  rw [lt_iff_le_and_ne, and_iff_right hf.meromorphicOrderAt_nonneg, ne_comm,
    hf.meromorphicOrderAt_eq, ← hf.analyticOrderAt_ne_zero]
  cases analyticOrderAt f x <;> simp

/-- If `f - h` has smaller order at `x` than the function `h`, meromorphic at `x`, then `f` has the
order of `f - h` there. This is the difference form of Mathlib's
`meromorphicOrderAt_add_eq_left_of_lt`. -/
theorem MeromorphicAt.meromorphicOrderAt_eq_sub_of_lt
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f h : 𝕜 → E} {x : 𝕜} (hh : MeromorphicAt h x)
    (hlt : meromorphicOrderAt (fun w ↦ f w - h w) x < meromorphicOrderAt h x) :
    meromorphicOrderAt f x = meromorphicOrderAt (fun w ↦ f w - h w) x := by
  have hsum : f = (fun w ↦ f w - h w) + h := by
    funext w
    simp
  conv_lhs => rw [hsum]
  exact meromorphicOrderAt_add_eq_left_of_lt hh hlt

/-- If `h` is analytic at `x` and `f - h` has negative order at `x`, then `f` has the order of
`f - h` there: subtracting an analytic function leaves a pole in place. -/
theorem AnalyticAt.meromorphicOrderAt_eq_sub_of_neg
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f h : 𝕜 → E} {x : 𝕜} (hh : AnalyticAt 𝕜 h x)
    (hneg : meromorphicOrderAt (fun w ↦ f w - h w) x < 0) :
    meromorphicOrderAt f x = meromorphicOrderAt (fun w ↦ f w - h w) x :=
  hh.meromorphicAt.meromorphicOrderAt_eq_sub_of_lt (hneg.trans_le hh.meromorphicOrderAt_nonneg)

open Filter Metric Topology

section SimplePole

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {c : 𝕜}

/-- A meromorphic function has an exact simple pole if multiplying by the displacement from
that point gives a nonzero punctured limit. -/
theorem MeromorphicAt.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (hf : MeromorphicAt f c) {a : E} (ha : a ≠ 0)
    (hlim : Tendsto (fun z ↦ (z - c) • f z) (𝓝[≠] c) (𝓝 a)) :
    meromorphicOrderAt f c = (-1 : ℤ) := by
  have hm : MeromorphicAt (fun z : 𝕜 ↦ z - c) c := by fun_prop
  have h := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm.smul hf)).mp
    ⟨a, ha, hlim⟩
  rw [meromorphicOrderAt_smul hm hf, meromorphicOrderAt_id_sub_const] at h
  exact (WithTop.add_left_inj (by simp : (1 : WithTop ℤ) ≠ ⊤)).mp
    (h.trans (by norm_num : (0 : WithTop ℤ) = 1 + (-1 : ℤ)))

/-- **Detecting a pole by its residue.** Let `f` be meromorphic at `c` and let `(z - c) • f z` have
a punctured limit `a` at `c`, so that `f` has at most a simple pole there. Then `f` has a pole at
`c` if and only if `a ≠ 0`. -/
theorem MeromorphicAt.meromorphicOrderAt_lt_zero_iff_of_tendsto_sub_smul
    (hf : MeromorphicAt f c) {a : E}
    (hlim : Tendsto (fun z ↦ (z - c) • f z) (𝓝[≠] c) (𝓝 a)) :
    meromorphicOrderAt f c < 0 ↔ a ≠ 0 := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro hneg rfl
    have hm : MeromorphicAt (fun z : 𝕜 ↦ z - c) c := by fun_prop
    have h := (tendsto_zero_iff_meromorphicOrderAt_pos (hm.smul hf)).mp hlim
    rw [meromorphicOrderAt_smul hm hf, meromorphicOrderAt_id_sub_const] at h
    lift meromorphicOrderAt f c to ℤ using hneg.ne_top with n
    norm_cast at h hneg
    omega
  · rw [hf.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul ha hlim]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)

end SimplePole

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {c : 𝕜} {R : ℝ}

/-- If `f` is meromorphic on `closedBall c R` and has finite meromorphic order at every point of
the bounding sphere `sphere c R`, then `f` has finite meromorphic order throughout
`closedBall c R`. -/
theorem MeromorphicOn.meromorphicOrderAt_ne_top_of_forall_mem_sphere
    (hf : MeromorphicOn f (closedBall c R))
    (hsphere : ∀ ζ ∈ sphere c R, meromorphicOrderAt f ζ ≠ ⊤)
    {z : 𝕜} (hz : z ∈ closedBall c R) : meromorphicOrderAt f z ≠ ⊤ := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_closedBall.1 hz)
  have hmem : c + (R : 𝕜) ∈ sphere c R := by simp [abs_of_nonneg hR]
  exact hf.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_closedBall c R).isPreconnected (sphere_subset_closedBall hmem) hz (hsphere _ hmem)

/-- If `f` is analytic on `closedBall c R` and nonvanishing on the bounding sphere `sphere c R`,
then `f` has finite meromorphic order throughout `closedBall c R`. -/
theorem AnalyticOnNhd.meromorphicOrderAt_ne_top_of_forall_mem_sphere_ne_zero
    (hf : AnalyticOnNhd 𝕜 f (closedBall c R))
    (hsphere : ∀ ζ ∈ sphere c R, f ζ ≠ 0)
    {z : 𝕜} (hz : z ∈ closedBall c R) : meromorphicOrderAt f z ≠ ⊤ :=
  hf.meromorphicOn.meromorphicOrderAt_ne_top_of_forall_mem_sphere
    (fun ζ hζ ↦ by
      rw [(hf ζ (sphere_subset_closedBall hζ)).meromorphicOrderAt_eq,
        (hf ζ (sphere_subset_closedBall hζ)).analyticOrderAt_eq_zero.2 (hsphere ζ hζ)]
      exact WithTop.zero_ne_top) hz

/-- If `f` is complex differentiable on the complement of a closed set `S` in an open set `U`,
then an order bound of `-1` at `w ∈ U` need only be checked when `w ∈ S`. At other points
the bound follows from analyticity. -/
theorem DifferentiableOn.neg_one_le_meromorphicOrderAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {U S : Set ℂ} {w : ℂ} (hU : IsOpen U)
    (hS : IsClosed S) (hf : DifferentiableOn ℂ f (U \ S))
    (hw : w ∈ U) (h_simple : w ∈ S → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f w) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f w := by
  by_cases hwS : w ∈ S
  · exact h_simple hwS
  · have h_an : AnalyticAt ℂ f w := hf.analyticOnNhd (hU.sdiff hS) w ⟨hw, hwS⟩
    exact le_trans (by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0))
      h_an.meromorphicOrderAt_nonneg

section Bounded

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {g : 𝕜 → E} {x : 𝕜}

/-- A function which is bounded on a punctured neighbourhood of `x` has nonnegative meromorphic
order at `x`. -/
theorem _root_.Filter.BoundedAtFilter.meromorphicOrderAt_nonneg
    (hbdd : BoundedAtFilter (𝓝[≠] x) g) :
    0 ≤ meromorphicOrderAt g x := by
  by_contra hlt
  exact Filter.not_isBoundedUnder_of_tendsto_atTop
    (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hlt)))
    ((Asymptotics.isBigO_one_iff (F := ℝ)).mp hbdd)

/-- A negative meromorphic order is `-(m + 1)` for some `m : ℕ`: this is the form of the pole
order taken by `Contour.exists_laurent_data_of_meromorphicOrderAt_eq_neg_succ`. -/
theorem exists_meromorphicOrderAt_eq_neg_succ_of_lt_zero (h : meromorphicOrderAt g x < 0) :
    ∃ m : ℕ, meromorphicOrderAt g x = (-(↑(m + 1) : ℤ) : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
  have hn' : n < 0 := WithTop.coe_lt_coe.mp (hn ▸ h)
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hn'
  exact ⟨m, by simpa [Int.negSucc_eq] using hn.symm⟩

/-- A function with a pole at `x` (negative meromorphic order) is not analytic at `x`. -/
theorem TauCeti.not_analyticAt_of_meromorphicOrderAt_neg (h : meromorphicOrderAt g x < 0) :
    ¬ AnalyticAt 𝕜 g x := fun han ↦ han.meromorphicOrderAt_nonneg.not_gt h

/-- In characteristic zero, a function whose order at `x` is not zero and whose derivative vanishes
on a punctured neighbourhood of `x` vanishes on a punctured neighbourhood of `x`: a nonzero finite
order would drop by one under differentiation. -/
theorem TauCeti.eventuallyEq_zero_of_deriv_eventuallyEq_zero_of_meromorphicOrderAt_ne_zero
    [CharZero 𝕜] [CompleteSpace E] (hd : deriv g =ᶠ[𝓝[≠] x] 0) (h : meromorphicOrderAt g x ≠ 0) :
    g =ᶠ[𝓝[≠] x] 0 := by
  refine meromorphicOrderAt_eq_top_iff.1 ?_
  by_contra htop
  lift meromorphicOrderAt g x to ℤ using htop with n hn
  have := meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast h) hn.symm
  rw [meromorphicOrderAt_eq_top_iff.2 hd] at this
  exact WithTop.top_ne_coe this

end Bounded

section Mul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : 𝕜 → E} {g : 𝕜 → 𝕜} {x : 𝕜}

/-- At a point where `f` is analytic, the order of `f` is at most `0` exactly when `f` does not
vanish there. -/
theorem AnalyticAt.meromorphicOrderAt_nonpos_iff (hf : AnalyticAt 𝕜 f x) :
    meromorphicOrderAt f x ≤ 0 ↔ f x ≠ 0 := by
  rw [← hf.analyticOrderAt_eq_zero, hf.meromorphicOrderAt_eq]
  induction analyticOrderAt f x using ENat.recTopCoe with
  | top => simp
  | coe n => simp

/-- Subtracting `F` from a function analytic at `x` leaves `x` a pole exactly when it is a pole
of `F`. If `F` is not meromorphic at `x`, both orders are the junk value `0`. -/
theorem AnalyticAt.meromorphicOrderAt_fun_sub_nonneg_iff {P F : 𝕜 → E} {x : 𝕜}
    (hP : AnalyticAt 𝕜 P x) :
    0 ≤ meromorphicOrderAt (fun z ↦ P z - F z) x ↔ 0 ≤ meromorphicOrderAt F x := by
  have hsub : (fun z ↦ P z - F z) = P + fun z ↦ -F z := funext fun z ↦ sub_eq_add_neg _ _
  rw [hsub]
  constructor
  · intro h
    by_contra! hp
    have hlt : meromorphicOrderAt (fun z ↦ -F z) x < meromorphicOrderAt P x := by
      rw [← meromorphicOrderAt_fun_neg]
      exact hp.trans_le hP.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_add_eq_right_of_lt hP.meromorphicAt hlt,
      ← meromorphicOrderAt_fun_neg] at h
    exact h.not_gt hp
  · intro h
    by_cases hF : MeromorphicAt F x
    · refine (le_min hP.meromorphicOrderAt_nonneg ?_).trans
        (meromorphicOrderAt_add hP.meromorphicAt hF.fun_neg)
      rwa [← meromorphicOrderAt_fun_neg]
    · rw [meromorphicOrderAt_of_not_meromorphicAt fun hm ↦ hF ?_]
      convert hP.meromorphicAt.sub hm using 1
      funext z
      simp

/-- Multiplying by a scalar function `g` that is meromorphic at `x` and does not vanish identically
near `x` does not change whether a function is meromorphic at `x`. For `g` analytic and nonzero at
`x` this is Mathlib's `meromorphicAt_smul_iff_of_ne_zero`. -/
theorem MeromorphicAt.meromorphicAt_smul_iff_of_meromorphicOrderAt_ne_top
    (hg : MeromorphicAt g x) (hg' : meromorphicOrderAt g x ≠ ⊤) :
    MeromorphicAt (g • f) x ↔ MeromorphicAt f x := by
  refine ⟨fun hgf => (hg.inv.smul hgf).congr ?_, hg.smul⟩
  filter_upwards [(meromorphicOrderAt_ne_top_iff_mul_inv_eventuallyEq hg).1 hg'] with y hy
  rw [Pi.smul_apply', Pi.smul_apply', smul_smul, mul_comm]
  exact (congrArg (· • f y) hy).trans (one_smul 𝕜 (f y))

/-- The case of `MeromorphicAt.meromorphicAt_smul_iff_of_meromorphicOrderAt_ne_top` for a product
of scalar functions. For `g` analytic and nonzero at `x` this is Mathlib's
`meromorphicAt_mul_iff_of_ne_zero`. -/
theorem MeromorphicAt.meromorphicAt_mul_iff_of_meromorphicOrderAt_ne_top {f : 𝕜 → 𝕜}
    (hg : MeromorphicAt g x) (hg' : meromorphicOrderAt g x ≠ ⊤) :
    MeromorphicAt (g * f) x ↔ MeromorphicAt f x :=
  hg.meromorphicAt_smul_iff_of_meromorphicOrderAt_ne_top hg'

/-- Multiplying by a scalar function that is meromorphic of order `0` at `x` does not change the
order at `x`, whether or not the other factor is meromorphic there. For `g` analytic and nonzero
at `x` this is Mathlib's `meromorphicOrderAt_smul_of_ne_zero`; here the value of `g` at `x` is not
read. -/
theorem MeromorphicAt.meromorphicOrderAt_smul_of_meromorphicOrderAt_eq_zero
    (hg : MeromorphicAt g x) (hg0 : meromorphicOrderAt g x = 0) :
    meromorphicOrderAt (g • f) x = meromorphicOrderAt f x := by
  by_cases hf : MeromorphicAt f x
  · rw [meromorphicOrderAt_smul hg hf, hg0, zero_add]
  · rw [meromorphicOrderAt_of_not_meromorphicAt hf, meromorphicOrderAt_of_not_meromorphicAt
      fun h => hf ((hg.meromorphicAt_smul_iff_of_meromorphicOrderAt_ne_top
        (by rw [hg0]; exact WithTop.zero_ne_top)).1 h)]

/-- The case of `MeromorphicAt.meromorphicOrderAt_smul_of_meromorphicOrderAt_eq_zero` for a product
of scalar functions. For `g` analytic and nonzero at `x` this is Mathlib's
`meromorphicOrderAt_mul_of_ne_zero`. -/
theorem MeromorphicAt.meromorphicOrderAt_mul_of_meromorphicOrderAt_eq_zero {f : 𝕜 → 𝕜}
    (hg : MeromorphicAt g x) (hg0 : meromorphicOrderAt g x = 0) :
    meromorphicOrderAt (g * f) x = meromorphicOrderAt f x :=
  hg.meromorphicOrderAt_smul_of_meromorphicOrderAt_eq_zero hg0

/-- If the scalar function `g` is meromorphic of order at most `0` at `x` and `f` has order at
most `0` at `x`, then `g • f` has order at most `0` at `x`. If `f` is not meromorphic at `x`,
neither is `g • f`, and its order is the junk value `0`. -/
theorem MeromorphicAt.meromorphicOrderAt_smul_nonpos (hg : MeromorphicAt g x)
    (hg0 : meromorphicOrderAt g x ≤ 0) (hf0 : meromorphicOrderAt f x ≤ 0) :
    meromorphicOrderAt (g • f) x ≤ 0 := by
  by_cases hf : MeromorphicAt f x
  · rw [meromorphicOrderAt_smul hg hf]
    exact add_nonpos hg0 hf0
  · rw [meromorphicOrderAt_of_not_meromorphicAt fun h =>
      hf ((hg.meromorphicAt_smul_iff_of_meromorphicOrderAt_ne_top
        (ne_top_of_le_ne_top WithTop.zero_ne_top hg0)).1 h)]

/-- The product of two scalar functions of order at most `0` at `x`, one of which is meromorphic
at `x`, has order at most `0` at `x`: the case of `MeromorphicAt.meromorphicOrderAt_smul_nonpos`
for scalar functions. -/
theorem MeromorphicAt.meromorphicOrderAt_mul_nonpos {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f x)
    (hf0 : meromorphicOrderAt f x ≤ 0) (hg0 : meromorphicOrderAt g x ≤ 0) :
    meromorphicOrderAt (f * g) x ≤ 0 :=
  hf.meromorphicOrderAt_smul_nonpos hf0 hg0

/-- If the scalar function `g` is meromorphic at `x` and the orders of `g` and `f` at `x` have a
nonnegative sum, then `g • f` has nonnegative order at `x`. If `f` is not meromorphic at `x`, the
product has order `⊤` when `g` vanishes near `x`, and the junk order `0` otherwise. -/
theorem MeromorphicAt.meromorphicOrderAt_smul_nonneg (hg : MeromorphicAt g x)
    (h : 0 ≤ meromorphicOrderAt g x + meromorphicOrderAt f x) :
    0 ≤ meromorphicOrderAt (g • f) x := by
  by_cases hf : MeromorphicAt f x
  · rwa [meromorphicOrderAt_smul hg hf]
  by_cases hg' : meromorphicOrderAt g x = ⊤
  · -- `g`, hence `g • f`, vanishes on a punctured neighbourhood of `x`
    have hgf : meromorphicOrderAt (g • f) x = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff] at hg' ⊢
      filter_upwards [hg'] with z hz
      simp [hz]
    simp [hgf]
  · -- otherwise `g • f` is not meromorphic at `x`, as `f` is not
    exact (meromorphicOrderAt_of_not_meromorphicAt fun hgf ↦
      hf ((hg.meromorphicAt_smul_iff_of_meromorphicOrderAt_ne_top hg').1 hgf)).ge

/-- A function of order at least `-m` at `x`, multiplied by a function analytic at `x` that
vanishes to order at least `m` there, has nonnegative order at `x`: the case of
`MeromorphicAt.meromorphicOrderAt_smul_nonneg` for an analytic factor. -/
theorem AnalyticAt.meromorphicOrderAt_mul_nonneg_of_le {f g : 𝕜 → 𝕜} {m : ℕ}
    (hg : AnalyticAt 𝕜 g x) (hfm : ((-m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x)
    (hgm : (m : ℕ∞) ≤ analyticOrderAt g x) : 0 ≤ meromorphicOrderAt (f * g) x := by
  have hgm' : ((m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g x := by
    simpa [hg.meromorphicOrderAt_eq] using
      (ENat.monotone_map_iff (f := ((↑) : ℕ → ℤ))).2 Nat.mono_cast hgm
  rw [mul_comm]
  refine hg.meromorphicAt.meromorphicOrderAt_smul_nonneg (f := f)
    ((add_le_add hgm' hfm).trans_eq' ?_)
  rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

/-- For a scalar function `g` and a function `f` meromorphic at `x`, such that a pole of either at
`x` is not a zero of the other, `g • f` has order at most `0` at `x` exactly when `g` and `f` both
do. The two conditions exclude the cancellation of a zero against a pole, as in
`(z - x)⁻¹ • (z - x)`. -/
theorem MeromorphicAt.meromorphicOrderAt_smul_nonpos_iff (hg : MeromorphicAt g x)
    (hf : MeromorphicAt f x)
    (hgf : meromorphicOrderAt g x < 0 → meromorphicOrderAt f x ≤ 0)
    (hfg : meromorphicOrderAt f x < 0 → meromorphicOrderAt g x ≤ 0) :
    meromorphicOrderAt (g • f) x ≤ 0 ↔
      meromorphicOrderAt g x ≤ 0 ∧ meromorphicOrderAt f x ≤ 0 := by
  refine ⟨fun h => ?_, fun h => hg.meromorphicOrderAt_smul_nonpos h.1 h.2⟩
  rw [meromorphicOrderAt_smul hg hf] at h
  rcases lt_or_ge (meromorphicOrderAt g x) 0 with hg0 | hg0
  · exact ⟨hg0.le, hgf hg0⟩
  rcases lt_or_ge (meromorphicOrderAt f x) 0 with hf0 | hf0
  · exact ⟨hfg hf0, hf0.le⟩
  · exact ⟨(le_add_of_nonneg_right hf0).trans h, (le_add_of_nonneg_left hg0).trans h⟩

/-- The case of `MeromorphicAt.meromorphicOrderAt_smul_nonpos_iff` for a product of scalar
functions: for `f` and `g` meromorphic at `x`, such that a pole of either at `x` is not a zero of
the other, `f * g` has order at most `0` at `x` exactly when `f` and `g` both do. -/
theorem MeromorphicAt.meromorphicOrderAt_mul_nonpos_iff {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f x)
    (hg : MeromorphicAt g x)
    (hfg : meromorphicOrderAt f x < 0 → meromorphicOrderAt g x ≤ 0)
    (hgf : meromorphicOrderAt g x < 0 → meromorphicOrderAt f x ≤ 0) :
    meromorphicOrderAt (f * g) x ≤ 0 ↔
      meromorphicOrderAt f x ≤ 0 ∧ meromorphicOrderAt g x ≤ 0 :=
  hf.meromorphicOrderAt_smul_nonpos_iff hg hfg hgf

/-- If `f * g` agrees on a punctured neighbourhood of `x` with a function analytic and nonzero at
`x`, where `f` is meromorphic and `g` analytic at `x`, then `f` has no zero at `x`. -/
theorem MeromorphicAt.meromorphicOrderAt_nonpos_of_mul_eventuallyEq {f g h : 𝕜 → 𝕜}
    (hf : MeromorphicAt f x) (hg : AnalyticAt 𝕜 g x) (hh : AnalyticAt 𝕜 h x) (hh0 : h x ≠ 0)
    (hfg : f * g =ᶠ[𝓝[≠] x] h) : meromorphicOrderAt f x ≤ 0 := by
  have h0 : meromorphicOrderAt (f * g) x ≤ 0 := by
    rw [meromorphicOrderAt_congr hfg]
    exact hh.meromorphicOrderAt_nonpos_iff.2 hh0
  rw [meromorphicOrderAt_mul hf hg.meromorphicAt] at h0
  exact (le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg).trans h0

end Mul

section Sum

/-- A common lower bound on the meromorphic orders of the summands also bounds the order of
the sum from below. In particular, a finite sum cannot acquire a pole of higher order than
those of its summands. -/
theorem le_meromorphicOrderAt_sum {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Finset ι} {f : ι → 𝕜 → E} {z : 𝕜}
    {m : WithTop ℤ} (hf : ∀ i ∈ s, MeromorphicAt (f i) z)
    (hm : ∀ i ∈ s, m ≤ meromorphicOrderAt (f i) z) :
    m ≤ meromorphicOrderAt (∑ i ∈ s, f i) z := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Pi.zero_def, meromorphicOrderAt_const]
    simp
  | cons i s hi ih =>
    have hf' j (hj : j ∈ s) := hf j (Finset.mem_cons_of_mem hj)
    rw [Finset.sum_cons]
    exact (le_min (hm i (Finset.mem_cons_self i s))
      (ih hf' fun j hj ↦ hm j (Finset.mem_cons_of_mem hj))).trans
        (meromorphicOrderAt_add (hf i (Finset.mem_cons_self i s)) (MeromorphicAt.sum hf'))

end Sum

section PrincipalPart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜} {x : 𝕜}

/-- **Cancelling a leading term.** If `g` is meromorphic at `x`, of finite order at most the order
of `f`, then `f - c * g` has larger order than `g` at `x` for a suitable constant `c`. -/
theorem MeromorphicAt.exists_lt_meromorphicOrderAt_sub_mul (hf : MeromorphicAt f x)
    (hg : MeromorphicAt g x) (hg' : meromorphicOrderAt g x ≠ ⊤)
    (hle : meromorphicOrderAt g x ≤ meromorphicOrderAt f x) :
    ∃ c : 𝕜, meromorphicOrderAt g x < meromorphicOrderAt (fun z ↦ f z - c * g z) x := by
  have hq : MeromorphicAt (fun z ↦ f z / g z) x := hf.fun_div hg
  have hq' : 0 ≤ meromorphicOrderAt (fun z ↦ f z / g z) x := by
    rw [fun_meromorphicOrderAt_div hf hg,
      ← LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top hg']
    exact (LinearOrderedAddCommGroupWithTop.sub_le_sub_iff_left_of_ne_top hg').mpr hle
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hq hq'
  have hd : 0 < meromorphicOrderAt (fun z ↦ f z / g z - c) x :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hq.fun_sub analyticAt_const.meromorphicAt)).mp
      (by simpa using hc.sub_const c)
  have hEq : (fun z ↦ f z - c * g z) =ᶠ[𝓝[≠] x] fun z ↦ (f z / g z - c) * g z := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hg).mp hg'] with z hz
    rw [sub_mul, div_mul_cancel₀ _ hz]
  refine ⟨c, ?_⟩
  rw [meromorphicOrderAt_congr hEq,
    fun_meromorphicOrderAt_mul (hq.fun_sub analyticAt_const.meromorphicAt) hg]
  simpa only [zero_add] using WithTop.add_lt_add_right hg' hd

/-- **Matching a principal part.** If `g j` has a pole of order exactly `j + 1` at `x` for every
`j < n`, then every function of order at least `-n` at `x` differs from a combination
`∑_{j < n} c j * g j` by a function of nonnegative order at `x`. -/
theorem TauCeti.exists_meromorphicOrderAt_sub_sum_mul_nonneg {g : ℕ → 𝕜 → 𝕜} {n : ℕ}
    (hg : ∀ j < n, meromorphicOrderAt (g j) x = ((-(j + 1) : ℤ) : WithTop ℤ))
    (hf : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x) :
    ∃ c : ℕ → 𝕜, 0 ≤ meromorphicOrderAt (fun z ↦ f z - ∑ j ∈ Finset.range n, c j * g j z) x := by
  induction n generalizing f with
  | zero => exact ⟨0, by simpa using hf⟩
  | succ n ih =>
    -- Remove the term of order `-(n + 1)` of `f`, then match the rest by induction.
    obtain ⟨a, ha⟩ : ∃ a : 𝕜,
        ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ f z - a * g n z) x := by
      by_cases hfn : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x
      · exact ⟨0, by simpa using hfn⟩
      have hgn := hg n n.lt_succ_self
      -- `f` has order exactly `-(n + 1)` at `x`
      have hfo : meromorphicOrderAt f x = ((-(n + 1) : ℤ) : WithTop ℤ) := by
        cases h : meromorphicOrderAt f x with
        | top => simp [h] at hfn
        | coe k =>
          rw [h, WithTop.coe_le_coe] at hf hfn
          rw [WithTop.coe_inj]
          omega
      have hfm : MeromorphicAt f x :=
        meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hfo]; norm_cast)
      have hgm : MeromorphicAt (g n) x :=
        meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hgn]; norm_cast)
      obtain ⟨a, ha⟩ := hfm.exists_lt_meromorphicOrderAt_sub_mul hgm (by simp [hgn])
        (by rw [hgn, hfo])
      refine ⟨a, ?_⟩
      rw [hgn] at ha
      cases h : meromorphicOrderAt (fun z ↦ f z - a * g n z) x with
      | top => exact le_top
      | coe k =>
        rw [h, WithTop.coe_lt_coe] at ha
        rw [WithTop.coe_le_coe]
        omega
    obtain ⟨c, hc⟩ := ih (fun j hj ↦ hg j (by omega)) ha
    refine ⟨Function.update c n a, ?_⟩
    convert hc using 2
    funext z
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]]
    ring

/-- **Uniqueness of the matching.** If `g j` has a pole of order exactly `j + 1` at `x` for every
`j < n`, and the combination `∑_{j < n} c j * g j` has nonnegative order at `x`, then every
coefficient `c j` with `j < n` is `0`. -/
theorem TauCeti.eq_zero_of_meromorphicOrderAt_sum_mul_nonneg {g : ℕ → 𝕜 → 𝕜} {n : ℕ}
    {c : ℕ → 𝕜} (hg : ∀ j < n, meromorphicOrderAt (g j) x = ((-(j + 1) : ℤ) : WithTop ℤ))
    (h : 0 ≤ meromorphicOrderAt (fun z ↦ ∑ j ∈ Finset.range n, c j * g j z) x) :
    ∀ j < n, c j = 0 := by
  have hgm (j : ℕ) (hj : j < n) : MeromorphicAt (g j) x :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hg j hj]; norm_cast)
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    -- The terms with `j < n` have order at least `-n`, so the term `c n * g n` has order at
    -- least `-n` too, which forces `c n = 0`.
    have hS : ((-n : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ ∑ j ∈ Finset.range n, c j * g j z) x := by
      rw [← Finset.sum_fn]
      refine le_meromorphicOrderAt_sum
        (fun j hj ↦ (MeromorphicAt.const _ x).fun_mul (hgm j (by simp at hj; omega)))
        fun j hj ↦ ?_
      have hj : j < n := Finset.mem_range.1 hj
      rw [fun_meromorphicOrderAt_mul (MeromorphicAt.const _ x) (hgm j (by omega)),
        hg j (by omega), meromorphicOrderAt_const]
      split_ifs
      · simp
      · rw [zero_add, WithTop.coe_le_coe]
        omega
    have hn : c n = 0 := by
      by_contra hcn
      have hlt : meromorphicOrderAt (fun z ↦ c n * g n z) x <
          meromorphicOrderAt (fun z ↦ ∑ j ∈ Finset.range n, c j * g j z) x := by
        refine lt_of_lt_of_le ?_ hS
        rw [fun_meromorphicOrderAt_mul (MeromorphicAt.const _ x) (hgm n n.lt_succ_self),
          hg n n.lt_succ_self, meromorphicOrderAt_const]
        simp only [hcn, ↓reduceIte, zero_add, WithTop.coe_lt_coe]
        omega
      have hsum : (fun z ↦ ∑ j ∈ Finset.range (n + 1), c j * g j z) =
          (fun z ↦ c n * g n z) + fun z ↦ ∑ j ∈ Finset.range n, c j * g j z := by
        ext z
        simp [Finset.sum_range_succ, add_comm]
      rw [hsum, meromorphicOrderAt_add_eq_left_of_lt
        (MeromorphicAt.fun_sum fun j hj ↦ (MeromorphicAt.const _ x).fun_mul
          (hgm j (by simp at hj; omega))) hlt,
        fun_meromorphicOrderAt_mul (MeromorphicAt.const _ x) (hgm n n.lt_succ_self),
        hg n n.lt_succ_self, meromorphicOrderAt_const] at h
      simp only [hcn, ↓reduceIte, zero_add] at h
      exact absurd h (by norm_cast)
    have h' : 0 ≤ meromorphicOrderAt (fun z ↦ ∑ j ∈ Finset.range n, c j * g j z) x := by
      simpa [Finset.sum_range_succ, hn] using h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih (fun j hj ↦ hg j (by omega)) h' (fun j hj ↦ hgm j (by omega)) j hj
    · exact hn

end PrincipalPart

end

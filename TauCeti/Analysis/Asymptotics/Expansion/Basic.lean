/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic scales and asymptotic expansions

An *asymptotic scale* along a filter `l` is a sequence of functions `φ n` with
`φ (n + 1) = o(φ n)` along `l`. A function `f` has the *asymptotic expansion* `∑ a n φ n` along
`l` when, for every `N`, the remainder after the first `N` terms is `O(φ N)`. This is
Poincaré's notion of an asymptotic expansion in the generality of an arbitrary scale
(N. M. Temme, *Asymptotic Methods for Integrals*, §2.2; DLMF §2.1(iii) and §2.1(v)).

The definition of an expansion does not require the scale property; it is needed for the
remainder estimate `HasAsymptoticExpansion.isLittleO` and for uniqueness of the coefficients.

## Main definitions

* `Asymptotics.IsAsymptoticScale l φ`: `φ (n + 1) =o[l] φ n` for every `n`.
* `Asymptotics.HasAsymptoticExpansion l φ a f`: for every `N`,
  `f - ∑ n < N, φ n • a n =O[l] φ N`.

Both definitions are characterized by `isAsymptoticScale_iff` and `hasAsymptoticExpansion_iff`,
with introduction lemmas `IsAsymptoticScale.of_isLittleO`, `HasAsymptoticExpansion.of_isBigO` and
elimination lemmas `IsAsymptoticScale.isLittleO`, `HasAsymptoticExpansion.isBigO`.

## Main results

* `Asymptotics.IsAsymptoticScale.isLittleO_of_lt`, `isBigO_of_le`: comparison of any two
  functions of a scale.
* `Asymptotics.IsAsymptoticScale.mono`, `congr'`, `const_mul`, `mul_left`, `comp_tendsto`: the
  scale property under a finer filter, eventual equality, nonzero constant factors, a common
  factor and composition.
* `Asymptotics.hasAsymptoticExpansion_zero`, `HasAsymptoticExpansion.single_zero`,
  `IsAsymptoticScale.hasAsymptoticExpansion_single`, `HasAsymptoticExpansion.sum`: the zero
  expansion, single-term expansions and finite sums.
* `Asymptotics.HasAsymptoticExpansion.of_isLittleO`,
  `IsAsymptoticScale.hasAsymptoticExpansion_iff_isLittleO`: expansions from `o(φ N)` remainders.
* `Asymptotics.hasAsymptoticExpansion_congr`, `HasAsymptoticExpansion.congr'`, `congr_coeff`,
  `congr_scale`, `mono`: congruence and restriction of the filter.
* `Asymptotics.HasAsymptoticExpansion.smul_scale`: rescaling the scale by constants.
* `Asymptotics.HasAsymptoticExpansion.add`, `const_smul`, `neg`, `sub`: linearity.
* `Asymptotics.HasAsymptoticExpansion.smul_left`: multiplication of the function and of the scale
  by a common scalar function.
* `Asymptotics.HasAsymptoticExpansion.comp_tendsto`: composition with `Tendsto g l' l`, and
  `comp_inv_atTop`: the substitution `t ↦ t⁻¹` turns an expansion at `+∞` in the powers
  `t ^ (-w k)` into one at `0+` in the powers `t ^ w k`.
* `Asymptotics.HasAsymptoticExpansion.sup`, `of_forall_abs_add_le`: expansions along two filters
  give one along their supremum, and expansions in the sectors around a family of rays give one in
  the sector that they cover.
* `Asymptotics.HasAsymptoticExpansion.of_succ`: shift of the index of the scale.
* `Asymptotics.HasAsymptoticExpansion.isLittleO`: the remainder after `N + 1` terms is `o(φ N)`.
* `Asymptotics.HasAsymptoticExpansion.tendsto_coeff_zero_of_pow`: an expansion in the powers of a
  function tending to `0` gives the limit `f → a 0`.
* `Asymptotics.HasAsymptoticExpansion.unique`: uniqueness of the coefficients.
* `Asymptotics.IsAsymptoticScale.hasAsymptoticExpansion_iff_tendsto`: ratio-limit
  characterization when `φ n` is eventually nonzero.
* `Asymptotics.isAsymptoticScale_pow`: the powers of a function tending to `0` form a scale.

The definitions and proofs are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Analysis/Asymptotics/AsymptoticExpansion.lean`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Asymptotics

variable {α 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {l : Filter α} {φ : ℕ → α → 𝕜}

/-- An asymptotic scale along `l`: each function is little-o of its predecessor. -/
def IsAsymptoticScale (l : Filter α) (φ : ℕ → α → 𝕜) : Prop :=
  ∀ n, φ (n + 1) =o[l] φ n

/-- `f` has the asymptotic expansion `∑ n, φ n • a n` along `l`: for every `N`, the remainder
after the first `N` terms is `O(φ N)` along `l`. -/
def HasAsymptoticExpansion (l : Filter α) (φ : ℕ → α → 𝕜) (a : ℕ → E) (f : α → E) : Prop :=
  ∀ N, (fun x => f x - ∑ n ∈ range N, φ n x • a n) =O[l] φ N

/-- The defining property of an asymptotic scale. -/
theorem isAsymptoticScale_iff : IsAsymptoticScale l φ ↔ ∀ n, φ (n + 1) =o[l] φ n := Iff.rfl

/-- Introduction rule for asymptotic scales. -/
theorem IsAsymptoticScale.of_isLittleO (h : ∀ n, φ (n + 1) =o[l] φ n) : IsAsymptoticScale l φ := h

/-- Each function of an asymptotic scale is little-o of its predecessor. -/
theorem IsAsymptoticScale.isLittleO (hφ : IsAsymptoticScale l φ) (n : ℕ) :
    φ (n + 1) =o[l] φ n := hφ n

/-- Every family is an asymptotic scale along `⊥`. -/
@[simp]
theorem isAsymptoticScale_bot : IsAsymptoticScale ⊥ φ := fun _ => isLittleO_bot _ _

namespace IsAsymptoticScale

/-- In an asymptotic scale, a later function is little-o of an earlier one. -/
theorem isLittleO_of_lt (hφ : IsAsymptoticScale l φ) {m n : ℕ} (h : m < n) :
    φ n =o[l] φ m := by
  induction n, h using Nat.le_induction with
  | base => exact hφ m
  | succ n _ ih => exact (hφ n).trans ih

/-- In an asymptotic scale, a later function is big-O of an earlier one. -/
theorem isBigO_of_le (hφ : IsAsymptoticScale l φ) {m n : ℕ} (h : m ≤ n) :
    φ n =O[l] φ m := by
  rcases h.eq_or_lt with rfl | h
  · exact isBigO_refl _ _
  · exact (hφ.isLittleO_of_lt h).isBigO

/-- An asymptotic scale along `l` is one along every finer filter. -/
theorem mono (hφ : IsAsymptoticScale l φ) {l' : Filter α} (hl : l' ≤ l) :
    IsAsymptoticScale l' φ := fun n => (hφ n).mono hl

/-- A family that agrees termwise eventually along `l` with an asymptotic scale is one. -/
theorem congr' (hφ : IsAsymptoticScale l φ) {ψ : ℕ → α → 𝕜} (h : ∀ n, φ n =ᶠ[l] ψ n) :
    IsAsymptoticScale l ψ := fun n => (hφ n).congr' (h (n + 1)) (h n)

/-- Multiplying the functions of a scale by nonzero constants gives a scale. -/
theorem const_mul (hφ : IsAsymptoticScale l φ) {κ : ℕ → 𝕜} (hκ : ∀ n, κ n ≠ 0) :
    IsAsymptoticScale l (fun n x => κ n * φ n x) := fun n =>
  ((hφ n).const_mul_left (κ (n + 1))).trans_isBigO (isBigO_self_const_mul (hκ n) (φ n) l)

/-- Multiplying every function of a scale by a common function gives a scale. -/
theorem mul_left (hφ : IsAsymptoticScale l φ) (g : α → 𝕜) :
    IsAsymptoticScale l (fun n x => g x * φ n x) := fun n =>
  (isBigO_refl g l).mul_isLittleO (hφ n)

/-- An asymptotic scale along `l` pulls back along a map tending to `l`. -/
theorem comp_tendsto (hφ : IsAsymptoticScale l φ) {β : Type*} {l' : Filter β} {g : β → α}
    (hg : Tendsto g l' l) : IsAsymptoticScale l' (fun n x => φ n (g x)) := fun n =>
  (hφ n).comp_tendsto hg

end IsAsymptoticScale

/-- Congruence of asymptotic scales under termwise eventual equality. -/
theorem isAsymptoticScale_congr {ψ : ℕ → α → 𝕜} (h : ∀ n, φ n =ᶠ[l] ψ n) :
    IsAsymptoticScale l φ ↔ IsAsymptoticScale l ψ :=
  ⟨fun hφ => hφ.congr' h, fun hψ => hψ.congr' fun n => (h n).symm⟩

/-- The defining property of an asymptotic expansion. -/
theorem hasAsymptoticExpansion_iff {a : ℕ → E} {f : α → E} :
    HasAsymptoticExpansion l φ a f ↔
      ∀ N, (fun x => f x - ∑ n ∈ range N, φ n x • a n) =O[l] φ N := Iff.rfl

/-- Every function has every expansion along `⊥`. -/
@[simp]
theorem hasAsymptoticExpansion_bot {a : ℕ → E} {f : α → E} :
    HasAsymptoticExpansion ⊥ φ a f := fun _ => isBigO_bot _ _

/-- The zero function has the zero expansion. -/
@[simp]
theorem hasAsymptoticExpansion_zero : HasAsymptoticExpansion l φ (0 : ℕ → E) 0 := fun N => by
  simpa using isBigO_zero (φ N) l

/-- A function has the zero expansion iff it is `O(φ N)` for every `N`. -/
theorem hasAsymptoticExpansion_zero_iff {f : α → E} :
    HasAsymptoticExpansion l φ 0 f ↔ ∀ N, f =O[l] φ N := by
  simp [hasAsymptoticExpansion_iff]

namespace HasAsymptoticExpansion

variable {a b : ℕ → E} {f g : α → E}

/-- Introduction rule for asymptotic expansions. -/
theorem of_isBigO (h : ∀ N, (fun x => f x - ∑ n ∈ range N, φ n x • a n) =O[l] φ N) :
    HasAsymptoticExpansion l φ a f := h

/-- The remainder after the first `N` terms of an asymptotic expansion is `O(φ N)`. -/
theorem isBigO (hf : HasAsymptoticExpansion l φ a f) (N : ℕ) :
    (fun x => f x - ∑ n ∈ range N, φ n x • a n) =O[l] φ N := hf N

/-- An expansion passes to a function that agrees eventually along `l`. -/
theorem congr' (hf : HasAsymptoticExpansion l φ a f) (hfg : f =ᶠ[l] g) :
    HasAsymptoticExpansion l φ a g := fun N =>
  (hf N).congr' (hfg.mono fun x hx => by simp only [hx]) EventuallyEq.rfl

/-- An expansion may be restated with equal coefficients. -/
theorem congr_coeff (hf : HasAsymptoticExpansion l φ a f) (hab : ∀ n, a n = b n) :
    HasAsymptoticExpansion l φ b f := funext hab ▸ hf

/-- An expansion along `l` is one along every finer filter. -/
theorem mono (hf : HasAsymptoticExpansion l φ a f) {l' : Filter α} (hl : l' ≤ l) :
    HasAsymptoticExpansion l' φ a f := fun N => (hf N).mono hl

/-- Expansions along `l` and `l'` with the same scale and coefficients give one along `l ⊔ l'`. -/
theorem sup {l' : Filter α} (hf : HasAsymptoticExpansion l φ a f)
    (hf' : HasAsymptoticExpansion l' φ a f) : HasAsymptoticExpansion (l ⊔ l') φ a f := fun N =>
  (hf N).sup (hf' N)

/-- **Gluing expansions over a family of rays.** Let `g` be a real function, such as a multiple of
the argument. If for all `|θ| < Θ` and `η > 0` the function `f` has an expansion along `l` in
`|g + θ| ≤ r - η`, with the same scale and coefficients, then it has this expansion in
`|g| ≤ Θ + r - δ` for every `δ > 0`. -/
theorem of_forall_abs_add_le {g : α → ℝ} {Θ r δ : ℝ} (hΘ : 0 < Θ) (hr : 0 < r) (hδ : 0 < δ)
    (h : ∀ θ, |θ| < Θ → ∀ η > 0, HasAsymptoticExpansion (l ⊓ 𝓟 {x | |g x + θ| ≤ r - η}) φ a f) :
    HasAsymptoticExpansion (l ⊓ 𝓟 {x | |g x| ≤ Θ + r - δ}) φ a f := by
  -- the values of `g` lie in a compact interval, which finitely many of the sectors cover
  suffices H : HasAsymptoticExpansion (l ⊓ 𝓟 (g ⁻¹' Set.Icc (-(Θ + r - δ)) (Θ + r - δ))) φ a f by
    simpa only [Set.preimage, Set.mem_Icc, ← abs_le] using H
  refine isCompact_Icc.induction_on (p := fun s => HasAsymptoticExpansion (l ⊓ 𝓟 (g ⁻¹' s)) φ a f)
    (by simp) (fun s t hst ht => ht.mono (inf_le_inf_left _ (principal_mono.2
      (Set.preimage_mono hst)))) (fun s t hs ht => ?_) fun t ht => ?_
  · rw [Set.preimage_union, ← sup_principal, inf_sup_left]
    exact hs.sup ht
  · -- some `y` has `|y| < Θ` and `|t - y| < r`; the ray `θ = -y` serves near `t`
    obtain ⟨y, htr, hy⟩ := exists_dist_lt_lt (x := t) (z := 0) hr hΘ <| by
      rw [Real.dist_0_eq_abs]
      exact (abs_le.2 ht).trans_lt (by linarith)
    rw [Real.dist_eq, sub_eq_add_neg] at htr
    rw [Real.dist_0_eq_abs, ← abs_neg] at hy
    obtain ⟨c, hc, hcr⟩ := exists_between htr
    refine ⟨{x | |x + -y| ≤ c}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
    · exact (continuous_add_const _).abs.continuousAt.eventually_le_const hc
    · simpa only [sub_sub_cancel, Set.preimage, Set.mem_ofPred_eq] using
        h _ hy (r - c) (sub_pos.2 hcr)

/-- An expansion passes, with the same coefficients, to a scale that agrees termwise eventually
along `l`. -/
theorem congr_scale {ψ : ℕ → α → 𝕜} (hf : HasAsymptoticExpansion l φ a f)
    (h : ∀ n, φ n =ᶠ[l] ψ n) : HasAsymptoticExpansion l ψ a f := fun N => by
  have hall : ∀ᶠ x in l, ∀ n ∈ range N, φ n x = ψ n x :=
    (eventually_all_finset (range N)).mpr fun n _ => h n
  refine (hf N).congr' (hall.mono fun x hx => ?_) (h N)
  simp only
  rw [sum_congr rfl fun n hn => by rw [hx n hn]]

/-- Rescaling the scale by constants: if `φ n = κ n * ψ n` eventually along `l`, an expansion
with coefficients `a n` in `φ` is one with coefficients `κ n • a n` in `ψ`. -/
theorem smul_scale {ψ : ℕ → α → 𝕜} {κ : ℕ → 𝕜} (hf : HasAsymptoticExpansion l φ a f)
    (h : ∀ n, φ n =ᶠ[l] fun x => κ n * ψ n x) :
    HasAsymptoticExpansion l ψ (fun n => κ n • a n) f := fun N => by
  have hall : ∀ᶠ x in l, ∀ n ∈ range N, φ n x = κ n * ψ n x :=
    (eventually_all_finset (range N)).mpr fun n _ => h n
  refine ((hf N).trans ((isBigO_const_mul_self (κ N) (ψ N) l).congr' (h N).symm
    EventuallyEq.rfl)).congr' (hall.mono fun x hx => ?_) EventuallyEq.rfl
  simp only
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [hx n hn, smul_smul, mul_comm]

/-- Multiplying the function and the scale by a common scalar function preserves the
coefficients. -/
theorem smul_left (hf : HasAsymptoticExpansion l φ a f) (g : α → 𝕜) :
    HasAsymptoticExpansion l (fun n x => g x * φ n x) a (fun x => g x • f x) := fun N =>
  ((isBigO_refl g l).smul (hf N)).congr_left fun x => by
    simp only [smul_sub, smul_sum, smul_smul]

/-- An expansion along `l` pulls back along a map tending to `l`. -/
theorem comp_tendsto {β : Type*} {l' : Filter β} {g : β → α}
    (hf : HasAsymptoticExpansion l φ a f) (hg : Tendsto g l' l) :
    HasAsymptoticExpansion l' (fun n x => φ n (g x)) a (f ∘ g) :=
  fun N => (hf N).comp_tendsto hg

/-- An expansion at `+∞` in the powers `t ^ (-w k)` becomes, under `t ↦ t⁻¹`, an expansion at
`0+` in the powers `t ^ w k`, with the same coefficients. -/
theorem comp_inv_atTop {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {w : ℕ → ℂ}
    {c : ℕ → F} {h : ℝ → F}
    (hh : HasAsymptoticExpansion atTop (fun k (t : ℝ) => (t : ℂ) ^ (-w k)) c h) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun k (t : ℝ) => (t : ℂ) ^ w k) c fun t => h t⁻¹ :=
  (hh.comp_tendsto tendsto_inv_nhdsGT_zero).congr_scale fun k => by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ht.le, Complex.cpow_neg,
      inv_inv]

/-- Expansions in a common scale add coefficientwise: `f + g` has coefficients `a + b`. -/
theorem add (hf : HasAsymptoticExpansion l φ a f) (hg : HasAsymptoticExpansion l φ b g) :
    HasAsymptoticExpansion l φ (a + b) (f + g) := fun N =>
  ((hf N).add (hg N)).congr_left fun x => by
    simp only [Pi.add_apply, smul_add, sum_add_distrib]; abel

/-- A constant multiple `c • f` has the coefficients `c • a`, for scalars `c` in any normed ring
acting on `E` compatibly with `𝕜`. -/
theorem const_smul {R : Type*} [SeminormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass 𝕜 R E] (hf : HasAsymptoticExpansion l φ a f) (c : R) :
    HasAsymptoticExpansion l φ (c • a) (c • f) := fun N =>
  ((hf N).const_smul_left c).congr_left fun x => by
    simp only [Pi.smul_apply, smul_sub, smul_sum]
    exact congrArg _ (sum_congr rfl fun n _ => (smul_comm (φ n x) c (a n)).symm)

/-- Multiplication by a bounded variable inserts a zero before the first coefficient. -/
theorem smul_of_pow {w : α → 𝕜}
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) a f) (hw : w =O[l] fun _ => (1 : 𝕜)) :
    HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => if n = 0 then 0 else a (n - 1))
      fun x => w x • f x := by
  refine .of_isBigO fun N => ?_
  cases N with
  | zero => simpa using hw.smul (hf.isBigO 0)
  | succ k =>
    simpa [sum_range_succ', pow_succ', mul_smul, smul_sub, smul_sum] using
      (isBigO_refl w l).smul (hf.isBigO k)

/-- If the leading coefficient vanishes, division by the variable shifts the coefficients down. -/
theorem inv_smul_of_pow {w : α → 𝕜}
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) a f)
    (hw : ∀ᶠ x in l, w x ≠ 0) (ha : a 0 = 0) :
    HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => a (n + 1))
      fun x => (w x)⁻¹ • f x := by
  refine .of_isBigO fun N => ?_
  refine ((isBigO_refl (fun x => (w x)⁻¹) l).smul (hf.isBigO (N + 1))).congr'
    (hw.mono fun x hx => ?_) (hw.mono fun x hx => ?_)
  · simp only [sum_range_succ', ha, smul_zero, add_zero, smul_sub, smul_sum, pow_succ',
      mul_smul, inv_smul_smul₀ hx]
  · simp only [smul_eq_mul, pow_succ', inv_mul_cancel_left₀ hx]

/-- `-f` has the coefficients `-a`. -/
theorem neg (hf : HasAsymptoticExpansion l φ a f) :
    HasAsymptoticExpansion l φ (-a) (-f) := by
  simpa using hf.const_smul (-1 : 𝕜)

/-- Expansions in a common scale subtract coefficientwise: `f - g` has coefficients `a - b`. -/
theorem sub (hf : HasAsymptoticExpansion l φ a f) (hg : HasAsymptoticExpansion l φ b g) :
    HasAsymptoticExpansion l φ (a - b) (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- A finite sum of expansions in a common scale has the summed coefficients. -/
theorem sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → E} {f : ι → α → E}
    (h : ∀ i ∈ s, HasAsymptoticExpansion l φ (a i) (f i)) :
    HasAsymptoticExpansion l φ (∑ i ∈ s, a i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The single term `φ 0 • c` has the expansion with the coefficient `c` at index `0`. -/
theorem single_zero (c : E) :
    HasAsymptoticExpansion l φ (Pi.single 0 c) (fun x => φ 0 x • c) := by
  intro N
  rcases N with _ | N
  · simpa using isBigO_smul_const_self (φ 0) c (norm_smul_le · c)
  · simpa [Pi.single_apply, smul_ite, sum_ite_eq'] using isBigO_zero (φ (N + 1)) l

/-- If, for every `N`, the remainder after `N + 1` terms is `o(φ N)`, then `f` has the
expansion. This is the converse of `HasAsymptoticExpansion.isLittleO`; it needs no scale
property. -/
theorem of_isLittleO
    (h : ∀ N, (fun x => f x - ∑ n ∈ range (N + 1), φ n x • a n) =o[l] φ N) :
    HasAsymptoticExpansion l φ a f := fun N =>
  ((h N).isBigO.add (isBigO_smul_const_self (φ N) (a N) (norm_smul_le · _))).congr_left fun x => by
    rw [sum_range_succ]; abel

/-- For an asymptotic scale, the remainder after `N + 1` terms is `o(φ N)`. -/
theorem isLittleO (hφ : IsAsymptoticScale l φ) (hf : HasAsymptoticExpansion l φ a f) (N : ℕ) :
    (fun x => f x - ∑ n ∈ range (N + 1), φ n x • a n) =o[l] φ N :=
  (hf (N + 1)).trans_isLittleO (hφ N)

/-- The form of `HasAsymptoticExpansion.isLittleO` with the term of index `N` split off. -/
theorem sub_smul_isLittleO (hφ : IsAsymptoticScale l φ) (hf : HasAsymptoticExpansion l φ a f)
    (N : ℕ) : (fun x => f x - ∑ n ∈ range N, φ n x • a n - φ N x • a N) =o[l] φ N :=
  (hf.isLittleO hφ N).congr_left fun x => by rw [sum_range_succ]; abel

/-- An expansion in the powers `w x ^ n` of a function `w` tending to `0` along `l` gives the
limit of `f`: `f → a 0`. -/
theorem tendsto_coeff_zero_of_pow {w : α → 𝕜}
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) a f) (hw : Tendsto w l (𝓝 0)) :
    Tendsto f l (𝓝 (a 0)) := by
  have h := (hf.isBigO 1).trans_tendsto (by simpa using hw)
  simpa using h.add_const (a 0)

/-- **Shift of the index.** If the coefficient `a 0` vanishes and `φ 1 = O(φ 0)`, an expansion in
the scale `φ 1, φ 2, …` with the coefficients `a 1, a 2, …` is one in the scale `φ 0, φ 1, …` with
the coefficients `a 0, a 1, …`. -/
theorem of_succ (h₀ : a 0 = 0) (hφ : φ 1 =O[l] φ 0)
    (hf : HasAsymptoticExpansion l (fun n => φ (n + 1)) (fun n => a (n + 1)) f) :
    HasAsymptoticExpansion l φ a f
  | 0 => by simpa using (hf.isBigO 0).trans (by simpa using hφ)
  | N + 1 => (hf.isBigO N).congr_left fun x => by rw [sum_range_succ', h₀, smul_zero, add_zero]

/-- If the coefficients `a n` vanish for all `n` outside the range of a strictly increasing
`g : ℕ → ℕ`, then `f ∼ ∑ φ n • a n` implies `f ∼ ∑ φ (g k) • a (g k)`. -/
theorem comp_strictMono (hf : HasAsymptoticExpansion l φ a f) {g : ℕ → ℕ}
    (hg : StrictMono g) (ha : ∀ n ∉ Set.range g, a n = 0) :
    HasAsymptoticExpansion l (fun k => φ (g k)) (fun k => a (g k)) f := by
  refine .of_isBigO fun N => (hf.isBigO (g N)).congr_left fun x => ?_
  congr 1
  rw [← sum_image (s := range N) (f := fun n => φ n x • a n) hg.injective.injOn]
  refine (sum_subset (fun n hn => ?_) fun n hn hn' => ?_).symm
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (hg (mem_range.1 hk))
  · rw [ha n, smul_zero]
    rintro ⟨k, rfl⟩
    exact hn' (mem_image_of_mem g (mem_range.2 (hg.lt_iff_lt.1 (mem_range.1 hn))))

/-- `-f` has the coefficients `-a` iff `f` has the coefficients `a`. -/
@[simp]
theorem _root_.Asymptotics.hasAsymptoticExpansion_neg_iff :
    HasAsymptoticExpansion l φ (-a) (-f) ↔ HasAsymptoticExpansion l φ a f :=
  ⟨fun h => by simpa using h.neg, neg⟩

end HasAsymptoticExpansion

/-- Congruence of expansions: termwise eventually equal scales, equal coefficients and eventually
equal functions give the same expansions. -/
theorem hasAsymptoticExpansion_congr {ψ : ℕ → α → 𝕜} {a b : ℕ → E} {f g : α → E}
    (hφψ : ∀ n, φ n =ᶠ[l] ψ n) (hab : ∀ n, a n = b n) (hfg : f =ᶠ[l] g) :
    HasAsymptoticExpansion l φ a f ↔ HasAsymptoticExpansion l ψ b g := by
  obtain rfl : a = b := funext hab
  exact ⟨fun h => (h.congr_scale hφψ).congr' hfg,
    fun h => (h.congr_scale fun n => (hφψ n).symm).congr' hfg.symm⟩

/-- In an asymptotic scale, the single term `φ k • c` has the expansion with the coefficient `c`
at index `k`. -/
theorem IsAsymptoticScale.hasAsymptoticExpansion_single (hφ : IsAsymptoticScale l φ) (k : ℕ)
    (c : E) : HasAsymptoticExpansion l φ (Pi.single k c) (fun x => φ k x • c) := by
  intro N
  by_cases hk : k < N
  · simpa [Pi.single_apply, smul_ite, sum_ite_eq', hk] using isBigO_zero (φ N) l
  · simpa [Pi.single_apply, smul_ite, sum_ite_eq', hk] using
      (isBigO_smul_const_self (φ k) c (norm_smul_le · c)).trans (hφ.isBigO_of_le (not_lt.mp hk))

/-- For an asymptotic scale, an expansion is the same as `o(φ N)` remainders after `N + 1`
terms. -/
theorem IsAsymptoticScale.hasAsymptoticExpansion_iff_isLittleO (hφ : IsAsymptoticScale l φ)
    {a : ℕ → E} {f : α → E} :
    HasAsymptoticExpansion l φ a f ↔
      ∀ N, (fun x => f x - ∑ n ∈ range (N + 1), φ n x • a n) =o[l] φ N :=
  ⟨fun hf => hf.isLittleO hφ, HasAsymptoticExpansion.of_isLittleO⟩

/-- The coefficients of an expansion in an asymptotic scale whose functions are each frequently
nonzero along `l` are unique. -/
theorem HasAsymptoticExpansion.unique {a b : ℕ → E} {f : α → E} (hφ : IsAsymptoticScale l φ)
    (hne : ∀ n, ∃ᶠ x in l, φ n x ≠ 0) (ha : HasAsymptoticExpansion l φ a f)
    (hb : HasAsymptoticExpansion l φ b f) : a = b := by
  funext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hsum : ∀ x, ∑ n ∈ range N, φ n x • a n = ∑ n ∈ range N, φ n x • b n := fun x =>
    sum_congr rfl fun n hn => by rw [ih n (mem_range.mp hn)]
  have h := (ha.sub_smul_isLittleO hφ N).sub (hb.sub_smul_isLittleO hφ N)
  have h' : (fun x => φ N x • (b N - a N)) =o[l] φ N := h.congr_left fun x => by
    simp only [hsum, smul_sub]; abel
  exact (sub_eq_zero.mp ((isLittleO_smul_const_self_iff (.of_forall fun _ ↦ norm_nonneg _)
    ((hne N).mono fun _ ↦ norm_ne_zero_iff.mpr) (norm_smul · _)).mp h')).symm

/-- The powers of a function tending to `0` along `l` form an asymptotic scale. -/
theorem isAsymptoticScale_pow {w : α → 𝕜} (hw : Tendsto w l (𝓝 0)) :
    IsAsymptoticScale l (fun n x => w x ^ n) := by
  intro n
  have h := ((isLittleO_one_iff 𝕜).mpr hw).mul_isBigO (isBigO_refl (fun x => w x ^ n) l)
  simpa only [pow_succ, one_mul, mul_one, mul_comm] using h

/-- Ratio-limit characterization of an asymptotic expansion when the scale functions are eventually
nonzero along `l`. -/
theorem IsAsymptoticScale.hasAsymptoticExpansion_iff_tendsto {a : ℕ → E} {f : α → E}
    (hφ : IsAsymptoticScale l φ) (hne : ∀ n, ∀ᶠ x in l, φ n x ≠ 0) :
    HasAsymptoticExpansion l φ a f ↔
      ∀ n, Tendsto (fun x => (φ n x)⁻¹ • (f x - ∑ s ∈ range n, φ s x • a s))
        l (𝓝 (a n)) := by
  rw [hφ.hasAsymptoticExpansion_iff_isLittleO]
  refine forall_congr' fun n => ?_
  rw [← isLittleO_norm_left, ← isLittleO_norm_right,
    isLittleO_iff_tendsto' ((hne n).mono fun x hx h => absurd (norm_eq_zero.mp h) hx)]
  conv_rhs => rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_congr' ((hne n).mono fun x hx => ?_)
  dsimp only
  have hrew : (φ n x)⁻¹ • (f x - ∑ s ∈ range n, φ s x • a s) - a n =
      (φ n x)⁻¹ • (f x - ∑ s ∈ range (n + 1), φ s x • a s) := by
    conv_rhs => rw [sum_range_succ, sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ hx]
  rw [hrew, norm_smul, norm_inv, div_eq_inv_mul]

end Asymptotics

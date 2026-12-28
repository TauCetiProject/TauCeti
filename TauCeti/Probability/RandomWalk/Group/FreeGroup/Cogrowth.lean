/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.FreeGroup.Cogrowth
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Basic
import TauCeti.GroupTheory.FreeGroup.StartsWith
import TauCeti.Probability.RandomWalk.Group.Kesten

/-!
# The cogrowth formula and Grigorchuk's criterion

Let `φ : FreeGroup α →* Γ` be a homomorphism out of the free group on a finite type with `k`
elements, and let `ρ` be the spectral radius of the image under `φ` of the simple random walk: the
walk on `Γ` whose steps are the images of the `2k` letters, each with probability `1 / (2k)`. The
cogrowth `c` of `φ` counts the reduced words in the kernel, and `ρ` counts all words that `φ`
sends to `1`. The **cogrowth formula** says that each determines the other above a threshold: with
`M = max c √(2k - 1)`,

```text
2k ρ = M + (2k - 1) / M.
```

So `ρ` is `√(2k - 1)/k`, its value for the free group itself, as long as `c ≤ √(2k - 1)`, and is
strictly larger afterwards. For `φ` surjective and `k ≥ 2`, combining this with Kesten's criterion
gives **Grigorchuk's criterion**: `Γ` is amenable exactly when `c = 2k - 1`, the growth rate of the
free group.

## Proof

Write `λ(t) = t + (2k - 1)/t`. Off `1`, the function `x ↦ t^(-|x|)` on the Cayley tree is an
eigenfunction of the adjacency operator, with eigenvalue `λ(t)`
(`FreeGroup.sum_inv_pow_norm_mk_singleton_mul`). Let `μ` be the step law of the walk on the free
group, so that the return probability `p_n` of the image walk is the sum of `μ^{*n}` over the kernel
of `φ` (`MonoidAlgebra.hasSum_ker_coeff_pow`).

* For `t ≥ 1` the function is superharmonic also at `1`, so `μ^{*n}(x) ≤ (λ(t)/2k)ⁿ t^(-|x|)`. If
  `t > c`, summing over the kernel gives `p_n ≤ K (λ(t)/2k)ⁿ`, hence `2k ρ ≤ λ(t)`.
* For `t > √(2k - 1)` the walk killed at rate `2k/λ(t)` satisfies
  `t^(-|x|) ≤ ∑ₙ (2k/λ(t))ⁿ μ^{*n}(x)`. If `2k ρ < λ(t)`, summing over the kernel gives
  `∑_{x ∈ ker φ} t^(-|x|) ≤ ∑ₙ (2k ρ/λ(t))ⁿ < ∞`, hence `c ≤ t`.

This replaces the comparison of singularities of generating functions in the cited proof.

## Main results

* `MonoidHom.two_mul_card_mul_walkSpectralRadius_eq`: the cogrowth formula.
* `MonoidHom.sqrt_lt_cogrowth_iff`,
  `MonoidHom.two_mul_card_mul_walkSpectralRadius_eq_of_sqrt_lt_cogrowth`,
  `MonoidHom.walkSpectralRadius_eq_of_cogrowth_le_sqrt`: its three clauses, for `c` above and below
  the threshold.
* `MonoidHom.walkSpectralRadius_eq_one_iff_cogrowth_eq`: for `k ≥ 2`, `ρ = 1` exactly when
  `c = 2k - 1`.
* `MonoidHom.amenable_iff_cogrowth_eq`: Grigorchuk's criterion.

## References

* R. I. Grigorchuk, *Symmetrical random walks on discrete groups*, in: Multicomponent Random
  Systems, Adv. Probab. Related Topics 6, Dekker, New York, 1980, 285–325.
* S. Northshield, *Cogrowth of regular graphs*, Proc. Amer. Math. Soc. 116 (1992), 203–205.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 6.10, p. 190, and Exercise 6.10, p. 191.
-/

public section

open Filter Finset FreeGroup MonoidAlgebra Topology

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The laws of the walk on the free group against radial eigenfunctions -/

/-- The eigenvalue `λ(t) = t + (2k - 1)/t` of the radial function `x ↦ t^(-|x|)` on the Cayley tree
of the free group of rank `k`. -/
private noncomputable def eigen (α : Type*) [Fintype α] (t : ℝ) : ℝ :=
  t + (2 * Fintype.card α - 1) / t

omit [DecidableEq α] in
private theorem eigen_pos [Nonempty α] {t : ℝ} (ht : 0 < t) : 0 < eigen α t := by
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have : (0 : ℝ) ≤ 2 * Fintype.card α - 1 := by linarith
  unfold eigen
  positivity

omit [DecidableEq α] in
/-- One step of the walk: `μ^{*(n+1)}(g)` is the average of `μ^{*n}` over the neighbours of `g`. -/
private theorem coeff_freeGroupStep_pow_succ (n : ℕ) (g : FreeGroup α) :
    (freeGroupStep α ^ (n + 1)).coeff g =
      (2 * Fintype.card α : ℝ)⁻¹ *
        ∑ x : α × Bool, (freeGroupStep α ^ n).coeff (mk [x] * g) := by
  classical
  rw [pow_succ', freeGroupStep_eq_smul_sphereSum_one, smul_mul_assoc, coeff_smul_apply,
    coeff_sphereSum_one_mul, smul_eq_mul]

omit [DecidableEq α] in
private theorem coeff_step_nonneg (g : FreeGroup α) : 0 ≤ (freeGroupStep α).coeff g := by
  classical
  rw [coeff_freeGroupStep]
  split_ifs <;> positivity

omit [DecidableEq α] in
private theorem coeff_freeGroupStep_pow_nonneg (n : ℕ) (g : FreeGroup α) :
    0 ≤ (freeGroupStep α ^ n).coeff g := by
  rw [← MonoidAlgebra.convPow_coeff]
  exact convPow_nonneg coeff_step_nonneg n g

/-- For `t ≥ 1` the radial function `x ↦ t^(-|x|)` is superharmonic for the eigenvalue `λ(t)`. -/
private theorem sum_inv_pow_norm_le {t : ℝ} (ht : 1 ≤ t) (g : FreeGroup α) :
    ∑ x : α × Bool, t⁻¹ ^ norm (mk [x] * g) ≤ eigen α t * t⁻¹ ^ norm g := by
  have ht0 : 0 < t := by linarith
  rw [sum_inv_pow_norm_mk_singleton_mul ht0.ne']
  split_ifs with hg
  · subst hg
    have : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht).trans ht
    rw [FreeGroup.norm_one, pow_zero, mul_one, eigen, sub_div, one_div]
    linarith
  · exact le_rfl

/-- For `t ≥ 1`, `μ^{*n}(g) ≤ (λ(t) / 2k)ⁿ t^(-|g|)`. -/
private theorem coeff_freeGroupStep_pow_le [Nonempty α] {t : ℝ} (ht : 1 ≤ t) (n : ℕ)
    (g : FreeGroup α) :
    (freeGroupStep α ^ n).coeff g ≤
      (eigen α t / (2 * Fintype.card α)) ^ n * t⁻¹ ^ norm g := by
  have ht0 : 0 < t := by linarith
  have hE := eigen_pos (α := α) ht0
  induction n generalizing g with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, one_def, coeff_single]
    by_cases hg : g = 1
    · simp [hg]
    · rw [Finsupp.single_eq_of_ne hg]
      positivity
  | succ n ih =>
    rw [coeff_freeGroupStep_pow_succ]
    calc _ ≤ (2 * Fintype.card α : ℝ)⁻¹ * ∑ x : α × Bool,
          (eigen α t / (2 * Fintype.card α)) ^ n * t⁻¹ ^ norm (mk [x] * g) := by
          gcongr with x
          exact ih _
      _ ≤ (2 * Fintype.card α : ℝ)⁻¹ * ((eigen α t / (2 * Fintype.card α)) ^ n *
          (eigen α t * t⁻¹ ^ norm g)) := by
          rw [← mul_sum]
          gcongr
          exact sum_inv_pow_norm_le ht g
      _ = _ := by ring

/-- For `1 ≤ u` and `1 ≤ t`, the function `x ↦ t^(-|x|)` is at most the partial sums of the Green
function `∑ₙ (2k/λ(t))ⁿ μ^{*n}` of the walk on the free group, up to an error that tends to `0`
when `λ(u) < λ(t)`. -/
private theorem inv_pow_norm_le_sum [Nonempty α] {t u : ℝ} (hu : 1 ≤ u) (hut : u ≤ t) (N : ℕ)
    (g : FreeGroup α) :
    t⁻¹ ^ norm g ≤
      ∑ n ∈ range N, (2 * Fintype.card α / eigen α t) ^ n * (freeGroupStep α ^ n).coeff g +
        (eigen α u / eigen α t) ^ N * u⁻¹ ^ norm g := by
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hE := eigen_pos (α := α) ht0
  have hEu := eigen_pos (α := α) hu0
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  induction N generalizing g with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero, one_mul, zero_add]
    gcongr
  | succ N ih =>
    -- sum the induction hypothesis over the neighbours of `g`
    have h1 := Finset.sum_le_sum fun (x : α × Bool) (_ : x ∈ univ) ↦ ih (mk [x] * g)
    rw [sum_add_distrib, ← mul_sum, sum_comm] at h1
    have h2 := h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sum_inv_pow_norm_le hu g)
      (by positivity : 0 ≤ (eigen α u / eigen α t) ^ N)) _)
    -- the partial sums satisfy `S_{N+1} = δ₁ + (2k/λ(t)) μ ⋆ S_N`
    have h3 : ∑ n ∈ range (N + 1),
        (2 * Fintype.card α / eigen α t) ^ n * (freeGroupStep α ^ n).coeff g =
        (if g = 1 then 1 else 0) + (eigen α t)⁻¹ * ∑ n ∈ range N, ∑ x : α × Bool,
          (2 * Fintype.card α / eigen α t) ^ n * (freeGroupStep α ^ n).coeff (mk [x] * g) := by
      rw [sum_range_succ', add_comm, mul_sum]
      congr 1
      · simp [one_def, Finsupp.single_apply]
      · refine sum_congr rfl fun n _ ↦ ?_
        rw [coeff_freeGroupStep_pow_succ, ← mul_sum, pow_succ]
        field_simp
    have h4 : t⁻¹ ^ norm g ≤ (if g = 1 then 1 else 0) +
        (eigen α t)⁻¹ * ∑ x : α × Bool, t⁻¹ ^ norm (mk [x] * g) := by
      rw [sum_inv_pow_norm_mk_singleton_mul ht0.ne']
      split_ifs with hg
      · subst hg
        simp only [FreeGroup.norm_one, pow_zero, le_add_iff_nonneg_right]
        positivity
      · rw [← eigen, inv_mul_cancel_left₀ hE.ne', zero_add]
    rw [h3, add_assoc]
    refine h4.trans (add_le_add le_rfl ?_)
    calc _ ≤ (eigen α t)⁻¹ * _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
        rw [mul_add, pow_succ]
        congr 1
        field_simp

/-! ### Comparison of the cogrowth and the spectral radius -/

section Image

variable {Γ : Type*} [Monoid Γ]

omit [DecidableEq α] in
private theorem coeff_mapDomain_freeGroupStep_nonneg (φ : FreeGroup α →* Γ) (g : Γ) :
    0 ≤ (mapDomain φ (freeGroupStep α)).coeff g := by
  rw [coeff_mapDomain]
  exact Finsupp.mapDomain_nonneg (fun w ↦ coeff_step_nonneg w) g

/-- For `t ≥ 1` above the cogrowth, `2k ρ ≤ λ(t)`. -/
private theorem mul_walkSpectralRadius_le_eigen [Nonempty α] {φ : FreeGroup α →* Γ} {t : ℝ}
    (ht : 1 ≤ t) (hc : φ.cogrowth < t) :
    2 * Fintype.card α * walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff ≤
      eigen α t := by
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hE := eigen_pos (α := α) (zero_lt_one.trans_le ht)
  have hsum := MonoidHom.summable_inv_pow_norm_of_cogrowth_lt hc
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  refine walkSpectralRadius_le_of_returnProb_le_mul_pow
    (K := ∑' w : φ.ker, t⁻¹ ^ norm (w : FreeGroup α))
    (coeff_mapDomain_freeGroupStep_nonneg φ) (by positivity) (.of_forall fun n ↦ ?_)
  rw [mul_comm]
  exact hasSum_le (fun w ↦ coeff_freeGroupStep_pow_le ht n _) (hasSum_ker_coeff_pow φ _ n)
    (hsum.hasSum.mul_left _)

/-- For `t > √(2k - 1)` with `2k ρ < λ(t)`, the cogrowth is at most `t`. -/
private theorem cogrowth_le_of_mul_walkSpectralRadius_lt_eigen [Nonempty α]
    {φ : FreeGroup α →* Γ} {t : ℝ} (ht : √(2 * Fintype.card α - 1) < t)
    (hρ : 2 * Fintype.card α * walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff <
      eigen α t) : φ.cogrowth ≤ t := by
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  set ν := (mapDomain φ (freeGroupStep α)).coeff
  set ρ := walkSpectralRadius ⇑ν
  have hk : 1 ≤ k := Nat.one_le_cast.2 Fintype.card_pos
  set u := √(2 * k - 1)
  have hu : 1 ≤ u := Real.one_le_sqrt.2 (by linarith)
  have ht0 : 0 < t := by linarith
  have hE := eigen_pos (α := α) ht0
  have hν0 := coeff_mapDomain_freeGroupStep_nonneg φ
  have hρ0 : 0 ≤ ρ := walkSpectralRadius_nonneg hν0
  -- the killed walk has a finite Green function at `1`
  have hq0 : 0 ≤ 2 * k / eigen α t * ρ := by positivity
  have hq1 : 2 * k / eigen α t * ρ < 1 := by rwa [div_mul_eq_mul_div, div_lt_one hE]
  -- `λ` is smallest at `u = √(2k - 1)`
  have hu2 : u ^ 2 = 2 * k - 1 := Real.sq_sqrt (by linarith)
  have hlt : eigen α u / eigen α t < 1 := by
    rw [div_lt_one hE, eigen, eigen, ← hk_def, ← hu2, ← sub_pos]
    have : t + u ^ 2 / t - (u + u ^ 2 / u) = (t - u) ^ 2 / t := by field_simp; ring
    rw [this]
    have := sub_pos.2 ht
    positivity
  have hE0 : 0 ≤ eigen α u / eigen α t := div_nonneg (eigen_pos (by linarith)).le hE.le
  refine MonoidHom.cogrowth_le_of_summable_inv_pow_norm ht0 (summable_of_sum_le
    (c := (1 - 2 * k / eigen α t * ρ)⁻¹) (fun w ↦ by positivity) fun s ↦ ?_)
  -- for a finite set `s` of the kernel, sum the bound of `t^(-|x|)` by the Green function over `s`
  have hbound (N : ℕ) : ∑ w ∈ s, t⁻¹ ^ norm (w : FreeGroup α) ≤
      (1 - 2 * k / eigen α t * ρ)⁻¹ +
        (eigen α u / eigen α t) ^ N * ∑ w ∈ s, u⁻¹ ^ norm (w : FreeGroup α) := by
    refine (sum_le_sum (g := fun w : φ.ker ↦ _) fun w _ ↦
      inv_pow_norm_le_sum hu ht.le N (w : FreeGroup α)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_comm]
    gcongr
    refine le_trans (sum_le_sum fun n _ ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (range N) fun _ _ ↦ by positivity)
      |>.trans_eq (tsum_geometric_of_lt_one hq0 hq1)
    rw [← mul_sum, mul_pow]
    gcongr
    exact (sum_le_hasSum s (fun w _ ↦ coeff_freeGroupStep_pow_nonneg n _)
      (hasSum_ker_coeff_pow φ _ n)).trans (returnProb_le_walkSpectralRadius_pow hν0
        (summable_of_hasFiniteSupport ν.hasFiniteSupport) n)
  refine ge_of_tendsto' (x := atTop) ?_ hbound
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hE0 hlt).mul_const _).const_add
    (1 - 2 * k / eigen α t * ρ)⁻¹

omit [DecidableEq α] in
/-- The image walk returns to `1` at least as often as the walk on the free group, so
`2 √(2k - 1) ≤ 2k ρ`. -/
private theorem two_mul_sqrt_le_mul_walkSpectralRadius [Nonempty α] (φ : FreeGroup α →* Γ) :
    2 * √(2 * Fintype.card α - 1) ≤
      2 * Fintype.card α * walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff := by
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hμ0 := coeff_step_nonneg (α := α)
  have hν0 := coeff_mapDomain_freeGroupStep_nonneg φ
  have h : walkSpectralRadius ⇑(freeGroupStep α).coeff ≤
      walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff := by
    rw [walkSpectralRadius_def, walkSpectralRadius_def]
    refine limsup_le_limsup (.of_forall fun n ↦ Real.rpow_le_rpow (returnProb_nonneg hμ0 n) ?_
      (by positivity)) (isCoboundedUnder_le_of_le atTop fun n ↦
        Real.rpow_nonneg (returnProb_nonneg hμ0 n) _)
      (isBoundedUnder_returnProb_rpow hν0 (summable_of_hasFiniteSupport
        (mapDomain φ (freeGroupStep α)).coeff.hasFiniteSupport))
    rw [returnProb_coeff]
    exact le_hasSum (hasSum_ker_coeff_pow φ _ n) 1 fun _ _ ↦ coeff_freeGroupStep_pow_nonneg n _
  rw [walkSpectralRadius_freeGroupStep, div_le_iff₀ hk] at h
  linarith

end Image

end TauCeti

/-! ### The cogrowth formula -/

namespace MonoidHom

open TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {Γ : Type*} [Monoid Γ]

/-- **The cogrowth formula** (Grigorchuk; Lyons–Peres, Theorem 6.10). Let `φ` be a homomorphism out
of the free group of rank `k` with cogrowth `c`, let `ρ` be the spectral radius of the image under
`φ` of the simple random walk, and put `M = max c √(2k - 1)`. Then `2k ρ = M + (2k - 1) / M`. -/
theorem two_mul_card_mul_walkSpectralRadius_eq (φ : FreeGroup α →* Γ) :
    2 * Fintype.card α * walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff =
      max (φ.cogrowth) √(2 * Fintype.card α - 1) +
        (2 * Fintype.card α - 1) / max (φ.cogrowth) √(2 * Fintype.card α - 1) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : φ.cogrowth = 0 :=
      cogrowth_eq_zero_of_injective (Function.injective_of_subsingleton _)
    simp [this, Real.sqrt_eq_zero_of_nonpos]
  set r := √(2 * Fintype.card α - 1 : ℝ)
  set M := max (φ.cogrowth) r with hM
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith)
  have hrM : r ≤ M := le_max_right _ _
  have hM0 : M ≠ 0 := by linarith
  have hcont : ContinuousAt (eigen α) M := by
    unfold eigen
    fun_prop (disch := assumption)
  refine le_antisymm ?_ ?_
  · -- `2k ρ ≤ λ(t)` for every `t > M`; let `t` tend to `M`
    refine ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] M) _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_walkSpectralRadius_le_eigen ((hr1.trans hrM).trans (Set.mem_Ioi.1 ht).le)
      ((le_max_left _ _).trans_lt ht)
  · rcases le_or_gt (φ.cogrowth) r with hc | hc
    · have h2 : (2 * Fintype.card α - 1 : ℝ) = r * r :=
        (Real.mul_self_sqrt (by linarith)).symm
      rw [hM, max_eq_right hc, h2, mul_div_cancel_right₀ _ (by linarith), ← two_mul]
      exact two_mul_sqrt_le_mul_walkSpectralRadius φ
    · -- `λ(t) ≤ 2k ρ` for `r < t < c`; let `t` tend to `c`
      have hMc : M = φ.cogrowth := max_eq_left hc.le
      refine le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] M) _) ?_
      filter_upwards [Ioo_mem_nhdsLT (hMc ▸ hc : r < M)] with t ht
      by_contra! hlt
      exact (cogrowth_le_of_mul_walkSpectralRadius_lt_eigen ht.1 hlt).not_gt (hMc ▸ ht.2)

/-- **The cogrowth formula below the threshold.** If the cogrowth is at most `√(2k - 1)`, then the
image walk has the spectral radius `√(2k - 1)/k` of the walk on the free group itself. -/
theorem walkSpectralRadius_eq_of_cogrowth_le_sqrt {φ : FreeGroup α →* Γ}
    (hc : φ.cogrowth ≤ √(2 * Fintype.card α - 1)) :
    walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff =
      √(2 * Fintype.card α - 1) / Fintype.card α := by
  have h := φ.two_mul_card_mul_walkSpectralRadius_eq
  rcases isEmpty_or_nonempty α with hα | hα
  · -- over an empty alphabet the step law is `0`
    have hs : freeGroupStep α = 0 := by simp [freeGroupStep_eq_smul_sphereSum_one]
    simp [hs]
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  rw [max_eq_right hc, Real.div_sqrt] at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- **The cogrowth formula above the threshold.** If the cogrowth `c` exceeds `√(2k - 1)`, then
`2k ρ = c + (2k - 1) / c`. -/
theorem two_mul_card_mul_walkSpectralRadius_eq_of_sqrt_lt_cogrowth {φ : FreeGroup α →* Γ}
    (hc : √(2 * Fintype.card α - 1) < φ.cogrowth) :
    2 * Fintype.card α * walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff =
      φ.cogrowth + (2 * Fintype.card α - 1) / φ.cogrowth := by
  rw [two_mul_card_mul_walkSpectralRadius_eq, max_eq_left hc.le]

/-- The cogrowth exceeds `√(2k - 1)` exactly when the spectral radius of the image walk exceeds
the spectral radius `√(2k - 1)/k` of the walk on the free group. -/
theorem sqrt_lt_cogrowth_iff {φ : FreeGroup α →* Γ} :
    √(2 * Fintype.card α - 1) < φ.cogrowth ↔ √(2 * Fintype.card α - 1) / Fintype.card α <
      walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff := by
  refine ⟨fun hc ↦ ?_, fun h ↦ lt_of_not_ge fun hc ↦
    h.ne' (walkSpectralRadius_eq_of_cogrowth_le_sqrt hc)⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [cogrowth_eq_zero_of_injective (Function.injective_of_subsingleton _)] at hc
    exact absurd hc (Real.sqrt_nonneg _).not_gt
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have h := two_mul_card_mul_walkSpectralRadius_eq_of_sqrt_lt_cogrowth hc
  have hc0 : 0 < φ.cogrowth := (Real.sqrt_nonneg _).trans_lt hc
  have hr2 : √(2 * Fintype.card α - 1 : ℝ) ^ 2 = 2 * Fintype.card α - 1 :=
    Real.sq_sqrt (by linarith)
  -- `c + r² / c - 2 r = (c - r)² / c > 0` for `r = √(2k - 1)`
  have hpos : 0 < (φ.cogrowth - √(2 * Fintype.card α - 1 : ℝ)) ^ 2 / φ.cogrowth := by
    have := sub_pos.2 hc
    positivity
  have heq : (φ.cogrowth - √(2 * Fintype.card α - 1 : ℝ)) ^ 2 / φ.cogrowth = φ.cogrowth +
      (2 * Fintype.card α - 1) / φ.cogrowth - 2 * √(2 * Fintype.card α - 1 : ℝ) := by
    rw [sub_sq, hr2]
    field_simp
    ring
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-! ### Grigorchuk's criterion -/

/-- For a free group of rank `k ≥ 2`, the image of the simple random walk has spectral radius `1`
exactly when the kernel has the largest cogrowth `2k - 1`. -/
theorem walkSpectralRadius_eq_one_iff_cogrowth_eq [Nontrivial α] {φ : FreeGroup α →* Γ} :
    walkSpectralRadius ⇑(mapDomain φ (freeGroupStep α)).coeff = 1 ↔
      φ.cogrowth = 2 * Fintype.card α - 1 := by
  have hk : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.one_lt_card (α := α)
  have hr1 : 1 < √(2 * Fintype.card α - 1 : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hrk := sqrt_two_mul_card_sub_one_lt_card (α := α)
  constructor <;> intro h
  · have hc : √(2 * Fintype.card α - 1) < φ.cogrowth := by
      rwa [sqrt_lt_cogrowth_iff, h, div_lt_one (by linarith)]
    have h' := two_mul_card_mul_walkSpectralRadius_eq_of_sqrt_lt_cogrowth hc
    -- `2k = c + (2k - 1) / c` means `(c - 1) (c - (2k - 1)) = 0`, and `c > 1`
    rw [h, mul_one, ← sub_eq_iff_eq_add', eq_div_iff (by linarith)] at h'
    have : (φ.cogrowth - 1) * (φ.cogrowth - (2 * Fintype.card α - 1)) = 0 := by
      linear_combination -h'
    rcases mul_eq_zero.1 this with h1 | h1 <;> linarith
  · have h' := two_mul_card_mul_walkSpectralRadius_eq_of_sqrt_lt_cogrowth
      (φ := φ) (by rw [h]; linarith)
    rw [h, div_self (by linarith)] at h'
    exact mul_left_cancel₀ (by linarith : (2 * Fintype.card α : ℝ) ≠ 0) (by linarith)

omit [DecidableEq α] in
/-- The step law of the image walk: each of the `2k` letters `a`, `a⁻¹` contributes `1 / (2k)` at
its image. -/
private theorem coeff_mapDomain_freeGroupStep {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (φ : FreeGroup α →* Γ) (h : Γ) :
    (mapDomain φ (freeGroupStep α)).coeff h = (2 * Fintype.card α : ℝ)⁻¹ *
      ∑ a : α, ((if h = φ (of a) then 1 else 0) + if h = (φ (of a))⁻¹ then 1 else 0) := by
  classical
  rw [freeGroupStep_eq_smul_sphereSum_one, sphereSum_one_eq_sum_of, ← mapDomainRingHom_apply]
  simp [coeff_sum, Finsupp.single_apply, mapDomainRingHom_apply, Finset.mul_sum, @eq_comm _ h,
    Finset.smul_sum, Finsupp.mapDomain_add, Finsupp.mapDomain_single, mul_add]

/-- **Grigorchuk's criterion.** Let `φ` be a surjective homomorphism from the free group of rank
`k ≥ 2` onto a discrete group `Γ`. Then `Γ` is amenable exactly when the kernel of `φ` has the
largest cogrowth `2k - 1`. -/
theorem amenable_iff_cogrowth_eq [Nontrivial α] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {φ : FreeGroup α →* Γ} (hφ : Function.Surjective φ) :
    Amenable Γ ↔ φ.cogrowth = 2 * Fintype.card α - 1 := by
  classical
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  set ν := ⇑(mapDomain φ (freeGroupStep α)).coeff with hν
  have hν0 : ∀ h, 0 ≤ ν h := coeff_mapDomain_freeGroupStep_nonneg φ
  have hνs (h : Γ) : ν h⁻¹ = ν h := by
    simp only [hν, coeff_mapDomain_freeGroupStep, inv_eq_iff_eq_inv, inv_inv]
    exact congrArg _ (sum_congr rfl fun a _ ↦ add_comm _ _)
  have hν1 : HasSum ν 1 := by
    have h := (hasSum_sum (s := univ) fun (a : α) _ ↦
      (hasSum_ite_eq (φ (of a)) (1 : ℝ)).add (hasSum_ite_eq (φ (of a))⁻¹ 1)).mul_left
        (2 * Fintype.card α : ℝ)⁻¹
    convert h using 1
    · exact funext fun h ↦ by rw [hν, coeff_mapDomain_freeGroupStep]
    · simp only [sum_const, card_univ, nsmul_eq_mul]
      field_simp
      norm_num
  -- the support contains the images of the free generators, which generate `Γ`
  have hgen : Subgroup.closure (Function.support ν) = ⊤ := by
    rw [eq_top_iff, ← Subgroup.map_top_of_surjective φ hφ, ← FreeGroup.closure_range_of,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    refine Subgroup.subset_closure (ne_of_gt ?_)
    rw [hν, coeff_mapDomain_freeGroupStep]
    have h0 (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by split_ifs <;> norm_num
    refine mul_pos (by positivity)
      (sum_pos' (fun _ _ ↦ add_nonneg (h0 _) (h0 _)) ⟨a, mem_univ _, ?_⟩)
    exact add_pos_of_pos_of_nonneg (by simp) (h0 _)
  rw [← walkSpectralRadius_eq_iff_amenable hν0 hν1 hνs hgen, hν,
    walkSpectralRadius_eq_one_iff_cogrowth_eq]

end MonoidHom

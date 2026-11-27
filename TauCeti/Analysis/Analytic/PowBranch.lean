/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

-- Proof-only: products, powers and composites of analytic functions.
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
-- Proof-only: the isolated-zeros dichotomy `AnalyticAt.eventually_eq_or_eventually_ne`.
import Mathlib.Analysis.Analytic.IsolatedZeros
-- Proof-only: an injective linear map out of `𝕜 × 𝕜` is antilipschitz.
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local injectivity and isolated coincidences of power branches

After the Micallef–White normal form, a branch of a pseudoholomorphic curve through a point of
multiplicity `k` is written, in suitable source and target coordinates, as a **power branch**

`u z = (z ^ k, f z)`

with `f` analytic at `0`, and two branches through the same point either have independent tangent
lines or are written in common coordinates as two power branches. This file supplies the two
local facts about such branches on which positivity and isolation of local intersection numbers
rest: when a branch is injective near `0`, and when two branches meet only at the origin.

* **Local injectivity.** If `u z = u w` with `z ≠ 0`, then `w = ζ z` for a `k`th root of unity
  `ζ`. For each of the finitely many roots `ζ ≠ 1` the difference `f (ζ z) - f z` is analytic at
  `0`, so it either vanishes near `0` or has no zero in a punctured neighbourhood of `0`. Hence a
  power branch is injective on a neighbourhood of `0` unless `f ∘ (ζ * ·)` and `f` agree near `0`
  for some `k`th root of unity `ζ ≠ 1` (`AnalyticAt.exists_mem_nhds_injOn_pow_prod_or`), and that
  exception is exactly the failure of local injectivity
  (`AnalyticAt.exists_mem_nhds_injOn_pow_prod_iff`). In the exceptional case every point near `0`
  other than `0` shares its value with another point. So a branch whose injective points
  accumulate at `0`, as they do for a simple curve, whose noninjective points contain no open set,
  is injective near `0` (`AnalyticAt.exists_mem_nhds_injOn_pow_prod_of_frequently`).
* **Isolation of tangent branches.** Over an algebraically closed field, let
  `u₁ z = (z ^ k₁, f₁ z)` and `u₂ w = (w ^ k₂, f₂ w)`. A coincidence `u₁ z = u₂ w` with
  `z = t ^ k₂ ≠ 0` forces `w = β t ^ k₁` for a `k₂`th root of unity `β`, so the coincidences near
  the origin are the zeros near `0` of the finitely many analytic functions
  `t ↦ f₁ (t ^ k₂) - f₂ (β t ^ k₁)`. The origin is therefore an isolated coincidence exactly when
  none of them vanishes identically near `0` (`AnalyticAt.eventually_nhdsNE_pow_prod_ne_or`,
  `AnalyticAt.eventually_nhdsNE_pow_prod_ne_iff`); otherwise the two branches share the arc
  `t ↦ u₁ (t ^ k₂) = u₂ (β t ^ k₁)`.
* **Isolation of transverse branches.** If `u₁ z = z ^ k₁ a + O(z ^ (k₁ + 1))` and
  `u₂ w = w ^ k₂ b + O(w ^ (k₂ + 1))` with `a`, `b` linearly independent, then `u₁ z = u₂ w` near
  the origin only for `z = w = 0` (`LinearIndependent.eventually_apply_eq_apply_imp_eq_zero`). The
  proof is the lower bound `‖λ a + μ b‖ ≥ c max ‖λ‖ ‖μ‖` for independent `a`, `b`, against which
  the remainders are of higher order.

## References

* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E (local behaviour of branches and positivity of
  intersections).
-/

public section

open Filter Set Asymptotics Polynomial
open scoped Topology

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace AnalyticAt

/-! ### Local injectivity of a power branch -/

section Injectivity

variable {f : 𝕜 → F} {k : ℕ}

/-- A **power branch** `z ↦ (z ^ k, f z)` with `k ≠ 0` and `f` analytic at `0` is injective on a
neighbourhood of `0`, unless `f (ζ z) = f z` near `0` for some `k`th root of unity `ζ ≠ 1`. -/
theorem exists_mem_nhds_injOn_pow_prod_or (hf : AnalyticAt 𝕜 f 0) (hk : k ≠ 0) :
    (∃ U ∈ 𝓝 (0 : 𝕜), InjOn (fun z => (z ^ k, f z)) U) ∨
      ∃ ζ : 𝕜, ζ ^ k = 1 ∧ ζ ≠ 1 ∧ ∀ᶠ z in 𝓝 0, f (ζ * z) = f z := by
  classical
  by_cases hζ : ∃ ζ : 𝕜, ζ ^ k = 1 ∧ ζ ≠ 1 ∧ ∀ᶠ z in 𝓝 0, f (ζ * z) = f z
  · exact Or.inr hζ
  refine Or.inl ?_
  -- Off `0`, no root of unity `ζ ≠ 1` identifies `f (ζ z)` with `f z`.
  have hne : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), ∀ ζ ∈ nthRootsFinset k (1 : 𝕜), ζ ≠ 1 → f (ζ * z) ≠ f z := by
    refine (eventually_all_finset _).2 fun ζ hζk => ?_
    by_cases hζ1 : ζ = 1
    · exact Eventually.of_forall fun _ h => (h hζ1).elim
    have hfζ : AnalyticAt 𝕜 (fun z => f (ζ * z)) 0 :=
      hf.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero ζ)
    refine ((hfζ.eventually_eq_or_eventually_ne hf).resolve_left fun h => hζ
      ⟨ζ, (mem_nthRootsFinset (Nat.pos_of_ne_zero hk) 1).1 hζk, hζ1, h⟩).mono fun _ h _ => h
  refine ⟨_, eventually_nhdsWithin_iff.1 hne, fun z hz w _ hzw => ?_⟩
  obtain ⟨hpow, hfzw⟩ := Prod.mk.inj hzw
  by_cases hz0 : z = 0
  · subst hz0
    rw [zero_pow hk, eq_comm, pow_eq_zero_iff hk] at hpow
    exact hpow.symm
  have hζk : (w / z) ^ k = 1 := by rw [div_pow, ← hpow, div_self (pow_ne_zero _ hz0)]
  have hw : w = w / z * z := (div_mul_cancel₀ w hz0).symm
  by_contra hzw'
  refine hz hz0 (w / z) ((mem_nthRootsFinset (Nat.pos_of_ne_zero hk) 1).2 hζk)
    (fun h => hzw' ?_) ?_
  · rw [hw, h, one_mul]
  · rw [← hw, hfzw]

/-- A **power branch** `z ↦ (z ^ k, f z)` with `k ≠ 0` and `f` analytic at `0` is injective on a
neighbourhood of `0` if and only if there is no `k`th root of unity `ζ ≠ 1` with `f (ζ z) = f z`
near `0`. -/
theorem exists_mem_nhds_injOn_pow_prod_iff (hf : AnalyticAt 𝕜 f 0) (hk : k ≠ 0) :
    (∃ U ∈ 𝓝 (0 : 𝕜), InjOn (fun z => (z ^ k, f z)) U) ↔
      ¬∃ ζ : 𝕜, ζ ^ k = 1 ∧ ζ ≠ 1 ∧ ∀ᶠ z in 𝓝 0, f (ζ * z) = f z := by
  refine ⟨?_, (hf.exists_mem_nhds_injOn_pow_prod_or hk).resolve_right⟩
  rintro ⟨U, hU, hinj⟩ ⟨ζ, hζk, hζ1, hfζ⟩
  have hζU : ∀ᶠ z in 𝓝 (0 : 𝕜), ζ * z ∈ U :=
    ((continuous_const_mul ζ).tendsto' 0 0 (mul_zero ζ)).eventually hU
  have hev : ∀ᶠ z in 𝓝 (0 : 𝕜), z ∈ U ∧ ζ * z ∈ U ∧ f (ζ * z) = f z :=
    (show ∀ᶠ z in 𝓝 (0 : 𝕜), z ∈ U from hU).and (hζU.and hfζ)
  obtain ⟨z, hz0, hzU, hζzU, hfz⟩ :=
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hev)).exists (f := 𝓝[≠] (0 : 𝕜))
  have hζz : ζ * z = z := hinj hζzU hzU (by simp [mul_pow, hζk, hfz])
  exact hζ1 (mul_right_cancel₀ hz0 (by rw [hζz, one_mul]))

/-- A **power branch** `z ↦ (z ^ k, f z)` with `k ≠ 0` and `f` analytic at `0` is injective on a
neighbourhood of `0` if its injective points, those `z` at which no `w ≠ z` takes the same value,
accumulate at `0`. For the branch of a simple curve the noninjective points contain no open set,
so this holds. -/
theorem exists_mem_nhds_injOn_pow_prod_of_frequently (hf : AnalyticAt 𝕜 f 0) (hk : k ≠ 0)
    (h : ∃ᶠ z in 𝓝[≠] (0 : 𝕜), ∀ w, (w ^ k, f w) = (z ^ k, f z) → w = z) :
    ∃ U ∈ 𝓝 (0 : 𝕜), InjOn (fun z => (z ^ k, f z)) U := by
  refine (hf.exists_mem_nhds_injOn_pow_prod_or hk).resolve_right ?_
  rintro ⟨ζ, hζk, hζ1, hfζ⟩
  obtain ⟨z, hinj, hz0, hfz⟩ :=
    (h.and_eventually (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hfζ))).exists
  refine hζ1 (mul_right_cancel₀ (show z ≠ 0 from hz0) ?_)
  rw [one_mul]
  exact hinj (ζ * z) (by simp [mul_pow, hζk, hfz])

end Injectivity

/-! ### Isolated coincidences of two tangent power branches -/

section Tangent

variable [IsAlgClosed 𝕜] {f₁ f₂ : 𝕜 → F} {k₁ k₂ : ℕ}

/-- Over an algebraically closed field, two **power branches** `z ↦ (z ^ k₁, f₁ z)` and
`w ↦ (w ^ k₂, f₂ w)`, with `k₁, k₂ ≠ 0` and `f₁`, `f₂` analytic at `0`, meet near the origin only
at `(0, 0)`, unless `f₁ (t ^ k₂) = f₂ (β t ^ k₁)` near `0` for some `k₂`th root of unity `β`. -/
theorem eventually_nhdsNE_pow_prod_ne_or (hf₁ : AnalyticAt 𝕜 f₁ 0) (hf₂ : AnalyticAt 𝕜 f₂ 0)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (∀ᶠ p in 𝓝[≠] (0 : 𝕜 × 𝕜), (p.1 ^ k₁, f₁ p.1) ≠ (p.2 ^ k₂, f₂ p.2)) ∨
      ∃ β : 𝕜, β ^ k₂ = 1 ∧ ∀ᶠ t in 𝓝 0, f₁ (t ^ k₂) = f₂ (β * t ^ k₁) := by
  by_cases h : ∃ β : 𝕜, β ^ k₂ = 1 ∧ ∀ᶠ t in 𝓝 0, f₁ (t ^ k₂) = f₂ (β * t ^ k₁)
  · exact Or.inr h
  refine Or.inl ?_
  -- Off `0`, no root of unity `β` identifies `f₁ (t ^ k₂)` with `f₂ (β t ^ k₁)`.
  have hne : ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ∀ β ∈ nthRootsFinset k₂ (1 : 𝕜),
      f₁ (t ^ k₂) ≠ f₂ (β * t ^ k₁) := by
    refine (eventually_all_finset _).2 fun β hβ => ?_
    have hg₁ : AnalyticAt 𝕜 (fun t => f₁ (t ^ k₂)) 0 :=
      hf₁.comp_of_eq (analyticAt_id.pow k₂) (by simp [hk₂])
    have hg₂ : AnalyticAt 𝕜 (fun t => f₂ (β * t ^ k₁)) 0 :=
      hf₂.comp_of_eq (analyticAt_const.mul (analyticAt_id.pow k₁)) (by simp [hk₁])
    exact (hg₁.eventually_eq_or_eventually_ne hg₂).resolve_left fun h' =>
      h ⟨β, (mem_nthRootsFinset (Nat.pos_of_ne_zero hk₂) 1).1 hβ, h'⟩
  obtain ⟨δ, hδ, hδne⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
  have hδk : ‖(0 : 𝕜 × 𝕜).1‖ < δ ^ k₂ := by simpa using pow_pos hδ k₂
  have hsmall : ∀ᶠ p in 𝓝 (0 : 𝕜 × 𝕜), ‖p.1‖ < δ ^ k₂ :=
    (continuous_fst.norm.tendsto (0 : 𝕜 × 𝕜)).eventually (gt_mem_nhds hδk)
  refine eventually_nhdsWithin_iff.2 (hsmall.mono fun ⟨z, w⟩ hp hp0 heq => ?_)
  obtain ⟨hpow, hf⟩ := Prod.mk.inj heq
  simp only at hp hpow hf
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hk₁, eq_comm, pow_eq_zero_iff hk₂] at hpow
    exact hp0 (by rw [hpow]; rfl)
  -- Write `z = t ^ k₂`; then `w = β t ^ k₁` for a `k₂`th root of unity `β`.
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hk₂)
  have ht0 : t ≠ 0 := fun ht => hz0 (by rw [ht, zero_pow hk₂])
  have hβ : (w / t ^ k₁) ^ k₂ = 1 := by
    rw [div_pow, ← hpow, ← pow_mul, ← pow_mul, mul_comm, div_self (pow_ne_zero _ ht0)]
  have htδ : ‖t‖ < δ := by
    rw [norm_pow] at hp
    exact (pow_lt_pow_iff_left₀ (norm_nonneg t) hδ.le hk₂).1 hp
  refine hδne (by simpa using htδ) ht0 (w / t ^ k₁)
    ((mem_nthRootsFinset (Nat.pos_of_ne_zero hk₂) 1).2 hβ) ?_
  rw [div_mul_cancel₀ w (pow_ne_zero k₁ ht0), hf]

/-- Over an algebraically closed field, two **power branches** `z ↦ (z ^ k₁, f₁ z)` and
`w ↦ (w ^ k₂, f₂ w)`, with `k₁, k₂ ≠ 0` and `f₁`, `f₂` analytic at `0`, meet near the origin only
at `(0, 0)` if and only if they share no arc `t ↦ (t ^ k₂, β t ^ k₁)` with `β ^ k₂ = 1`, that is,
`f₁ (t ^ k₂) = f₂ (β t ^ k₁)` near `0` for no `k₂`th root of unity `β`. -/
theorem eventually_nhdsNE_pow_prod_ne_iff (hf₁ : AnalyticAt 𝕜 f₁ 0) (hf₂ : AnalyticAt 𝕜 f₂ 0)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (∀ᶠ p in 𝓝[≠] (0 : 𝕜 × 𝕜), (p.1 ^ k₁, f₁ p.1) ≠ (p.2 ^ k₂, f₂ p.2)) ↔
      ¬∃ β : 𝕜, β ^ k₂ = 1 ∧ ∀ᶠ t in 𝓝 0, f₁ (t ^ k₂) = f₂ (β * t ^ k₁) := by
  refine ⟨?_, (hf₁.eventually_nhdsNE_pow_prod_ne_or hf₂ hk₁ hk₂).resolve_right⟩
  rintro hne ⟨β, hβ, hf⟩
  -- The arc `t ↦ (t ^ k₂, β t ^ k₁)` leaves the origin and consists of coincidences.
  have hφ : Tendsto (fun t : 𝕜 => (t ^ k₂, β * t ^ k₁)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((((continuous_pow k₂).prodMk (continuous_const.mul (continuous_pow k₁))).tendsto' 0 0
        (by simp [hk₁, hk₂])).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact fun h => pow_ne_zero k₂ ht (congrArg Prod.fst h)
  obtain ⟨t, ht, hft⟩ := ((hφ.eventually hne).and (nhdsWithin_le_nhds hf)).exists
  refine ht (Prod.ext ?_ hft)
  dsimp only
  rw [mul_pow, hβ, one_mul, ← pow_mul, ← pow_mul, mul_comm]

end Tangent

end AnalyticAt

/-! ### Isolated coincidences of two transverse branches -/

namespace LinearIndependent

variable [CompleteSpace 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Two branches `u₁ z = z ^ k₁ a + O(z ^ (k₁ + 1))` and `u₂ w = w ^ k₂ b + O(w ^ (k₂ + 1))` with
linearly independent leading vectors `a` and `b` meet near the origin only at `(0, 0)`. -/
theorem eventually_apply_eq_apply_imp_eq_zero {a b : E} (hab : LinearIndependent 𝕜 ![a, b])
    {u₁ u₂ : 𝕜 → E} {k₁ k₂ : ℕ}
    (hu₁ : (fun z => u₁ z - z ^ k₁ • a) =O[𝓝 0] fun z => z ^ (k₁ + 1))
    (hu₂ : (fun w => u₂ w - w ^ k₂ • b) =O[𝓝 0] fun w => w ^ (k₂ + 1)) :
    ∀ᶠ p in 𝓝 (0 : 𝕜 × 𝕜), u₁ p.1 = u₂ p.2 → p = 0 := by
  -- The lower bound `max ‖s‖ ‖t‖ ≤ K ‖s a + t b‖`: `(s, t) ↦ s a + t b` is injective.
  obtain ⟨K, -, hK⟩ := ((LinearMap.toSpanSingleton 𝕜 E a).coprod
      (LinearMap.toSpanSingleton 𝕜 E b)).exists_antilipschitzWith <| LinearMap.ker_eq_bot'.2
    fun x hx => Prod.ext_iff.2 (LinearIndependent.pair_iff.1 hab x.1 x.2 (by simpa using hx))
  have hlow (s t : 𝕜) : max ‖s‖ ‖t‖ ≤ K * ‖s • a + t • b‖ := by
    simpa [Prod.norm_def] using ZeroHomClass.bound_of_antilipschitz _ hK (s, t)
  obtain ⟨C₁, hC₁⟩ := hu₁.bound
  obtain ⟨C₂, hC₂⟩ := hu₂.bound
  obtain ⟨ρ, hρ, hKρ⟩ := exists_pos_mul_lt one_pos (K * (|C₁| + |C₂|))
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜 × 𝕜) hρ,
    (continuous_fst.tendsto (0 : 𝕜 × 𝕜)).eventually hC₁,
    (continuous_snd.tendsto (0 : 𝕜 × 𝕜)).eventually hC₂] with ⟨z, w⟩ hp hp₁ hp₂ heq
  simp only [mem_ball_zero_iff] at hp hp₁ hp₂ heq
  have hz : ‖z‖ < ρ := (norm_fst_le (z, w)).trans_lt hp
  have hw : ‖w‖ < ρ := (norm_snd_le (z, w)).trans_lt hp
  -- Against the size `X` of the leading parts, the remainders are smaller by the factor `ρ`.
  set X := max (‖z‖ ^ k₁) (‖w‖ ^ k₂)
  have h₁ : ‖u₁ z - z ^ k₁ • a‖ ≤ |C₁| * ρ * X := by
    have := mul_le_mul (le_max_left _ _ : ‖z‖ ^ k₁ ≤ X) hz.le (norm_nonneg z) (by positivity)
    calc _ ≤ C₁ * (‖z‖ ^ k₁ * ‖z‖) := by rwa [norm_pow, pow_succ] at hp₁
      _ ≤ |C₁| * (X * ρ) := mul_le_mul (le_abs_self _) this (by positivity) (abs_nonneg _)
      _ = |C₁| * ρ * X := by ring
  have h₂ : ‖u₂ w - w ^ k₂ • b‖ ≤ |C₂| * ρ * X := by
    have := mul_le_mul (le_max_right _ _ : ‖w‖ ^ k₂ ≤ X) hw.le (norm_nonneg w) (by positivity)
    calc _ ≤ C₂ * (‖w‖ ^ k₂ * ‖w‖) := by rwa [norm_pow, pow_succ] at hp₂
      _ ≤ |C₂| * (X * ρ) := mul_le_mul (le_abs_self _) this (by positivity) (abs_nonneg _)
      _ = |C₂| * ρ * X := by ring
  have hX : X ≤ K * (|C₁| + |C₂|) * ρ * X := by
    calc X ≤ K * ‖z ^ k₁ • a + (-w ^ k₂) • b‖ := by simpa [X] using hlow (z ^ k₁) (-w ^ k₂)
      _ = K * ‖(u₂ w - w ^ k₂ • b) - (u₁ z - z ^ k₁ • a)‖ := by rw [heq]; congr 2; module
      _ ≤ K * (|C₂| * ρ * X + |C₁| * ρ * X) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)
      _ = K * (|C₁| + |C₂|) * ρ * X := by ring
  have hX0 : X ≤ 0 := by nlinarith [show 0 ≤ X by positivity]
  have hz0 : ‖z‖ ^ k₁ = 0 := le_antisymm ((le_max_left _ _).trans hX0) (by positivity)
  have hw0 : ‖w‖ ^ k₂ = 0 := le_antisymm ((le_max_right _ _).trans hX0) (by positivity)
  exact Prod.ext (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hz0))
    (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hw0))

end LinearIndependent

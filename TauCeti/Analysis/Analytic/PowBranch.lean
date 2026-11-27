/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

-- Proof-only: products, powers and composites of analytic functions.
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
-- Proof-only: the isolated-zeros dichotomy `AnalyticAt.eventually_eq_or_eventually_ne`.
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Local injectivity and isolated coincidences of power branches

After the Micallef–White normal form, a branch of a pseudoholomorphic curve through a point of
multiplicity `k` is written, in suitable source and target coordinates, as a **power branch**

`u z = (z ^ k, f z)`

with `f` analytic at `0`, and two branches through the same point either have independent tangent
lines or are written in common coordinates as two power branches. This file supplies the two
local facts about such branches on which positivity and isolation of local intersection numbers
rest: when a branch is injective near `0`, and when two tangent branches meet only at the origin.
Branches with independent tangent lines are treated in
`TauCeti.Analysis.Asymptotics.LinearIndependent`
(`LinearIndependent.eventually_apply_eq_apply_imp_eq_zero`).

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

## References

* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E (local behaviour of branches and positivity of
  intersections).
-/

public section

open Filter Set Polynomial
open scoped Topology

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace AnalyticAt

/-- For finitely many pairs `g₁ β`, `g₂ β` of functions analytic at `0`, none of which agree near
`0`, near `0` and off `0` every pair takes different values. -/
private theorem eventually_nhdsNE_forall_mem_finset_ne {ι : Type*} (s : Finset ι)
    {g₁ g₂ : ι → 𝕜 → F} (hg₁ : ∀ β ∈ s, AnalyticAt 𝕜 (g₁ β) 0)
    (hg₂ : ∀ β ∈ s, AnalyticAt 𝕜 (g₂ β) 0) (h : ∀ β ∈ s, ¬∀ᶠ t in 𝓝 0, g₁ β t = g₂ β t) :
    ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ∀ β ∈ s, g₁ β t ≠ g₂ β t :=
  (eventually_all_finset s).2 fun β hβ =>
    ((hg₁ β hβ).eventually_eq_or_eventually_ne (hg₂ β hβ)).resolve_left (h β hβ)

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
  have hne : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), ∀ ζ ∈ (nthRootsFinset k (1 : 𝕜)).erase 1,
      f (ζ * z) ≠ f z :=
    eventually_nhdsNE_forall_mem_finset_ne _
      (fun ζ _ => hf.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero ζ))
      (fun _ _ => hf) fun ζ hζs h => hζ ⟨ζ,
        (mem_nthRootsFinset (Nat.pos_of_ne_zero hk) 1).1 (Finset.mem_of_mem_erase hζs),
        Finset.ne_of_mem_erase hζs, h⟩
  refine ⟨_, eventually_nhdsWithin_iff.1 hne, fun z hz w _ hzw => ?_⟩
  obtain ⟨hpow, hfzw⟩ := Prod.mk.inj hzw
  by_cases hz0 : z = 0
  · subst hz0
    rw [zero_pow hk, eq_comm, pow_eq_zero_iff hk] at hpow
    exact hpow.symm
  have hζk : (w / z) ^ k = 1 := by rw [div_pow, ← hpow, div_self (pow_ne_zero _ hz0)]
  have hw : w = w / z * z := (div_mul_cancel₀ w hz0).symm
  by_contra hzw'
  refine hz (mem_compl_singleton_iff.2 hz0) (w / z) (Finset.mem_erase.2 ⟨fun h => hzw' ?_,
    (mem_nthRootsFinset (Nat.pos_of_ne_zero hk) 1).2 hζk⟩) ?_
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
    (eventually_mem_set.2 hU).and (hζU.and hfζ)
  obtain ⟨z, hz0, hzU, hζzU, hfz⟩ :=
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hev)).exists (f := 𝓝[≠] (0 : 𝕜))
  have hζz : ζ * z = z := hinj hζzU hzU (by simp [mul_pow, hζk, hfz])
  exact hζ1 (mul_right_cancel₀ (mem_compl_singleton_iff.1 hz0) (by rw [hζz, one_mul]))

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
  refine hζ1 (mul_right_cancel₀ (mem_compl_singleton_iff.1 hz0) ?_)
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
      f₁ (t ^ k₂) ≠ f₂ (β * t ^ k₁) :=
    eventually_nhdsNE_forall_mem_finset_ne (g₁ := fun _ t => f₁ (t ^ k₂)) _
      (fun _ _ => hf₁.comp_of_eq (analyticAt_id.pow k₂) (by simp [hk₂]))
      (fun _ _ => hf₂.comp_of_eq (analyticAt_const.mul (analyticAt_id.pow k₁)) (by simp [hk₁]))
      fun β hβ h' => h ⟨β, (mem_nthRootsFinset (Nat.pos_of_ne_zero hk₂) 1).1 hβ, h'⟩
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
    exact hp0 (by rw [hpow, mem_singleton_iff, Prod.mk_eq_zero]; exact ⟨rfl, rfl⟩)
  -- Write `z = t ^ k₂`; then `w = β t ^ k₁` for a `k₂`th root of unity `β`.
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hk₂)
  have ht0 : t ≠ 0 := fun ht => hz0 (by rw [ht, zero_pow hk₂])
  have hβ : (w / t ^ k₁) ^ k₂ = 1 := by
    rw [div_pow, ← hpow, ← pow_mul, ← pow_mul, mul_comm k₂ k₁, div_self (pow_ne_zero _ ht0)]
  have htδ : ‖t‖ < δ := by
    rw [norm_pow] at hp
    exact (pow_lt_pow_iff_left₀ (norm_nonneg t) hδ.le hk₂).1 hp
  refine hδne (by rwa [dist_zero_right]) (mem_compl_singleton_iff.2 ht0) (w / t ^ k₁)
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
  rw [mul_pow, hβ, one_mul, ← pow_mul, ← pow_mul, mul_comm k₂ k₁]

end Tangent

end AnalyticAt

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Leading factors of linear maps out of a normed field

Let `𝕜'` be a normed field that is a normed `𝕜`-algebra. A family `z ↦ L z` of `𝕜`-linear maps
out of `𝕜'` factors near `a` through a power of `z - a` when `L z = F z ∘ (z - a) ^ k`,
multiplication by `(z - a) ^ k` followed by `F z`, with `F` continuous and nonzero at `a`. For
`𝕜 = ℝ` and `𝕜' = ℂ` this is the shape of the derivative of a pseudoholomorphic curve at a critical
point of order `k`.

Off `a`, the exponent `k` and the leading value `F a` of such a factorization are unique
(`ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow`); this is the analogue for
precomposition of `ContinuousAt.eq_and_eq_of_eventuallyEq_sub_zpow_smul`. The proof cancels
nonzero multipliers (`ContinuousLinearMap.eq_comp_lsmul_of_comp_lsmul_eq`), and precomposing with a
nonzero multiplier does not change the range (`ContinuousLinearMap.range_comp_lsmul`) or
injectivity (`ContinuousLinearMap.injective_comp_lsmul_iff`). Off `a`,
`F z ∘ (z - a) ^ k` is therefore injective exactly when `F z` is, with the range of `F z`
(`ContinuousLinearMap.injective_iff_and_range_eq_of_eq_comp_lsmul_sub_pow`).

The range of the leading value is therefore an invariant of the family, its leading range at `a`
(`TauCeti.leadingRange`, computed by `TauCeti.leadingRange_eq`). Where `L` is continuous and
nonzero at `a`, it is the range of `L a` (`TauCeti.leadingRange_eq_range`); where `L` has no such
factorization, it is `⊥` (`TauCeti.leadingRange_eq_bot`). For the derivative of a
pseudoholomorphic curve it is the tangent line at a critical point.

Likewise the exponent is an invariant of the family, its leading order at `a`
(`TauCeti.leadingOrder`, computed by `TauCeti.leadingOrder_eq`). Where `L` is continuous and
nonzero at `a`, it is `0` (`TauCeti.leadingOrder_eq_zero`), and it is `0` where `L` has no such
factorization (`TauCeti.leadingOrder_eq_zero_of_forall`), for example for the zero family
(`TauCeti.leadingOrder_zero`). For the derivative of a
pseudoholomorphic curve it is the order of a critical point.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in
  dimension four*, Comment. Math. Helv. 85 (2010), Section 3.3 (the order of a critical point and
  the generalized tangent bundle).
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

variable {𝕜 𝕜' V : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

namespace ContinuousLinearMap

/-- Precomposing a linear map out of `𝕜'` with multiplication by a nonzero `c` does not change its
range. -/
theorem range_comp_lsmul (F : 𝕜' →L[𝕜] V) {c : 𝕜'} (hc : c ≠ 0) :
    LinearMap.range (F ∘L lsmul 𝕜 𝕜' c : 𝕜' →ₗ[𝕜] V) = LinearMap.range (F : 𝕜' →ₗ[𝕜] V) := by
  rw [ContinuousLinearMap.toLinearMap_comp]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr fun w ↦ ⟨c⁻¹ * w, ?_⟩)
  simp [hc]

/-- Precomposing a linear map out of `𝕜'` with multiplication by a nonzero `c` does not change
whether it is injective. -/
theorem injective_comp_lsmul_iff (F : 𝕜' →L[𝕜] V) {c : 𝕜'} (hc : c ≠ 0) :
    Function.Injective (F ∘L lsmul 𝕜 𝕜' c) ↔ Function.Injective F := by
  rw [coe_comp]
  exact Function.Injective.of_comp_iff' F (MulAction.bijective (Units.mk0 _ hc))

/-- An injective continuous linear map out of a nontrivial module is nonzero. This is the
continuous version of `LinearMap.ne_zero_of_injective`. -/
theorem ne_zero_of_injective {R M M₂ : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
    [Module R M] [Nontrivial M] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
    {f : M →L[R] M₂} (hf : Function.Injective f) : f ≠ 0 := fun h ↦
  LinearMap.ne_zero_of_injective (f := (f : M →ₗ[R] M₂)) hf (by rw [h, toLinearMap_zero])

/-- Precomposing a linear map out of `𝕜'` with multiplication by a nonzero `c` gives zero exactly
when the map is zero. -/
theorem comp_lsmul_eq_zero_iff (F : 𝕜' →L[𝕜] V) {c : 𝕜'} (hc : c ≠ 0) :
    F ∘L lsmul 𝕜 𝕜' c = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_comp]⟩
  ext w
  simpa [hc] using congr($h (c⁻¹ * w))

/-- Off `a`, a linear map `L = F ∘ (z - a) ^ k` out of `𝕜'` is injective exactly when `F` is, and
has the range of `F`. -/
theorem injective_iff_and_range_eq_of_eq_comp_lsmul_sub_pow {L F : 𝕜' →L[𝕜] V} {z a : 𝕜'}
    {k : ℕ} (h : L = F ∘L lsmul 𝕜 𝕜' ((z - a) ^ k)) (hz : z ≠ a) :
    (Function.Injective L ↔ Function.Injective F) ∧
      LinearMap.range (L : 𝕜' →ₗ[𝕜] V) = LinearMap.range (F : 𝕜' →ₗ[𝕜] V) := by
  have hc : (z - a) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
  subst h
  exact ⟨injective_comp_lsmul_iff F hc, range_comp_lsmul F hc⟩

/-- Cancelling a nonzero multiplier `c` from `F ∘ c = G ∘ (c * d)`, for linear maps `F` and `G`
out of `𝕜'`, leaves `F = G ∘ d`. -/
theorem eq_comp_lsmul_of_comp_lsmul_eq {F G : 𝕜' →L[𝕜] V} {c d : 𝕜'}
    (hc : c ≠ 0) (h : F ∘L lsmul 𝕜 𝕜' c = G ∘L lsmul 𝕜 𝕜' (c * d)) :
    F = G ∘L lsmul 𝕜 𝕜' d := by
  ext w
  have hw := congrArg (fun L : 𝕜' →L[𝕜] V ↦ L (c⁻¹ * w)) h
  simp only [comp_apply, lsmul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc] at hw
  rw [hw, comp_apply, lsmul_apply, smul_eq_mul]
  congr 1
  field_simp

end ContinuousLinearMap

/-- Two factorizations `F z ∘ (z - a) ^ m` and `G z ∘ (z - a) ^ n` off `a` of the same family of
linear maps out of `𝕜'`, with `F` and `G` continuous and nonzero at `a`, have the same exponent
and the same leading value. -/
theorem ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow {a : 𝕜'} [(𝓝[≠] a).NeBot]
    {L F G : 𝕜' → 𝕜' →L[𝕜] V} {m n : ℕ} (hF : ContinuousAt F a) (hG : ContinuousAt G a)
    (hF₀ : F a ≠ 0) (hG₀ : G a ≠ 0)
    (hLF : L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ m))
    (hLG : L =ᶠ[𝓝[≠] a] fun z ↦ G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ n)) :
    m = n ∧ F a = G a := by
  wlog hmn : m ≤ n generalizing m n F G
  · obtain ⟨h₁, h₂⟩ := this hG hF hG₀ hF₀ hLG hLF (le_of_not_ge hmn)
    exact ⟨h₁.symm, h₂.symm⟩
  -- Off `a`, cancelling `(z - a) ^ m` gives `F z = G z ∘ (z - a) ^ (n - m)`.
  have hcancel : ∀ᶠ z in 𝓝[≠] a, F z = G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ (n - m)) := by
    filter_upwards [hLF, hLG, self_mem_nhdsWithin] with z hzF hzG hz
    refine eq_comp_lsmul_of_comp_lsmul_eq (pow_ne_zero m (sub_ne_zero.mpr hz)) ?_
    rw [← pow_add, Nat.add_sub_cancel' hmn, ← hzF, hzG]
  have hlim : Tendsto (fun z ↦ G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ (n - m))) (𝓝[≠] a) (𝓝 (F a)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hcancel
  have hcont : ContinuousAt (fun z ↦ G z ∘L lsmul 𝕜 𝕜' ((z - a) ^ (n - m))) a :=
    hG.clm_comp ((lsmul 𝕜 𝕜').continuous.continuousAt.comp
      ((continuousAt_id.sub continuousAt_const).pow _))
  have hval := tendsto_nhds_unique hlim (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  obtain rfl : m = n := by
    by_contra hne
    apply hF₀
    rw [hval, sub_self, zero_pow (by omega), map_zero, comp_zero]
  refine ⟨rfl, ?_⟩
  rw [hval, Nat.sub_self, pow_zero]
  ext
  simp

namespace TauCeti

/-- The **leading range** of a family `L` of linear maps out of `𝕜'` at `a`: the range of the
leading value `F a` of a factorization `L z = F z ∘ (z - a) ^ k` off `a`, with `F` continuous and
nonzero at `a`. All such factorizations have the same leading value
(`ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow`), so the leading range is the range of
any one of them (`TauCeti.leadingRange_eq`); it is `⊥` when there is none
(`TauCeti.leadingRange_eq_bot`). -/
def leadingRange (L : 𝕜' → 𝕜' →L[𝕜] V) (a : 𝕜') : Submodule 𝕜 V :=
  ⨆ (p : ℕ × (𝕜' → 𝕜' →L[𝕜] V)) (_ : ContinuousAt p.2 a ∧ p.2 a ≠ 0 ∧
      L =ᶠ[𝓝[≠] a] fun z ↦ p.2 z ∘L lsmul 𝕜 𝕜' ((z - a) ^ p.1)),
    LinearMap.range (p.2 a : 𝕜' →ₗ[𝕜] V)

/-- The leading range of `L` at `a` is the range of the leading value `F a` of any factorization
`L z = F z ∘ (z - a) ^ k` off `a` with `F` continuous and nonzero at `a`. -/
theorem leadingRange_eq {a : 𝕜'} [(𝓝[≠] a).NeBot] {L F : 𝕜' → 𝕜' →L[𝕜] V} {k : ℕ}
    (hF : ContinuousAt F a) (hF₀ : F a ≠ 0)
    (hLF : L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ k)) :
    leadingRange L a = LinearMap.range (F a : 𝕜' →ₗ[𝕜] V) := by
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (le_iSup₂_of_le (k, F) ⟨hF, hF₀, hLF⟩ le_rfl)
  rw [(hp.1.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow hF hp.2.1 hF₀ hp.2.2 hLF).2]

/-- At a point where `L` is continuous and nonzero, its leading range is the range of `L a`. -/
theorem leadingRange_eq_range {a : 𝕜'} [(𝓝[≠] a).NeBot] {L : 𝕜' → 𝕜' →L[𝕜] V}
    (hL : ContinuousAt L a) (hL₀ : L a ≠ 0) :
    leadingRange L a = LinearMap.range (L a : 𝕜' →ₗ[𝕜] V) :=
  leadingRange_eq (k := 0) hL hL₀ (Eventually.of_forall fun z ↦ by ext; simp)

/-- The leading range of `L` at `a` is `⊥` when `L` has no factorization `L z = F z ∘ (z - a) ^ k`
off `a` with `F` continuous and nonzero at `a`. -/
theorem leadingRange_eq_bot {a : 𝕜'} {L : 𝕜' → 𝕜' →L[𝕜] V}
    (h : ∀ (k : ℕ) (F : 𝕜' → 𝕜' →L[𝕜] V), ContinuousAt F a → F a ≠ 0 →
      ¬ L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ k)) :
    leadingRange L a = ⊥ :=
  iSup₂_eq_bot.2 fun p hp ↦ (h p.1 p.2 hp.1 hp.2.1 hp.2.2).elim

/-- The **leading order** of a family `L` of linear maps out of `𝕜'` at `a`: the exponent `k` of a
factorization `L z = F z ∘ (z - a) ^ k` off `a`, with `F` continuous and nonzero at `a`. All such
factorizations have the same exponent (`ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow`),
so the leading order is the exponent of any one of them (`TauCeti.leadingOrder_eq`); it is `0`
when there is none (`TauCeti.leadingOrder_eq_zero_of_forall`). -/
noncomputable def leadingOrder (L : 𝕜' → 𝕜' →L[𝕜] V) (a : 𝕜') : ℕ :=
  sInf {k | ∃ F : 𝕜' → 𝕜' →L[𝕜] V, ContinuousAt F a ∧ F a ≠ 0 ∧
    L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ k)}

/-- The leading order at `a` depends only on the family off `a`, near `a`. -/
theorem leadingOrder_congr {a : 𝕜'} {L L' : 𝕜' → 𝕜' →L[𝕜] V} (h : L =ᶠ[𝓝[≠] a] L') :
    leadingOrder L a = leadingOrder L' a := by
  have hset : ∀ k : ℕ, ∀ F : 𝕜' → 𝕜' →L[𝕜] V,
      (L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ k)) ↔
        L' =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ k) :=
    fun _ _ ↦ ⟨h.symm.trans, h.trans⟩
  simp only [leadingOrder, hset]

/-- The leading order of `L` at `a` is the exponent `k` of any factorization
`L z = F z ∘ (z - a) ^ k` off `a` with `F` continuous and nonzero at `a`. -/
theorem leadingOrder_eq {a : 𝕜'} {L F : 𝕜' → 𝕜' →L[𝕜] V} {k : ℕ}
    (hF : ContinuousAt F a) (hF₀ : F a ≠ 0)
    (hLF : L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ k)) :
    leadingOrder L a = k := by
  -- `𝕜'` contains a copy of the nontrivially normed field `𝕜`, so `a` is not isolated.
  have := Module.punctured_nhds_neBot 𝕜 𝕜' a
  refine le_antisymm (Nat.sInf_le ⟨F, hF, hF₀, hLF⟩) (le_csInf ⟨k, F, hF, hF₀, hLF⟩ ?_)
  rintro n ⟨G, hG, hG₀, hLG⟩
  exact (hF.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow hG hF₀ hG₀ hLF hLG).1.le

/-- At a point where `L` is continuous and nonzero, its leading order is `0`. -/
theorem leadingOrder_eq_zero {a : 𝕜'} {L : 𝕜' → 𝕜' →L[𝕜] V}
    (hL : ContinuousAt L a) (hL₀ : L a ≠ 0) : leadingOrder L a = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨L, hL, hL₀, Eventually.of_forall fun z ↦ by ext; simp⟩)

/-- The leading order of `L` at `a` is `0` when `L` has no factorization
`L z = F z ∘ (z - a) ^ k` off `a` with `F` continuous and nonzero at `a`. -/
theorem leadingOrder_eq_zero_of_forall {a : 𝕜'} {L : 𝕜' → 𝕜' →L[𝕜] V}
    (h : ∀ (k : ℕ) (F : 𝕜' → 𝕜' →L[𝕜] V), ContinuousAt F a → F a ≠ 0 →
      ¬ L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul 𝕜 𝕜' ((z - a) ^ k)) :
    leadingOrder L a = 0 :=
  Nat.sInf_eq_zero.2 <| Or.inr <| Set.eq_empty_iff_forall_notMem.2 fun k ⟨F, hF, hF₀, hLF⟩ ↦
    h k F hF hF₀ hLF

/-- The zero family has leading order `0`: a factorization `0 = F z ∘ (z - a) ^ k` off `a` forces
`F` to vanish off `a`, hence at `a` by continuity. -/
@[simp]
theorem leadingOrder_zero {a : 𝕜'} : leadingOrder (0 : 𝕜' → 𝕜' →L[𝕜] V) a = 0 := by
  have := Module.punctured_nhds_neBot 𝕜 𝕜' a
  refine leadingOrder_eq_zero_of_forall fun k F hF hF₀ hLF ↦ hF₀ ?_
  have hF0 : F =ᶠ[𝓝[≠] a] 0 := by
    filter_upwards [hLF, self_mem_nhdsWithin] with z hz hza
    exact (comp_lsmul_eq_zero_iff (F z) (pow_ne_zero k (sub_ne_zero.2 hza))).1 hz.symm
  exact tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hF0.symm)

end TauCeti

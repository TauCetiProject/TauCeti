/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.SwanSlope
import TauCeti.Data.List.TakeDrop
import TauCeti.Data.Multiset.Sort

/-!
# Swan slopes and degrees of the vertex fields

Let `L/K` be a finite separable extension of nonarchimedean local fields inside a finite Galois
extension `M/K`, with `G = Gal(M/K)`, `H = Gal(M/L)`, Swan slopes `s_1 ≤ ⋯ ≤ s_w` and residue
characteristic `p`. For an upper index `v ≥ -1`, the **vertex field** of `L/K` at `v` is the fixed
field `E ⊆ L` of `G^v H`. It is characterized by `embeddingSubgroup K E M = G^v ⊔ H`, the hypothesis
used below.

The Swan slopes of `E/K` are the Swan slopes of `L/K` smaller than `v`. When `s_k < v ≤ s_{k+1}`,
the field `E` has degree `f ε p ^ k` over `K`, where `f` and `ε` are the residue degree and tame
ramification index of `L/K`.

## Main results

* `TauCeti.swanSlopes_eq_filter_of_embeddingSubgroup_eq`,
  `TauCeti.wildRamificationExponent_of_embeddingSubgroup_eq`,
  `TauCeti.swanSlope_of_embeddingSubgroup_eq`: the Swan slopes of a vertex field, their number and
  their order.
* `TauCeti.finrank_of_embeddingSubgroup_eq`: the degree `f ε p ^ k` of a vertex field.
* `TauCeti.inertiaDegree_mul_tameRamificationIndex_of_embeddingSubgroup_eq`: if `v > 0`, the
  product `f ε` is the same for the vertex field at `v` as for `L/K`.

## References

* J. W. Jones and D. P. Roberts, *A database of local fields*, J. Symbolic Comput. 41 (2006),
  80–97 (arXiv:math/0309309), §§3–4.
* The LMFDB Collaboration, *The L-functions and modular forms database*, local-field knowls
  `lf.herbrand_invariant` and `lf.means`.
-/

public section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification

namespace TauCeti

variable {K L M E : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Algebra E M] [IsScalarTower K E M]
  [ValuativeExtension K M] [Module.Finite K M] [IsGalois K M]
  {v : RamificationIndexDomain}

/-- **The Swan slopes of a vertex field.** If `Gal(M/E) = G^v H`, then the Swan slopes of `E/K`
are the Swan slopes of `L/K` smaller than `v`. -/
theorem swanSlopes_eq_filter_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M) :
    swanSlopes K E M = (swanSlopes K L M).filter fun s : ℚ ↦ (s : ℝ) < v := by
  refine Multiset.ext.2 fun s ↦ ?_
  rcases le_or_gt s 0 with hs | hs
  · rw [Multiset.count_eq_zero.2 fun h ↦ (pos_of_mem_swanSlopes K E M h).not_ge hs,
      Multiset.count_eq_zero.2 fun h ↦
        (pos_of_mem_swanSlopes K L M (Multiset.mem_filter.1 h).1).not_ge hs]
  have hs' : (0 : ℝ) < s := Rat.cast_pos.2 hs
  let u : RamificationIndexDomain := ⟨s, Set.mem_Ici.2 (by linarith)⟩
  have hp := (CharP.prime_ringChar 𝓀[K]).two_le
  -- The multiplicity of `s` is read from the orbit count at `u = s` and just past it.
  obtain ⟨w₁, huw₁, hw₁⟩ :=
    exists_gt_forall_embeddingOrbitCount_eq_mul_pow_count_swanSlopes K E M (u := u) hs' rfl
  rw [Multiset.count_filter]
  split_ifs with hsv
  · obtain ⟨w₂, huw₂, hw₂⟩ :=
      exists_gt_forall_embeddingOrbitCount_eq_mul_pow_count_swanSlopes K L M (u := u) hs' rfl
    have huv : u < v := Subtype.coe_lt_coe.1 hsv
    have hut : u < min (min w₁ w₂) v := lt_min (lt_min huw₁ huw₂) huv
    have h := hw₁ _ hut ((min_le_left _ _).trans (min_le_left _ _))
    rw [embeddingOrbitCount_of_embeddingSubgroup_eq hE,
      embeddingOrbitCount_of_embeddingSubgroup_eq hE, min_eq_left (min_le_right _ _),
      min_eq_left huv.le, hw₂ _ hut ((min_le_left _ _).trans (min_le_right _ _))] at h
    exact (Nat.pow_right_injective hp
      (Nat.eq_of_mul_eq_mul_left (embeddingOrbitCount_pos K L M u) h)).symm
  · have hvu : v ≤ u := Subtype.coe_le_coe.1 (not_lt.1 hsv)
    have h := hw₁ w₁ huw₁ le_rfl
    rw [embeddingOrbitCount_of_embeddingSubgroup_eq hE,
      embeddingOrbitCount_of_embeddingSubgroup_eq hE, min_eq_right hvu,
      min_eq_right (hvu.trans huw₁.le)] at h
    exact Nat.pow_right_injective hp
      (Nat.eq_of_mul_eq_mul_left (embeddingOrbitCount_pos K L M v) (by simpa using h.symm))

section LocalFieldE

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension K E]

/-- The wild ramification exponent of a vertex field `E` of `L/K`, with `Gal(M/E) = G^v H`, is the
number of Swan slopes of `L/K` smaller than `v`. -/
theorem wildRamificationExponent_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M) :
    wildRamificationExponent K E =
      (swanSlopes K L M).countP fun s : ℚ ↦ (s : ℝ) < v := by
  rw [← card_swanSlopes K E M, swanSlopes_eq_filter_of_embeddingSubgroup_eq hE,
    Multiset.countP_eq_card_filter]

/-- The first Swan slopes of `L/K` are those of a vertex field `E`: if `Gal(M/E) = G^v H`,
then `s_k(E/K) = s_k(L/K)` for `k ≤ w(E/K)`. -/
theorem swanSlope_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    {k : ℕ} (hk : k ≤ wildRamificationExponent K E) :
    swanSlope K E M k = swanSlope K L M k := by
  cases k with
  | zero => simp
  | succ k =>
    have hsort : (swanSlopes K E M).sort (· ≤ ·) =
        ((swanSlopes K L M).sort (· ≤ ·)).take (wildRamificationExponent K E) := by
      rw [swanSlopes_eq_filter_of_embeddingSubgroup_eq hE, ← Multiset.filter_sort,
        wildRamificationExponent_of_embeddingSubgroup_eq hE,
        ← List.take_countP_eq_filter ((Multiset.pairwise_sort _ _).imp fun {a b} hab hb ↦ by
          simpa using (Rat.cast_le.2 hab).trans_lt (of_decide_eq_true hb)),
        ← Multiset.coe_countP, Multiset.sort_eq]
    rw [swanSlope_def, swanSlope_def, List.getD_cons_succ, List.getD_cons_succ, hsort,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

end LocalFieldE

section LocalFieldL

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]

/-- **The degree of a vertex field.** If `Gal(M/E) = G^v H` with `v` in `(s_k, s_{k+1}]`, or in
`(s_w, ∞)` for `k = w`, then `[E : K] = f ε p ^ k`, for the residue degree `f` and tame ramification
index `ε` of `L/K`. -/
theorem finrank_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    {k : ℕ} (hk : k ≤ wildRamificationExponent K L) (hv₁ : (swanSlope K L M k : ℝ) < v)
    (hv₂ : k < wildRamificationExponent K L → (v : ℝ) ≤ swanSlope K L M (k + 1)) :
    Module.finrank K E =
      inertiaDegree K L * tameRamificationIndex K L * ringChar 𝓀[K] ^ k := by
  have := Algebra.isSeparable_tower_bot_of_isSeparable K E M
  rw [← embeddingOrbitCount_of_swanSlope_lt_of_le K L M hk hv₁ hv₂, embeddingOrbitCount_def, ← hE,
    index_embeddingSubgroup]

/-- A vertex field `E` of `L/K` at an upper index `v > 0` has the same tame degree `f ε` as `L/K`:
if `Gal(M/E) = G^v H` with `v > 0`, then `f(E/K) ε(E/K) = f(L/K) ε(L/K)`. -/
theorem inertiaDegree_mul_tameRamificationIndex_of_embeddingSubgroup_eq
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension K E]
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    (hv : 0 < (v : ℝ)) :
    inertiaDegree K E * tameRamificationIndex K E =
      inertiaDegree K L * tameRamificationIndex K L := by
  -- Both sides are the orbit count at `u = min v φ_{M/K}(1)`.
  have hu : 0 < ((min v (herbrand K M ⟨1, by norm_num⟩) : RamificationIndexDomain) : ℝ) := by
    have hmin : Monotone ((↑) : RamificationIndexDomain → ℝ) := Subtype.val_monotone _
    rw [hmin.map_min]
    exact lt_min hv ((coe_herbrand_pos_iff K M).2 one_pos)
  rw [← embeddingOrbitCount_of_mem_Ioc_herbrand_one K E M hu (min_le_right _ _),
    ← embeddingOrbitCount_of_mem_Ioc_herbrand_one K L M hu (min_le_right _ _),
    embeddingOrbitCount_of_embeddingSubgroup_eq hE, min_eq_left (min_le_left _ _)]

end LocalFieldL

end TauCeti

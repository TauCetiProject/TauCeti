/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Discriminant.Height
public import TauCeti.NumberTheory.LocalField.Discriminant.Integral
public import TauCeti.NumberTheory.LocalField.Herbrand.Means
public import TauCeti.NumberTheory.LocalField.Herbrand.SwanSlope
import TauCeti.Data.List.TakeDrop
import TauCeti.Data.Multiset.CountLE
import TauCeti.Data.Multiset.Sort

/-!
# The means of the Swan slopes are the means of the vertex fields

Let `L/K` be a finite separable extension of nonarchimedean local fields inside a finite Galois
extension `M/K`, with Swan slopes `s_1 ≤ ⋯ ≤ s_w` and residue characteristic `p`. The mean
`m(L/K) = H(L/K) / e(L/K)` is the normalized height, the wild part of the discriminant exponent.
This file identifies it with the last mean `m_w = ∑_{j ≤ w} (p - 1) s_j / p^{w+1-j}` of the Swan
slopes (`TauCeti.slopeMean`).

The earlier means `m_k` have the same meaning for the **vertex fields** of `L/K`. For an upper index
`v > 0`, let `E ⊆ L` be the fixed field of `G^v H`, where `G = Gal(M/K)` and `H = Gal(M/L)`; it is
characterized by `embeddingSubgroup K E M = G^v ⊔ H`, the hypothesis used below. Its Swan slopes are
the Swan slopes of `L/K` smaller than `v`. When `s_k < v ≤ s_{k+1}`, the field `E` has degree
`f ε p ^ k` over `K`, where `f` and `ε` are the residue degree and tame ramification index of `L/K`,
and its mean is `m_k`.

## Main results

* `TauCeti.mean_eq_slopeMean`: `m(L/K) = m_w`.
* `TauCeti.natCast_height_eq_ramificationIndex_mul_slopeMean`: the **height identity**
  `H(L/K) = e(L/K) m_w`.
* `TauCeti.swanSlopes_eq_filter_of_embeddingSubgroup_eq`: the Swan slopes of a vertex field.
* `TauCeti.finrank_of_embeddingSubgroup_eq`, `TauCeti.mean_eq_slopeMean_of_embeddingSubgroup_eq`:
  the degree `f ε p ^ k` and the mean `m_k` of a vertex field.

## References

* J. W. Jones and D. P. Roberts, *A database of local fields*, J. Symbolic Comput. 41 (2006),
  80–97 (arXiv:math/0309309), §§3–4.
* The LMFDB Collaboration, *The L-functions and modular forms database*, local-field knowls
  `lf.herbrand_invariant` and `lf.means`.
-/

public section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification

namespace TauCeti

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K M] [Module.Finite K M] [IsGalois K M]

/-! ### The mean is the last mean of the Swan slopes -/

/-- **The mean of `L/K` is the last mean of its Swan slopes.** For a separable extension `L/K`
inside a finite Galois extension `M/K`, `m(L/K) = ∑_{1 ≤ j ≤ w} (p - 1) s_j / p ^ (w + 1 - j)`,
where `s_1 ≤ ⋯ ≤ s_w` are the Swan slopes of `L/K` and `p = ringChar 𝓀[K]`. -/
theorem mean_eq_slopeMean [Algebra.IsSeparable K L] :
    mean K L =
      slopeMean (ringChar 𝓀[K]) (swanSlope K L M) (wildRamificationExponent K L) := by
  have hf : (inertiaDegree K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 inertiaDegree_pos.ne'
  have he : (ramificationIndex K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ramificationIndex_pos.ne'
  have hsum : (slopeMean (ringChar 𝓀[K]) (swanSlope K L M) (wildRamificationExponent K L) : ℝ) =
      ∑ i : Fin (artinSlopeList K L M).length, ((ringChar 𝓀[K] : ℝ) - 1) *
        ((artinSlopeList K L M).get i - 1) /
          (ringChar 𝓀[K] : ℝ) ^ ((artinSlopeList K L M).length - i.val) := by
    rw [slopeMean_def, ← length_artinSlopeList K L M, Finset.sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.get_eq_getElem, getElem_artinSlopeList, add_sub_cancel_right]
  have hc := congrArg ((↑) : ℚ → ℝ) (natCast_discriminantExponent_eq_inertiaDegree_mul_mean K L)
  push_cast at hc
  rw [discriminantExponent_eq_sum_artinSlopeList K L M, ← hsum, mul_add, mul_assoc,
    add_right_inj, mul_right_inj' hf, mul_right_inj' he] at hc
  exact_mod_cast hc.symm

/-- **The height identity.** For a separable extension `L/K` inside a finite Galois extension
`M/K`, `H(L/K) = e(L/K) m_w`, where `m_w` is the last mean of the Swan slopes of `L/K`. -/
theorem natCast_height_eq_ramificationIndex_mul_slopeMean [Algebra.IsSeparable K L] :
    (height K L : ℚ) = ramificationIndex K L *
      slopeMean (ringChar 𝓀[K]) (swanSlope K L M) (wildRamificationExponent K L) := by
  rw [← mean_eq_slopeMean K L M, ramificationIndex_mul_mean]

/-! ### Vertex fields -/

section VertexField

variable {K L M}
variable {E : Type*} [Field E] [Algebra K E] [Algebra E M] [IsScalarTower K E M]
  {v : RamificationIndexDomain}

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L] in
/-- If `Gal(M/E) = G^v H`, the orbit count of `E/K` at `u` is that of `L/K` at `min u v`. -/
theorem embeddingOrbitCount_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    (u : RamificationIndexDomain) :
    embeddingOrbitCount K E M u = embeddingOrbitCount K L M (min u v) := by
  rw [embeddingOrbitCount_def, embeddingOrbitCount_def, hE, ← sup_assoc]
  rcases le_total u v with h | h
  · rw [min_eq_left h, sup_eq_left.2 (upperRamificationGroup_antitone K M h)]
  · rw [min_eq_right h, sup_eq_right.2 (upperRamificationGroup_antitone K M h)]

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

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension K E]

/-- A vertex field `E` of `L/K` has the same maximal tamely ramified part as `L/K`:
`f(E/K) ε(E/K) = f(L/K) ε(L/K)`. -/
private theorem inertiaDegree_mul_tameRamificationIndex_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    (hv : 0 < (v : ℝ)) :
    inertiaDegree K E * tameRamificationIndex K E =
      inertiaDegree K L * tameRamificationIndex K L := by
  -- Both sides are the orbit count at `u = min v φ_{M/K}(1)`.
  have hu : 0 < ((min v (herbrand K M ⟨1, by norm_num⟩) : RamificationIndexDomain) : ℝ) := by
    rcases min_choice v (herbrand K M ⟨1, by norm_num⟩) with h | h <;> rw [h]
    · exact hv
    · exact (coe_herbrand_pos_iff K M).2 one_pos
  rw [← embeddingOrbitCount_of_mem_Ioc_herbrand_one K E M hu (min_le_right _ _),
    ← embeddingOrbitCount_of_mem_Ioc_herbrand_one K L M hu (min_le_right _ _),
    embeddingOrbitCount_of_embeddingSubgroup_eq hE, min_eq_left (min_le_left _ _)]

/-- The wild ramification exponent of a vertex field `E` of `L/K`, with `Gal(M/E) = G^v H`, is the
number of Swan slopes of `L/K` smaller than `v`. -/
theorem wildRamificationExponent_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    (hv : 0 < (v : ℝ)) :
    wildRamificationExponent K E =
      (swanSlopes K L M).countP fun s : ℚ ↦ (s : ℝ) < v := by
  have := Algebra.isSeparable_tower_bot_of_isSeparable K E M
  have hfin := index_embeddingSubgroup K E M
  rw [hE, ← embeddingOrbitCount_def, embeddingOrbitCount_eq_mul_pow_countP_swanSlopes K L M hv,
    ← ramificationIndex_mul_inertiaDegree (K := K) (L := E),
    ← tameRamificationIndex_mul_pow_wildRamificationExponent K E,
    ← inertiaDegree_mul_tameRamificationIndex_of_embeddingSubgroup_eq hE hv] at hfin
  exact (Nat.pow_right_injective (CharP.prime_ringChar 𝓀[K]).two_le (Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos inertiaDegree_pos (tameRamificationIndex_pos K E)) (hfin.trans (by ring)))).symm

/-- **The Swan slopes of a vertex field.** If `Gal(M/E) = G^v H` with `v > 0`, then the Swan slopes
of `E/K` are the Swan slopes of `L/K` smaller than `v`. -/
theorem swanSlopes_eq_filter_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    (hv : 0 < (v : ℝ)) :
    swanSlopes K E M = (swanSlopes K L M).filter fun s : ℚ ↦ (s : ℝ) < v := by
  have hcard : (swanSlopes K E M).card =
      ((swanSlopes K L M).filter fun s : ℚ ↦ (s : ℝ) < v).card := by
    rw [card_swanSlopes, wildRamificationExponent_of_embeddingSubgroup_eq hE hv,
      Multiset.countP_eq_card_filter]
  -- The two multisets have equally many elements below every `a > 0`.
  have hlt {a : ℚ} (ha : 0 < a) : (swanSlopes K E M).countP (· < a) =
      ((swanSlopes K L M).filter fun s : ℚ ↦ (s : ℝ) < v).countP (· < a) := by
    have ha' : (0 : ℝ) < a := Rat.cast_pos.2 ha
    let u : RamificationIndexDomain := ⟨a, Set.mem_Ici.2 (by linarith)⟩
    have hmin : 0 < ((min u v : RamificationIndexDomain) : ℝ) := by
      rcases min_choice u v with h | h <;> rw [h]
      · exact ha'
      · exact hv
    have h := embeddingOrbitCount_of_embeddingSubgroup_eq hE u
    rw [embeddingOrbitCount_eq_mul_pow_countP_swanSlopes K E M (u := u) ha',
      embeddingOrbitCount_eq_mul_pow_countP_swanSlopes K L M hmin,
      inertiaDegree_mul_tameRamificationIndex_of_embeddingSubgroup_eq hE hv] at h
    have h' := Nat.pow_right_injective (CharP.prime_ringChar 𝓀[K]).two_le
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos inertiaDegree_pos (tameRamificationIndex_pos K L)) h)
    have hcoe : ((min u v : RamificationIndexDomain) : ℝ) = min (a : ℝ) v :=
      (Subtype.val_monotone _).map_min
    simpa only [hcoe, u, lt_min_iff, Rat.cast_lt, Multiset.countP_filter] using h'
  refine Multiset.eq_of_forall_mem_countP_ge_eq fun a ha ↦ ?_
  have ha₀ : 0 < a := by
    rcases Multiset.mem_add.1 ha with h | h
    · exact pos_of_mem_swanSlopes K E M h
    · exact pos_of_mem_swanSlopes K L M (Multiset.mem_filter.1 h).1
  have h₁ := Multiset.card_eq_countP_add_countP (· < a) (swanSlopes K E M)
  have h₂ := Multiset.card_eq_countP_add_countP (· < a)
    ((swanSlopes K L M).filter fun s : ℚ ↦ (s : ℝ) < v)
  simp only [not_lt] at h₁ h₂
  have := hlt ha₀
  omega

/-- The first Swan slopes of `L/K` are those of a vertex field `E`: if `Gal(M/E) = G^v H` with
`v > 0`, then `s_k(E/K) = s_k(L/K)` for `k ≤ w(E/K)`. -/
theorem swanSlope_of_embeddingSubgroup_eq
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    (hv : 0 < (v : ℝ)) {k : ℕ} (hk : k ≤ wildRamificationExponent K E) :
    swanSlope K E M k = swanSlope K L M k := by
  cases k with
  | zero => simp
  | succ k =>
    have hsort : (swanSlopes K E M).sort (· ≤ ·) =
        ((swanSlopes K L M).sort (· ≤ ·)).take (wildRamificationExponent K E) := by
      rw [swanSlopes_eq_filter_of_embeddingSubgroup_eq hE hv, ← Multiset.filter_sort,
        wildRamificationExponent_of_embeddingSubgroup_eq hE hv,
        ← List.take_countP_eq_filter ((Multiset.pairwise_sort _ _).imp fun {a b} hab hb ↦ by
          simpa using (Rat.cast_le.2 hab).trans_lt (of_decide_eq_true hb)),
        ← Multiset.coe_countP, Multiset.sort_eq]
    rw [swanSlope_def, swanSlope_def, List.getD_cons_succ, List.getD_cons_succ, hsort,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

/-- **The `k`-th mean of `L/K` is the mean of its `k`-th vertex field.** If `Gal(M/E) = G^v H` with
`v` in `(s_k, s_{k+1}]`, or in `(s_w, ∞)` for `k = w`, then
`m(E/K) = m_k = ∑_{1 ≤ j ≤ k} (p - 1) s_j / p ^ (k + 1 - j)`, for the Swan slopes `s_j` of `L/K`. -/
theorem mean_eq_slopeMean_of_embeddingSubgroup_eq [Algebra.IsSeparable K E]
    (hE : embeddingSubgroup K E M = upperRamificationGroup K M v ⊔ embeddingSubgroup K L M)
    {k : ℕ} (hk : k ≤ wildRamificationExponent K L) (hv₁ : (swanSlope K L M k : ℝ) < v)
    (hv₂ : k < wildRamificationExponent K L → (v : ℝ) ≤ swanSlope K L M (k + 1)) :
    mean K E = slopeMean (ringChar 𝓀[K]) (swanSlope K L M) k := by
  have hv : 0 < (v : ℝ) := (Rat.cast_nonneg.2 (swanSlope_nonneg K L M k)).trans_lt hv₁
  have hw : wildRamificationExponent K E = k :=
    (wildRamificationExponent_of_embeddingSubgroup_eq hE hv).trans
      (countP_swanSlopes_lt_eq K L M hk hv₁ hv₂)
  rw [mean_eq_slopeMean K E M, hw, slopeMean_def, slopeMean_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [swanSlope_of_embeddingSubgroup_eq hE hv (hw ▸ Finset.mem_range.1 hj)]

end VertexField

end TauCeti

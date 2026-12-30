/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.Subextension
import TauCeti.Data.List.GetD
import TauCeti.Data.List.TakeDrop
import TauCeti.Data.Multiset.Sort

/-!
# Upper breaks and Swan slopes of a separable subextension

Let `L/K` be a finite separable extension of nonarchimedean local fields inside a finite Galois
extension `M/K`, with `G = Gal(M/K)`, upper ramification filtration `G^u`, and
`H = embeddingSubgroup K L M`. Following Deligne, the ramification of `L/K` is read from the action
of `G^u` on the coset space `G / H` of `K`-embeddings of `L` into `M`.

`TauCeti.UpperBreak K L M u` says that `u ≥ -1` is an **upper break** of `L/K`: the subgroup
`G^u H` strictly contains `G^v H` for every `v > u`, equivalently the orbit count
`TauCeti.embeddingOrbitCount K L M` grows immediately to the right of `u`. The upper breaks do not
depend on `M`, form a finite set, and for `L = M` are the jumps `UpperJump K M` of the upper
filtration. The break `-1` occurs exactly when the residue degree is greater than one, the break `0`
exactly when the tame ramification index is greater than one.

`TauCeti.swanSlopes K L M` is the multiset of positive upper breaks, rational numbers, each counted
with multiplicity `log_p` of the jump of the orbit count, and `TauCeti.artinSlopes K L M` adds one
to each. The list `TauCeti.artinSlopeList K L M` is the multiset of Artin slopes, cast to `ℝ` and
sorted. There are `w(L/K)` Swan slopes, where `p ^ w(L/K)` is the wild ramification index. For
`L = M` the multiplicity of a Swan slope `s` is `log_p [G^s : G^v]` for all `v > s` close enough to
`s`, and for abelian `M/K` the Swan slopes are integers by the Hasse–Arf theorem.

`TauCeti.swanSlope K L M k` is the `k`-th Swan slope `s_k` in nondecreasing order, with `s_0 = 0`.
The orbit count is constant between consecutive Swan slopes: it is `f ε p ^ k` on `(s_k, s_{k+1}]`,
where `f` and `ε` are the residue degree and tame ramification index of `L/K`.

These are the slopes that the LMFDB lists for a `p`-adic field; the Artin slopes are the slopes
greater than `1` of the lower convex envelope of the degrees and discriminant exponents of the
subfields of `L` (`TauCeti.slopePolygon_eq_of_embeddingOrbitCount_eq`).

## Main definitions

* `TauCeti.UpperBreak`: upper breaks of `L/K`.
* `TauCeti.swanSlopes`, `TauCeti.artinSlopes`: the Swan and Artin slopes of `L/K` as multisets of
  rational numbers.
* `TauCeti.swanSlope`: the `k`-th Swan slope of `L/K` in nondecreasing order.

## Main results

* `TauCeti.upperBreak_iff_embeddingOrbitCount_lt`, `TauCeti.upperBreak_self_iff`,
  `TauCeti.upperBreak_iff_upperBreak`, `TauCeti.upperBreak_iff_of_algEquiv`: characterization by
  the orbit count, the Galois case, and independence of `M` and of `L` up to `K`-isomorphism.
* `TauCeti.upperBreak_neg_one_iff`, `TauCeti.upperBreak_zero_iff`,
  `TauCeti.not_upperBreak_of_mem_Ioo`, `TauCeti.finite_setOf_upperBreak`: the breaks at most `0`
  and finiteness.
* `TauCeti.mem_swanSlopes_iff`,
  `TauCeti.exists_gt_forall_embeddingOrbitCount_eq_mul_pow_count_swanSlopes`: the Swan slopes are
  the positive upper breaks, with multiplicity the `p`-adic logarithm of the jump of the orbit
  count.
* `TauCeti.coe_artinSlopeList`: `artinSlopeList K L M` lists the Artin slopes.
* `TauCeti.mem_artinSlopes_iff`, `TauCeti.count_artinSlopes`: the Artin slopes are the Swan
  slopes shifted by one, with the same multiplicities.
* `TauCeti.card_swanSlopes`, `TauCeti.swanSlopes_eq`, `TauCeti.swanSlopes_eq_of_algEquiv`,
  `TauCeti.exists_gt_forall_count_swanSlopes_self_eq_natLog_relIndex`,
  `TauCeti.exists_nat_eq_of_mem_swanSlopes_self`: number of slopes, independence of `M`, the
  Galois multiplicity, and Hasse–Arf integrality.
* `TauCeti.embeddingOrbitCount_eq_mul_pow_countP_swanSlopes`,
  `TauCeti.embeddingOrbitCount_of_swanSlope_lt_of_le`: the orbit count from the Swan slopes.
* `TauCeti.map_swanSlope_succ_range`, `TauCeti.monotoneOn_swanSlope`,
  `TauCeti.getElem_artinSlopeList`: `s_1 ≤ ⋯ ≤ s_w` are the Swan slopes, and the `s_k + 1` are the
  entries of `artinSlopeList K L M`.
* `TauCeti.swanSlope_eq_zero_of_wildRamificationExponent_lt`: `s_k = 0` for `k > w(L/K)`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3, and Chapter V, §7.
* P. Deligne, *Les corps locaux de caractéristique p, limites de corps locaux de caractéristique 0*,
  in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, Appendix, §A.6.
* J. W. Jones and D. P. Roberts, *A database of local fields*, J. Symbolic Comput. 41 (2006),
  80–97 (arXiv:math/0309309), §§3–4.
* The LMFDB Collaboration, *The L-functions and modular forms database*, local-field knowls
  `lf.slopes` and `lf.herbrand_invariant`.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification

namespace TauCeti

/-! ### Upper breaks -/

section UpperBreak

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [Algebra K L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K M] [Module.Finite K M] [IsGalois K M]

/-- An **upper break** of `L/K` at `u ≥ -1`, read in a finite Galois extension `M/K` with
`G = Gal(M/K)` and `H = embeddingSubgroup K L M`: the subgroup `G^u H` strictly contains `G^v H`
for every `v > u`. -/
def UpperBreak (u : RamificationIndexDomain) : Prop :=
  ∀ v : RamificationIndexDomain, u < v →
    upperRamificationGroup K M v ⊔ embeddingSubgroup K L M <
      upperRamificationGroup K M u ⊔ embeddingSubgroup K L M

/-- An upper break of `L/K` is a strict drop of `G^u H` at every later index. -/
theorem upperBreak_iff (u : RamificationIndexDomain) :
    UpperBreak K L M u ↔ ∀ v : RamificationIndexDomain, u < v →
      upperRamificationGroup K M v ⊔ embeddingSubgroup K L M <
        upperRamificationGroup K M u ⊔ embeddingSubgroup K L M := Iff.rfl

/-- An upper break of `L/K` is an index past which the orbit count `[G : G^v H]` is strictly
larger than at `u`. -/
theorem upperBreak_iff_embeddingOrbitCount_lt (u : RamificationIndexDomain) :
    UpperBreak K L M u ↔ ∀ v : RamificationIndexDomain, u < v →
      embeddingOrbitCount K L M u < embeddingOrbitCount K L M v := by
  refine forall₂_congr fun v huv ↦ ?_
  rw [embeddingOrbitCount_def, embeddingOrbitCount_def]
  refine ⟨fun h ↦ Subgroup.index_strictAnti h, fun h ↦ lt_of_le_of_ne
    (sup_le_sup_right (upperRamificationGroup_antitone K M huv.le) _) fun heq ↦ ?_⟩
  rw [heq] at h
  exact h.false

/-- For `L = M`, the upper breaks of `M/K` are the jumps of its upper ramification filtration. -/
@[simp]
theorem upperBreak_self_iff (u : RamificationIndexDomain) :
    UpperBreak K M M u ↔ UpperJump K M u := by
  simp [upperBreak_iff, upperJump_iff]

/-- The trivial extension `K/K` has no upper break. -/
@[simp]
theorem not_upperBreak_self_left (u : RamificationIndexDomain) : ¬ UpperBreak K K M u := by
  rw [upperBreak_iff_embeddingOrbitCount_lt]
  intro h
  simpa using h ⟨u + 1, u.property.trans (by linarith)⟩ (Subtype.mk_lt_mk.2 (by linarith))

/-- **Independence of the finite Galois overfield.** -/
theorem upperBreak_iff_upperBreak (M₂ : Type*)
    [Field M₂] [ValuativeRel M₂] [TopologicalSpace M₂] [IsNonarchimedeanLocalField M₂]
    [Algebra K M₂] [Algebra L M₂] [IsScalarTower K L M₂]
    [ValuativeExtension K M₂] [Module.Finite K M₂] [IsGalois K M₂] (u : RamificationIndexDomain) :
    UpperBreak K L M u ↔ UpperBreak K L M₂ u := by
  simp only [upperBreak_iff_embeddingOrbitCount_lt, embeddingOrbitCount_eq K L M M₂]

/-- Invariance of the upper breaks under a `K`-algebra equivalence `e : L ≃ₐ[K] L'` between
subextensions of possibly different finite Galois overfields `M` and `M'`. -/
theorem upperBreak_iff_of_algEquiv {L' M' : Type*}
    [Field L'] [Algebra K L']
    [Field M'] [ValuativeRel M'] [TopologicalSpace M'] [IsNonarchimedeanLocalField M']
    [Algebra K M'] [Algebra L' M'] [IsScalarTower K L' M']
    [ValuativeExtension K M'] [Module.Finite K M'] [IsGalois K M']
    (e : L ≃ₐ[K] L') (u : RamificationIndexDomain) :
    UpperBreak K L M u ↔ UpperBreak K L' M' u := by
  simp only [upperBreak_iff_embeddingOrbitCount_lt,
    embeddingOrbitCount_eq_of_algEquiv_left K L M (M' := M') e]

/-- A positive `u` is an upper break of `L/K` exactly when `u + 1` is an entry of
`artinSlopeList K L M`. -/
theorem upperBreak_iff_add_one_mem_artinSlopeList {u : RamificationIndexDomain}
    (hu : 0 < (u : ℝ)) : UpperBreak K L M u ↔ (u : ℝ) + 1 ∈ artinSlopeList K L M := by
  simp only [mem_artinSlopeList_iff, add_sub_cancel_right, upperBreak_iff_embeddingOrbitCount_lt]
  exact ⟨fun h ↦ ⟨by linarith, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- On `(-1, 0)` there is no upper break: there `G^u` is the inertia group `G^0`. -/
theorem not_upperBreak_of_mem_Ioo {u : RamificationIndexDomain} (hu₁ : (-1 : ℝ) < u)
    (hu₂ : (u : ℝ) < 0) : ¬ UpperBreak K L M u := by
  have hinertia {v : RamificationIndexDomain} (hv₁ : (-1 : ℝ) < v) (hv₂ : (v : ℝ) ≤ 0) :
      upperRamificationGroup K M v = lowerRamificationGroup K M 0 := by
    rw [upperRamificationGroup_of_coe_le_zero K M hv₂,
      lowerRamificationGroupReal_eq_of_sub_one_lt_of_le K M (i := 0) (by simpa using hv₁)
        (by simpa using hv₂)]
  intro h
  have h₀ := h ⟨0, by norm_num⟩ (Subtype.mk_lt_mk.2 hu₂)
  rw [hinertia (by norm_num) le_rfl, hinertia hu₁ hu₂.le] at h₀
  exact h₀.false

/-- The upper breaks of `L/K` form a finite set. -/
theorem finite_setOf_upperBreak : {u | UpperBreak K L M u}.Finite := by
  refine (((Set.toFinite ({-1, 0} : Set ℝ)).union
    ((List.finite_toSet (artinSlopeList K L M)).image (· - 1))).preimage
      Subtype.val_injective.injOn).subset fun u hu ↦ ?_
  rcases lt_trichotomy (u : ℝ) 0 with h | h | h
  · rcases u.property.eq_or_lt with h' | h'
    · exact Or.inl (Or.inl h'.symm)
    · exact absurd hu (not_upperBreak_of_mem_Ioo K L M h' h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨(u : ℝ) + 1, (upperBreak_iff_add_one_mem_artinSlopeList K L M h).1 hu,
      add_sub_cancel_right _ _⟩

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]

/-- `-1` is an upper break of `L/K` exactly when `L/K` has residue degree greater than one. -/
theorem upperBreak_neg_one_iff : UpperBreak K L M ⟨-1, le_rfl⟩ ↔ 1 < inertiaDegree K L := by
  rw [upperBreak_iff_embeddingOrbitCount_lt, embeddingOrbitCount_neg_one]
  refine ⟨fun h ↦ ?_, fun hf v hv ↦ ?_⟩
  · simpa using h ⟨0, by norm_num⟩ (Subtype.mk_lt_mk.2 (by norm_num))
  · rcases le_or_gt (v : ℝ) 0 with hv₀ | hv₀
    · rwa [embeddingOrbitCount_of_mem_Ioc_zero K L M hv hv₀]
    · exact hf.trans_le <| (embeddingOrbitCount_zero K L M).symm.trans_le <|
        embeddingOrbitCount_mono K L M (Subtype.mk_le_mk.2 hv₀.le)

/-- `0` is an upper break of `L/K` exactly when `L/K` has tame ramification index greater than
one. -/
theorem upperBreak_zero_iff :
    UpperBreak K L M ⟨0, by norm_num⟩ ↔ 1 < tameRamificationIndex K L := by
  have hφ : (0 : ℝ) < herbrand K M ⟨1, by norm_num⟩ := (coe_herbrand_pos_iff K M).2 one_pos
  have hf := inertiaDegree_pos (K := K) (L := L)
  rw [upperBreak_iff_embeddingOrbitCount_lt, embeddingOrbitCount_zero]
  refine ⟨fun h ↦ ?_, fun hε v hv ↦ ?_⟩
  · have h₁ := h (herbrand K M ⟨1, by norm_num⟩) (Subtype.coe_lt_coe.1 hφ)
    rw [embeddingOrbitCount_of_mem_Ioc_herbrand_one K L M hφ le_rfl] at h₁
    exact (Nat.lt_mul_iff_one_lt_right hf).1 h₁
  · have hlt : inertiaDegree K L < inertiaDegree K L * tameRamificationIndex K L :=
      (Nat.lt_mul_iff_one_lt_right hf).2 hε
    rcases le_or_gt v (herbrand K M ⟨1, by norm_num⟩) with hv₁ | hv₁
    · rwa [embeddingOrbitCount_of_mem_Ioc_herbrand_one K L M hv hv₁]
    · exact hlt.trans_le <|
        (embeddingOrbitCount_of_mem_Ioc_herbrand_one K L M hφ le_rfl).symm.trans_le <|
          embeddingOrbitCount_mono K L M hv₁.le

end UpperBreak

/-! ### Swan and Artin slopes -/

section SwanSlopes

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [Algebra K L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K M] [Module.Finite K M] [IsGalois K M]

/-- The **Swan slopes** of `L/K`, read in a finite Galois extension `M/K`: the multiset of the
positive upper breaks of `L/K`, rational numbers, each counted `log_p` of the jump of the orbit
count `[G : G^u H]` immediately past it. On the lower filtration, for each integer index
`1 ≤ i ≤ largestLowerJump K M`, the value `φ_{M/K}(i) = (#G_1 + ⋯ + #G_i) / #G_0` is counted
`log_p [G_i H : G_{i+1} H]` times, where `H = embeddingSubgroup K L M` and `p = ringChar 𝓀[K]`. -/
def swanSlopes : Multiset ℚ :=
  ((List.range (largestLowerJump K M).toNat).flatMap fun j =>
    List.replicate
      (Nat.log (ringChar 𝓀[K])
        ((lowerRamificationGroup K M ((j + 2 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M).relIndex
          (lowerRamificationGroup K M ((j + 1 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M)))
      ((∑ i ∈ Finset.Icc 1 (j + 1), (Nat.card (lowerRamificationGroup K M i) : ℚ)) /
        Nat.card (lowerRamificationGroup K M 0)) : Multiset ℚ)

omit [IsGalois K M] in
/-- Defining formula for `swanSlopes`. -/
theorem swanSlopes_def :
    swanSlopes K L M =
      ((List.range (largestLowerJump K M).toNat).flatMap fun j =>
        List.replicate
          (Nat.log (ringChar 𝓀[K])
            ((lowerRamificationGroup K M ((j + 2 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M).relIndex
              (lowerRamificationGroup K M ((j + 1 : ℕ) : ℤ) ⊔ embeddingSubgroup K L M)))
          ((∑ i ∈ Finset.Icc 1 (j + 1), (Nat.card (lowerRamificationGroup K M i) : ℚ)) /
            Nat.card (lowerRamificationGroup K M 0)) : Multiset ℚ) := (rfl)

/-- The **Artin slopes** of `L/K`, read in a finite Galois extension `M/K`: the Swan slopes plus
one. -/
def artinSlopes : Multiset ℚ :=
  (swanSlopes K L M).map (· + 1)

omit [IsGalois K M] in
/-- Defining formula for `artinSlopes`. -/
theorem artinSlopes_def : artinSlopes K L M = (swanSlopes K L M).map (· + 1) := (rfl)

omit [IsGalois K M] in
/-- The multiplicity of `t` as an Artin slope is that of `t - 1` as a Swan slope. -/
@[simp]
theorem count_artinSlopes (t : ℚ) :
    (artinSlopes K L M).count t = (swanSlopes K L M).count (t - 1) := by
  rw [artinSlopes_def, ← Multiset.count_map_eq_count' (· + 1) _ (add_left_injective 1) (t - 1),
    sub_add_cancel]

omit [IsGalois K M] in
/-- A rational number `t` is an Artin slope of `L/K` exactly when `t - 1` is a Swan slope. -/
@[simp]
theorem mem_artinSlopes_iff {t : ℚ} : t ∈ artinSlopes K L M ↔ t - 1 ∈ swanSlopes K L M := by
  rw [← Multiset.count_pos, count_artinSlopes, Multiset.count_pos]

/-- `artinSlopeList K L M` lists the Artin slopes of `L/K` in nondecreasing order
(`pairwise_le_artinSlopeList`), cast to `ℝ`. -/
theorem coe_artinSlopeList :
    (artinSlopeList K L M : Multiset ℝ) = (artinSlopes K L M).map ((↑) : ℚ → ℝ) := by
  rw [artinSlopes_def, swanSlopes_def, Multiset.map_map, Multiset.map_coe, List.map_flatMap,
    artinSlopeList_def]
  congr 1
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [List.map_replicate]
  congr 1
  rw [Function.comp_apply, coe_herbrand_of_coe_eq_natCast K M (j + 1) rfl]
  simp

/-- Casting a Swan slope to `ℝ` and adding one gives an entry of `artinSlopeList K L M`, with the
same multiplicity. -/
theorem count_artinSlopeList_cast_add_one (s : ℚ) :
    (artinSlopeList K L M).count ((s : ℝ) + 1) = (swanSlopes K L M).count s := by
  have hinj : Function.Injective fun t : ℚ ↦ (t : ℝ) + 1 :=
    fun _ _ h ↦ Rat.cast_injective (add_right_cancel h)
  rw [← Multiset.coe_count, coe_artinSlopeList, artinSlopes_def, Multiset.map_map]
  simp only [Function.comp_def, Rat.cast_add, Rat.cast_one]
  exact Multiset.count_map_eq_count' _ _ hinj s

/-- A rational number is a Swan slope of `L/K` exactly when its cast plus one is an entry of
`artinSlopeList K L M`. -/
theorem cast_add_one_mem_artinSlopeList_iff {s : ℚ} :
    (s : ℝ) + 1 ∈ artinSlopeList K L M ↔ s ∈ swanSlopes K L M := by
  rw [← List.count_pos_iff, count_artinSlopeList_cast_add_one, Multiset.count_pos]

/-- Every Swan slope is positive. -/
theorem pos_of_mem_swanSlopes {s : ℚ} (hs : s ∈ swanSlopes K L M) : 0 < s := by
  have := one_lt_of_mem_artinSlopeList K L M ((cast_add_one_mem_artinSlopeList_iff K L M).2 hs)
  exact_mod_cast (by linarith : (0 : ℝ) < s)

/-- A rational number `s`, with `u` the corresponding index, is a Swan slope of `L/K` exactly
when it is a positive upper break. -/
theorem mem_swanSlopes_iff {u : RamificationIndexDomain} {s : ℚ} (hsu : (s : ℝ) = u) :
    s ∈ swanSlopes K L M ↔ 0 < s ∧ UpperBreak K L M u := by
  have key (hs : 0 < s) : UpperBreak K L M u ↔ s ∈ swanSlopes K L M := by
    rw [upperBreak_iff_add_one_mem_artinSlopeList K L M (hsu ▸ Rat.cast_pos.2 hs), ← hsu,
      cast_add_one_mem_artinSlopeList_iff]
  exact ⟨fun h ↦ ⟨pos_of_mem_swanSlopes K L M h, (key (pos_of_mem_swanSlopes K L M h)).2 h⟩,
    fun ⟨hs, h⟩ ↦ (key hs).1 h⟩

/-- **Multiplicity of a Swan slope.** For `u > 0` and `s` its rational value, immediately past `u`
the orbit count `[G : G^v H]` is `p ^ m` times its value at `u`, where `m` is the multiplicity of
`s` in `swanSlopes K L M` and `p = ringChar 𝓀[K]`. -/
theorem exists_gt_forall_embeddingOrbitCount_eq_mul_pow_count_swanSlopes
    {u : RamificationIndexDomain} (hu : 0 < (u : ℝ)) {s : ℚ} (hsu : (s : ℝ) = u) :
    ∃ w : RamificationIndexDomain, u < w ∧ ∀ v : RamificationIndexDomain, u < v → v ≤ w →
      embeddingOrbitCount K L M v =
        embeddingOrbitCount K L M u * ringChar 𝓀[K] ^ (swanSlopes K L M).count s := by
  rw [← count_artinSlopeList_cast_add_one, hsu]
  exact exists_gt_forall_embeddingOrbitCount_eq_mul_pow_count K L M hu

/-- **Multiplicity of a Galois Swan slope.** For `L = M`, `u > 0` and `s` its rational value, the
multiplicity of `s` in `swanSlopes K M M` is `log_p [G^u : G^v]` for every `v > u` close enough to
`u`. -/
theorem exists_gt_forall_count_swanSlopes_self_eq_natLog_relIndex
    {u : RamificationIndexDomain} (hu : 0 < (u : ℝ)) {s : ℚ} (hsu : (s : ℝ) = u) :
    ∃ w : RamificationIndexDomain, u < w ∧ ∀ v : RamificationIndexDomain, u < v → v ≤ w →
      (swanSlopes K M M).count s = Nat.log (ringChar 𝓀[K])
        ((upperRamificationGroup K M v).relIndex (upperRamificationGroup K M u)) := by
  obtain ⟨w, huw, hw⟩ :=
    exists_gt_forall_embeddingOrbitCount_eq_mul_pow_count_swanSlopes K M M hu hsu
  refine ⟨w, huw, fun v huv hvw ↦ ?_⟩
  have h := hw v huv hvw
  have hpos := embeddingOrbitCount_pos K M M u
  simp only [embeddingOrbitCount_self_right] at h hpos
  rw [← Subgroup.relIndex_mul_index (upperRamificationGroup_antitone K M huv.le), mul_comm] at h
  rw [Nat.eq_of_mul_eq_mul_left hpos h, Nat.log_pow (CharP.prime_ringChar 𝓀[K]).one_lt]

/-- **Independence of `swanSlopes` from the finite Galois overfield.** -/
theorem swanSlopes_eq (M₂ : Type*)
    [Field M₂] [ValuativeRel M₂] [TopologicalSpace M₂] [IsNonarchimedeanLocalField M₂]
    [Algebra K M₂] [Algebra L M₂] [IsScalarTower K L M₂]
    [ValuativeExtension K M₂] [Module.Finite K M₂] [IsGalois K M₂] :
    swanSlopes K L M = swanSlopes K L M₂ :=
  Multiset.ext.2 fun s ↦ by
    rw [← count_artinSlopeList_cast_add_one, ← count_artinSlopeList_cast_add_one,
      artinSlopeList_eq K L M M₂]

/-- Invariance of `swanSlopes` under a `K`-algebra equivalence `e : L ≃ₐ[K] L'` between
subextensions of possibly different finite Galois overfields `M` and `M'`. -/
theorem swanSlopes_eq_of_algEquiv {L' M' : Type*}
    [Field L'] [Algebra K L']
    [Field M'] [ValuativeRel M'] [TopologicalSpace M'] [IsNonarchimedeanLocalField M']
    [Algebra K M'] [Algebra L' M'] [IsScalarTower K L' M']
    [ValuativeExtension K M'] [Module.Finite K M'] [IsGalois K M']
    (e : L ≃ₐ[K] L') :
    swanSlopes K L M = swanSlopes K L' M' :=
  Multiset.ext.2 fun s ↦ by
    rw [← count_artinSlopeList_cast_add_one, ← count_artinSlopeList_cast_add_one,
      artinSlopeList_eq_of_algEquiv K L M (M' := M') e]

/-- The trivial extension `K/K` has no Swan slope. -/
@[simp]
theorem swanSlopes_self_left : swanSlopes K K M = 0 :=
  Multiset.eq_zero_of_forall_notMem fun s hs ↦ by
    simpa using (cast_add_one_mem_artinSlopeList_iff K K M).2 hs

/-- **Independence of `artinSlopes` from the finite Galois overfield.** -/
theorem artinSlopes_eq (M₂ : Type*)
    [Field M₂] [ValuativeRel M₂] [TopologicalSpace M₂] [IsNonarchimedeanLocalField M₂]
    [Algebra K M₂] [Algebra L M₂] [IsScalarTower K L M₂]
    [ValuativeExtension K M₂] [Module.Finite K M₂] [IsGalois K M₂] :
    artinSlopes K L M = artinSlopes K L M₂ := by
  rw [artinSlopes_def, artinSlopes_def, swanSlopes_eq K L M M₂]

/-- Invariance of `artinSlopes` under a `K`-algebra equivalence `e : L ≃ₐ[K] L'` between
subextensions of possibly different finite Galois overfields `M` and `M'`. -/
theorem artinSlopes_eq_of_algEquiv {L' M' : Type*}
    [Field L'] [Algebra K L']
    [Field M'] [ValuativeRel M'] [TopologicalSpace M'] [IsNonarchimedeanLocalField M']
    [Algebra K M'] [Algebra L' M'] [IsScalarTower K L' M']
    [ValuativeExtension K M'] [Module.Finite K M'] [IsGalois K M']
    (e : L ≃ₐ[K] L') :
    artinSlopes K L M = artinSlopes K L' M' := by
  rw [artinSlopes_def, artinSlopes_def, swanSlopes_eq_of_algEquiv K L M (M' := M') e]

/-- The trivial extension `K/K` has no Artin slope. -/
@[simp]
theorem artinSlopes_self_left : artinSlopes K K M = 0 := by
  simp [artinSlopes_def]

omit [IsGalois K M] in
/-- The `k`-th **Swan slope** `s_k` of `L/K`, for `1 ≤ k ≤ w(L/K)`: the `k`-th entry of
`swanSlopes K L M` in nondecreasing order. By convention `s_0 = 0`, and the value is `0` for
`k > w(L/K)`. -/
def swanSlope (k : ℕ) : ℚ :=
  (0 :: (swanSlopes K L M).sort (· ≤ ·)).getD k 0

omit [IsGalois K M] in
/-- Defining formula for `swanSlope`. -/
theorem swanSlope_def (k : ℕ) :
    swanSlope K L M k = (0 :: (swanSlopes K L M).sort (· ≤ ·)).getD k 0 := (rfl)

omit [IsGalois K M] in
/-- The convention `s_0 = 0`. -/
@[simp]
theorem swanSlope_zero : swanSlope K L M 0 = 0 := by simp [swanSlope_def]

/-- The `k`-th Swan slope does not depend on the finite Galois overfield. -/
theorem swanSlope_eq (M₂ : Type*)
    [Field M₂] [ValuativeRel M₂] [TopologicalSpace M₂] [IsNonarchimedeanLocalField M₂]
    [Algebra K M₂] [Algebra L M₂] [IsScalarTower K L M₂]
    [ValuativeExtension K M₂] [Module.Finite K M₂] [IsGalois K M₂] (k : ℕ) :
    swanSlope K L M k = swanSlope K L M₂ k := by
  rw [swanSlope_def, swanSlope_def, swanSlopes_eq K L M M₂]

/-- Invariance of the `k`-th Swan slope under a `K`-algebra equivalence `e : L ≃ₐ[K] L'` between
subextensions of possibly different finite Galois overfields `M` and `M'`. -/
theorem swanSlope_eq_of_algEquiv {L' M' : Type*}
    [Field L'] [Algebra K L']
    [Field M'] [ValuativeRel M'] [TopologicalSpace M'] [IsNonarchimedeanLocalField M']
    [Algebra K M'] [Algebra L' M'] [IsScalarTower K L' M']
    [ValuativeExtension K M'] [Module.Finite K M'] [IsGalois K M']
    (e : L ≃ₐ[K] L') (k : ℕ) :
    swanSlope K L M k = swanSlope K L' M' k := by
  rw [swanSlope_def, swanSlope_def, swanSlopes_eq_of_algEquiv K L M (M' := M') e]

/-- Every `s_k` is nonnegative; those with `1 ≤ k ≤ w(L/K)` are positive
(`pos_of_mem_swanSlopes`, `swanSlope_succ_mem`). -/
theorem swanSlope_nonneg (k : ℕ) : 0 ≤ swanSlope K L M k :=
  List.getD_of_forall_mem le_rfl (fun _ hs ↦ (List.mem_cons.1 hs).elim (fun h ↦ h.ge) fun h ↦
    (pos_of_mem_swanSlopes K L M ((Multiset.mem_sort _).1 h)).le) k

/-- There are as many Swan slopes below `u` as Artin slopes below `u + 1`. -/
private theorem countP_swanSlopes_lt (u : ℝ) :
    (swanSlopes K L M).countP (fun s : ℚ ↦ (s : ℝ) < u) =
      (artinSlopeList K L M).countP (· < u + 1) := by
  rw [← Multiset.coe_countP, coe_artinSlopeList, artinSlopes_def, Multiset.map_map,
    Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  simp

/-- The entry of index `k` of `artinSlopeList K L M` is `s_{k+1} + 1`. -/
theorem getElem_artinSlopeList {k : ℕ} (hk : k < (artinSlopeList K L M).length) :
    (artinSlopeList K L M)[k] = (swanSlope K L M (k + 1) : ℝ) + 1 := by
  have hlist : artinSlopeList K L M =
      ((swanSlopes K L M).sort (· ≤ ·)).map fun s : ℚ ↦ (s : ℝ) + 1 := by
    rw [Multiset.map_sort_of_imp (r' := (· ≤ ·)) (hs := fun a _ b _ h ↦ by simpa using h),
      Multiset.eq_sort_iff]
    refine ⟨pairwise_le_artinSlopeList K L M, ?_⟩
    rw [coe_artinSlopeList, artinSlopes_def, Multiset.map_map]
    simp
  have hk' : k < ((swanSlopes K L M).sort (· ≤ ·)).length := by
    simpa only [hlist, List.length_map] using hk
  simp only [hlist, List.getElem_map, swanSlope_def, List.getD_cons_succ,
    List.getD_eq_getElem _ _ hk']

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]

/-- There are `w(L/K)` Swan slopes, counted with multiplicity, where `p ^ w(L/K)` is the wild
ramification index of `L/K`. -/
@[simp]
theorem card_swanSlopes :
    Multiset.card (swanSlopes K L M) = wildRamificationExponent K L := by
  rw [← length_artinSlopeList K L M, ← Multiset.coe_card, coe_artinSlopeList, artinSlopes_def,
    Multiset.card_map, Multiset.card_map]

/-- `L/K` has no Swan slope exactly when it is tamely ramified. -/
@[simp]
theorem swanSlopes_eq_zero_iff : swanSlopes K L M = 0 ↔ IsTamelyRamified K L := by
  rw [← Multiset.card_eq_zero, card_swanSlopes, wildRamificationExponent_eq_zero_iff]

/-- There are `w(L/K)` Artin slopes, counted with multiplicity. -/
@[simp]
theorem card_artinSlopes :
    Multiset.card (artinSlopes K L M) = wildRamificationExponent K L := by
  simp [artinSlopes_def]

/-- `L/K` has no Artin slope exactly when it is tamely ramified. -/
@[simp]
theorem artinSlopes_eq_zero_iff : artinSlopes K L M = 0 ↔ IsTamelyRamified K L := by
  simp [artinSlopes_def]

/-! ### The orbit count from the Swan slopes -/

/-- **The orbit count from the Swan slopes.** For `u > 0`, the orbit count `[G : G^u H]` of `L/K`
is `f ε p ^ #{k | s_k < u}`, where `f` is the residue degree, `ε` the tame ramification index and
`s_1, …, s_w` are the Swan slopes of `L/K`. -/
theorem embeddingOrbitCount_eq_mul_pow_countP_swanSlopes {u : RamificationIndexDomain}
    (hu : 0 < (u : ℝ)) :
    embeddingOrbitCount K L M u = inertiaDegree K L * tameRamificationIndex K L *
      ringChar 𝓀[K] ^ (swanSlopes K L M).countP (fun s : ℚ ↦ (s : ℝ) < u) := by
  -- Read `u = φ_{M/K}(x)` in the lower numbering `x` of `M/K`, with `x ∈ (n, n + 1]`.
  set x := inverseHerbrand K M u
  have hux : herbrand K M x = u := herbrand_inverseHerbrand K M u
  have hx₀ : (0 : ℝ) < x := (coe_inverseHerbrand_pos_iff K M).2 hu
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 hx₀).ne'
  have hφ (j : ℕ) : (herbrand K M ⟨(j : ℝ), Nat.cast_mem_ramificationIndexDomain j⟩ : ℝ) < u ↔
      j ≤ n := by
    rw [← hux, Subtype.coe_lt_coe, (herbrand_strictMono K M).lt_iff_lt, ← Subtype.coe_lt_coe,
      ← Nat.lt_ceil, hn, Nat.lt_succ_iff]
  have hG : upperRamificationGroup K M u = lowerRamificationGroup K M ((n + 1 : ℕ) : ℤ) :=
    upperRamificationGroup_eq_of_herbrand_lt_of_le K M ((hφ n).2 le_rfl)
      (Subtype.coe_le_coe.1 (not_lt.1 fun h ↦ absurd ((hφ (n + 1)).1 h) (by omega)))
  rw [embeddingOrbitCount_def, hG, index_lowerRamificationGroup_succ_sup_embeddingSubgroup,
    countP_swanSlopes_lt, artinSlopeList_def, List.countP_flatMap,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, List.countP_replicate, decide_eq_true_eq, add_lt_add_iff_right,
    hφ]
  rw [← Finset.sum_filter]
  congr 2
  -- The indices `j < n` past the last lower jump of `M/K` contribute nothing.
  refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range, not_and] at hj hj'
    rw [lowerRamificationGroup_eq_bot_of_largestLowerJump_lt (by omega),
      lowerRamificationGroup_eq_bot_of_largestLowerJump_lt (by omega), Subgroup.relIndex_self,
      Nat.log_one_right]

/-- The `w(L/K)` Swan slopes `s_1, …, s_w` form the multiset `swanSlopes K L M`. -/
theorem map_swanSlope_succ_range :
    (Multiset.range (wildRamificationExponent K L)).map (fun k ↦ swanSlope K L M (k + 1)) =
      swanSlopes K L M := by
  conv_rhs => rw [← Multiset.sort_eq (swanSlopes K L M) (· ≤ ·)]
  rw [← Multiset.coe_range, Multiset.map_coe, Multiset.coe_eq_coe]
  refine List.Perm.of_eq (List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_)
  rw [List.getElem_map, List.getElem_range, swanSlope_def, List.getD_cons_succ,
    List.getD_eq_getElem _ _ h₂]

/-- Past the wild ramification exponent, the `k`-th Swan slope takes the default value `0`. -/
@[simp]
theorem swanSlope_eq_zero_of_wildRamificationExponent_lt {k : ℕ}
    (hk : wildRamificationExponent K L < k) : swanSlope K L M k = 0 := by
  rw [swanSlope_def, List.getD_eq_default _ _ (by simpa using hk)]

/-- For `k < w(L/K)`, the slope `s_{k+1}` is a member of `swanSlopes K L M`. -/
theorem swanSlope_succ_mem {k : ℕ} (hk : k < wildRamificationExponent K L) :
    swanSlope K L M (k + 1) ∈ swanSlopes K L M := by
  rw [← map_swanSlope_succ_range K L M]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_range.2 hk)

/-- The Swan slopes are listed in nondecreasing order: `0 = s_0 ≤ s_1 ≤ ⋯ ≤ s_w`. -/
theorem monotoneOn_swanSlope :
    MonotoneOn (swanSlope K L M) (Set.Iic (wildRamificationExponent K L)) := by
  have hsort : (0 :: (swanSlopes K L M).sort (· ≤ ·)).SortedLE :=
    (List.pairwise_cons.2 ⟨fun _ hs ↦
      (pos_of_mem_swanSlopes K L M ((Multiset.mem_sort _).1 hs)).le,
        Multiset.pairwise_sort _ _⟩).sortedLE
  have hlt {k : ℕ} (hk : k ∈ Set.Iic (wildRamificationExponent K L)) :
      k < (0 :: (swanSlopes K L M).sort (· ≤ ·)).length := by
    simpa [Nat.lt_succ_iff] using hk
  intro k hk l hl hkl
  rw [swanSlope_def, swanSlope_def, List.getD_eq_getElem _ _ (hlt hk),
    List.getD_eq_getElem _ _ (hlt hl)]
  exact hsort.getElem_le_getElem_of_le hkl

/-- For `k < w(L/K)`, the slope `s_{k+1}` is less than `x` exactly when more than `k` Swan slopes
are less than `x`. -/
theorem swanSlope_succ_lt_iff {k : ℕ} (hk : k < wildRamificationExponent K L) (x : ℝ) :
    (swanSlope K L M (k + 1) : ℝ) < x ↔
      k < (swanSlopes K L M).countP fun s : ℚ ↦ (s : ℝ) < x := by
  have hk' : k < (artinSlopeList K L M).length := by simpa using hk
  rw [countP_swanSlopes_lt, List.lt_countP_iff_getElem ((pairwise_le_artinSlopeList K L M).imp
    fun hab hb ↦ by simpa using hab.trans_lt (of_decide_eq_true hb)) hk', decide_eq_true_iff,
    getElem_artinSlopeList, add_lt_add_iff_right]

/-- For `k ≤ w(L/K)` and `x` in `(s_k, s_{k+1}]`, or in `(s_w, ∞)` for `k = w`, exactly `k` Swan
slopes are less than `x`. -/
theorem countP_swanSlopes_lt_eq {k : ℕ} (hk : k ≤ wildRamificationExponent K L) {x : ℝ}
    (hx₁ : (swanSlope K L M k : ℝ) < x)
    (hx₂ : k < wildRamificationExponent K L → x ≤ swanSlope K L M (k + 1)) :
    (swanSlopes K L M).countP (fun s : ℚ ↦ (s : ℝ) < x) = k := by
  refine le_antisymm (not_lt.1 fun h ↦ ?_) ?_
  · have hkw : k < wildRamificationExponent K L :=
      h.trans_le ((Multiset.countP_le_card _ _).trans_eq (card_swanSlopes K L M))
    exact ((swanSlope_succ_lt_iff K L M hkw x).2 h).not_ge (hx₂ hkw)
  · cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact (swanSlope_succ_lt_iff K L M hk x).1 hx₁

/-- **The orbit count between consecutive Swan slopes.** For `k ≤ w(L/K)` and `u` in
`(s_k, s_{k+1}]`, or in `(s_w, ∞)` for `k = w`, the orbit count `[G : G^u H]` of `L/K` is
`f ε p ^ k`. -/
theorem embeddingOrbitCount_of_swanSlope_lt_of_le {k : ℕ}
    (hk : k ≤ wildRamificationExponent K L) {u : RamificationIndexDomain}
    (hu₁ : (swanSlope K L M k : ℝ) < u)
    (hu₂ : k < wildRamificationExponent K L → (u : ℝ) ≤ swanSlope K L M (k + 1)) :
    embeddingOrbitCount K L M u =
      inertiaDegree K L * tameRamificationIndex K L * ringChar 𝓀[K] ^ k := by
  have hu : 0 < (u : ℝ) := (Rat.cast_nonneg.2 (swanSlope_nonneg K L M k)).trans_lt hu₁
  rw [embeddingOrbitCount_eq_mul_pow_countP_swanSlopes K L M hu,
    countP_swanSlopes_lt_eq K L M hk hu₁ hu₂]

end SwanSlopes

/-- **Hasse–Arf integrality.** When `M/K` is a finite abelian Galois extension, every Swan slope of
`M/K` is a positive integer. -/
theorem exists_nat_eq_of_mem_swanSlopes_self (K M : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M] [Module.Finite K M] [IsAbelianGalois K M] {s : ℚ}
    (hs : s ∈ swanSlopes K M M) : ∃ n : ℕ, 1 ≤ n ∧ s = n := by
  obtain ⟨n, hn, hsn⟩ := exists_nat_eq_of_mem_artinSlopeList_self K M
    ((cast_add_one_mem_artinSlopeList_iff K M M).2 hs)
  refine ⟨n - 1, by omega, ?_⟩
  have : (s : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  exact_mod_cast this

end TauCeti

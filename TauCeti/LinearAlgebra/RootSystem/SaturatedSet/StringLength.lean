/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.RankOne

/-!
# The length of a root string inside a saturated set of weights

Let `x` be a weight all of whose Weyl conjugates lie below `μ`, and let `α` be a root. In
characteristic zero the weights `x, x - α, x - 2α, …` stay in `RootPairing.saturatedSet P b μ` up to
a last one, and `RootPairing.saturatedStringLength P b μ x i` is the number `k_α` of steps to it,
for `α` the root of index `i`. For a dominant coweight `μ` (that is, for `P.flip` and `b.flip`) this
is the integer `k_α = max {j ≥ 0 : (λ - j α^∨)^dom ≤ μ}` which bounds the pole order of the affine
root curves `a ↦ t^λ x_α(t^{-j} a)` contained in the Schubert variety of `μ`.

The reflection in `α` reverses the string through `x`, which gives `k_α = ⟨x, α^∨⟩ + k_{-α}`.

## Main definitions

* `RootPairing.saturatedStringLength P b μ x i`: in characteristic zero and for `x` in the saturated
  set of `μ`, the largest `n` with `x - n α_i` in that set.

## Main results

* `RootPairing.sub_nsmul_root_mem_saturatedSet_iff`: for a member `x` of the saturated set
  and a natural number `n`, `x - n α_i` is a member exactly when `n` is at most the string length.
* `RootPairing.mem_saturatedSet_of_saturatedStringLength_ne_zero`: if `⟨x, α_i^∨⟩ ≤ 0` and the
  string length is not zero, then `x` lies in the saturated set.
* `RootPairing.dominantRepresentative_sub_nsmul_root_rootLE_iff`: the string length is the largest
  `n` for which the dominant representative of `x - n α_i` lies below `μ`.
* `RootPairing.saturatedStringLength_eq_add_reflectionPerm_self`: the identity
  `k_α = ⟨x, α^∨⟩ + k_{-α}` for a member `x` of the saturated set.
* `RootPairing.saturatedStringLength_weylGroup_smul`: equivariance under the Weyl group.
* `RootPairing.Equiv.saturatedStringLength_weightEquiv_map` and
  `RootPairing.Equiv.saturatedStringLength_flip_coweightMap`: an equivalence of root pairings
  preserves the string lengths of weights and of coweights.
* `RootPairing.saturatedStringLength_self_of_mem_posRoots` and
  `RootPairing.saturatedStringLength_self_of_mem_negRoots`: at `x = μ` the length is `⟨μ, α^∨⟩` for
  a positive root `α` when `μ` is dominant integral, and `0` for a negative one.
* `RootPairing.saturatedStringLength_zsmul_root` and
  `RootPairing.saturatedStringLength_zsmul_root_reflectionPerm_self`: in rank one, for `x = l α` and
  `μ = m α` with `0 ≤ m`, the lengths for `α` and `-α` are `m + l` and `m - l`, or `0` where these
  numbers are negative.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-- The supremum in `ℕ` of the `n` for which `x - n α_i` lies in the saturated set of `μ`. It is
meant for a coefficient ring of characteristic zero and `x` in the saturated set, where it is the
largest such `n`. If there is no such `n`, or if the coefficient ring does not have characteristic
zero, so that the string is periodic, it takes the default value `0`. -/
noncomputable def saturatedStringLength (μ x : M) (i : ι) : ℕ :=
  sSup {n : ℕ | x - n • P.root i ∈ P.saturatedSet b μ}

variable {P b} {μ ν x : M} {i : ι}

/-- The defining formula of `RootPairing.saturatedStringLength`. -/
theorem saturatedStringLength_def :
    P.saturatedStringLength b μ x i = sSup {n : ℕ | x - n • P.root i ∈ P.saturatedSet b μ} :=
  (rfl)

-- Not `@[simp]`: `simp` rewrites `P.weylGroupToPerm w i` to `(w : P.Aut).indexEquiv i` on the
-- left-hand side, so `simpNF` rejects it.
/-- **The string length is equivariant under the Weyl group.** -/
@[grind =]
theorem saturatedStringLength_weylGroup_smul (w : P.weylGroup) :
    P.saturatedStringLength b μ (w • x) (P.weylGroupToPerm w i) =
      P.saturatedStringLength b μ x i := by
  simp only [saturatedStringLength, ← P.weylGroup_apply_root, smul_comm _ w, ← smul_sub,
    weylGroup_smul_mem_saturatedSet_iff]

section Equiv

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {Q : RootPairing ι₂ R M₂ N₂} (e : P.Equiv Q)

/-- **An equivalence of root pairings preserves string lengths**, for the transported base. The
attribute is `simp↓` so that `simp` applies it before it rewrites `weightEquiv` to `weightMap`. -/
@[simp↓]
theorem Equiv.saturatedStringLength_weightEquiv_map (μ x : M) (i : ι) :
    Q.saturatedStringLength (b.map e) (e.weightEquiv μ) (e.weightEquiv x) (e.indexEquiv i) =
      P.saturatedStringLength b μ x i := by
  have h : Q.root (e.indexEquiv i) = e.weightEquiv (P.root i) := by
    rw [weightEquiv_apply, Hom.root_weightMap_apply]
  simp only [saturatedStringLength, h, ← map_nsmul, ← map_sub, ← e.image_saturatedSet,
    e.weightEquiv.injective.mem_set_image]

/-- The transport of the dual base along the flip of an equivalence. -/
private theorem Equiv.flip_map_map_flip (e : P.Equiv Q) : (b.map e).flip.map e.flip = b.flip := by
  classical
  refine Base.ext (Finset.ext fun i ↦ ?_)
  simp [Base.support_map_eq]

/-- An equivalence `e` of root pairings acts contravariantly on coweights. A coweight of the target
lies in a saturated set of coweights exactly when its image does. -/
@[simp]
theorem Equiv.coweightMap_mem_saturatedSet_flip_iff {μ y : N₂} :
    e.coweightMap y ∈ P.flip.saturatedSet b.flip (e.coweightMap μ) ↔
      y ∈ Q.flip.saturatedSet (b.map e).flip μ := by
  have h := congr(e.flip.weightEquiv y ∈ $(e.flip.image_saturatedSet (b := (b.map e).flip) μ))
  rw [e.flip.weightEquiv.injective.mem_set_image, e.flip_map_map_flip] at h
  simpa using h.symm

/-- **An equivalence of root pairings preserves the string lengths of coweights.** -/
@[simp]
theorem Equiv.saturatedStringLength_flip_coweightMap (μ y : N₂) (i : ι) :
    P.flip.saturatedStringLength b.flip (e.coweightMap μ) (e.coweightMap y) i =
      Q.flip.saturatedStringLength (b.map e).flip μ y (e.indexEquiv i) := by
  have h := e.flip.saturatedStringLength_weightEquiv_map (b := (b.map e).flip) μ y (e.indexEquiv i)
  rw [e.flip_map_map_flip] at h
  simpa using h

end Equiv

/-- The string length is `n` as soon as the `n`-th step of the string lies in the saturated set and
the next one does not. -/
theorem saturatedStringLength_eq_of_mem_of_notMem {n : ℕ}
    (hn : x - n • P.root i ∈ P.saturatedSet b μ)
    (hn' : x - (n + 1) • P.root i ∉ P.saturatedSet b μ) :
    P.saturatedStringLength b μ x i = n := by
  refine IsGreatest.csSup_eq ⟨hn, fun k hk ↦ ?_⟩
  by_contra! hlt
  -- the step `n + 1` lies between the members `n` and `k` of the string
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [Set.mem_ofPred_eq, add_assoc, add_smul, ← sub_sub] at hk
  rw [add_smul, ← sub_sub] at hn'
  exact hn' (sub_nsmul_root_mem_saturatedSet_of_le (by omega) hn hk)

variable [CharZero R]

/-- Only finitely many of the weights `x - n α_i` with `n` a natural number lie in the saturated
set. -/
theorem bddAbove_setOf_sub_nsmul_root_mem_saturatedSet (μ x : M) (i : ι) :
    BddAbove {n : ℕ | x - n • P.root i ∈ P.saturatedSet b μ} := by
  obtain hpos | hneg := mem_posRoots_or_mem_negRoots P b i
  · -- the reflected string `sᵢ x + n α` increases
    refine (P.bddAbove_setOf_nsmul_rootLE b (root_mem_posRootCone_of_mem_posRoots P b hpos)
      (P.ne_zero i) (μ - P.reflection i x)).mono fun n hn ↦ ?_
    have h := rootLE_of_mem_saturatedSet (reflection_mem_saturatedSet_iff (i := i).mpr hn)
    rw [map_sub, map_nsmul, P.reflection_apply_self, smul_neg, sub_neg_eq_add,
      rootLE_iff_sub_mem_posRootCone] at h
    rwa [Set.mem_ofPred_eq, rootLE_iff_sub_mem_posRootCone, sub_sub]
  · -- the string `x + n (-α)` increases
    refine (P.bddAbove_setOf_nsmul_rootLE b
      (neg_root_mem_posRootCone_iff.mpr ((mem_negRoots P b i).mp hneg))
      (neg_ne_zero.mpr (P.ne_zero i)) (μ - x)).mono fun n hn ↦ ?_
    have h := rootLE_of_mem_saturatedSet hn
    rw [rootLE_iff_sub_mem_posRootCone] at h
    rwa [Set.mem_ofPred_eq, rootLE_iff_sub_mem_posRootCone, smul_neg, sub_neg_eq_add, sub_add]

/-- A step of the string which lies in the saturated set is counted by the string length. -/
theorem le_saturatedStringLength {n : ℕ} (hn : x - n • P.root i ∈ P.saturatedSet b μ) :
    n ≤ P.saturatedStringLength b μ x i :=
  le_csSup (bddAbove_setOf_sub_nsmul_root_mem_saturatedSet μ x i) hn

/-- If the string length is not zero, then the last step of the string lies in the saturated set.
Here `x` itself need not lie in the saturated set. -/
theorem sub_saturatedStringLength_nsmul_root_mem_saturatedSet
    (h : P.saturatedStringLength b μ x i ≠ 0) :
    x - P.saturatedStringLength b μ x i • P.root i ∈ P.saturatedSet b μ := by
  refine Nat.sSup_mem (Set.ne_empty_iff_nonempty.mp fun h0 ↦ h ?_)
    (bddAbove_setOf_sub_nsmul_root_mem_saturatedSet μ x i)
  rw [saturatedStringLength, h0, sSup_empty, bot_eq_zero]

/-- **The string `x, x - α_i, x - 2 α_i, …` from a member `x` of the saturated set stays inside it
exactly up to the string length.** -/
theorem sub_nsmul_root_mem_saturatedSet_iff (hx : x ∈ P.saturatedSet b μ) {n : ℕ} :
    x - n • P.root i ∈ P.saturatedSet b μ ↔ n ≤ P.saturatedStringLength b μ x i := by
  refine ⟨le_saturatedStringLength, fun h ↦ sub_nsmul_root_mem_saturatedSet_of_le h hx ?_⟩
  exact Nat.sSup_mem ⟨0, by simpa using hx⟩ (bddAbove_setOf_sub_nsmul_root_mem_saturatedSet μ x i)

/-- If `⟨x, α_i^∨⟩ ≤ 0` and the string of `x` in the direction `α_i` has nonzero length, then `x`
lies in the saturated set: it lies between the last step of the string and its reflection. -/
theorem mem_saturatedSet_of_saturatedStringLength_ne_zero {m : ℕ} (hm : P.coroot' i x = -m)
    (h : P.saturatedStringLength b μ x i ≠ 0) : x ∈ P.saturatedSet b μ := by
  have hk := sub_saturatedStringLength_nsmul_root_mem_saturatedSet h
  set k := P.saturatedStringLength b μ x i
  have hrefl : P.reflection i (x - k • P.root i) = x + (m + k) • P.root i := by
    simp only [map_sub, map_nsmul, P.reflection_apply_self, P.reflection_apply i x, hm]
    module
  have h' := sub_nsmul_root_mem_saturatedSet_of_le (m := m + k) (n := m + k + k) (i := i) (by omega)
    (hrefl ▸ reflection_mem_saturatedSet_iff.mpr hk)
    (by convert hk using 1; module)
  rwa [add_sub_cancel_right] at h'

/-- The string length grows with `μ`. -/
theorem saturatedStringLength_mono (h : P.rootLE b μ ν) :
    P.saturatedStringLength b μ x i ≤ P.saturatedStringLength b ν x i :=
  csSup_le' fun _ hn ↦ le_saturatedStringLength (saturatedSet_mono h hn)

/-- One inequality of `saturatedStringLength_eq_add_reflectionPerm_self`. -/
private theorem add_saturatedStringLength_reflectionPerm_self_le (hx : x ∈ P.saturatedSet b μ)
    {m : ℤ} (hm : P.coroot' i x = m) :
    m + P.saturatedStringLength b μ x (P.reflectionPerm i i) ≤
      P.saturatedStringLength b μ x i := by
  set k := P.saturatedStringLength b μ x (P.reflectionPerm i i) with hk
  obtain hneg | hnonneg := lt_or_ge (m + k) 0
  · omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnonneg
  -- the reflection in `α_i` carries the last weight of the string of `-α_i` into that of `α_i`
  have hmem := reflection_mem_saturatedSet_iff (i := i).mpr
    ((sub_nsmul_root_mem_saturatedSet_iff hx).mpr hk.le)
  have heq : P.reflection i (x - k • P.root (P.reflectionPerm i i)) = x - n • P.root i := by
    rw [← natCast_zsmul _ n, ← hn]
    simp only [P.root_reflectionPerm_self, smul_neg, sub_neg_eq_add, map_add, map_nsmul,
      P.reflection_apply_self, P.reflection_apply i x, hm]
    module
  rw [hn]
  exact_mod_cast le_saturatedStringLength (heq ▸ hmem)

/-- **The string lengths of opposite roots differ by the coroot pairing**: for a member `x` of the
saturated set of `μ`, `k_α = ⟨x, α^∨⟩ + k_{-α}`. -/
theorem saturatedStringLength_eq_add_reflectionPerm_self (hx : x ∈ P.saturatedSet b μ) {m : ℤ}
    (hm : P.coroot' i x = m) :
    (P.saturatedStringLength b μ x i : ℤ) =
      m + P.saturatedStringLength b μ x (P.reflectionPerm i i) := by
  refine le_antisymm ?_ (add_saturatedStringLength_reflectionPerm_self_le hx hm)
  have h := add_saturatedStringLength_reflectionPerm_self_le (i := P.reflectionPerm i i) (m := -m)
    hx (by simp [hm])
  rw [reflectionPerm_reflectionPerm_self] at h
  omega

/-- **The string of a negative root has length `0` at `μ` itself.** -/
theorem saturatedStringLength_self_of_mem_negRoots (hi : i ∈ negRoots P b) :
    P.saturatedStringLength b μ μ i = 0 := by
  refine Nat.le_zero.mp (csSup_le' fun n hn ↦ ?_)
  by_contra! hn0
  have h := rootLE_of_mem_saturatedSet hn
  rw [rootLE_iff_sub_mem_posRootCone, sub_sub_cancel] at h
  have hneg := neg_root_mem_posRootCone_iff.mpr ((mem_negRoots P b i).mp hi)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn0
  rw [zero_add, add_smul, one_smul, add_comm] at h
  refine P.ne_zero i ((isPointed_posRootCone P b).eq_zero_of_mem_of_neg_mem ?_ hneg)
  simpa using add_mem h (nsmul_mem hneg m)

section Reduced

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

omit [CharZero R] in
/-- **The string length in terms of dominant representatives**: for a member `x` of the
saturated set of `μ`, the string length is the largest `n` for which the dominant weight in the Weyl
orbit of `x - n α_i` lies below `μ`. -/
theorem dominantRepresentative_sub_nsmul_root_rootLE_iff [LinearOrder R] [IsOrderedRing R]
    (hx : x ∈ P.saturatedSet b μ) {n : ℕ} :
    P.rootLE b (P.dominantRepresentative b (x - n • P.root i)) μ ↔
      n ≤ P.saturatedStringLength b μ x i := by
  rw [← sub_nsmul_root_mem_saturatedSet_iff hx,
    mem_saturatedSet_iff_dominantRepresentative_rootLE]
  intro j _
  obtain ⟨z, hz⟩ := exists_intCast_eq_coroot'_of_mem_saturatedSet hx j
  refine ⟨z - n * P.pairingIn ℤ i j, ?_⟩
  rw [map_sub, map_nsmul, hz, root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ]
  simp

/-- **The string of a positive root `α` has length `⟨μ, α^∨⟩` at a dominant integral `μ`.** -/
theorem saturatedStringLength_self_of_mem_posRoots
    (hμ : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i μ = n) (hi : i ∈ posRoots P b) {n : ℕ}
    (hn : P.coroot' i μ = n) : P.saturatedStringLength b μ μ i = n := by
  have h := saturatedStringLength_eq_add_reflectionPerm_self (self_mem_saturatedSet hμ)
    (i := i) (m := n) (by simpa using hn)
  have hneg : P.reflectionPerm i i ∈ negRoots P b := by
    rwa [← reflectionPerm_self_mem_posRoots_iff_mem_negRoots, reflectionPerm_reflectionPerm_self]
  rw [saturatedStringLength_self_of_mem_negRoots hneg] at h
  omega

end Reduced

/-! ### Rank one -/

/-- **The saturated set in rank one.** If `α_i` is the only simple root, then `l α_i` lies in the
saturated set of `m α_i` exactly when `|l| ≤ m`. -/
theorem zsmul_root_mem_saturatedSet_iff (hb : b.support = {i}) {l m : ℤ} :
    l • P.root i ∈ P.saturatedSet b (m • P.root i) ↔ |l| ≤ m := by
  have hsum (c : ℤ) : c • P.root i = ∑ j : b.support, c • P.root j := by
    rw [Finset.sum_coe_sort b.support fun j ↦ c • P.root j, hb, Finset.sum_singleton]
  have hle (c : ℤ) : P.rootLE b (c • P.root i) (m • P.root i) ↔ c ≤ m := by
    rw [hsum, hsum, rootLE_sum_int_iff]
    simp [hb]
  rw [abs_le']
  refine ⟨fun h ↦ ⟨(hle l).mp (rootLE_of_mem_saturatedSet h), (hle (-l)).mp ?_⟩,
    fun h ↦ mem_saturatedSet_iff.mpr fun w ↦ ?_⟩
  · simpa using rootLE_of_mem_saturatedSet (reflection_mem_saturatedSet_iff (i := i).mpr h)
  · -- An element of the Weyl group sends `α_i` to `α_i` or to `-α_i`.
    rw [smul_comm, P.weylGroup_apply_root]
    obtain hw | hw := Base.eq_or_eq_reflectionPerm_of_support_eq_singleton hb
      (P.weylGroupToPerm w i)
    · rw [hw]
      exact (hle l).mpr h.1
    · rw [hw, P.root_reflectionPerm_self, smul_neg, ← neg_smul]
      exact (hle (-l)).mpr h.2

/-- **String lengths in rank one.** If `α_i` is the only simple root and `0 ≤ m`, then the string of
`α_i` through `l α_i` has length `m + l` in the saturated set of `m α_i`, or `0` if `m + l` is
negative. -/
theorem saturatedStringLength_zsmul_root (hb : b.support = {i}) (l : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    P.saturatedStringLength b (m • P.root i) (l • P.root i) i = (m + l).toNat := by
  have hstep (n : ℕ) : l • P.root i - n • P.root i ∈ P.saturatedSet b (m • P.root i) ↔
      |l - n| ≤ m := by
    rw [← zsmul_root_mem_saturatedSet_iff hb, sub_smul, natCast_zsmul]
  obtain h | h := le_or_gt 0 (m + l)
  · refine saturatedStringLength_eq_of_mem_of_notMem ?_ ?_ <;> rw [hstep, abs_le] <;> omega
  · by_contra h0
    have := (hstep _).mp (sub_saturatedStringLength_nsmul_root_mem_saturatedSet (by omega))
    rw [abs_le] at this
    omega

/-- **String lengths of the negative root in rank one.** If `α_i` is the only simple root and
`0 ≤ m`, then the string of `-α_i` through `l α_i` has length `m - l` in the saturated set of
`m α_i`, or `0` if `m - l` is negative. -/
theorem saturatedStringLength_zsmul_root_reflectionPerm_self (hb : b.support = {i}) (l : ℤ) {m : ℤ}
    (hm : 0 ≤ m) :
    P.saturatedStringLength b (m • P.root i) (l • P.root i) (P.reflectionPerm i i) =
      (m - l).toNat := by
  -- The reflection in `α_i` exchanges `α_i` and `-α_i`.
  have h := saturatedStringLength_weylGroup_smul (P := P) (b := b) (μ := m • P.root i)
    (x := (-l) • P.root i) (i := i) (weylGroup.ofIdx P i)
  rw [saturatedStringLength_zsmul_root hb _ hm, ← sub_eq_add_neg] at h
  rw [← h]
  simp

end RootPairing

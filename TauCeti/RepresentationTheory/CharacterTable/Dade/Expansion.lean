/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dade.Isometry
public import TauCeti.RepresentationTheory.CharacterTable.Dade.Subsets
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import Mathlib.Algebra.Group.Pointwise.Set.Card
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.GroupTheory.SemidirectProduct.CyclicCoset
import TauCeti.RepresentationTheory.Induction.VirtualCharacter

/-!
# The Dade map as a signed sum of inductions, and its integrality

Let `(L, A, H)` be Dade data in a finite group `G` (`TauCeti.DadeDatum`). For a nonempty subset
`B` of `A` let `M(B) = H(B) ⋊ N_L(B)` (`TauCeti.dadeSubgroup`), and for a class function `f` of `L`
let `f_B` be its pullback to `M(B)` along the projection `M(B) → N_L(B) ≤ L`
(`TauCeti.DadeDatum.dadeProjection`). This file proves that the Dade map of `f ∈ CF(L, A)` is
`∑ (-1) ^ (|B| + 1) Ind_{M(B)}^G f_B`, the sum over representatives `B` of the `L`-classes of
nonempty subsets of `A` (Peterfalvi (2.10)). Pullback and induction preserve virtual characters, so
the Dade map carries virtual characters of `L` to virtual characters of `G` (Peterfalvi (2.6)(b)).
With the isometry already known, this completes the existence of the Dade isometry.

Summed over all nonempty `B ⊆ A`, with the weights `|N_L(B)|` that count the conjugates of `B`, the
terms attached to a base point `a` are averages of a class function over the cosets `a H(B)`, for
the `B` normalized by `a`. The element `a` has order prime to `|H(B)|` and its centralizer in `H(B)`
is `H(B ∪ {a})`, so the average over `a H(B)` is the average over `a H(B ∪ {a})`
(`Subgroup.natCard_nsmul_sum_mul_eq_of_coprime`). Adding or removing `a` therefore pairs off all
terms with opposite signs, except the one at `B = {a}`, whose partner is the excluded empty set.
That term is the average over `a (H a)`, which is the contribution of `a` to the Dade map.

## Main results

* `TauCeti.DadeDatum.dadeMap_eq_sum`: the expansion as a sum over representatives of the
  `L`-classes of nonempty subsets of `A` (Peterfalvi (2.10)).
* `TauCeti.DadeDatum.exists_representatives`: such representatives exist.
* `TauCeti.DadeDatum.dadeMap_mem_virtualCharacters`: the Dade map carries virtual characters of `L`
  to virtual characters of `G` (Peterfalvi (2.6)(b)).
* `TauCeti.DadeDatum.isDadeExtension_dadeMap`,
  `TauCeti.DadeDatum.isDadeExtension_iff_eq_dadeMap`: the Dade map is the Dade isometry, and the
  only one.

## References

* T. Peterfalvi, *Character Theory for the Odd Order Theorem*, LMS Lecture Note Series 272,
  Cambridge University Press (2000), Part I, §2.
* E. C. Dade, *Lifting group characters*, Ann. of Math. 79 (1964), 590–596.
-/

public section

namespace TauCeti

open scoped Pointwise
open _root_.Subgroup

variable {G : Type*} [Group G] [Fintype G] {k : Type*} [Field k]
  {L : Subgroup G} {A B : Set G} {H : G → Subgroup G}

/-! ### Averages over cosets -/

open Classical in
/-- The number of elements conjugating `x` to `y`. -/
private noncomputable def conjCount (k : Type*) [Field k] (x y : G) : k :=
  ∑ g : G, if g⁻¹ * x * g = y then 1 else 0

private theorem conjCount_conj (x y c : G) :
    conjCount k x (c * y * c⁻¹) = conjCount k x y := by
  classical
  rw [conjCount, conjCount, ← Equiv.sum_comp (Equiv.mulRight c⁻¹)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : (g * c⁻¹)⁻¹ * x * (g * c⁻¹) = c * (g⁻¹ * x * g) * c⁻¹ := by group
  simp only [Equiv.coe_mulRight, h, mul_left_inj, mul_right_inj]

private theorem conjCount_conj_left (x y c : G) :
    conjCount k (c * x * c⁻¹) y = conjCount k x y := by
  classical
  rw [conjCount, conjCount, ← Equiv.sum_comp (Equiv.mulLeft c)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : (c * g)⁻¹ * (c * x * c⁻¹) * (c * g) = g⁻¹ * x * g := by group
  simp only [Equiv.coe_mulLeft, h]

open Classical in
/-- The average over the coset `a N` of the function counting the elements conjugating `x` to a
given point. -/
private noncomputable def cosetAvg (k : Type*) [Field k] (x : G) (N : Subgroup G) (a : G) : k :=
  (Nat.card N : k)⁻¹ * ∑ n : N, conjCount k x (a * n)

private theorem cosetAvg_conj (x : G) (N : Subgroup G) (a c : G) :
    cosetAvg k x (MulAut.conj c • N) (c * a * c⁻¹) = cosetAvg k x N a := by
  classical
  let e := (equivSMul (MulAut.conj c) N).toEquiv
  rw [cosetAvg, cosetAvg, ← Nat.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← conjCount_conj x (a * n) c]
  congr 1
  simp [e, mul_assoc]

private theorem cosetAvg_conj_left (x c : G) (N : Subgroup G) (a : G) :
    cosetAvg k (c * x * c⁻¹) N a = cosetAvg k x N a := by
  simp only [cosetAvg, conjCount_conj_left]

/-- Adding `a` to a nonempty `B` normalized by `a` does not change the average over `a H(B)`. -/
private theorem DadeDatum.cosetAvg_insert [CharZero k] (hD : DadeDatum L A H) (hB : B ⊆ A)
    (hne : B.Nonempty) {a : G} (ha : a ∈ A) (haB : a ∈ normalizer B) (x : G) :
    cosetAvg k x (dadeKernel H (insert a B)) a = cosetAvg k x (dadeKernel H B) a := by
  classical
  have haL := hD.mem_inf_centralizer ha
  have h := natCard_nsmul_sum_mul_eq_of_coprime (dadeKernel H B) (F := conjCount k x)
    (hD.inf_normalizer_le_normalizer_dadeKernel hB (mem_inf.2 ⟨(mem_inf.1 haL).1, haB⟩))
    ((hD.coprime_natCard_dadeKernel hB hne ha).coprime_dvd_right
      (orderOf_dvd_natCard _ haL)) fun z _ y => conjCount_conj x y z
  rw [← hD.dadeKernel_inf_centralizer hB hne ha, cosetAvg, cosetAvg]
  have h₁ : (Nat.card (dadeKernel H B) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h₂ : (Nat.card (dadeKernel H B ⊓ centralizer {a} : Subgroup G) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  field_simp
  linear_combination -h

open Classical in
/-- **The cancellation.** In the signed sum of the averages over `a H(B)`, over the nonempty
`B ⊆ A` normalized by `a ∈ A`, only `B = {a}` survives. -/
private theorem DadeDatum.sum_cosetAvg [CharZero k] (hD : DadeDatum L A H) {a : G} (ha : a ∈ A)
    (x : G) :
    ∑ B : Set G with (B.Nonempty ∧ B ⊆ A) ∧ a ∈ normalizer B,
      (-1) ^ (B.ncard + 1) * cosetAvg k x (dadeKernel H B) a = cosetAvg k x (H a) a := by
  have hnorm {B : Set G} : a ∈ normalizer B ↔ ∀ b, b ∈ B ↔ a * b * a⁻¹ ∈ B :=
    mem_set_normalizer_iff
  have haa (b : G) : a * b * a⁻¹ = a ↔ b = a := by
    rw [mul_inv_eq_iff_eq_mul, mul_right_inj]
  have hins {B : Set G} (hB : a ∈ normalizer B) : a ∈ normalizer (insert a B) :=
    hnorm.2 fun b => by rw [Set.mem_insert_iff, Set.mem_insert_iff, haa, hnorm.1 hB b]
  have hdel {B : Set G} (hB : a ∈ normalizer B) : a ∈ normalizer (B \ {a}) :=
    hnorm.2 fun b => by
      rw [Set.mem_sdiff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_singleton_iff, haa,
        hnorm.1 hB b]
  have hterm {B : Set G} (hne : B.Nonempty) (hB : B ⊆ A) (haB : a ∈ normalizer B) (hnot : a ∉ B) :
      (-1) ^ (B.ncard + 1) * cosetAvg k x (dadeKernel H B) a +
        (-1) ^ ((insert a B).ncard + 1) * cosetAvg k x (dadeKernel H (insert a B)) a = 0 := by
    rw [hD.cosetAvg_insert hB hne ha haB, Set.ncard_insert_of_notMem hnot]
    ring
  have hnonempty {B : Set G} (h : a ∈ B) (hBa : B ≠ {a}) : (B \ {a}).Nonempty :=
    Set.sdiff_nonempty.2 fun hs => hBa (Set.Subset.antisymm hs (Set.singleton_subset_iff.2 h))
  rw [← Finset.add_sum_erase _ _ (a := ({a} : Set G)) (by
    simp [ha, hnorm, haa])]
  simp only [Set.ncard_singleton, dadeKernel_singleton]
  rw [Finset.sum_involution (fun B _ => if a ∈ B then B \ {a} else insert a B), add_zero]
  · norm_num
  · intro B hB
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    obtain ⟨hBa, ⟨hne, hBA⟩, haB⟩ := hB
    split_ifs with h
    · have := hterm (hnonempty h hBa) (Set.sdiff_subset.trans hBA) (hdel haB) (by simp)
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h, add_comm] at this
    · exact hterm hne hBA haB h
  · intro B _ _ h
    split_ifs at h with h'
    · exact (h ▸ h').2 rfl
    · exact h' (h ▸ Set.mem_insert a B)
  · intro B hB
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    obtain ⟨hBa, ⟨hne, hBA⟩, haB⟩ := hB
    split_ifs with h
    · refine ⟨fun h' => ?_, ⟨hnonempty h hBa, Set.sdiff_subset.trans hBA⟩, hdel haB⟩
      exact (h'.ge (Set.mem_singleton a)).2 rfl
    · refine ⟨fun h' => ?_, ⟨Set.insert_nonempty _ _, Set.insert_subset ha hBA⟩, hins haB⟩
      obtain ⟨b, hb⟩ := hne
      have hba : b = a := h'.le (Set.mem_insert_of_mem a hb)
      exact h (hba ▸ hb)
  · intro B _
    by_cases h : a ∈ B <;> simp [h]

/-! ### The induced class functions -/

open Classical in
/-- `|N_L(B)|` times the value at `x` of the class function induced from the pullback of `f` to
`M(B)`, written as a sum over base points. -/
private noncomputable def localValue (H : G → Subgroup G) (f : ClassFunction k L) (x : G)
    (B : Set G) : k :=
  ∑ l : L, if (l : G) ∈ normalizer B then f.val l * cosetAvg k x (dadeKernel H B) l else 0

open Classical in
/-- The value of the pullback of `f` to `M(B)`, extended by zero, as a sum over the factorizations
`l * n` with `l ∈ N_L(B)` and `n ∈ H(B)`. -/
private theorem DadeDatum.dite_comap_dadeProjection (hD : DadeDatum L A H) (hB : B ⊆ A)
    (hne : B.Nonempty) (f : ClassFunction k L) (z : G) :
    (if h : z ∈ dadeSubgroup L H B then
      (ClassFunction.comap (hD.dadeProjection hB hne) f).val ⟨z, h⟩ else 0) =
    ∑ l : L, if (l : G) ∈ normalizer B then
      ∑ n : dadeKernel H B, (if z = l * n then f.val l else 0) else 0 := by
  have hmem {l : L} (hl : (l : G) ∈ normalizer B) (n : dadeKernel H B) :
      (l : G) * n ∈ dadeSubgroup L H B :=
    have h := hD.isLocalComplement_dadeSubgroup hB hne
    mul_mem (h.right_le (mem_inf.2 ⟨l.property, hl⟩)) (h.left_le n.property)
  split_ifs with h
  · have hl := hD.dadeProjection_mem_normalizer hB hne ⟨z, h⟩
    have hn := (hD.dadeProjection_eq_iff hB hne hl).1 rfl
    rw [Finset.sum_eq_single_of_mem (hD.dadeProjection hB hne ⟨z, h⟩) (Finset.mem_univ _),
      ite_eq_left hl, Finset.sum_eq_single_of_mem ⟨_, hn⟩ (Finset.mem_univ _)]
    · simp
    · intro n _ hn'
      refine ite_eq_right fun hz => hn' (Subtype.ext ?_)
      exact eq_inv_mul_of_mul_eq hz.symm
    · intro l _ hl'
      refine ite_eq_right_iff.2 fun hlB => Finset.sum_eq_zero fun n _ => ite_eq_right fun hz =>
        hl' ?_
      refine ((hD.dadeProjection_eq_iff hB hne hlB).2 ?_).symm
      simp [hz]
  · refine (Finset.sum_eq_zero fun l _ => ite_eq_right_iff.2 fun hl => ?_).symm
    exact Finset.sum_eq_zero fun n _ => ite_eq_right fun hz =>
      h (by rw [hz]; exact hmem hl n)

private theorem DadeDatum.natCard_mul_indClassFun [CharZero k] (hD : DadeDatum L A H)
    (hB : B ⊆ A) (hne : B.Nonempty) (f : ClassFunction k L) (x : G) :
    (Nat.card (L ⊓ normalizer B : Subgroup G) : k) *
      (dadeSubgroup L H B).indClassFun
        (ClassFunction.comap (hD.dadeProjection hB hne) f).val x = localValue H f x B := by
  classical
  have hcard : (Nat.card (dadeKernel H B) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h := natCard_nsmul_indClassFun (dadeSubgroup L H B)
    (ClassFunction.mem_iff.1 (ClassFunction.comap (hD.dadeProjection hB hne) f).property) x
  simp_rw [hD.dite_comap_dadeProjection hB hne] at h
  have hswap : ∑ g : G, ∑ l : L, (if (l : G) ∈ normalizer B then
      ∑ n : dadeKernel H B, (if g⁻¹ * x * g = l * n then f.val l else 0) else 0) =
      Nat.card (dadeKernel H B) * localValue H f x B := by
    rw [Finset.sum_comm, localValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rw [Finset.sum_comm, cosetAvg, mul_left_comm, mul_inv_cancel_left₀ hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [conjCount, Finset.mul_sum]
      simp
    · simp
  rw [hswap, hD.natCard_dadeSubgroup hB hne, nsmul_eq_mul, Nat.cast_mul, mul_assoc] at h
  exact mul_left_cancel₀ hcard h

open Classical in
/-- An element `g` conjugates `b * v` into the coset `l (H l)` exactly when it conjugates `b` to
`l`. -/
private theorem DadeDatum.sum_conjCount_mul (hD : DadeDatum L A H) {b v : G} (hb : b ∈ A)
    (hv : v ∈ H b) {l : L} (hl : (l : G) ∈ A) :
    ∑ n : H l, conjCount k (b * v) (l * n) = ∑ g : G, if g * b * g⁻¹ = l then 1 else 0 := by
  simp only [conjCount]
  rw [Finset.sum_comm, ← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  have hg (n : H l) : g * (b * v) * g⁻¹ = l * n ↔ g * b * g⁻¹ = l ∧ g * v * g⁻¹ = n :=
    hD.conj_mul_eq_mul_iff hb hl hv n.property g
  simp only [hg]
  split_ifs with hgl
  · have hmem : g * v * g⁻¹ ∈ H l := hgl ▸ hD.conj_mem_of_conj_mem hb (hgl ▸ hl) hv
    rw [Finset.sum_eq_single_of_mem ⟨_, hmem⟩ (Finset.mem_univ _) fun n _ hn => ite_eq_right
      fun h => hn (Subtype.ext h.2.symm)]
    simp [hgl]
  · simp [hgl]

open Classical in
/-- The term at `l` of the surviving sum, at the point `b * v` of the Dade support. -/
private theorem DadeDatum.mul_cosetAvg (hD : DadeDatum L A H) (f : supportedClassFunctions k L A)
    {b v : G} (hb : b ∈ A) (hv : v ∈ H b) {l : L} (hl : (l : G) ∈ A) :
    f.val.val l * cosetAvg k (b * v) (H l) l = ∑ g : G, if g * b * g⁻¹ = l then
      (dadeMap k L A H f).val (b * v) * (Nat.card (H b) : k)⁻¹ else 0 := by
  rw [cosetAvg, hD.sum_conjCount_mul hb hv hl, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with hgl
  · rw [mul_one, hD.dadeMap_apply_of_isConj f hl
      (hgl ▸ hD.conj_mem_of_conj_mem hb (hgl ▸ hl) hv : g * v * g⁻¹ ∈ H l)
      (isConj_iff.2 ⟨g⁻¹, by rw [← hgl]; group⟩), ← hgl, hD.conj_eq_of_conj_mem hb (hgl ▸ hl),
      ← Nat.card_congr (equivSMul (MulAut.conj g) (H b)).toEquiv]
  · exact mul_zero _

open Classical in
/-- The surviving terms add up to the Dade map. -/
private theorem DadeDatum.sum_mul_cosetAvg [CharZero k] (hD : DadeDatum L A H)
    (f : supportedClassFunctions k L A) (x : G) :
    ∑ l : L, (if (l : G) ∈ A then f.val.val l * cosetAvg k x (H l) l else 0) =
      Nat.card L * (dadeMap k L A H f).val x := by
  by_cases hx : x ∈ dadeSupport A H
  swap
  · rw [dadeMap_apply_of_notMem f hx, mul_zero]
    refine Finset.sum_eq_zero fun l _ => ite_eq_right_iff.2 fun hl => ?_
    rw [cosetAvg, Finset.sum_eq_zero, mul_zero, mul_zero]
    refine fun n _ => Finset.sum_eq_zero fun g _ => ite_eq_right fun hg => hx ?_
    exact mem_dadeSupport_iff.2 ⟨l, hl, n, n.property, isConj_iff.2 ⟨g, by rw [← hg]; group⟩⟩
  obtain ⟨b, hb, v, hv, hx⟩ := mem_dadeSupport_iff.1 hx
  obtain ⟨c, rfl⟩ := isConj_iff.1 hx
  have hHb : (Nat.card (H b) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  simp only [ClassFunction.apply_conj, cosetAvg_conj_left]
  -- Each `g` with `g * b * g⁻¹ ∈ A` contributes once, at `l = g * b * g⁻¹`.
  have hbase (g : G) (D : k) : ∑ l : L, (if (l : G) ∈ A then
      (if g * b * g⁻¹ = l then D else 0) else 0) = if g * b * g⁻¹ ∈ A then D else 0 := by
    simp_rw [← ite_and]
    split_ifs with hg
    · rw [Finset.sum_eq_single_of_mem (⟨_, (hD.subset hg).1⟩ : L) (Finset.mem_univ _)]
      · exact ite_eq_left ⟨hg, rfl⟩
      · exact fun l _ hl => ite_eq_right fun h => hl (Subtype.ext h.2.symm)
    · exact Finset.sum_eq_zero fun l _ => ite_eq_right fun h => hg (by rw [h.2]; exact h.1)
  have hterm (l : L) : (if (l : G) ∈ A then f.val.val l * cosetAvg k (b * v) (H l) l else 0) =
      ∑ g : G, if (l : G) ∈ A then (if g * b * g⁻¹ = l then
        (dadeMap k L A H f).val (b * v) * (Nat.card (H b) : k)⁻¹ else 0) else 0 := by
    split_ifs with hl
    · exact hD.mul_cosetAvg f hb hv hl
    · simp
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ => hbase g _, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    hD.natCard_conj_mem hb, Nat.cast_mul]
  field_simp

/-! ### The expansion -/

open Classical in
/-- The weighted expansion, in terms of sums over base points. -/
private theorem DadeDatum.sum_localValue [CharZero k] (hD : DadeDatum L A H)
    (f : supportedClassFunctions k L A) (x : G) :
    ∑ B : Set G with B.Nonempty ∧ B ⊆ A, (-1) ^ (B.ncard + 1) * localValue H f.val x B =
      Nat.card L * (dadeMap k L A H f).val x := by
  rw [← hD.sum_mul_cosetAvg f x]
  simp_rw [localValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [← hD.sum_cosetAvg hl x, Finset.mul_sum,
      ← Finset.filter_filter (fun B : Set G => B.Nonempty ∧ B ⊆ A)
        (fun B => (l : G) ∈ normalizer B),
      Finset.sum_filter (fun B : Set G => (l : G) ∈ normalizer B)]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> ring
  · refine Finset.sum_eq_zero fun B _ => ?_
    simp [mem_supportedClassFunctions.1 f.property l hl]

private theorem DadeDatum.localValue_conj_smul (hD : DadeDatum L A H) (hB : B ⊆ A)
    (f : ClassFunction k L) (x : G) (l : L) :
    localValue H f x (MulAut.conj (l : G) • B) = localValue H f x B := by
  classical
  rw [localValue, localValue, ← Equiv.sum_comp (MulAut.conj l).toEquiv]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmem : (l : G) * m * (l : G)⁻¹ ∈ normalizer (MulAut.conj (l : G) • B) ↔
      (m : G) ∈ normalizer B := by
    -- The pointwise action of `MulAut G` on sets is by images.
    have hnorm {g : G} {S : Set G} : g ∈ normalizer S ↔ MulAut.conj g • S = S :=
      mem_normalizer_iff_conj_image_eq
    rw [hnorm, hnorm, smul_smul, ← map_mul,
      inv_mul_cancel_right, map_mul, mul_smul, smul_left_cancel_iff]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, coe_mul, coe_inv, hmem,
    hD.dadeKernel_conj_smul hB l.property, cosetAvg_conj]
  rw [show f.val (l * m * l⁻¹) = f.val m from ClassFunction.apply_conj ..]

/-- The conjugation action of `L` on the subsets of `G`. It is not an instance, since `L` also acts
on them by left multiplication. -/
private abbrev conjSetAction (L : Subgroup G) : MulAction L (Set G) :=
  MulAction.compHom (Set G) ((MulAut.conj (G := G)).comp L.subtype)

omit [Fintype G] in
/-- Two sets are in the same orbit of `conjSetAction L` when an element of `L` conjugates one to
the other. -/
private theorem orbitRel_conjSetAction_iff {B C : Set G} :
    letI := conjSetAction L
    MulAction.orbitRel L (Set G) B C ↔ ∃ l ∈ L, MulAut.conj l • C = B := by
  -- These shadow the pointwise action by left multiplication.
  let act := conjSetAction L
  let := act.toSMul
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.exists]
  simp only [MulAction.compHom_smul_def, MonoidHom.comp_apply, subtype_apply, exists_prop]

open Classical in
/-- Summing over the `L`-conjugates of `C` a function constant on them: there are `|L : N_L(C)|`
of them. This is `TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul` for the conjugation
action of `L` on sets. -/
private theorem natCard_mul_eq_sum_conj (C : Set G) {F : Set G → k}
    (hF : ∀ l : L, F (MulAut.conj (l : G) • C) = F C) :
    (Nat.card L : k) * F C = Nat.card (L ⊓ normalizer C : Subgroup G) *
      ∑ B : Set G with ∃ l ∈ L, MulAut.conj l • C = B, F B := by
  -- These shadow the pointwise action by left multiplication.
  let act := conjSetAction L
  let := act.toSMul
  have hstab : MulAction.stabilizer L C = (L ⊓ normalizer C).subgroupOf L := by
    ext l
    rw [MulAction.mem_stabilizer_iff, mem_subgroupOf, mem_inf, and_iff_right l.property]
    -- The action of `L` on sets is by images under conjugation.
    exact mem_normalizer_iff_conj_image_eq.symm
  have h := MulAction.sum_smul_eq_natCard_stabilizer_nsmul (G := L) F C
  rw [hstab, Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv, nsmul_eq_mul,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at h
  simp only [MulAction.compHom_smul_def, MonoidHom.comp_apply, subtype_apply, hF, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at h
  rw [h]
  congr 1
  refine Finset.sum_congr (Finset.ext fun B => ?_) fun _ _ => rfl
  rw [Set.Finite.mem_toFinset, ← MulAction.orbitRel_apply, orbitRel_conjSetAction_iff,
    Finset.mem_filter_univ]

/-- **The Dade map as a signed sum of inductions** (Peterfalvi (2.10)). Let `R` be a set of
representatives of the `L`-conjugacy classes of nonempty subsets of `A`. For `f ∈ CF(L, A)`, the
Dade map of `f` is the sum over `B ∈ R` of `(-1) ^ (|B| + 1)` times the class function induced from
the pullback of `f` to `M(B) = H(B) ⋊ N_L(B)`. -/
theorem DadeDatum.dadeMap_eq_sum {G : Type*} [Group G] [Finite G] {k : Type*} [Field k] [CharZero k]
    {L : Subgroup G} {A : Set G} {H : G → Subgroup G} (hD : DadeDatum L A H) {R : Finset (Set G)}
    (hRA : ∀ B ∈ R, B.Nonempty ∧ B ⊆ A)
    (hR : ∀ B ⊆ A, B.Nonempty → ∃! C, C ∈ R ∧ ∃ l ∈ L, MulAut.conj l • C = B)
    (f : supportedClassFunctions k L A) :
    dadeMap k L A H f =
      ∑ B : R, (-1 : ℤ) ^ (B.val.ncard + 1) •
        (dadeSubgroup L H B.val).indClassFunction
          (ClassFunction.comap (hD.dadeProjection (hRA B B.property).2 (hRA B B.property).1)
            f.val) := by
  classical
  have := Fintype.ofFinite G
  ext x
  have hL : (Nat.card L : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let F (B : Set G) : k := (-1) ^ (B.ncard + 1) * localValue H f.val x B
  -- The contribution of one representative is that of its whole conjugacy class.
  have hterm (C : R) : (Nat.card L : k) * ((-1 : ℤ) ^ (C.val.ncard + 1) •
      (dadeSubgroup L H C.val).indClassFunction (ClassFunction.comap
        (hD.dadeProjection (hRA C C.property).2 (hRA C C.property).1) f.val)).val x =
      ∑ B : Set G with ∃ l ∈ L, MulAut.conj l • C.val = B, F B := by
    obtain ⟨hne, hCA⟩ := hRA C C.property
    have hN : (Nat.card (L ⊓ normalizer C.val : Subgroup G) : k) ≠ 0 :=
      Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have h := natCard_mul_eq_sum_conj (L := L) C.val (F := F) fun l => by
      simp only [F, Set.ncard_smul_set, hD.localValue_conj_smul hCA]
    refine mul_left_cancel₀ hN (Eq.trans ?_ h)
    rw [AddSubgroupClass.coe_zsmul, Pi.smul_apply, indClassFunction_apply, zsmul_eq_mul]
    simp only [F, ← hD.natCard_mul_indClassFun hCA hne]
    push_cast
    ring
  refine mul_left_cancel₀ hL ?_
  rw [← hD.sum_localValue f x, Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_congr rfl fun C _ => hterm C]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs with hB
  · -- Exactly one representative is conjugate to `B`.
    obtain ⟨C, ⟨hCR, hC⟩, huniq⟩ := hR B hB.2 hB.1
    rw [Finset.sum_eq_single_of_mem (⟨C, hCR⟩ : R) (Finset.mem_univ _), ite_eq_left hC]
    exact fun C' _ hne => ite_eq_right fun h => hne (Subtype.ext (huniq C' ⟨C'.property, h⟩))
  · refine (Finset.sum_eq_zero fun C _ => ite_eq_right ?_).symm
    rintro ⟨l, hl, rfl⟩
    obtain ⟨hne, hCA⟩ := hRA C C.property
    exact hB ⟨hne.smul_set, hD.conj_smul_subset hCA hl⟩

omit [Fintype G] in
/-- The `L`-conjugacy classes of nonempty subsets of `A` have a set of representatives `R`, as
`TauCeti.DadeDatum.dadeMap_eq_sum` requires. -/
theorem DadeDatum.exists_representatives [Finite G] (hD : DadeDatum L A H) :
    ∃ R : Finset (Set G), (∀ B ∈ R, B.Nonempty ∧ B ⊆ A) ∧
      ∀ B ⊆ A, B.Nonempty → ∃! C, C ∈ R ∧ ∃ l ∈ L, MulAut.conj l • C = B := by
  classical
  let := conjSetAction L
  let s := MulAction.orbitRel L (Set G)
  have hs {B C : Set G} : s B C ↔ ∃ l ∈ L, MulAut.conj l • C = B := orbitRel_conjSetAction_iff
  let r (B : Set G) : Set G := (Quotient.mk s B).out
  have hr (B : Set G) : s (r B) B := Quotient.mk_out B
  refine ⟨(Set.toFinite (r '' {B | B.Nonempty ∧ B ⊆ A})).toFinset, ?_, fun B hB hne => ?_⟩
  · simp only [Set.Finite.mem_toFinset, Set.forall_mem_image]
    rintro B ⟨hne, hB⟩
    obtain ⟨l, hl, h⟩ := hs.1 (hr B)
    exact h ▸ ⟨hne.smul_set, hD.conj_smul_subset hB hl⟩
  · simp only [Set.Finite.mem_toFinset]
    refine ⟨r B, ⟨⟨B, ⟨hne, hB⟩, rfl⟩, hs.1 (s.symm (hr B))⟩, ?_⟩
    rintro _ ⟨⟨C, -, rfl⟩, h⟩
    have hBC : s C B := s.trans (s.symm (hr C)) (s.symm (hs.2 h))
    exact congrArg Quotient.out (Quotient.sound hBC)

/-! ### Integrality and the Dade isometry -/

/-- **The Dade map carries virtual characters to virtual characters** (Peterfalvi (2.6)(b)): if
`f ∈ CF(L, A)` is a virtual character of `L`, its Dade map is a virtual character of `G`. -/
theorem DadeDatum.dadeMap_mem_virtualCharacters {G : Type*} [Group G] [Finite G] {k : Type*}
    [Field k] [CharZero k] {L : Subgroup G} {A : Set G} {H : G → Subgroup G}
    (hD : DadeDatum L A H) {f : supportedClassFunctions k L A}
    (hf : f.val.val ∈ virtualCharacters k L) :
    (dadeMap k L A H f).val ∈ virtualCharacters k G := by
  obtain ⟨R, hRA, hR⟩ := hD.exists_representatives
  rw [hD.dadeMap_eq_sum hRA hR f, Submodule.coe_sum]
  refine sum_mem fun B _ => zsmul_mem ?_ _
  rw [funext (indClassFunction_apply (dadeSubgroup L H B.val) _)]
  exact indClassFun_mem_virtualCharacters _ (ClassFunction.comap_mem_virtualCharacters _ hf)

section Extension

variable {K : Type*} [RCLike K] [Fintype L]

/-- **The Dade isometry exists** (Peterfalvi, Definition (2.5) and (2.6)): under Dade data, the Dade
map preserves the normalized Hermitian pairing, takes the value `f a` at each `a * u` with `a ∈ A`
and `u ∈ H a`, and carries virtual characters of `L` to virtual characters of `G`. -/
theorem DadeDatum.isDadeExtension_dadeMap (hD : DadeDatum L A H) :
    IsDadeExtension L A H (dadeMap K L A H) :=
  hD.isDadeExtension_iff.2 ⟨rfl, fun _ => hD.dadeMap_mem_virtualCharacters⟩

/-- **Existence and uniqueness of the Dade isometry** (Peterfalvi (2.6)): under Dade data, the Dade
isometries are exactly the Dade map. -/
theorem DadeDatum.isDadeExtension_iff_eq_dadeMap (hD : DadeDatum L A H)
    {T : supportedClassFunctions K L A →ₗ[K] ClassFunction K G} :
    IsDadeExtension L A H T ↔ T = dadeMap K L A H :=
  ⟨fun hT => hT.eq_dadeMap hD, fun hT => hT ▸ hD.isDadeExtension_dadeMap⟩

end Extension

end TauCeti

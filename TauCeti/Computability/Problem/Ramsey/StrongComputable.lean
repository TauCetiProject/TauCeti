/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Ramsey.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Finite.List
import TauCeti.Computability.Problem.Ramsey.AvoidTree
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet

/-!
# Strong computable color-count separation for singleton Ramsey's theorem

This file proves that for all `1 ≤ j < k`, `RT¹_k ≰_sc RT¹_j` (and hence `RT¹_k ≰_sW RT¹_j`) via
the stronger separation theorem `exists_coloring_forall_exists_hom_not_turingReducible`: there is a
single `k`-coloring `C` of `ℕ` such that for *every* `j`-coloring `D` of `ℕ`, some infinite
`D`-homogeneous set computes no infinite `C`-homogeneous set.

The coloring `C` is constructed along a sequence of prefixes `diagStage` enumerating all query
tuples `(X, S, τ, Ψ, col)` with `X` an infinite member of a fixed countable Scott set `𝒮`, using
the block-avoidance trees of `TauCeti.Computability.Problem.Ramsey.AvoidTree`. Given any
`j`-coloring `D`, minimizing the number of colors from `Fin j` that remain infinite on members of
`𝒮` produces an infinite reservoir `X₀ ∈ 𝒮` whose color set `S` persists on every infinite
`𝒮`-subset. A forcing construction inside `𝒮` then builds infinite `D`-homogeneous sets
simultaneously for all `d ∈ S` while defeating every tuple `Ψ : Fin j → Code`.

## Main results

* `TauCeti.ReverseMathematics.exists_coloring_forall_exists_hom_not_turingReducible`: for
  `1 ≤ j < k`, some `k`-coloring `C` has the property that every `j`-coloring `D` admits an
  infinite homogeneous set computing no infinite `C`-homogeneous set.
* `TauCeti.ReverseMathematics.rt1_not_strongComputableReducible_of_lt`:
  `¬ (Problem.rt 1 k ≤_sc Problem.rt 1 j)` for `1 ≤ j < k`.
* `TauCeti.ReverseMathematics.rt1_not_strongWeihrauchReducible_of_lt`:
  `¬ (Problem.rt 1 k ≤_sW Problem.rt 1 j)` for `1 ≤ j < k`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Proposition 4.4.6.
* D. D. Dzhafarov, L. Patey, R. Solomon, and L. B. Westrick, *Ramsey's theorem for singletons
  and strong computable reducibility*, Proc. Amer. Math. Soc. 145 (2017), no. 3, 1343–1355.
-/

public section

namespace TauCeti.ReverseMathematics

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

private theorem getElem_of_isPrefix {α : Type*} {u v : List α} (h : u <+: v) {i : ℕ}
    (hi : i < u.length) : v[i]'(hi.trans_le h.length_le) = u[i]'hi := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem_append_left hi

private theorem setAnswers_spec (A : Set ℕ) :
    ∀ z y, Code.setAnswers A z = some y ↔ y ∈ A.oracle z := fun z y => by
  rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]

private theorem evaln_one_of_mem {A : Set ℕ} {c : Code} {X : Set ℕ} {n : ℕ}
    (hcomp : ComputesCharFun A.oracle c X) (hmem : n ∈ X) :
    ∃ fuel hd, Code.evaln (Code.setAnswers A) fuel c n = some hd ∧ hd.output = 1 := by
  have hval : 1 ∈ Code.eval A.oracle c n := by
    rw [computesCharFun_iff.1 hcomp, Set.oracle_apply, Part.mem_some_iff]
    simp [hmem]
  obtain ⟨fuel, hd, heval, hout⟩ := (Code.mem_eval_iff_exists_evaln (setAnswers_spec A)).1 hval
  exact ⟨fuel, hd, heval, hout⟩

private theorem mem_of_evaln_one {A : Set ℕ} {c : Code} {X : Set ℕ} {n fuel : ℕ} {hd : Code.Halt}
    (hcomp : ComputesCharFun A.oracle c X)
    (heval : Code.evaln (Code.setAnswers A) fuel c n = some hd) (hout : hd.output = 1) :
    n ∈ X := by
  have hval : 1 ∈ Code.eval A.oracle c n :=
    hout ▸ (Code.mem_eval_iff_exists_evaln (setAnswers_spec A)).2 ⟨fuel, hd, heval, rfl⟩
  rw [computesCharFun_iff.1 hcomp, Set.oracle_apply, Part.mem_some_iff] at hval
  by_contra hnot
  simp [hnot] at hval

/-! ### Diagonal coloring construction -/

private structure Query (j k : ℕ) (𝒮 : Set (Set ℕ)) where
  X : {X : Set ℕ // X ∈ 𝒮 ∧ X.Infinite}
  S : Finset (Fin j)
  τ : Fin j → List Bool
  Ψ : Fin j → Code
  col : Fin j → Fin k

private theorem countable_query {j k : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : 𝒮.Countable) :
    Countable (Query j k 𝒮) := by
  have : Countable {X : Set ℕ // X ∈ 𝒮 ∧ X.Infinite} :=
    Set.Countable.to_subtype (h𝒮.mono (fun _ h => h.1 : {X : Set ℕ | X ∈ 𝒮 ∧ X.Infinite} ⊆ 𝒮))
  let e : Query j k 𝒮 →
      {X : Set ℕ // X ∈ 𝒮 ∧ X.Infinite} × Finset (Fin j) × (Fin j → List Bool) ×
        (Fin j → Code) × (Fin j → Fin k) :=
    fun q => (q.X, q.S, q.τ, q.Ψ, q.col)
  have he : Function.Injective e := fun q₁ q₂ h => by
    cases q₁; cases q₂; simp only [e, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  exact Function.Injective.countable he

private theorem nonempty_query {j k : ℕ} (hk : 1 ≤ k) {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮) :
    Nonempty (Query j k 𝒮) :=
  ⟨⟨⟨Set.univ, h𝒮.toIsTuringIdeal.univ_mem, Set.infinite_univ⟩, ∅, fun _ => [], fun _ => .zero,
    fun _ => ⟨0, by omega⟩⟩⟩

private theorem exists_avoiding_color {j k : ℕ} (hjk : j < k) (col : Fin j → Fin k) :
    ∃ cstar : ℕ, cstar < k ∧ ∀ d : Fin j, cstar ≠ (col d).val := by
  have hcard : (Finset.univ.image fun d : Fin j => (col d).val).card < k :=
    (Finset.card_image_le.trans (Finset.card_le_univ _)).trans_lt (by simpa using hjk)
  by_contra hall
  push Not at hall
  have hsub : Finset.range k ⊆ Finset.univ.image fun d : Fin j => (col d).val := fun m hm => by
    obtain ⟨d, hd⟩ := hall m (Finset.mem_range.1 hm)
    exact Finset.mem_image.2 ⟨d, Finset.mem_univ d, hd.symm⟩
  exact hcard.not_ge (by simpa using Finset.card_le_card hsub)

private noncomputable def diagStage {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := diagStage hj hjk enum n
    let q := enum n
    let cstar := (exists_avoiding_color hjk q.col).choose
    let extLen :=
      open scoped Classical in
      if h : (avoidBlockTree j q.X.val q.S q.τ q.Ψ prev.length).Finite then
        max 1 ((exists_no_len_of_finite_avoidBlockTree hj h).choose - prev.length)
      else 1
    prev ++ List.replicate extLen cstar

private theorem diagStage_prefix_succ {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) (n : ℕ) :
    diagStage hj hjk enum n <+: diagStage hj hjk enum (n + 1) := by
  rw [diagStage]; exact List.prefix_append _ _

private theorem diagStage_prefix_of_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) {m n : ℕ} (hmn : m ≤ n) :
    diagStage hj hjk enum m <+: diagStage hj hjk enum n := by
  induction hmn with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (diagStage_prefix_succ hj hjk enum _)

private theorem le_length_diagStage {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) (n : ℕ) :
    n ≤ (diagStage hj hjk enum n).length := by
  classical
  induction n with
  | zero => simp [diagStage]
  | succ n ih =>
    rw [diagStage, List.length_append, List.length_replicate]
    by_cases h : (avoidBlockTree j (enum n).X.val (enum n).S (enum n).τ (enum n).Ψ
        (diagStage hj hjk enum n).length).Finite <;> simp [h] <;> omega

private theorem diagStage_getElem_lt {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) :
    ∀ n i (hi : i < (diagStage hj hjk enum n).length), (diagStage hj hjk enum n)[i]'hi < k
  | 0, _, hi => by simp [diagStage] at hi
  | n + 1, i, hi => by
    have hih := diagStage_getElem_lt hj hjk enum n
    by_cases h : i < (diagStage hj hjk enum n).length
    · rw [getElem_of_isPrefix (diagStage_prefix_succ hj hjk enum n) h]
      exact hih i h
    · simp only [diagStage, List.getElem_append_right (Nat.le_of_not_lt h), List.getElem_replicate]
      exact (exists_avoiding_color hjk (enum n).col).choose_spec.1

private noncomputable def diagColor {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) (x : ℕ) : ℕ :=
  (diagStage hj hjk enum (x + 1)).getD x 0

private theorem diagColor_eq_getElem {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) {n x : ℕ}
    (hx : x < (diagStage hj hjk enum n).length) :
    diagColor hj hjk enum x = (diagStage hj hjk enum n)[x]'hx := by
  have hx1 : x < (diagStage hj hjk enum (x + 1)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (le_length_diagStage hj hjk enum (x + 1))
  rw [diagColor, List.getD_eq_getElem _ _ hx1]
  rcases le_total (x + 1) n with h | h
  · exact (getElem_of_isPrefix (diagStage_prefix_of_le hj hjk enum h) hx1).symm
  · exact getElem_of_isPrefix (diagStage_prefix_of_le hj hjk enum h) hx

private theorem diagColor_lt {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) (x : ℕ) :
    diagColor hj hjk enum x < k := by
  have hx : x < (diagStage hj hjk enum (x + 1)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (le_length_diagStage hj hjk enum (x + 1))
  rw [diagColor_eq_getElem hj hjk enum hx]
  exact diagStage_getElem_lt hj hjk enum (x + 1) x hx

private theorem diagColor_ne_of_finite_avoid {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮) {n : ℕ}
    (hfin : (avoidBlockTree j (enum n).X.val (enum n).S (enum n).τ (enum n).Ψ
      (diagStage hj hjk enum n).length).Finite)
    {x : ℕ} (hMx : (diagStage hj hjk enum n).length ≤ x)
    (hxL : x < (exists_no_len_of_finite_avoidBlockTree hj hfin).choose)
    (d : Fin j) :
    diagColor hj hjk enum x ≠ ((enum n).col d).val := by
  classical
  have hlen : x < (diagStage hj hjk enum (n + 1)).length := by
    simp only [diagStage, List.length_append, List.length_replicate, hfin, ↓reduceDIte]
    omega
  rw [diagColor_eq_getElem hj hjk enum hlen]
  have hval : (diagStage hj hjk enum (n + 1))[x]'hlen =
      (exists_avoiding_color hjk (enum n).col).choose := by
    simp only [diagStage, List.getElem_append_right hMx, List.getElem_replicate]
  rw [hval]
  exact (exists_avoiding_color hjk (enum n).col).choose_spec.2 d

/-! ### Forcing inside the countable Scott set -/

private structure ForcingCond {j : ℕ} (𝒮 : Set (Set ℕ)) (X₀ : Set ℕ) (S : Finset (Fin j))
    (D : ℕ → Fin j) where
  X : Set ℕ
  X_sub : X ⊆ X₀
  X_mem : X ∈ 𝒮
  X_inf : X.Infinite
  τ : Fin j → List Bool
  one_mem : ∀ d ∈ S, ∀ y < (τ d).length, (τ d).getD y false = true → D y = d
  len_le : ∀ d ∈ S, ∀ y ∈ X, (τ d).length ≤ y

private def ForcingCond.Extends {j : ℕ} {𝒮 : Set (Set ℕ)} {X₀ : Set ℕ} {S : Finset (Fin j)}
    {D : ℕ → Fin j} (c₁ c₂ : ForcingCond 𝒮 X₀ S D) : Prop :=
  c₂.X ⊆ c₁.X ∧ (∀ d ∈ S, c₁.τ d <+: c₂.τ d) ∧
    ∀ d ∈ S, ∀ y < (c₂.τ d).length, (c₁.τ d).length ≤ y → (c₂.τ d).getD y false = true →
      y ∈ c₁.X ∧ D y = d

private theorem ForcingCond.Extends.refl {j : ℕ} {𝒮 : Set (Set ℕ)} {X₀ : Set ℕ}
    {S : Finset (Fin j)} {D : ℕ → Fin j} (c : ForcingCond 𝒮 X₀ S D) : c.Extends c :=
  ⟨Set.Subset.rfl, fun _ _ => List.prefix_rfl, fun _ _ _ hy1 hy2 => by omega⟩

private theorem ForcingCond.Extends.trans {j : ℕ} {𝒮 : Set (Set ℕ)} {X₀ : Set ℕ}
    {S : Finset (Fin j)} {D : ℕ → Fin j} {c₁ c₂ c₃ : ForcingCond 𝒮 X₀ S D}
    (h12 : c₁.Extends c₂) (h23 : c₂.Extends c₃) : c₁.Extends c₃ := by
  refine ⟨h23.1.trans h12.1, fun d hd => (h12.2.1 d hd).trans (h23.2.1 d hd),
    fun d hd y hy1 hy2 hy3 => ?_⟩
  by_cases hlt : y < (c₂.τ d).length
  · have hgd : (c₂.τ d).getD y false = true := by
      rw [List.getD_eq_getElem _ _ hlt, ← getElem_of_isPrefix (h23.2.1 d hd) hlt,
        ← List.getD_eq_getElem _ _ hy1]; exact hy3
    exact h12.2.2 d hd y hlt hy2 hgd
  · obtain ⟨hyX₂, hDy⟩ := h23.2.2 d hd y hy1 (Nat.le_of_not_lt hlt) hy3
    exact ⟨h12.1 hyX₂, hDy⟩

private noncomputable def forcingCond_shrink {j : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (cond : ForcingCond 𝒮 X₀ S D) (d : Fin j) (hdS : d ∈ S) (τ' : List Bool)
    (hpref : cond.τ d <+: τ')
    (hnew : ∀ y < τ'.length, (cond.τ d).length ≤ y → τ'.getD y false = true →
      y ∈ cond.X ∧ D y = d) :
    ForcingCond 𝒮 X₀ S D where
  X := cond.X \ Set.Iio τ'.length
  X_sub := Set.sdiff_subset.trans cond.X_sub
  X_mem := h𝒮.toIsTuringIdeal.diff_mem cond.X_mem
    (h𝒮.toIsTuringIdeal.mem_of_finite (Set.finite_lt_nat τ'.length))
  X_inf := cond.X_inf.sdiff (Set.finite_lt_nat τ'.length)
  τ := Function.update cond.τ d τ'
  one_mem d' hd' y hy htrue := by
    by_cases h : d' = d
    · subst h
      simp only [Function.update_self] at hy htrue
      by_cases hlt : y < (cond.τ d').length
      · have hgd : (cond.τ d').getD y false = true := by
          rw [List.getD_eq_getElem _ _ hlt, ← getElem_of_isPrefix hpref hlt,
            ← List.getD_eq_getElem _ _ hy]; exact htrue
        exact cond.one_mem d' hd' y hlt hgd
      · exact (hnew y hy (Nat.le_of_not_lt hlt) htrue).2
    · simp only [Function.update_of_ne h] at hy htrue
      exact cond.one_mem d' hd' y hy htrue
  len_le d' hd' y hy := by
    have hge : τ'.length ≤ y := Nat.le_of_not_lt hy.2
    by_cases h : d' = d
    · subst h; simpa using hge
    · simp only [Function.update_of_ne h]
      exact cond.len_le d' hd' y hy.1

private theorem forcingCond_shrink_extends {j : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (cond : ForcingCond 𝒮 X₀ S D) (d : Fin j) (hdS : d ∈ S) (τ' : List Bool)
    (hpref : cond.τ d <+: τ')
    (hnew : ∀ y < τ'.length, (cond.τ d).length ≤ y → τ'.getD y false = true →
      y ∈ cond.X ∧ D y = d) :
    cond.Extends (forcingCond_shrink h𝒮 cond d hdS τ' hpref hnew) :=
  ⟨Set.sdiff_subset,
    fun d' _ => by
      by_cases h : d' = d
      · subst h; simpa [forcingCond_shrink] using hpref
      · simp [forcingCond_shrink, h],
    fun d' _ y hy1 hy2 hy3 => by
      by_cases h : d' = d
      · subst h
        simp only [forcingCond_shrink, Function.update_self] at hy1 hy3
        exact hnew y hy1 hy2 hy3
      · simp only [forcingCond_shrink, Function.update_of_ne h] at hy1
        omega⟩

private theorem exists_extend_one {j : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (hmiracle : ∀ X ⊆ X₀, X ∈ 𝒮 → X.Infinite → ∀ d ∈ S, (X ∩ {y | D y = d}).Infinite)
    (cond : ForcingCond 𝒮 X₀ S D) (d : Fin j) (hdS : d ∈ S) (m : ℕ) :
    ∃ cond' : ForcingCond 𝒮 X₀ S D, cond.Extends cond' ∧
      ∃ y ≥ m, y < (cond'.τ d).length ∧ (cond'.τ d).getD y false = true := by
  have hinf := hmiracle cond.X cond.X_sub cond.X_mem cond.X_inf d hdS
  obtain ⟨y, ⟨hyX, hDy⟩, hym⟩ := (hinf.sdiff (Set.finite_lt_nat m)).nonempty
  have hy_ge : m ≤ y := Nat.le_of_not_lt hym
  have hlen_le : (cond.τ d).length ≤ y := cond.len_le d hdS y hyX
  let τ' := cond.τ d ++ List.replicate (y - (cond.τ d).length) false ++ [true]
  have hlen' : τ'.length = y + 1 := by simp [τ']; omega
  have hpref : cond.τ d <+: τ' := (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hget_y : τ'.getD y false = true := by
    have hlen_mid : (cond.τ d ++ List.replicate (y - (cond.τ d).length) false).length = y := by
      simp; omega
    have hlt_y :
        y < ((cond.τ d ++ List.replicate (y - (cond.τ d).length) false) ++ [true]).length :=
      by simp; omega
    rw [show τ' = (cond.τ d ++ List.replicate (y - (cond.τ d).length) false) ++ [true] from rfl,
      List.getD_eq_getElem _ _ hlt_y, List.getElem_append_right (by omega)]
    simp only [show y - (cond.τ d ++ List.replicate (y - (cond.τ d).length) false).length = 0 by
      omega, List.getElem_cons_zero]
  have hnew : ∀ z < τ'.length, (cond.τ d).length ≤ z → τ'.getD z false = true →
      z ∈ cond.X ∧ D z = d := fun z hz1 hz2 hz3 => by
    by_cases hzy : z = y
    · exact hzy ▸ ⟨hyX, hDy⟩
    · have hlt_mid : z < (cond.τ d ++ List.replicate (y - (cond.τ d).length) false).length := by
        simp; omega
      have hfalse : τ'.getD z false = false := by
        rw [List.getD_eq_getElem _ _ hz1]
        simp only [τ', List.getElem_append_left hlt_mid, List.getElem_append_right hz2,
          List.getElem_replicate]
      rw [hfalse] at hz3; cases hz3
  refine ⟨forcingCond_shrink h𝒮 cond d hdS τ' hpref hnew,
    forcingCond_shrink_extends h𝒮 cond d hdS τ' hpref hnew,
    y, hy_ge, by simp [forcingCond_shrink, hlen'], by simpa [forcingCond_shrink] using hget_y⟩

private theorem exists_extend_all {j : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (hmiracle : ∀ X ⊆ X₀, X ∈ 𝒮 → X.Infinite → ∀ d ∈ S, (X ∩ {y | D y = d}).Infinite)
    (cond : ForcingCond 𝒮 X₀ S D) (m : ℕ) :
    ∃ cond' : ForcingCond 𝒮 X₀ S D, cond.Extends cond' ∧
      ∀ d ∈ S, ∃ y ≥ m, y < (cond'.τ d).length ∧ (cond'.τ d).getD y false = true := by
  have hfold : ∀ s : Finset (Fin j), s ⊆ S →
      ∃ cond' : ForcingCond 𝒮 X₀ S D, cond.Extends cond' ∧
        ∀ d ∈ s, ∃ y ≥ m, y < (cond'.τ d).length ∧ (cond'.τ d).getD y false = true := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨cond, .refl _, by simp⟩
    | insert d s _ ih =>
      intro hsub
      obtain ⟨c₁, h1, hdone⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      obtain ⟨c₂, h2, y, hy, hyl, hyt⟩ :=
        exists_extend_one h𝒮 hmiracle c₁ d (hsub (Finset.mem_insert_self d s)) m
      refine ⟨c₂, h1.trans h2, fun d' hd' => ?_⟩
      rcases Finset.mem_insert.1 hd' with rfl | hd's
      · exact ⟨y, hy, hyl, hyt⟩
      · obtain ⟨y', hy', hyl', hyt'⟩ := hdone d' hd's
        have hp := h2.2.1 d' (hsub (Finset.mem_insert_of_mem hd's))
        exact ⟨y', hy', hyl'.trans_le hp.length_le, by
          rw [List.getD_eq_getElem _ _ (hyl'.trans_le hp.length_le), getElem_of_isPrefix hp hyl',
            ← List.getD_eq_getElem _ _ hyl']; exact hyt'⟩
  exact hfold S Finset.Subset.rfl

private def CanForceOne {j : ℕ} {𝒮 : Set (Set ℕ)} {X₀ : Set ℕ} {S : Finset (Fin j)}
    {D : ℕ → Fin j} (cond : ForcingCond 𝒮 X₀ S D) (d : Fin j) (ψ : Code) (P : ℕ → Prop) : Prop :=
  ∃ τ' : List Bool, cond.τ d <+: τ' ∧
    (∀ y < τ'.length, (cond.τ d).length ≤ y → τ'.getD y false = true → y ∈ cond.X ∧ D y = d) ∧
    ∃ fuel x, P x ∧ Code.AgreesAt (Code.bitAnswers τ') fuel ψ (fun _ => 1) x

private def DiagOutcome {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (cond' : ForcingCond 𝒮 X₀ S D) (Ψ : Fin j → Code) (d : Fin j) : Prop :=
  (∀ τ' : List Bool, cond'.τ d <+: τ' →
    (∀ y < τ'.length, (cond'.τ d).length ≤ y → τ'.getD y false = true →
      y ∈ cond'.X ∧ D y = d) →
    ∀ fuel x, ¬ Code.AgreesAt (Code.bitAnswers τ') fuel (Ψ d) (fun _ => 1) x) ∨
  (∃ M : ℕ, ∀ τ' : List Bool, cond'.τ d <+: τ' →
    (∀ y < τ'.length, (cond'.τ d).length ≤ y → τ'.getD y false = true →
      y ∈ cond'.X ∧ D y = d) →
    ∀ fuel x, M ≤ x → ¬ Code.AgreesAt (Code.bitAnswers τ') fuel (Ψ d) (fun _ => 1) x) ∨
  ∃ x₁ x₂ fuel₁ fuel₂,
    diagColor hj hjk enum x₁ ≠ diagColor hj hjk enum x₂ ∧
    Code.AgreesAt (Code.bitAnswers (cond'.τ d)) fuel₁ (Ψ d) (fun _ => 1) x₁ ∧
    Code.AgreesAt (Code.bitAnswers (cond'.τ d)) fuel₂ (Ψ d) (fun _ => 1) x₂

private theorem exists_force_all_one {j : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (cond : ForcingCond 𝒮 X₀ S D) (Ψ : Fin j → Code) :
    (∃ c₁ : ForcingCond 𝒮 X₀ S D, cond.Extends c₁ ∧
      ∃ d ∈ S, ∀ τ' : List Bool, c₁.τ d <+: τ' →
        (∀ y < τ'.length, (c₁.τ d).length ≤ y → τ'.getD y false = true → y ∈ c₁.X ∧ D y = d) →
        ∀ fuel x, ¬ Code.AgreesAt (Code.bitAnswers τ') fuel (Ψ d) (fun _ => 1) x) ∨
    (∃ c₁ : ForcingCond 𝒮 X₀ S D, cond.Extends c₁ ∧
      ∀ d ∈ S, ∃ fuel x, Code.AgreesAt (Code.bitAnswers (c₁.τ d)) fuel (Ψ d) (fun _ => 1) x) := by
  classical
  have hfold : ∀ s : Finset (Fin j), s ⊆ S →
      (∃ c₁ : ForcingCond 𝒮 X₀ S D, cond.Extends c₁ ∧
        ∃ d ∈ s, ∀ τ' : List Bool, c₁.τ d <+: τ' →
          (∀ y < τ'.length, (c₁.τ d).length ≤ y → τ'.getD y false = true → y ∈ c₁.X ∧ D y = d) →
          ∀ fuel x, ¬ Code.AgreesAt (Code.bitAnswers τ') fuel (Ψ d) (fun _ => 1) x) ∨
      (∃ c₁ : ForcingCond 𝒮 X₀ S D, cond.Extends c₁ ∧
        ∀ d ∈ s, ∃ fuel x, Code.AgreesAt (Code.bitAnswers (c₁.τ d)) fuel (Ψ d) (fun _ => 1) x) := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => Or.inr ⟨cond, .refl _, by simp⟩
    | insert d s _ ih =>
      intro hsub
      rcases ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) with
        ⟨c₁, h1, d₀, hd₀, hno⟩ | ⟨c₁, h1, hok⟩
      · exact Or.inl ⟨c₁, h1, d₀, Finset.mem_insert_of_mem hd₀, hno⟩
      · by_cases hcan : CanForceOne c₁ d (Ψ d) (fun _ => True)
        · obtain ⟨τ', hpref, hnew, fuel, x, -, hag⟩ := hcan
          have hdS : d ∈ S := hsub (Finset.mem_insert_self d s)
          let c₂ := forcingCond_shrink h𝒮 c₁ d hdS τ' hpref hnew
          have h12 := forcingCond_shrink_extends h𝒮 c₁ d hdS τ' hpref hnew
          refine Or.inr ⟨c₂, h1.trans h12, fun d' hd' => ?_⟩
          rcases Finset.mem_insert.1 hd' with rfl | hd's
          · exact ⟨fuel, x, by simpa [c₂, forcingCond_shrink] using hag⟩
          · obtain ⟨f', x', hag'⟩ := hok d' hd's
            exact ⟨f', x', Code.agreesAt_bitAnswers_of_prefix_of_le
              (h12.2.1 d' (hsub (Finset.mem_insert_of_mem hd's))) le_rfl hag'⟩
        · exact Or.inl ⟨c₁, h1, d, Finset.mem_insert_self d s, fun τ' hpref hnew fuel x hag =>
            hcan ⟨τ', hpref, hnew, fuel, x, trivial, hag⟩⟩
  exact hfold S Finset.Subset.rfl

private theorem isInfiniteBinaryTree_avoidBlockTree_of_not_disagree
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) {𝒮 : Set (Set ℕ)}
    (enum : ℕ → Query j k 𝒮) {n : ℕ}
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (hX₀S : ∀ y ∈ X₀, D y ∈ S)
    {c₁ : ForcingCond 𝒮 X₀ S D} {Ψ : Fin j → Code} {col : Fin j → Fin k}
    (hn : enum n = ⟨⟨c₁.X, c₁.X_mem, c₁.X_inf⟩, S, c₁.τ, Ψ, col⟩)
    (hdis : ¬ ∃ d ∈ S, CanForceOne c₁ d (Ψ d) (fun x => diagColor hj hjk enum x ≠ (col d).val)) :
    IsInfiniteBinaryTree
      (avoidBlockTree j c₁.X S c₁.τ Ψ (diagStage hj hjk enum n).length) := by
  let M := (diagStage hj hjk enum n).length
  refine isInfiniteTree_iff.2 ⟨isTree_avoidBlockTree hj _ _ _ _ _, ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hfin' : (avoidBlockTree j (enum n).X.val (enum n).S (enum n).τ (enum n).Ψ M).Finite :=
    by simpa [hn] using hfin
  let L := (exists_no_len_of_finite_avoidBlockTree hj hfin').choose
  have hnoL : ∀ w : List Bool, w.length = L * j →
      w ∉ avoidBlockTree j c₁.X S c₁.τ Ψ M := by
    have hsp := (exists_no_len_of_finite_avoidBlockTree hj hfin').choose_spec
    change ∀ w : List Bool, w.length = L * j →
      w ∉ avoidBlockTree j (enum n).X.val (enum n).S (enum n).τ (enum n).Ψ M at hsp
    simpa [hn] using hsp
  obtain ⟨d, hdS, τ', hpref, hnew, x, hxL, hMx, hag⟩ :=
    witness_of_no_len_avoidBlockTree hj c₁.X_inf (fun y hy => hX₀S y (c₁.X_sub hy)) hnoL
  have hne : diagColor hj hjk enum x ≠ (col d).val := by
    simpa [hn] using diagColor_ne_of_finite_avoid hj hjk enum hfin' hMx hxL d
  exact hdis ⟨d, hdS, τ', hpref, hnew, L, x, hne, hag⟩

private theorem exists_diag_step {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    (enum : ℕ → Query j k 𝒮) (henum : Function.Surjective enum)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {D : ℕ → Fin j}
    (hX₀S : ∀ y ∈ X₀, D y ∈ S)
    (cond : ForcingCond 𝒮 X₀ S D) (Ψ : Fin j → Code) :
    ∃ cond' : ForcingCond 𝒮 X₀ S D, cond.Extends cond' ∧
      ∃ d ∈ S, DiagOutcome hj hjk enum cond' Ψ d := by
  classical
  rcases exists_force_all_one h𝒮 cond Ψ with ⟨c₁, h1, d, hdS, hno⟩ | ⟨c₁, h1, hok⟩
  · exact ⟨c₁, h1, d, hdS, Or.inl hno⟩
  · let col : Fin j → Fin k := fun d =>
      if hd : d ∈ S then ⟨diagColor hj hjk enum (hok d hd).choose_spec.choose,
        diagColor_lt hj hjk enum _⟩
      else ⟨0, by omega⟩
    by_cases hdis :
        ∃ d ∈ S, CanForceOne c₁ d (Ψ d) (fun x => diagColor hj hjk enum x ≠ (col d).val)
    · obtain ⟨d, hdS, τ', hpref, hnew, fuel₂, x₂, hne, hag₂⟩ := hdis
      let c₂ := forcingCond_shrink h𝒮 c₁ d hdS τ' hpref hnew
      have h12 := forcingCond_shrink_extends h𝒮 c₁ d hdS τ' hpref hnew
      refine ⟨c₂, h1.trans h12, d, hdS, Or.inr (Or.inr
        ⟨(hok d hdS).choose_spec.choose, x₂, (hok d hdS).choose, fuel₂,
          by simpa [col, hdS, eq_comm] using hne,
          Code.agreesAt_bitAnswers_of_prefix_of_le (h12.2.1 d hdS) le_rfl
            (hok d hdS).choose_spec.choose_spec,
          by simpa [c₂, forcingCond_shrink] using hag₂⟩)⟩
    · obtain ⟨n, hn⟩ := henum ⟨⟨c₁.X, c₁.X_mem, c₁.X_inf⟩, S, c₁.τ, Ψ, col⟩
      have hinf := isInfiniteBinaryTree_avoidBlockTree_of_not_disagree hj hjk enum hX₀S hn hdis
      obtain ⟨r, hrS, X', hX'sub, hX'𝒮, hX'inf, havoid⟩ :=
        exists_partition_mem_scottSet_of_infinite_avoidBlockTree hj h𝒮 c₁.X_mem c₁.X_inf hinf
      let c₂ : ForcingCond 𝒮 X₀ S D :=
        ⟨X', hX'sub.trans c₁.X_sub, hX'𝒮, hX'inf, c₁.τ, c₁.one_mem,
          fun d hd y hy => c₁.len_le d hd y (hX'sub hy)⟩
      exact ⟨c₂, h1.trans ⟨hX'sub, fun _ _ => List.prefix_rfl,
        fun _ _ _ hy1 hy2 => by simp only [c₂] at hy1; omega⟩,
        r, hrS, Or.inr (Or.inl ⟨(diagStage hj hjk enum n).length, fun τ' hpref hnew fuel x hMx =>
          havoid τ' hpref (fun y hy1 hy2 hy3 => (hnew y hy1 hy2 hy3).1) fuel x hMx⟩)⟩

private theorem exists_minimal_reservoir {j : ℕ} {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    (D : ℕ → Fin j) :
    ∃ (X₀ : Set ℕ) (S : Finset (Fin j)),
      X₀ ∈ 𝒮 ∧ X₀.Infinite ∧ S.Nonempty ∧
      (∀ y ∈ X₀, D y ∈ S) ∧
      ∀ X ⊆ X₀, X ∈ 𝒮 → X.Infinite → ∀ d ∈ S, (X ∩ {y | D y = d}).Infinite := by
  classical
  let countInf : Set ℕ → ℕ :=
    fun X => (Finset.univ.filter fun d : Fin j => (X ∩ {y | D y = d}).Infinite).card
  have hex : ∃ m : ℕ, ∃ X ∈ 𝒮, X.Infinite ∧ countInf X = m :=
    ⟨countInf Set.univ, Set.univ, h𝒮.toIsTuringIdeal.univ_mem, Set.infinite_univ, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨X₁, hX₁𝒮, hX₁inf, hcard₁⟩ := Nat.find_spec hex
  let S : Finset (Fin j) := Finset.univ.filter fun d : Fin j => (X₁ ∩ {y | D y = d}).Infinite
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ d : Fin j, (X₁ ∩ {y | D y = d}).Finite := fun d => by
      by_contra h
      have : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ d, h⟩
      simp [hemp] at this
    exact hX₁inf ((Set.finite_iUnion hall).subset fun y hy => Set.mem_iUnion.2 ⟨D y, hy, rfl⟩)
  let bad : Set ℕ := ⋃ d ∈ Sᶜ, X₁ ∩ {y | D y = d}
  have hbad_fin : bad.Finite := Sᶜ.finite_toSet.biUnion fun d hd => by
    simpa [S, Set.not_infinite] using Finset.mem_compl.1 hd
  let X₀ : Set ℕ := X₁ \ bad
  refine ⟨X₀, S, h𝒮.toIsTuringIdeal.diff_mem hX₁𝒮 (h𝒮.toIsTuringIdeal.mem_of_finite hbad_fin),
    hX₁inf.sdiff hbad_fin, hS_ne,
    fun y hy => by
      by_contra hnot; exact hy.2 (Set.mem_biUnion (Finset.mem_compl.2 hnot) ⟨hy.1, rfl⟩),
    fun X hXsub hX𝒮 hXinf d hdS => ?_⟩
  by_contra hdnot
  have hsub : Finset.univ.filter (fun e : Fin j => (X ∩ {y | D y = e}).Infinite) ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ e,
      (Finset.mem_filter.1 he).2.mono
        (Set.inter_subset_inter_left _ (hXsub.trans Set.sdiff_subset))⟩, fun heq => ?_⟩
    have : d ∈ Finset.univ.filter (fun e : Fin j => (X ∩ {y | D y = e}).Infinite) := heq ▸ hdS
    exact hdnot (Finset.mem_filter.1 this).2
  have hlt : countInf X < m₀ := by
    change (Finset.univ.filter _).card < m₀
    rw [show m₀ = S.card from hcard₁.symm]
    exact Finset.card_lt_card hsub
  exact Nat.find_min hex hlt ⟨X, hX𝒮, hXinf, rfl⟩

private theorem new_bits_of_bitLimit {j : ℕ} {𝒮 : Set (Set ℕ)} {X₀ : Set ℕ} {S : Finset (Fin j)}
    {D : ℕ → Fin j} {conds : ℕ → ForcingCond 𝒮 X₀ S D}
    (hpref_le : ∀ {s t}, s ≤ t → (conds s).Extends (conds t))
    {d : Fin j} (hdS : d ∈ S) {s : ℕ} {δ : List Bool}
    (hδ : (TauCeti.bitLimit fun t => (conds t).τ d).ExtendsBits ((conds s).τ d ++ δ)) :
    ∀ y < ((conds s).τ d ++ δ).length, ((conds s).τ d).length ≤ y →
      ((conds s).τ d ++ δ).getD y false = true → y ∈ (conds s).X ∧ D y = d := by
  intro y hy1 hy2 hy3
  have hyH : y ∈ TauCeti.bitLimit fun t => (conds t).τ d :=
    hδ.mem_iff_getElem hy1 |>.2 (by rw [← List.getD_eq_getElem _ _ hy1]; exact hy3)
  obtain ⟨t, ht⟩ := TauCeti.mem_bitLimit.1 hyH
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 ht
  have hp := (hpref_le (le_max_left t s)).2.1 d hdS
  have hylt : y < ((conds (max t s)).τ d).length := hlt.trans_le hp.length_le
  have hgd : ((conds (max t s)).τ d).getD y false = true := by
    rw [List.getD_eq_getElem _ _ hylt, getElem_of_isPrefix hp hlt, hget]
  exact (hpref_le (le_max_right t s)).2.2 d hdS y hylt hy2 hgd

private theorem forcingChain_contradiction {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (enum : ℕ → Query j k 𝒮)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {Df : ℕ → Fin j}
    {conds : ℕ → ForcingCond 𝒮 X₀ S Df}
    (hpref_le : ∀ {s t}, s ≤ t → (conds s).Extends (conds t))
    {s : ℕ} {d : Fin j} (hdS : d ∈ S) {Ψ : Fin j → Code} {H : Set ℕ}
    (hH_ext : (TauCeti.bitLimit fun t => (conds t).τ d).ExtendsBits ((conds (s + 1)).τ d))
    (hcomp : ComputesCharFun (TauCeti.bitLimit fun t => (conds t).τ d).oracle (Ψ d) H)
    (hHhom : IsHomogeneousFor 1 H (encodeColoring 1 fun t => diagColor hj hjk enum (t.headD 0)))
    (hcase : DiagOutcome hj hjk enum (conds (s + 1)) Ψ d) : False := by
  let Hd := TauCeti.bitLimit fun t => (conds t).τ d
  have hhom := isHomogeneousFor_one_iff.1 hHhom
  rcases hcase with hnever | ⟨M, hbound⟩ | ⟨x₁, x₂, f₁, f₂, hne, hag₁, hag₂⟩
  · obtain ⟨x, hx⟩ := hhom.1.nonempty
    obtain ⟨fuel, hd, heval, hout⟩ := evaln_one_of_mem hcomp hx
    obtain ⟨δ, f', d', hδ, hd', hout'⟩ :=
      Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle hH_ext
        (hout ▸ (Code.mem_eval_iff_exists_evaln (setAnswers_spec Hd)).2 ⟨fuel, hd, heval, rfl⟩)
    exact hnever _ (List.prefix_append _ _)
      (new_bits_of_bitLimit (conds := conds) (fun {a b} h => hpref_le h) hdS hδ)
      f' x (Code.agreesAt_iff.2 ⟨d', hd', hout'⟩)
  · obtain ⟨x, hxH, hxM⟩ := (hhom.1.sdiff (Set.finite_lt_nat M)).nonempty
    obtain ⟨fuel, hd, heval, hout⟩ := evaln_one_of_mem hcomp hxH
    obtain ⟨δ, f', d', hδ, hd', hout'⟩ :=
      Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle hH_ext
        (hout ▸ (Code.mem_eval_iff_exists_evaln (setAnswers_spec Hd)).2 ⟨fuel, hd, heval, rfl⟩)
    exact hbound _ (List.prefix_append _ _)
      (new_bits_of_bitLimit (conds := conds) (fun {a b} h => hpref_le h) hdS hδ)
      f' x (Nat.le_of_not_lt hxM) (Code.agreesAt_iff.2 ⟨d', hd', hout'⟩)
  · obtain ⟨d₁, hd₁, ho₁⟩ := Code.agreesAt_iff.1 hag₁
    obtain ⟨d₂, hd₂, ho₂⟩ := Code.agreesAt_iff.1 hag₂
    have hx₁ := mem_of_evaln_one hcomp (Code.evaln_setAnswers_of_evaln_bitAnswers hH_ext hd₁) ho₁
    have hx₂ := mem_of_evaln_one hcomp (Code.evaln_setAnswers_of_evaln_bitAnswers hH_ext hd₂) ho₂
    obtain ⟨col, hcol⟩ := hhom.2
    have h1 := hcol x₁ hx₁
    have h2 := hcol x₂ hx₂
    rw [pair_encode_mem_encodeColoring_iff (isIncreasingTuple_singleton _)] at h1 h2
    exact hne (by simp only [List.headD_cons] at h1 h2; exact h1.symm.trans h2)

private theorem bitLimit_mem_solutions_rt1 {j : ℕ} {𝒮 : Set (Set ℕ)}
    {X₀ : Set ℕ} {S : Finset (Fin j)} {g : List ℕ → ℕ}
    {Df : ℕ → Fin j} (hDf : ∀ y, (Df y).val = g [y])
    (hDinst : IsColoringSet 1 j (encodeColoring 1 g))
    {conds : ℕ → ForcingCond 𝒮 X₀ S Df}
    (hpref_step : ∀ s, (conds s).Extends (conds (s + 1)))
    (hinf_step : ∀ m, ∀ d ∈ S, ∃ y ≥ m, y < ((conds (m + 1)).τ d).length ∧
      ((conds (m + 1)).τ d).getD y false = true)
    {d : Fin j} (hd : d ∈ S) :
    (TauCeti.bitLimit fun s => (conds s).τ d) ∈
      (Problem.rt 1 j).solutions (encodeColoring 1 g) := by
  have hext : ∀ s, (TauCeti.bitLimit fun t => (conds t).τ d).ExtendsBits ((conds s).τ d) :=
    TauCeti.extendsBits_bitLimit fun t => (hpref_step t).2.1 d hd
  refine Problem.mem_solutions_rt.2 ⟨hDinst, isHomogeneousFor_one_iff.2 ⟨?_, d.val, ?_⟩⟩
  · refine Set.infinite_of_forall_exists_gt fun m => ?_
    obtain ⟨y, hy, hyl, hyt⟩ := hinf_step (m + 1) d hd
    have hmem : y ∈ TauCeti.bitLimit fun s => (conds s).τ d :=
      (hext (m + 2)).mem_iff_getElem hyl |>.2 (by rw [← List.getD_eq_getElem _ _ hyl]; exact hyt)
    exact ⟨y, hmem, by omega⟩
  · intro y hy
    rw [pair_encode_mem_encodeColoring_iff (isIncreasingTuple_singleton y)]
    obtain ⟨s, hs⟩ := TauCeti.mem_bitLimit.1 hy
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hs
    have hDy := (conds s).one_mem d hd y hlt (by rw [List.getD_eq_getElem _ _ hlt]; exact hget)
    rw [← hDf y]
    exact (congrArg Fin.val hDy).symm

private theorem not_forall_turingReducible_of_forcingChain {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    (enum : ℕ → Query j k 𝒮) (henum : Function.Surjective enum)
    {X₀ : Set ℕ} {S : Finset (Fin j)} {g : List ℕ → ℕ} {Df : ℕ → Fin j}
    (hX₀S : ∀ y ∈ X₀, Df y ∈ S)
    (hmiracle : ∀ X ⊆ X₀, X ∈ 𝒮 → X.Infinite → ∀ d ∈ S, (X ∩ {y | Df y = d}).Infinite)
    (enumPsi : ℕ → Fin j → Code) (henumPsi : Function.Surjective enumPsi)
    {conds : ℕ → ForcingCond 𝒮 X₀ S Df}
    (hstep_def : ∀ s, conds (s + 1) = (exists_diag_step hj hjk h𝒮 enum henum hX₀S
      (exists_extend_all h𝒮 hmiracle (conds s) s).choose (enumPsi s)).choose)
    (hpref_le : ∀ {s t}, s ≤ t → (conds s).Extends (conds t))
    (hH'_ext : ∀ d ∈ S, ∀ s,
      (TauCeti.bitLimit fun t => (conds t).τ d).ExtendsBits ((conds s).τ d))
    (hH'_sol : ∀ d ∈ S, (TauCeti.bitLimit fun t => (conds t).τ d) ∈
      (Problem.rt 1 j).solutions (encodeColoring 1 g)) :
    ¬ ∀ H' ∈ (Problem.rt 1 j).solutions (encodeColoring 1 g),
      ∃ H ∈ (Problem.rt 1 k).solutions
          (encodeColoring 1 fun t => diagColor hj hjk enum (t.headD 0)),
        TuringReducible H.oracle H'.oracle := by
  classical
  let C := encodeColoring 1 fun t => diagColor hj hjk enum (t.headD 0)
  let H' : Fin j → Set ℕ := fun d => TauCeti.bitLimit fun s => (conds s).τ d
  intro hall
  have hpick : ∀ d ∈ S, ∃ H ∈ (Problem.rt 1 k).solutions C,
      ∃ ψ : Code, ComputesCharFun (H' d).oracle ψ H := fun d hd => by
    obtain ⟨H, hH, hred⟩ := hall (H' d) (hH'_sol d hd)
    obtain ⟨ψ, hψ⟩ := Code.turingReducible_iff_exists_code.1 hred
    exact ⟨H, hH, ψ, computesCharFun_iff.2 hψ⟩
  let Ψ : Fin j → Code := fun d => if hd : d ∈ S then (hpick d hd).choose_spec.2.choose else .zero
  obtain ⟨s, hs⟩ := henumPsi Ψ
  obtain ⟨d, hdS, hcase⟩ := (exists_diag_step hj hjk h𝒮 enum henum hX₀S
    (exists_extend_all h𝒮 hmiracle (conds s) s).choose (enumPsi s)).choose_spec.2
  have hcase' : DiagOutcome hj hjk enum (conds (s + 1)) Ψ d := by
    rw [← hstep_def s] at hcase
    exact hs ▸ hcase
  have hcomp : ComputesCharFun (H' d).oracle (Ψ d) (hpick d hdS).choose := by
    simpa [Ψ, hdS] using (hpick d hdS).choose_spec.2.choose_spec
  exact forcingChain_contradiction hj hjk enum hpref_le hdS (hH'_ext d hdS (s + 1)) hcomp
    (Problem.mem_solutions_rt.1 (hpick d hdS).choose_spec.1).2 hcase'

private theorem forcingChain_defeats {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {𝒮 : Set (Set ℕ)} (h𝒮 : IsScottSet 𝒮)
    (enum : ℕ → Query j k 𝒮) (henum : Function.Surjective enum)
    {g : List ℕ → ℕ} (hg : ∀ s : List ℕ, IsIncreasingTuple 1 s → g s < j)
    (hDinst : IsColoringSet 1 j (encodeColoring 1 g)) :
    ∃ H' ∈ (Problem.rt 1 j).solutions (encodeColoring 1 g),
      ∀ H ∈ (Problem.rt 1 k).solutions
          (encodeColoring 1 fun t => diagColor hj hjk enum (t.headD 0)),
        ¬ TuringReducible H.oracle H'.oracle := by
  let Df : ℕ → Fin j := fun y => ⟨g [y], hg [y] (isIncreasingTuple_singleton y)⟩
  obtain ⟨X₀, S, hX₀𝒮, hX₀inf, -, hX₀S, hmiracle⟩ := exists_minimal_reservoir h𝒮 Df
  have : Nonempty (Fin j → Code) := ⟨fun _ => .zero⟩
  obtain ⟨enumPsi, henumPsi⟩ := exists_surjective_nat (Fin j → Code)
  let c0 : ForcingCond 𝒮 X₀ S Df :=
    ⟨X₀, Set.Subset.rfl, hX₀𝒮, hX₀inf, fun _ => [], by simp, by simp⟩
  let step : ℕ → ForcingCond 𝒮 X₀ S Df → ForcingCond 𝒮 X₀ S Df := fun s cond =>
    (exists_diag_step hj hjk h𝒮 enum henum hX₀S
      (exists_extend_all h𝒮 hmiracle cond s).choose (enumPsi s)).choose
  let conds : ℕ → ForcingCond 𝒮 X₀ S Df := fun s => Nat.rec c0 step s
  have hpref_step : ∀ s, (conds s).Extends (conds (s + 1)) := fun s =>
    (exists_extend_all h𝒮 hmiracle (conds s) s).choose_spec.1.trans
      (exists_diag_step hj hjk h𝒮 enum henum hX₀S _ (enumPsi s)).choose_spec.1
  have hpref_le : ∀ {s t}, s ≤ t → (conds s).Extends (conds t) := fun hst => by
    induction hst with | refl => exact .refl _ | step _ ih => exact ih.trans (hpref_step _)
  have hinf_step : ∀ m, ∀ d ∈ S, ∃ y ≥ m, y < ((conds (m + 1)).τ d).length ∧
      ((conds (m + 1)).τ d).getD y false = true := fun m d hd => by
    obtain ⟨y, hy, hyl, hyt⟩ := (exists_extend_all h𝒮 hmiracle (conds m) m).choose_spec.2 d hd
    have hp := (exists_diag_step hj hjk h𝒮 enum henum hX₀S
      (exists_extend_all h𝒮 hmiracle (conds m) m).choose (enumPsi m)).choose_spec.1.2.1 d hd
    exact ⟨y, hy, hyl.trans_le hp.length_le, by
      rw [List.getD_eq_getElem _ _ (hyl.trans_le hp.length_le), getElem_of_isPrefix hp hyl,
        ← List.getD_eq_getElem _ _ hyl]; exact hyt⟩
  have hH'_ext : ∀ d ∈ S, ∀ s,
      (TauCeti.bitLimit fun t => (conds t).τ d).ExtendsBits ((conds s).τ d) := fun d hd s =>
    TauCeti.extendsBits_bitLimit (fun t => (hpref_step t).2.1 d hd) s
  have hH'_sol : ∀ d ∈ S, (TauCeti.bitLimit fun t => (conds t).τ d) ∈
      (Problem.rt 1 j).solutions (encodeColoring 1 g) := fun d hd =>
    bitLimit_mem_solutions_rt1 (fun _ => rfl) hDinst hpref_step hinf_step hd
  by_contra hall
  push Not at hall
  exact not_forall_turingReducible_of_forcingChain hj hjk h𝒮 enum henum hX₀S hmiracle enumPsi
    henumPsi (fun _ => rfl) hpref_le hH'_ext hH'_sol hall

/-- Strong separation of `RT¹_k` and `RT¹_j` (`1 ≤ j < k`): there exists a single `k`-coloring
`C` of `ℕ` such that for *every* `j`-coloring `D` of `ℕ`, some infinite `D`-homogeneous set
computes no infinite `C`-homogeneous set (Dzhafarov–Patey–Solomon–Westrick; Dzhafarov–Mummert,
Proposition 4.4.6). -/
theorem exists_coloring_forall_exists_hom_not_turingReducible {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    ∃ C ∈ (Problem.rt 1 k).instances,
      ∀ D ∈ (Problem.rt 1 j).instances,
        ∃ H' ∈ (Problem.rt 1 j).solutions D,
          ∀ H ∈ (Problem.rt 1 k).solutions C, ¬ TuringReducible H.oracle H'.oracle := by
  obtain ⟨𝒮, h𝒮, h𝒮_cnt, -, -⟩ := exists_low_scottSet_mem Set.low_empty
  have : Countable (Query j k 𝒮) := countable_query h𝒮_cnt
  have : Nonempty (Query j k 𝒮) := nonempty_query (by omega) h𝒮
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Query j k 𝒮)
  refine ⟨encodeColoring 1 fun t => diagColor hj hjk enum (t.headD 0),
    Problem.mem_instances_rt.2
      (isColoringSet_encodeColoring le_rfl (by omega) fun s _ => diagColor_lt hj hjk enum _),
    fun D hDinst => ?_⟩
  rw [Problem.mem_instances_rt] at hDinst
  obtain ⟨g, hg, rfl⟩ := hDinst.exists_eq_encodeColoring
  exact forcingChain_defeats hj hjk h𝒮 enum henum hg hDinst

/-- `RT¹_k` is not strongly computably reducible to `RT¹_j` for `1 ≤ j < k`
(Dzhafarov–Mummert, Proposition 4.4.6). -/
theorem rt1_not_strongComputableReducible_of_lt {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    ¬ (Problem.rt 1 k ≤_sc Problem.rt 1 j) := by
  intro hsc
  obtain ⟨C, hCinst, hsep⟩ := exists_coloring_forall_exists_hom_not_turingReducible hj hjk
  obtain ⟨D, hDinst, -, hback⟩ := strongComputableReducible_iff.1 hsc C hCinst
  obtain ⟨H', hH'sol, hnot⟩ := hsep D hDinst
  obtain ⟨H, hHsol, hred⟩ := hback H' hH'sol
  exact hnot H hHsol hred

/-- `RT¹_k` is not strongly Weihrauch reducible to `RT¹_j` for `1 ≤ j < k`. -/
theorem rt1_not_strongWeihrauchReducible_of_lt {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    ¬ (Problem.rt 1 k ≤_sW Problem.rt 1 j) :=
  fun h => rt1_not_strongComputableReducible_of_lt hj hjk h.strongComputableReducible

end TauCeti.ReverseMathematics

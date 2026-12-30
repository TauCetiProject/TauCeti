/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Join
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Problem.Cohesive.ConeAvoidance
import TauCeti.Computability.Problem.Ramsey.StrongConeAvoidance

/-!
# Seetapun's theorem (cone avoidance for pair colorings)

This file proves **Seetapun's theorem**: given an oracle `A : Set ℕ`, a set `C : Set ℕ` with
`¬ (C ≤_T A)`, and an `A`-computable finite coloring `c : ℕ × ℕ → α` of pairs, there exist a color
`a : α` and an infinite set `H` such that `c (x, y) = a` for all `x < y` in `H` and
`¬ (C ≤_T H ⊕ A)`
(`TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join`).

The proof combines three steps:

1. Apply cone avoidance for cohesiveness (`Set.exists_isCohesive_not_turingReducible_join`) to the
   `A`-computable sequence of color fibers of `c`, obtaining an infinite cohesive set `G` with
   `¬ (C ≤_T G ⊕ A)`. Every `x` then has a unique limit color along `G`.
2. Apply strong cone avoidance for `RT¹`
   (`Set.Infinite.exists_infinite_subset_monochromatic_not_turingReducible_join`) relative to
   `G ⊕ A` to the limit coloring on `G`, obtaining a color `a` and an infinite set `H₀ ⊆ G` with
   `¬ (C ≤_T H₀ ⊕ (G ⊕ A))` such that for each `x ∈ H₀`, `c (x, y) = a` for all sufficiently large
   `y ∈ H₀`.
3. Greedily thin `H₀` into an infinite `(H₀ ⊕ A)`-computable subset `H ⊆ H₀` by adding `n ∈ H₀`
   whenever `c (x, n) = a` for every previously chosen `x < n`. Then `H` is monochromatic of color
   `a` and still avoids `C`.

## Main results

* `TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join`:
  Seetapun's theorem for finite pair colorings whose fibers are `Σ⁰₀(A)` (equivalently
  `A`-computable).
* `TauCeti.ReverseMathematics.exists_infinite_pair_monochromatic_not_turingReducible_join_of_computableIn`:
  specialization to `ComputableIn {A.oracle}` colorings into a finite `Primcodable` type.

## References

* D. Seetapun and T. A. Slaman, *On the strength of Ramsey's theorem*, Notre Dame J. Formal Logic
  36 (1995), no. 4, 570–582.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Theorem 8.3.1 and Section 8.5.
-/

public section

open TauCeti.ArithmeticalHierarchy

namespace TauCeti.ReverseMathematics

/-! ### Limit colors from cohesiveness -/

private theorem exists_limit_color_of_isCohesive {α : Type*} [Finite α] {k : ℕ} (e : α ≃ Fin k)
    {c : ℕ × ℕ → α} {G : Set ℕ}
    (hG : G.IsCohesive fun n =>
      {y | ∃ h : n.unpair.2 < k, c (n.unpair.1, y) = e.symm ⟨n.unpair.2, h⟩})
    (x : ℕ) : ∃ a : α, {y ∈ G | c (x, y) ≠ a}.Finite := by
  have : Nonempty α := ⟨c (0, 0)⟩
  have hcov : G ⊆ ⋃ a : α, {y ∈ G | c (x, y) = a} := fun y hy =>
    Set.mem_iUnion.2 ⟨c (x, y), hy, rfl⟩
  have hex : ∃ a : α, {y ∈ G | c (x, y) = a}.Infinite := by
    by_contra h
    push Not at h
    exact hG.infinite ((Set.finite_iUnion h).subset hcov)
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  have hcoh := hG.finite_inter_or_finite_diff (Nat.pair x (e a).val)
  have hcol : {y | ∃ h : (Nat.pair x (e a).val).unpair.2 < k,
      c ((Nat.pair x (e a).val).unpair.1, y) = e.symm ⟨(Nat.pair x (e a).val).unpair.2, h⟩} =
      {y | c (x, y) = a} := by
    ext y
    simp [Nat.unpair_pair, (e a).isLt]
  rw [hcol] at hcoh
  rcases hcoh with hinter | hdiff
  · exact absurd ha (Set.not_infinite.2 hinter)
  · exact hdiff

/-! ### Greedy `(H₀ ⊕ A)`-computable thinning -/

private noncomputable def thinPrefix (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let w := thinPrefix H₀ p n
    open Classical in w ++ [decide (n ∈ H₀ ∧ ∀ x < n, w.getD x false = true → p (x, n))]

@[simp]
private theorem length_thinPrefix (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) (n : ℕ) :
    (thinPrefix H₀ p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [thinPrefix, ih]

private theorem thinPrefix_prefix_succ (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) (n : ℕ) :
    thinPrefix H₀ p n <+: thinPrefix H₀ p (n + 1) := by
  simp [thinPrefix]

private theorem thinPrefix_prefix_of_le (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) {m n : ℕ} (h : m ≤ n) :
    thinPrefix H₀ p m <+: thinPrefix H₀ p n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (thinPrefix_prefix_succ H₀ p _)

private theorem getD_thinPrefix_eq_of_lt (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) {x n : ℕ} (h : x < n) :
    (thinPrefix H₀ p n).getD x false = (thinPrefix H₀ p (x + 1)).getD x false := by
  have hpre := thinPrefix_prefix_of_le H₀ p (Nat.succ_le_of_lt h)
  have hlt : x < (thinPrefix H₀ p (x + 1)).length := by simp
  have hget := List.prefix_iff_getElem?.1 hpre x hlt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget, List.getElem?_eq_getElem hlt]

private def thinSet (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) : Set ℕ :=
  {y | (thinPrefix H₀ p (y + 1)).getD y false = true}

private theorem mem_thinSet_iff {H₀ : Set ℕ} {p : ℕ × ℕ → Prop} {y : ℕ} :
    y ∈ thinSet H₀ p ↔ y ∈ H₀ ∧ ∀ x < y, x ∈ thinSet H₀ p → p (x, y) := by
  classical
  simp only [thinSet, Set.mem_ofPred_eq, thinPrefix, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [length_thinPrefix]), length_thinPrefix, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some, decide_eq_true_eq]
  refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
  have := getD_thinPrefix_eq_of_lt H₀ p hx
  simp only [List.getD_eq_getElem?_getD] at this
  rw [this]
  rfl

private theorem thinSet_subset (H₀ : Set ℕ) (p : ℕ × ℕ → Prop) : thinSet H₀ p ⊆ H₀ :=
  fun _ h => (mem_thinSet_iff.1 h).1

private theorem thinSet_rel {H₀ : Set ℕ} {p : ℕ × ℕ → Prop} {x y : ℕ}
    (hx : x ∈ thinSet H₀ p) (hy : y ∈ thinSet H₀ p) (hxy : x < y) : p (x, y) :=
  (mem_thinSet_iff.1 hy).2 x hxy hx

private theorem infinite_thinSet {H₀ : Set ℕ} {p : ℕ × ℕ → Prop} (hH₀ : H₀.Infinite)
    (hlim : ∀ x ∈ H₀, {y ∈ H₀ | ¬ p (x, y)}.Finite) : (thinSet H₀ p).Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  let F := (Finset.range (b + 1)).filter (· ∈ thinSet H₀ p)
  let B : Set ℕ := ⋃ x ∈ F, {y ∈ H₀ | ¬ p (x, y)}
  have hBfin : B.Finite :=
    Set.Finite.biUnion F.finite_toSet fun x hx =>
      hlim x (thinSet_subset H₀ p (Finset.mem_filter.1 hx).2)
  have hex : ∃ y, y ∈ H₀ ∧ b < y ∧ y ∉ B := by
    obtain ⟨y, hyH, hyNot⟩ := (hH₀.sdiff (hBfin.union (Set.finite_Iic_nat b))).nonempty
    exact ⟨y, hyH, Nat.lt_of_not_ge fun h => hyNot (Or.inr h), fun h => hyNot (Or.inl h)⟩
  let y₀ := Nat.find hex
  obtain ⟨hy₀H, hby₀, hy₀B⟩ := Nat.find_spec hex
  by_cases hmid : ∃ z ∈ thinSet H₀ p, b < z ∧ z < y₀
  · obtain ⟨z, hz, hbz, -⟩ := hmid
    exact ⟨z, hz, hbz⟩
  · refine ⟨y₀, mem_thinSet_iff.2 ⟨hy₀H, fun x hxy hx => ?_⟩, hby₀⟩
    have hxb : x ≤ b := Nat.le_of_not_lt fun hbx => hmid ⟨x, hx, hbx, hxy⟩
    by_contra hnp
    exact hy₀B (Set.mem_biUnion
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hxb), hx⟩)
      ⟨hy₀H, hnp⟩)

private theorem computableIn_thinPrefix {H₀ A : Set ℕ} {p : ℕ × ℕ → Prop}
    (hp : IsSigma (H₀.join A) 0 p) :
    ComputableIn {(H₀.join A).oracle} (thinPrefix H₀ p) := by
  have hmemH : IsSigma (H₀.join A) 0 fun q : ℕ × List Bool => q.1 ∈ H₀ :=
    (isSigma_zero_mem_iff_turingReducible.2 Set.turingReducible_join_left).preimage ComputableIn.fst
  have hget : IsSigma (H₀.join A) 0 fun r : (ℕ × List Bool) × ℕ =>
      r.1.2.getD r.2 false = true :=
    (isSigma_zero_empty_iff_computablePred.2
      (Primrec.eq.comp
        ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const true)).computablePred).of_empty
  have hrel : IsSigma (H₀.join A) 0 fun r : (ℕ × List Bool) × ℕ => p (r.2, r.1.1) :=
    hp.preimage (ComputableIn.snd.pair (ComputableIn.fst.comp ComputableIn.fst))
  have hcond : IsSigma (H₀.join A) 0 fun q : ℕ × List Bool =>
      q.1 ∈ H₀ ∧ ∀ x < q.1, q.2.getD x false = true → p (x, q.1) :=
    hmemH.and ((IsSigma.imp (isPi_zero_iff.2 hget) hrel).forall_lt ComputableIn.fst)
  obtain ⟨dec, hdec, hdec_iff⟩ := isSigma_zero_iff.1 hcond
  have hstep : ComputableIn₂ {(H₀.join A).oracle} fun (_ : ℕ) (q : ℕ × List Bool) =>
      q.2 ++ [dec q] :=
    Primrec.list_append.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        ((Primrec.list_cons.comp Primrec.id (Primrec.const [])).computableIn.comp
          (hdec.comp ComputableIn.snd)))
  refine (ComputableIn.nat_rec (f := id) (g := fun _ : ℕ => ([] : List Bool))
    (h := fun (_ : ℕ) (q : ℕ × List Bool) => q.2 ++ [dec q])
    ComputableIn.id (ComputableIn.const []) hstep).of_eq fun n => congrArg Part.some ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    classical
    rw [ih, thinPrefix]
    dsimp only
    congr 2
    exact Bool.eq_iff_iff.2 (by simpa using hdec_iff (n, thinPrefix H₀ p n))

private theorem turingReducible_thinSet {H₀ A : Set ℕ} {p : ℕ × ℕ → Prop}
    (hp : IsSigma (H₀.join A) 0 p) :
    TuringReducible (thinSet H₀ p).oracle (H₀.join A).oracle := by
  have hpref := computableIn_thinPrefix hp
  have htest : ComputableIn {(H₀.join A).oracle} fun y : ℕ =>
      (thinPrefix H₀ p (y + 1)).getD y false :=
    (Primrec.list_getD false).computableIn.comp
      ((hpref.comp (Primrec.succ.computableIn)).pair ComputableIn.id)
  exact isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2 ⟨_, htest, fun _ => Iff.rfl⟩)

/-! ### Seetapun's theorem -/

/-- **Seetapun's theorem** (Seetapun–Slaman; Dzhafarov–Mummert, Theorem 8.3.1): for any sets
`A, C` with `¬ (C ≤_T A)` and any finite pair coloring `c : ℕ × ℕ → α` whose color fibers are
`Σ⁰₀(A)`, there exist a color `a` and an infinite set `H` such that `c (x, y) = a` for all
`x < y` in `H` and `¬ (C ≤_T H ⊕ A)`. -/
theorem exists_infinite_pair_monochromatic_not_turingReducible_join {α : Type*} [Finite α]
    {A C : Set ℕ} (hCA : ¬ TuringReducible C.oracle A.oracle) (c : ℕ × ℕ → α)
    (hc : ∀ a : α, IsSigma A 0 fun p : ℕ × ℕ => c p = a) :
    ∃ a : α, ∃ H : Set ℕ, H.Infinite ∧
      (∀ x ∈ H, ∀ y ∈ H, x < y → c (x, y) = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let R : ℕ → Set ℕ := fun n =>
    {y | ∃ h : n.unpair.2 < k, c (n.unpair.1, y) = e.symm ⟨n.unpair.2, h⟩}
  have hR : IsSigma A 0 fun p : ℕ × ℕ => p.2 ∈ R p.1 := by
    have hfib : ∀ a : α, IsSigma A 0 fun p : ℕ × ℕ =>
        p.1.unpair.2 = (e a).val ∧ c (p.1.unpair.1, p.2) = a := fun a =>
      ((isSigma_zero_empty_iff_computablePred.2
          (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
            (Primrec.const (e a).val)).computablePred).of_empty).and
        ((hc a).preimage
          (((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair Primrec.snd).computableIn))
    refine (IsSigma.exists_mem_finset (s := Finset.univ) fun a _ => hfib a).of_eq fun p => ?_
    simp only [Finset.mem_univ, true_and, R, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, hca⟩
      exact ⟨ha ▸ (e a).isLt, by
        rw [hca]
        exact (e.symm_apply_apply a).symm.trans (congrArg e.symm (Fin.ext ha.symm))⟩
    · rintro ⟨hlt, hca⟩
      exact ⟨e.symm ⟨p.1.unpair.2, hlt⟩, by simp, hca⟩
  obtain ⟨G, hGcoh, hGavoid⟩ := Set.exists_isCohesive_not_turingReducible_join hCA hR
  choose limCol hlim using fun x => exists_limit_color_of_isCohesive e hGcoh x
  obtain ⟨a, H₀, hH₀sub, hH₀inf, hH₀hom, hH₀avoid⟩ :=
    hGcoh.infinite.exists_infinite_subset_monochromatic_not_turingReducible_join
      Set.turingReducible_join_left hGavoid limCol
  let p : ℕ × ℕ → Prop := fun q => c q = a
  have hHlim : ∀ x ∈ H₀, {y ∈ H₀ | ¬ p (x, y)}.Finite := fun x hx =>
    (hlim x).subset fun y ⟨hyH, hnp⟩ => ⟨hH₀sub hyH, by simpa [p, hH₀hom x hx] using hnp⟩
  let H := thinSet H₀ p
  have hHred : TuringReducible (H.join A).oracle (H₀.join (G.join A)).oracle :=
    Set.join_turingReducible
      ((turingReducible_thinSet ((hc a).mono_oracle Set.turingReducible_join_right)).trans
        (Set.join_turingReducible Set.turingReducible_join_left
          (Set.turingReducible_join_right.trans Set.turingReducible_join_right)))
      (Set.turingReducible_join_right.trans Set.turingReducible_join_right)
  exact ⟨a, H, infinite_thinSet hH₀inf hHlim, fun x hx y hy hxy => thinSet_rel hx hy hxy,
    fun hred => hH₀avoid (hred.trans hHred)⟩

/-- Specialization of Seetapun's theorem to an `A`-computable coloring `c : ℕ × ℕ → α` into a
finite primitive-codable type. -/
theorem exists_infinite_pair_monochromatic_not_turingReducible_join_of_computableIn
    {α : Type*} [Primcodable α] [Finite α] {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle) {c : ℕ × ℕ → α}
    (hc : ComputableIn {A.oracle} c) :
    ∃ a : α, ∃ H : Set ℕ, H.Infinite ∧
      (∀ x ∈ H, ∀ y ∈ H, x < y → c (x, y) = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle :=
  exists_infinite_pair_monochromatic_not_turingReducible_join hCA c fun a =>
    isSigma_zero_iff.2 ⟨fun p => Encodable.encode (c p) == Encodable.encode a,
      Primrec.beq.computableIn.comp
        (((Primrec.encode.comp Primrec.fst).pair
          (Primrec.encode.comp Primrec.snd)).computableIn.comp
            (hc.pair (ComputableIn.const a))),
      fun p => by simp [Encodable.encode_inj]⟩

end TauCeti.ReverseMathematics

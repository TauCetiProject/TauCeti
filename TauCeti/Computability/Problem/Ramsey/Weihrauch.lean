/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Ramsey.Basic
import Mathlib.Order.Preorder.Finite
import TauCeti.Computability.SingleOracle.Stage

/-!
# Weihrauch color-count separation for singleton Ramsey's theorem

Although `RT¹_k` is computably equivalent to `Problem.id` (and hence to `RT¹_j`) for all standard
`j, k ≥ 1`, its uniform strength strictly increases with the number of colors: for all `j < k`,
`RT¹_k ≰_W RT¹_j`.

Suppose programs `Φ` and `Ψ` witnessed a Weihrauch reduction `RT¹_k ≤_W RT¹_j`. We maintain a
finite set `S ⊆ Fin j` of colors, a finite prefix `c` below a cutoff `M`, an oracle-use bound
`N ≤ M` (which automatically satisfies `N ≤ Nat.pair (Encodable.encode [n]) col` for all `n ≥ M`
and every color `col`), and for each committed color `d ∈ S` a witnessing point `x d < M` and
partial `d`-homogeneous set `A d` whose membership below `B d` is verified by `Φ` with use `≤ N`
and from which `Ψ` accepts `x d` with use `≤ 2 * min N (B d)`. At each step we pick a fresh color
`c* < k` not appearing among `{c (x d) | d ∈ S}`, extend `c` constantly by `c*` from `M` onward,
and pick an infinite monochromatic set `E` of some color `d* : Fin j` for the `j`-coloring
computed by `Φ`. If `d* ∈ S`, stitching `A d*` below `B d*` with `E` above `B d*` forces `Ψ` to
include `x d*` in a homogeneous set that also contains an element `z ≥ M` of color `c*`, a
contradiction. Otherwise `d* ∉ S` and we add `d*` to `S`. Taking a maximal invariant-satisfying
subset `S ⊆ Fin j` yields an immediate contradiction.

## Main results

* `TauCeti.ReverseMathematics.rt1_not_weihrauchReducible_of_lt`:
  `¬ (Problem.rt 1 k ≤_W Problem.rt 1 j)` for `j < k`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Proposition 4.3.7.
-/

public section

namespace TauCeti.ReverseMathematics

open TauCeti.Oracle.Single

private def singletonColoring (c : ℕ → ℕ) : Set ℕ :=
  encodeColoring 1 (fun s => c (s.headD 0))

private theorem singletonColoring_eqOn {c c' : ℕ → ℕ} {M N : ℕ}
    (hNM : N ≤ M) (heq : ∀ n < M, c' n = c n) :
    ∀ p < N, p ∈ singletonColoring c' ↔ p ∈ singletonColoring c := by
  have hbound : ∀ n ≥ M, ∀ col : ℕ, N ≤ Nat.pair (Encodable.encode [n]) col := by
    intro n hn col
    calc
      N ≤ n := hNM.trans hn
      _ = Encodable.encode n := (Encodable.encode_nat n).symm
      _ ≤ Nat.pair (Encodable.encode n) (Encodable.encode ([] : List ℕ)) := Nat.left_le_pair _ _
      _ ≤ Encodable.encode [n] := by rw [Encodable.encode_list_cons]; exact Nat.le_succ _
      _ ≤ Nat.pair (Encodable.encode [n]) col := Nat.left_le_pair _ _
  intro p hp
  simp only [singletonColoring, mem_encodeColoring_iff, isIncreasingTuple_one_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    have hn : n < M := by
      by_contra hge
      exact (hbound n (Nat.le_of_not_lt hge) (c' n)).not_gt hp
    exact ⟨[n], ⟨n, rfl⟩, by simp [heq n hn]⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    have hn : n < M := by
      by_contra hge
      exact (hbound n (Nat.le_of_not_lt hge) (c n)).not_gt hp
    exact ⟨[n], ⟨n, rfl⟩, by simp [heq n hn]⟩

private def Committed (Φ Ψ : Code) (j : ℕ) (c : ℕ → ℕ) (M N : ℕ)
    (x : Fin j → ℕ) (A : Fin j → Set ℕ) (B : Fin j → ℕ) (d : Fin j) : Prop :=
  x d < M ∧
    (∀ y < B d, y ∈ A d →
      ∃ fuel hd,
        Code.evaln (Code.setAnswers (singletonColoring c)) fuel Φ
          (Nat.pair (Encodable.encode [y]) d.val) = some hd ∧
        hd.output = 1 ∧ hd.use ≤ N) ∧
    ∃ fuel hd,
      Code.evaln (Code.setAnswers ((singletonColoring c).join (A d))) fuel Ψ (x d) = some hd ∧
      hd.output = 1 ∧ hd.use ≤ 2 * min N (B d)

private structure WeihrauchInv (Φ Ψ : Code) (j k : ℕ) (S : Finset (Fin j)) : Prop where
  intro ::
  exists_state :
    ∃ (c : ℕ → ℕ) (M N : ℕ) (x : Fin j → ℕ) (A : Fin j → Set ℕ) (B : Fin j → ℕ),
      (∀ n, c n < k) ∧
      N ≤ M ∧
      ∀ d ∈ S, Committed Φ Ψ j c M N x A B d

private theorem color_eq_of_committed {Φ Ψ : Code} {j k M N : ℕ}
    {c c' : ℕ → ℕ} {cstar : ℕ} {D' : Set ℕ} {dstar : Fin j} {E A : Set ℕ} {B x : ℕ}
    (hD'inst : IsColoringSet 1 j D')
    (hΦ : ComputesCharFun (singletonColoring c').oracle Φ D')
    (hback : ∀ H' ∈ (Problem.rt 1 j).solutions D',
      ∃ H ∈ (Problem.rt 1 k).solutions (singletonColoring c'),
        ComputesCharFun ((singletonColoring c').join H').oracle Ψ H)
    (hC'eq : ∀ p < N, p ∈ singletonColoring c' ↔ p ∈ singletonColoring c)
    (hc'_lt : ∀ n < M, c' n = c n) (hc'_ge : ∀ n ≥ M, c' n = cstar)
    (hEinf : E.Infinite)
    (hEsub : ∀ y ∈ E, Nat.pair (Encodable.encode [y]) dstar.val ∈ D')
    (hxM : x < M)
    (hA_ok : ∀ y < B, y ∈ A → ∃ fy dy,
      Code.evaln (Code.setAnswers (singletonColoring c)) fy Φ
        (Nat.pair (Encodable.encode [y]) dstar.val) = some dy ∧ dy.output = 1 ∧ dy.use ≤ N)
    {fuel : ℕ} {hd : Code.Halt}
    (heval : Code.evaln (Code.setAnswers ((singletonColoring c).join A)) fuel Ψ x = some hd)
    (hout : hd.output = 1) (huse : hd.use ≤ 2 * min N B) : cstar = c x := by
  let H' : Set ℕ := {y | (y < B ∧ y ∈ A) ∨ (B ≤ y ∧ y ∈ E)}
  have hH'inf : H'.Infinite :=
    (hEinf.sdiff (Set.finite_lt_nat B)).mono fun y hy => by
      rcases hy with ⟨hyE, hyB⟩
      exact Or.inr ⟨Nat.le_of_not_lt hyB, hyE⟩
  have hH'hom : IsHomogeneousFor 1 H' D' :=
    isHomogeneousFor_one_iff.2 ⟨hH'inf, dstar.val, fun y hy => by
      rcases hy with ⟨hlt, hyA⟩ | ⟨-, hyE⟩
      · obtain ⟨fy, dy, hey, houy, husey⟩ := hA_ok y hlt hyA
        exact hΦ.mem_iff_exists_evaln_setAnswers.2
          ⟨fy, dy, Code.evaln_setAnswers_eq_some_of_forall_mem_iff hey
            (fun z hz => (hC'eq z (hz.trans_le husey)).symm), houy⟩
      · exact hEsub y hyE⟩
  obtain ⟨H, hHsol, hΨ⟩ := hback H' (Problem.mem_solutions_rt.2 ⟨hD'inst, hH'hom⟩)
  have hH'A : ∀ y < B, y ∈ A ↔ y ∈ H' := fun y hy => by
    simp only [H', Set.mem_ofPred_eq, hy, true_and, Nat.not_le.2 hy, false_and, or_false]
  have hxH : x ∈ H := hΨ.mem_iff_exists_evaln_setAnswers.2
    ⟨fuel, hd, Code.evaln_setAnswers_eq_some_of_forall_mem_iff heval
      (fun z hz => Set.mem_join_iff_of_lt (fun p hp => (hC'eq p hp).symm) hH'A
        (hz.trans_le huse)), hout⟩
  obtain ⟨hHinf, col, hcol⟩ :=
    isHomogeneousFor_one_encodeColoring_iff.1 (Problem.mem_solutions_rt.1 hHsol).2
  obtain ⟨z, hzH, hzM⟩ := (hHinf.sdiff (Set.finite_lt_nat M)).nonempty
  have hceq : c' z = c' x := (hcol z hzH).trans (hcol x hxH).symm
  rw [hc'_ge z (Nat.le_of_not_lt hzM), hc'_lt x hxM] at hceq
  exact hceq

private theorem committed_mono {Φ Ψ : Code} {j M M' N N' : ℕ}
    {c c' : ℕ → ℕ} {x : Fin j → ℕ} {A : Fin j → Set ℕ} {B : Fin j → ℕ} {d : Fin j}
    (hC'eq : ∀ p < N, p ∈ singletonColoring c' ↔ p ∈ singletonColoring c)
    (hMM : M ≤ M') (hNN : N ≤ N') (hc : Committed Φ Ψ j c M N x A B d) :
    Committed Φ Ψ j c' M' N' x A B d := by
  obtain ⟨hxM, hA_ok, fy, dy, hey, houy, husey⟩ := hc
  refine ⟨hxM.trans_le hMM, fun y hy hyA => ?_,
    fy, dy, Code.evaln_setAnswers_eq_some_of_forall_mem_iff hey
      (fun z hz => Set.mem_join_iff_of_lt (fun p hp => (hC'eq p hp).symm)
        (fun _ _ => Iff.rfl) (hz.trans_le husey)), houy, by omega⟩
  obtain ⟨fy', dy', hey', houy', husey'⟩ := hA_ok y hy hyA
  exact ⟨fy', dy', Code.evaln_setAnswers_eq_some_of_forall_mem_iff hey'
    (fun z hz => (hC'eq z (hz.trans_le husey')).symm), houy', husey'.trans hNN⟩

private theorem weihrauchInv_extend {Φ Ψ : Code} {j k M N : ℕ} {S : Finset (Fin j)}
    {c c' : ℕ → ℕ} {x : Fin j → ℕ} {A : Fin j → Set ℕ} {B : Fin j → ℕ}
    {D' : Set ℕ} {dstar : Fin j} {E : Set ℕ}
    (hc'k : ∀ n, c' n < k)
    (hC'eq : ∀ p < N, p ∈ singletonColoring c' ↔ p ∈ singletonColoring c)
    (hS : ∀ d ∈ S, Committed Φ Ψ j c M N x A B d)
    (hD'inst : IsColoringSet 1 j D')
    (hΦ : ComputesCharFun (singletonColoring c').oracle Φ D')
    (hback : ∀ H' ∈ (Problem.rt 1 j).solutions D',
      ∃ H ∈ (Problem.rt 1 k).solutions (singletonColoring c'),
        ComputesCharFun ((singletonColoring c').join H').oracle Ψ H)
    (hEinf : E.Infinite)
    (hEsub : ∀ y ∈ E, Nat.pair (Encodable.encode [y]) dstar.val ∈ D')
    (hmem : dstar ∉ S) : WeihrauchInv Φ Ψ j k (insert dstar S) := by
  classical
  have hEsol : E ∈ (Problem.rt 1 j).solutions D' :=
    Problem.mem_solutions_rt.2 ⟨hD'inst, isHomogeneousFor_one_iff.2 ⟨hEinf, dstar.val, hEsub⟩⟩
  obtain ⟨H, hHsol, hΨ⟩ := hback E hEsol
  obtain ⟨xstar, hxstar⟩ := (Problem.mem_solutions_rt.1 hHsol).2.infinite.nonempty
  obtain ⟨fuel₁, d₁, heval₁, hout₁⟩ := hΨ.mem_iff_exists_evaln_setAnswers.1 hxstar
  let I : Finset ℕ := (Finset.range d₁.use).filter (· ∈ E)
  have hE_eval : ∀ y ∈ I, ∃ fy u,
      Code.evaln (Code.setAnswers (singletonColoring c')) fy Φ
        (Nat.pair (Encodable.encode [y]) dstar.val) = some ⟨1, u⟩ := fun y hy => by
    obtain ⟨fy, dy, hev, hou⟩ := hΦ.mem_iff_exists_evaln_setAnswers.1
      (hEsub y (Finset.mem_filter.1 hy).2)
    exact ⟨fy, dy.use, by cases dy; simp only at hou; subst hou; exact hev⟩
  obtain ⟨u, s, hs⟩ := Code.exists_forall_evalStage_eq_some_of_forall_exists_evaln
    (I := I) (c := fun _ => Φ) (x := fun y => Nat.pair (Encodable.encode [y]) dstar.val)
    (y := fun _ => 1) hE_eval
  have hstage := hs _ (Set.eqOn_refl _ _) s le_rfl
  let N' := max N (max d₁.use s)
  let M' := max (max M (xstar + 1)) N'
  refine ⟨c', M', N', Function.update x dstar xstar, Function.update A dstar E,
    Function.update B dstar d₁.use, hc'k, le_max_right _ _, fun d hd => ?_⟩
  rcases Finset.mem_insert.1 hd with rfl | hdS
  · refine ⟨by simp only [Function.update_self]; omega, fun y hy hyE => ?_,
      fuel₁, d₁, by simpa using heval₁, hout₁, by simp only [Function.update_self]; omega⟩
    have hyI : y ∈ I := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by simpa using hy),
      by simpa using hyE⟩
    exact ⟨s, ⟨1, u y⟩, (Code.evalStage_eq_some_iff.1 (hstage y hyI)).2.1, rfl,
      (Code.evalStage_use_le (hstage y hyI)).trans (by omega)⟩
  · have hne : d ≠ dstar := fun h => hmem (h ▸ hdS)
    have hupd := committed_mono (N' := N') hC'eq (by omega : M ≤ M') (le_max_left _ _) (hS d hdS)
    simpa [Committed, Function.update_of_ne hne] using hupd

private theorem weihrauchInv_step {Φ Ψ : Code} {j k : ℕ} (hjk : j < k)
    (hred : ∀ C ∈ (Problem.rt 1 k).instances, ∃ D ∈ (Problem.rt 1 j).instances,
      ComputesCharFun C.oracle Φ D ∧
      ∀ H' ∈ (Problem.rt 1 j).solutions D, ∃ H ∈ (Problem.rt 1 k).solutions C,
        ComputesCharFun (C.join H').oracle Ψ H)
    {S : Finset (Fin j)} (hinv : WeihrauchInv Φ Ψ j k S) :
    ∃ d : Fin j, d ∉ S ∧ WeihrauchInv Φ Ψ j k (insert d S) := by
  obtain ⟨c, M, N, x, A, B, hck, hNM, hS⟩ := hinv.exists_state
  obtain ⟨cstar, hcstar_mem, hcstar_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S.image fun d => c (x d)) (t := Finset.range k)
    (by simpa using
      (Finset.card_image_le.trans (Finset.card_le_univ S)).trans_lt (by simpa using hjk))
  have hcstar_lt : cstar < k := Finset.mem_range.1 hcstar_mem
  let c' : ℕ → ℕ := fun n => if n < M then c n else cstar
  have hc'k : ∀ n, c' n < k := fun n => by dsimp [c']; split_ifs <;> [exact hck n; exact hcstar_lt]
  have hC'eq := singletonColoring_eqOn (c := c) (c' := c') hNM (fun n hn => by simp [c', hn])
  have hC'inst : singletonColoring c' ∈ (Problem.rt 1 k).instances :=
    Problem.mem_instances_rt.2
      (isColoringSet_encodeColoring le_rfl fun s _ => hc'k (s.headD 0))
  obtain ⟨D', hD'inst, hΦ, hback⟩ := hred (singletonColoring c') hC'inst
  rw [Problem.mem_instances_rt] at hD'inst
  obtain ⟨dval, hdlt, hEinf⟩ := hD'inst.exists_infinite_fiber
  let dstar : Fin j := ⟨dval, hdlt⟩
  by_cases hmem : dstar ∈ S
  · obtain ⟨hxM, hA_ok, fuel, hd, heval, hout, huse⟩ := hS dstar hmem
    have hcontra := color_eq_of_committed (cstar := cstar) hD'inst hΦ hback hC'eq
      (fun n hn => by simp [c', hn]) (fun n hn => by simp [c', Nat.not_lt.2 hn])
      hEinf (fun _ h => h) hxM hA_ok heval hout huse
    exact False.elim (hcstar_not (Finset.mem_image.2 ⟨dstar, hmem, hcontra.symm⟩))
  · exact ⟨dstar, hmem, weihrauchInv_extend hc'k hC'eq hS hD'inst hΦ hback hEinf
      (fun _ h => h) hmem⟩

/-- `RT¹_k` is not Weihrauch reducible to `RT¹_j` for `j < k`
(Dzhafarov–Mummert, Proposition 4.3.7). -/
theorem rt1_not_weihrauchReducible_of_lt {j k : ℕ} (hjk : j < k) :
    ¬ (Problem.rt 1 k ≤_W Problem.rt 1 j) := by
  intro hW
  obtain ⟨Φ, Ψ, hred⟩ := weihrauchReducible_iff.1 hW
  let 𝒜 : Set (Finset (Fin j)) := {S | WeihrauchInv Φ Ψ j k S}
  have h0 : ∅ ∈ 𝒜 := ⟨fun _ => 0, 0, 0, fun _ => 0, fun _ => ∅, fun _ => 0,
    fun _ => by dsimp only; omega, le_rfl, by simp⟩
  obtain ⟨S, hSinv, hmax⟩ := (Set.toFinite 𝒜).exists_maximal ⟨∅, h0⟩
  obtain ⟨d, hd, hinv'⟩ := weihrauchInv_step hjk hred hSinv
  exact hd (hmax hinv' (Finset.subset_insert d S) (Finset.mem_insert_self d S))

end TauCeti.ReverseMathematics

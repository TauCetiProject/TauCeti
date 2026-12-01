/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.NumberTheory.Divisors
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Prime cycles and the Euler product of the Ihara zeta function

A closed non-backtracking walk of positive length `m` in a simple graph `G` is determined by its
vertex sequence `a : Fin m → V`, in which consecutive vertices modulo `m` are adjacent and no two
vertices two steps apart coincide (`a i ≠ a (i + 2)`). Such sequences are called *cyclically
reduced* (`SimpleGraph.IsCyclicallyReduced`).

Every cyclically reduced sequence of length `m ≥ 1` has a minimal positive period `d ∣ m` under
cyclic rotation (`finRotate m`), so it is obtained by repeating a unique *primitive* cyclically
reduced sequence of length `d`—one fixed by no nontrivial rotation. Summing over divisors gives
the counting identity

`N_m = ∑_{d ∣ m} P_d`,

where `N_m` is the number of closed non-backtracking walks of length `m`
(`SimpleGraph.closedNonBacktrackingCount`) and `P_d` is the number of primitive cyclically reduced
sequences of length `d` (`SimpleGraph.primitiveCount`). Moreover, cyclic rotation acts freely on the
primitive sequences of length `m ≥ 1`, so `m ∣ P_m` and the quotient by rotation—the *prime cycles*
(`SimpleGraph.PrimeCycle`)—has cardinality `P_m / m`.

Taking formal logarithms turns `N_m = ∑_{d ∣ m} P_d` into the **Euler product** of the Ihara zeta
function (`SimpleGraph.iharaZeta`): for every truncation degree `M`, modulo `u ^ (M + 1)`,

`ζ(u) ≡ ∏_{d = 1}^{M} (1 - u ^ d) ^ (- P_d / d)`.

## Main definitions

* `SimpleGraph.IsCyclicallyReduced`: a cyclic sequence `a : Fin m → V` of adjacent vertices with
  `a i ≠ a (finRotate m (finRotate m i))`.
* `SimpleGraph.cyclicallyReducedCount`: the number of cyclically reduced sequences of length `m`.
* `SimpleGraph.primitiveCount`: the number `P_m` of primitive cyclically reduced sequences of
  length `m`.
* `SimpleGraph.PrimeCycle`: rotation classes of primitive cyclically reduced sequences of
  length `m`.
* `SimpleGraph.cyclicallyReducedEquivNonBacktrackingCycle`: for `0 < m`, the explicit bijection
  between cyclically reduced sequences of length `m` and closed non-backtracking cycles of
  length `m`.

## Main results

* `SimpleGraph.cyclicallyReducedCount_eq`: for `0 < m` on a finite vertex type,
  `G.cyclicallyReducedCount m = G.closedNonBacktrackingCount m`.
* `SimpleGraph.cyclicallyReducedCount_eq_sum_primitiveCount`: for `0 < m` on a finite vertex type,
  `G.cyclicallyReducedCount m = ∑ d ∈ m.divisors, G.primitiveCount d` and `m ∣ G.primitiveCount m`.
* `SimpleGraph.primitiveCount_eq_mul_card_primeCycle`:
  `G.primitiveCount m = m * Nat.card (G.PrimeCycle m)`.
* `SimpleGraph.trunc_iharaZeta`: the Euler product modulo `u ^ (M + 1)`.
* `SimpleGraph.IsAcyclic.iharaZeta_eq_one`: an acyclic finite graph has Ihara zeta function `1`.

## References

* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in Mathematics
  125, Birkhäuser, 1994, p. 58.
* A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in Advanced
  Mathematics 128, Cambridge University Press, 2011.
* H. Bass, *The Ihara–Selberg zeta function of a tree lattice*, Internat. J. Math. 3 (1992),
  717–797.
-/

public section

open Finset PowerSeries

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-! ### Cyclically reduced sequences and prime cycles -/

/-- A cyclic sequence `a : Fin m → V` of length `m` is *cyclically reduced* in `G` if consecutive
vertices modulo `m` are adjacent and no two vertices two steps apart coincide: `a i ≠ a (i + 2)`. -/
def IsCyclicallyReduced (m : ℕ) (a : Fin m → V) : Prop :=
  ∀ i, G.Adj (a i) (a (finRotate m i)) ∧ a i ≠ a (finRotate m (finRotate m i))

variable {G}

theorem isCyclicallyReduced_def {m : ℕ} {a : Fin m → V} :
    G.IsCyclicallyReduced m a ↔
      ∀ i, G.Adj (a i) (a (finRotate m i)) ∧ a i ≠ a (finRotate m (finRotate m i)) :=
  Iff.rfl

theorem IsCyclicallyReduced.adj {m : ℕ} {a : Fin m → V} (ha : G.IsCyclicallyReduced m a)
    (i : Fin m) : G.Adj (a i) (a (finRotate m i)) :=
  (ha i).1

theorem IsCyclicallyReduced.ne_two_step {m : ℕ} {a : Fin m → V} (ha : G.IsCyclicallyReduced m a)
    (i : Fin m) : a i ≠ a (finRotate m (finRotate m i)) :=
  (ha i).2

/-- Cyclic reducedness is invariant under cyclic rotation. -/
@[simp]
theorem isCyclicallyReduced_comp_finRotate_iff {m : ℕ} {a : Fin m → V} :
    G.IsCyclicallyReduced m (a ∘ finRotate m) ↔ G.IsCyclicallyReduced m a := by
  refine ⟨fun h i => ?_, fun h i => h (finRotate m i)⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h ((finRotate m).symm i)

theorem IsCyclicallyReduced.comp_finRotate {m : ℕ} {a : Fin m → V}
    (ha : G.IsCyclicallyReduced m a) : G.IsCyclicallyReduced m (a ∘ finRotate m) :=
  isCyclicallyReduced_comp_finRotate_iff.mpr ha

theorem IsCyclicallyReduced.comp_finRotate_iterate {m : ℕ} {a : Fin m → V}
    (ha : G.IsCyclicallyReduced m a) (k : ℕ) :
    G.IsCyclicallyReduced m (a ∘ (finRotate m)^[k]) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ]
    exact ih.comp_finRotate

@[simp]
theorem isCyclicallyReduced_zero (a : Fin 0 → V) : G.IsCyclicallyReduced 0 a :=
  fun i => i.elim0

@[simp]
theorem not_isCyclicallyReduced_one (a : Fin 1 → V) : ¬ G.IsCyclicallyReduced 1 a :=
  fun h => (h 0).2 rfl

@[simp]
theorem not_isCyclicallyReduced_two (a : Fin 2 → V) : ¬ G.IsCyclicallyReduced 2 a :=
  fun h => (h 0).2 (by simp)

theorem IsCyclicallyReduced.three_le_length {m : ℕ} {a : Fin m → V} (hm : 0 < m)
    (ha : G.IsCyclicallyReduced m a) : 3 ≤ m := by
  rcases m with _ | _ | _ | m
  · omega
  · exact absurd ha (not_isCyclicallyReduced_one a)
  · exact absurd ha (not_isCyclicallyReduced_two a)
  · omega

variable (G)

/-- The number of cyclically reduced sequences of length `m` in `G`. -/
noncomputable def cyclicallyReducedCount (m : ℕ) : ℕ :=
  Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a}

theorem cyclicallyReducedCount_def (m : ℕ) :
    G.cyclicallyReducedCount m = Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a} :=
  (rfl)

@[simp]
theorem cyclicallyReducedCount_zero : G.cyclicallyReducedCount 0 = 1 := by
  have : Unique {a : Fin 0 → V // G.IsCyclicallyReduced 0 a} :=
    ⟨⟨⟨Fin.elim0, isCyclicallyReduced_zero _⟩⟩, fun ⟨a, _⟩ => Subtype.ext (Subsingleton.elim a _)⟩
  exact Nat.card_unique

@[simp]
theorem cyclicallyReducedCount_one : G.cyclicallyReducedCount 1 = 0 := by
  have : IsEmpty {a : Fin 1 → V // G.IsCyclicallyReduced 1 a} :=
    ⟨fun ⟨a, ha⟩ => not_isCyclicallyReduced_one a ha⟩
  exact Nat.card_of_isEmpty

@[simp]
theorem cyclicallyReducedCount_two : G.cyclicallyReducedCount 2 = 0 := by
  have : IsEmpty {a : Fin 2 → V // G.IsCyclicallyReduced 2 a} :=
    ⟨fun ⟨a, ha⟩ => not_isCyclicallyReduced_two a ha⟩
  exact Nat.card_of_isEmpty

/-- The number `P_m` of primitive cyclically reduced sequences of length `m`: those fixed by no
nontrivial rotation. It equals `m` times the number of prime cycles of length `m`. -/
noncomputable def primitiveCount (m : ℕ) : ℕ :=
  Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a ∧
    ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}

theorem primitiveCount_def (m : ℕ) :
    G.primitiveCount m = Nat.card {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} :=
  (rfl)

@[simp]
theorem primitiveCount_zero : G.primitiveCount 0 = 1 := by
  have : Unique {a : Fin 0 → V // G.IsCyclicallyReduced 0 a ∧
      ∀ d, 0 < d → d < 0 → a ∘ (finRotate 0)^[d] ≠ a} :=
    ⟨⟨⟨Fin.elim0, isCyclicallyReduced_zero _, fun _ _ hd => by omega⟩⟩,
      fun ⟨a, _⟩ => Subtype.ext (Subsingleton.elim a _)⟩
  exact Nat.card_unique

@[simp]
theorem primitiveCount_one : G.primitiveCount 1 = 0 := by
  have : IsEmpty {a : Fin 1 → V // G.IsCyclicallyReduced 1 a ∧
      ∀ d, 0 < d → d < 1 → a ∘ (finRotate 1)^[d] ≠ a} :=
    ⟨fun ⟨a, ha, _⟩ => not_isCyclicallyReduced_one a ha⟩
  exact Nat.card_of_isEmpty

@[simp]
theorem primitiveCount_two : G.primitiveCount 2 = 0 := by
  have : IsEmpty {a : Fin 2 → V // G.IsCyclicallyReduced 2 a ∧
      ∀ d, 0 < d → d < 2 → a ∘ (finRotate 2)^[d] ≠ a} :=
    ⟨fun ⟨a, ha, _⟩ => not_isCyclicallyReduced_two a ha⟩
  exact Nat.card_of_isEmpty

/-- The equivalence relation of cyclic rotation on primitive cyclically reduced sequences of
length `m`. -/
private def primeCycleSetoid (m : ℕ) :
    Setoid {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} where
  r a b := ∃ k, a.val ∘ (finRotate m)^[k] = b.val
  iseqv :=
    { refl a := ⟨0, rfl⟩
      symm := by
        rintro a b ⟨k, hk⟩
        cases m with
        | zero => exact ⟨0, Subsingleton.elim _ _⟩
        | succ m =>
          have hself : (finRotate (m + 1))^[m + 1] = id := by
            ext i
            have hcyc : (finRotate (m + 1))^[m] i = i + Fin.last m := by
              simpa [finCycle_apply] using
                (congrFun (finCycle_eq_finRotate_iterate (k := Fin.last m)) i).symm
            have hlast : Fin.last m + (1 : Fin (m + 1)) = 0 := by ext; simp [Fin.add_def]
            rw [Function.iterate_succ_apply', hcyc, finRotate_apply, add_assoc, hlast, add_zero,
              id_eq]
          refine ⟨(m + 1) - k % (m + 1), ?_⟩
          ext i
          rw [← hk, Function.comp_apply, Function.comp_apply, ← Function.iterate_add_apply]
          have hdiv := Nat.div_add_mod k (m + 1)
          have hmod := Nat.mod_lt k (Nat.succ_pos m)
          rw [Nat.succ_eq_add_one] at hmod
          have hsum : k + ((m + 1) - k % (m + 1)) = (k / (m + 1) + 1) * (m + 1) := by
            rw [add_mul, one_mul, mul_comm (k / (m + 1))]
            omega
          rw [hsum, mul_comm _ (m + 1), Function.iterate_mul, hself, Function.iterate_id, id_eq]
      trans := by
        rintro a b c ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨k₁ + k₂, ?_⟩
        rw [← hk₂, ← hk₁, Function.comp_assoc, Function.iterate_add] }

/-- A *prime cycle* of length `m` in `G`: a rotation class of primitive cyclically reduced
sequences of length `m`. -/
def PrimeCycle (m : ℕ) : Type _ :=
  Quotient (primeCycleSetoid G m)

/-- The prime cycle represented by a primitive cyclically reduced sequence. -/
def PrimeCycle.mk {m : ℕ}
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}) : G.PrimeCycle m :=
  Quotient.mk (primeCycleSetoid G m) a

@[simp]
theorem PrimeCycle.mk_eq_mk_iff {m : ℕ}
    (a b : {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}) :
    PrimeCycle.mk G a = PrimeCycle.mk G b ↔ ∃ k, a.val ∘ (finRotate m)^[k] = b.val :=
  Quotient.eq

theorem PrimeCycle.mk_surjective {m : ℕ} : Function.Surjective (PrimeCycle.mk G (m := m)) :=
  Quotient.mk_surjective

/-! ### Bijection with closed non-backtracking walks -/

section WalkBijection

variable {G}

private theorem darts_of_isCyclicallyReduced_ne_nil {m : ℕ} (hm : 0 < m)
    {a : Fin m → V} (ha : G.IsCyclicallyReduced m a) :
    List.ofFn (fun i : Fin m => (⟨(a i, a (finRotate m i)), ha.adj i⟩ : G.Dart)) ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [List.length_ofFn, List.length_nil] at this
  omega

private theorem isChain_darts_of_isCyclicallyReduced {m : ℕ} (hm : 0 < m)
    {a : Fin m → V} (ha : G.IsCyclicallyReduced m a) :
    (List.ofFn fun i : Fin m => (⟨(a i, a (finRotate m i)), ha.adj i⟩ : G.Dart)).IsChain
      G.DartAdj := by
  rw [List.isChain_iff_getElem]
  intro k hk
  simp only [List.length_ofFn] at hk
  simp only [List.getElem_ofFn, DartAdj]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [finRotate_of_lt (by omega)]

private def walkOfCyclicallyReduced {m : ℕ} (hm : 0 < m)
    {a : Fin m → V} (ha : G.IsCyclicallyReduced m a) :
    G.Walk (a ⟨0, hm⟩) (a ⟨0, hm⟩) :=
  let l : List G.Dart :=
    List.ofFn fun i : Fin m => (⟨(a i, a (finRotate m i)), ha.adj i⟩ : G.Dart)
  have hne : l ≠ [] := darts_of_isCyclicallyReduced_ne_nil hm ha
  have hc : l.IsChain G.DartAdj := isChain_darts_of_isCyclicallyReduced hm ha
  have hhead : (l.head hne).fst = a ⟨0, hm⟩ := by
    simp [l, List.head_eq_getElem_zero]
  have hlast : (l.getLast hne).snd = a ⟨0, hm⟩ := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [l, List.getLast_eq_getElem, List.length_ofFn, List.getElem_ofFn]
    have hlast_idx : (⟨m'.succ - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m'.succ) = Fin.last m' :=
      Fin.ext (by simp)
    rw [hlast_idx, finRotate_last]
    rfl
  (Walk.ofDarts l hne hc).copy hhead hlast

private theorem darts_walkOfCyclicallyReduced {m : ℕ} (hm : 0 < m)
    {a : Fin m → V} (ha : G.IsCyclicallyReduced m a) :
    (walkOfCyclicallyReduced hm ha).darts =
      List.ofFn fun i : Fin m => (⟨(a i, a (finRotate m i)), ha.adj i⟩ : G.Dart) := by
  unfold walkOfCyclicallyReduced
  rw [Walk.darts_copy, Walk.darts_ofDarts]

private theorem length_walkOfCyclicallyReduced {m : ℕ} (hm : 0 < m)
    {a : Fin m → V} (ha : G.IsCyclicallyReduced m a) :
    (walkOfCyclicallyReduced hm ha).length = m := by
  rw [← Walk.length_darts, darts_walkOfCyclicallyReduced hm ha, List.length_ofFn]

private theorem isNonBacktrackingCycle_walkOfCyclicallyReduced {m : ℕ} (hm : 0 < m)
    {a : Fin m → V} (ha : G.IsCyclicallyReduced m a) :
    (walkOfCyclicallyReduced hm ha).IsNonBacktrackingCycle := by
  set p := walkOfCyclicallyReduced hm ha
  have hpd : p.darts = List.ofFn fun i : Fin m =>
      (⟨(a i, a (finRotate m i)), ha.adj i⟩ : G.Dart) :=
    darts_walkOfCyclicallyReduced hm ha
  rw [Walk.isNonBacktrackingCycle_iff]
  refine ⟨?_, fun hp => ?_⟩
  · rw [hpd, List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_ofFn] at hk
    simp only [List.getElem_ofFn]
    intro heq
    have hsnd := congrArg (·.snd) heq
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hrot : finRotate m'.succ ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := finRotate_of_lt (by omega)
    simp only [Dart.symm_toProd, Prod.snd_swap] at hsnd
    exact ha.ne_two_step ⟨k, by omega⟩ (hsnd.symm.trans (by rw [hrot]))
  · have hpos : 0 < p.darts.length := by rw [hpd, List.length_ofFn]; exact hm
    have h0 : p.firstDart hp = p.darts[0]'hpos := Walk.firstDart_eq hp hpos
    have hl : p.lastDart hp = p.darts[p.darts.length - 1]'(Nat.sub_lt hpos Nat.one_pos) :=
      Walk.lastDart_eq hp hpos
    intro heq
    have hsnd := congrArg (·.snd) heq
    rw [h0, hl] at hsnd
    simp only [hpd, List.length_ofFn, List.getElem_ofFn, Dart.symm_toProd, Prod.snd_swap] at hsnd
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hlast_idx : (⟨m'.succ - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m'.succ) = Fin.last m' :=
      Fin.ext (by simp)
    have hrot : finRotate m'.succ (Fin.last m') = ⟨0, hm⟩ := finRotate_last
    exact ha.ne_two_step (Fin.last m') ((hlast_idx ▸ hsnd).symm.trans (by rw [hrot]))

private theorem getVert_eq_of_closed_walk {u : V} {p : G.Walk u u} {m : ℕ}
    (hp : p.length = m) (k : Fin m) :
    p.getVert (finRotate m k).val = p.getVert (k.val + 1) := by
  by_cases hlt : k.val + 1 < m
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [finRotate_of_lt (by omega)]
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk : k = Fin.last m' := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hk, finRotate_last, Fin.val_zero, p.getVert_zero, Fin.val_last, ← Nat.succ_eq_add_one,
      ← hp, p.getVert_length]

private theorem isCyclicallyReduced_getVert {u : V} {p : G.Walk u u} {m : ℕ} (hm : 0 < m)
    (hp : p.length = m) (hnb : p.IsNonBacktrackingCycle) :
    G.IsCyclicallyReduced m (fun i : Fin m => p.getVert i.val) := by
  intro i
  have hadj : G.Adj (p.getVert i.val) (p.getVert (finRotate m i).val) := by
    rw [getVert_eq_of_closed_walk hp i]
    exact p.adj_getVert_succ (hp ▸ i.isLt)
  refine ⟨hadj, ?_⟩
  rw [Walk.isNonBacktrackingCycle_iff] at hnb
  have hdart (k : Fin m) :
      p.darts[k.val]'(p.length_darts ▸ hp ▸ k.isLt) =
        ⟨(p.getVert k.val, p.getVert (finRotate m k).val), by
          rw [getVert_eq_of_closed_walk hp k]; exact p.adj_getVert_succ (hp ▸ k.isLt)⟩ := by
    apply Dart.ext
    rw [Walk.darts_getElem_eq_getVert]
    exact Prod.ext rfl (getVert_eq_of_closed_walk hp k).symm
  have hne_dart : p.darts[(finRotate m i).val]'(p.length_darts ▸ hp ▸ (finRotate m i).isLt) ≠
      (p.darts[i.val]'(p.length_darts ▸ hp ▸ i.isLt)).symm := by
    by_cases hlt : i.val + 1 < m
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hrot : finRotate m'.succ i = ⟨i.val + 1, hlt⟩ := finRotate_of_lt (by omega)
      simp only [hrot]
      exact (List.isChain_iff_getElem.mp hnb.1) i.val (by rw [p.length_darts, hp]; exact hlt)
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hi : i = Fin.last m' := Fin.ext (by rw [Fin.val_last]; omega)
      subst hi
      have hnil : ¬ p.Nil := by rw [Walk.not_nil_iff_lt_length, hp]; exact hm
      have hpos : 0 < p.darts.length := by rw [p.length_darts, hp]; exact hm
      have hf : p.firstDart hnil = p.darts[0]'hpos := Walk.firstDart_eq hnil hpos
      have hl : p.lastDart hnil =
          p.darts[(Fin.last m').val]'(p.length_darts ▸ hp ▸ (Fin.last m').isLt) := by
        simpa [Fin.val_last, p.length_darts, hp] using Walk.lastDart_eq hnil hpos
      simp only [finRotate_last, Fin.val_zero]
      rw [← hf, ← hl]
      exact hnb.2 hnil
  intro heq
  apply hne_dart
  rw [hdart (finRotate m i), hdart i]
  exact Dart.ext _ _ (Prod.ext rfl heq.symm)

variable (G)

/-- For `m ≥ 1`, the cyclically reduced sequences of length `m` are in explicit bijection with
the closed non-backtracking cycles of length `m`. -/
noncomputable def cyclicallyReducedEquivNonBacktrackingCycle {m : ℕ} (hm : 0 < m) :
    {a : Fin m → V // G.IsCyclicallyReduced m a} ≃
      {c : Σ u : V, G.Walk u u // c.snd.length = m ∧ c.snd.IsNonBacktrackingCycle} where
  toFun a := ⟨⟨a.val ⟨0, hm⟩, walkOfCyclicallyReduced hm a.property⟩,
    length_walkOfCyclicallyReduced hm a.property,
    isNonBacktrackingCycle_walkOfCyclicallyReduced hm a.property⟩
  invFun c := ⟨fun i => c.val.snd.getVert i.val,
    isCyclicallyReduced_getVert hm c.property.1 c.property.2⟩
  left_inv a := by
    ext i
    have hi : i.val < (walkOfCyclicallyReduced hm a.property).darts.length := by
      rw [Walk.length_darts, length_walkOfCyclicallyReduced hm a.property]
      exact i.isLt
    have hfst := congrArg (·.fst) (Walk.darts_getElem_eq_getVert i.val hi)
    simp only [darts_walkOfCyclicallyReduced hm a.property, List.getElem_ofFn] at hfst
    exact hfst.symm
  right_inv c := by
    rcases c with ⟨⟨u, p⟩, hp, hnb⟩
    apply Subtype.ext
    have hu : p.getVert (⟨0, hm⟩ : Fin m).val = u := p.getVert_zero
    have hsigma : ∀ (v : V), v = u → ∀ (q : G.Walk v v),
        q.darts = p.darts → (⟨v, q⟩ : Σ w : V, G.Walk w w) = ⟨u, p⟩ := by
      rintro v rfl q hq
      exact congrArg (Sigma.mk v) (Walk.darts_injective hq)
    refine hsigma _ hu _ (List.ext_getElem ?_ fun k hk₁ hk₂ => ?_)
    · rw [darts_walkOfCyclicallyReduced, List.length_ofFn, p.length_darts, hp]
    · have hget := Walk.darts_getElem_eq_getVert k hk₂
      simp only [darts_walkOfCyclicallyReduced, List.getElem_ofFn]
      rw [hget]
      have hk' : k < m := by rw [p.length_darts, hp] at hk₂; exact hk₂
      exact Dart.ext _ _ (Prod.ext rfl (getVert_eq_of_closed_walk hp ⟨k, hk'⟩))

variable {G}

private theorem nonBacktrackingDartAdj_of_nonBacktrackingDartSeq {m : ℕ} (hm : 0 < m)
    {d₀ : G.Dart} {s : G.NonBacktrackingDartSeq m d₀ d₀} (i : Fin m) :
    G.NonBacktrackingDartAdj
      ((d₀ :: s.val)[i.val]'(by simp [s.property.1]))
      ((d₀ :: s.val)[(finRotate m i).val]'(by simp [s.property.1])) := by
  rcases s with ⟨l, hl, hc, hb⟩
  by_cases hlt : i.val + 1 < m
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hrot : finRotate m'.succ i = ⟨i.val + 1, hlt⟩ := finRotate_of_lt (by omega)
    simp only [hrot]
    exact (List.isChain_iff_getElem.mp hc) i.val (by simp [hl]; omega)
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hi : i = Fin.last m' := Fin.ext (by rw [Fin.val_last]; omega)
    have hstep := (List.isChain_iff_getElem.mp hc) m' (by simp [hl])
    have hlast : (d₀ :: l)[m'.succ]'(by simp [hl]) = (d₀ :: l)[0]'(by simp) := by
      have hg : (d₀ :: l)[(d₀ :: l).length - 1] = d₀ := by
        rw [← List.getLast_eq_getElem]
        exact hb
      simpa [hl] using hg
    simpa [hi, finRotate_last, hlast] using hstep

private def dartSeqOfCyclicallyReduced {m : ℕ} (hm : 0 < m)
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a}) :
    Σ d : G.Dart, G.NonBacktrackingDartSeq m d d :=
  let dartAt (i : Fin m) : G.Dart := ⟨(a.val i, a.val (finRotate m i)), a.property.adj i⟩
  let d₀ : G.Dart := dartAt ⟨0, hm⟩
  let l : List G.Dart := List.ofFn fun i : Fin m => dartAt (finRotate m i)
  have hself : (finRotate m)^[m] = id := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    ext i
    have hcyc : (finRotate m'.succ)^[m'] i = i + Fin.last m' := by
      simpa [finCycle_apply] using
        (congrFun (finCycle_eq_finRotate_iterate (k := Fin.last m')) i).symm
    have hlast : Fin.last m' + (1 : Fin m'.succ) = 0 := by ext; simp [Fin.add_def]
    rw [Function.iterate_succ_apply', hcyc, finRotate_apply, add_assoc, hlast, add_zero, id_eq]
  have hnth (k : ℕ) (hk : k < m + 1) :
      (d₀ :: l)[k]'(by simp [l]; omega) = dartAt ((finRotate m)^[k] ⟨0, hm⟩) := by
    cases k with
    | zero => rfl
    | succ j =>
      have : NeZero m := ⟨hm.ne'⟩
      have hj : j < m := Nat.lt_of_succ_lt_succ hk
      have hrot : (finRotate m)^[j] ⟨0, hm⟩ = ⟨j, hj⟩ := by
        have hcyc := congrFun (finCycle_eq_finRotate_iterate (k := (⟨j, hj⟩ : Fin m))) ⟨0, hm⟩
        simpa [finCycle_apply] using hcyc.symm
      rw [List.getElem_cons_succ, List.getElem_ofFn, Function.iterate_succ_apply', hrot]
  have hc : (d₀ :: l).IsChain G.NonBacktrackingDartAdj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_cons, List.length_ofFn, l] at hk
    rw [hnth k (by omega), hnth (k + 1) (by omega), Function.iterate_succ_apply']
    exact ⟨rfl, fun heq => a.property.ne_two_step _ (congrArg (·.snd) heq).symm⟩
  have hb : (d₀ :: l).getLast (List.cons_ne_nil d₀ l) = d₀ := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_cons, List.length_ofFn, Nat.add_sub_cancel, l]
    rw [hnth m (Nat.lt_succ_self m), hself, id_eq]
  ⟨d₀, l, List.length_ofFn, hc, hb⟩

private def cyclicallyReducedOfDartSeq {m : ℕ} (hm : 0 < m)
    (s : Σ d : G.Dart, G.NonBacktrackingDartSeq m d d) :
    {a : Fin m → V // G.IsCyclicallyReduced m a} :=
  ⟨fun i => ((s.fst :: s.snd.val)[i.val]'(by simp [s.snd.property.1])).fst, by
    intro i
    have hadj := nonBacktrackingDartAdj_of_nonBacktrackingDartSeq hm (s := s.snd) i
    have hsnd := nonBacktrackingDartAdj_of_nonBacktrackingDartSeq hm (s := s.snd) (finRotate m i)
    refine ⟨?_, fun heq => ?_⟩
    · dsimp only
      rw [← hadj.1]
      exact ((s.fst :: s.snd.val)[i.val]'(by simp [s.snd.property.1])).adj
    · apply hadj.2
      apply Dart.ext
      exact Prod.ext hadj.1.symm (hsnd.1.trans heq.symm)⟩

private theorem cyclicallyReducedOfDartSeq_dartSeqOfCyclicallyReduced {m : ℕ} (hm : 0 < m)
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a}) :
    cyclicallyReducedOfDartSeq hm (dartSeqOfCyclicallyReduced hm a) = a := by
  ext i
  rcases i with ⟨_ | j, hj⟩
  · rfl
  · have : NeZero m := ⟨hm.ne'⟩
    have hji : (finRotate m)^[j + 1] ⟨0, hm⟩ = ⟨j + 1, hj⟩ := by
      have hcyc := congrFun (finCycle_eq_finRotate_iterate (k := (⟨j + 1, hj⟩ : Fin m))) ⟨0, hm⟩
      simpa [finCycle_apply] using hcyc.symm
    have hcyc : (finRotate m)^[j] ⟨0, hm⟩ = ⟨j, by omega⟩ := by
      have h := congrFun (finCycle_eq_finRotate_iterate (k := (⟨j, by omega⟩ : Fin m))) ⟨0, hm⟩
      simpa [finCycle_apply] using h.symm
    have hrot : finRotate m ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
      rw [← hji, Function.iterate_succ_apply', hcyc]
    simp only [cyclicallyReducedOfDartSeq, dartSeqOfCyclicallyReduced,
      List.getElem_cons_succ, List.getElem_ofFn, hrot]

private theorem dartSeqOfCyclicallyReduced_cyclicallyReducedOfDartSeq {m : ℕ} (hm : 0 < m)
    (s : Σ d : G.Dart, G.NonBacktrackingDartSeq m d d) :
    dartSeqOfCyclicallyReduced hm (cyclicallyReducedOfDartSeq hm s) = s := by
  rcases s with ⟨d₀, l, hl, hc, hb⟩
  have h_at (k : Fin m) :
      ((d₀ :: l)[k.val]'(by simp [hl])).snd =
        ((d₀ :: l)[(finRotate m k).val]'(by simp [hl])).fst :=
    (nonBacktrackingDartAdj_of_nonBacktrackingDartSeq hm (s := ⟨l, hl, hc, hb⟩) k).1
  have hd₀ : d₀ = ⟨((d₀ :: l)[0].fst,
      ((d₀ :: l)[(finRotate m ⟨0, hm⟩).val]'(by simp [hl])).fst),
      by rw [← h_at ⟨0, hm⟩]; exact d₀.adj⟩ :=
    Dart.ext _ _ (Prod.ext rfl (h_at ⟨0, hm⟩))
  have heq_sigma : ∀ {d₁ d₂ : G.Dart}, d₁ = d₂ →
      ∀ (x : G.NonBacktrackingDartSeq m d₁ d₁) (y : G.NonBacktrackingDartSeq m d₂ d₂),
      x.val = y.val → (⟨d₁, x⟩ : Σ d : G.Dart, G.NonBacktrackingDartSeq m d d) = ⟨d₂, y⟩ := by
    rintro d₁ d₂ rfl x y hxy
    exact congrArg (Sigma.mk d₁) (Subtype.ext hxy)
  refine heq_sigma hd₀.symm _ _ (List.ext_getElem (by simp [hl]) fun k hk₁ hk₂ => ?_)
  simp only [cyclicallyReducedOfDartSeq, List.getElem_ofFn]
  have hk_lt : k < m := by rw [hl] at hk₂; exact hk₂
  have hget : l[k]'hk₂ = (d₀ :: l)[k + 1]'(by rw [List.length_cons, hl]; omega) := rfl
  have hrot : (d₀ :: l)[(finRotate m ⟨k, hk_lt⟩).val]'(by simp [hl]) =
      (d₀ :: l)[k + 1]'(by rw [List.length_cons, hl]; omega) := by
    by_cases hlt : k + 1 < m
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      simp [finRotate_of_lt (by omega : k < m')]
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hkm : k = m' := by omega
      have hlast : (d₀ :: l)[m'.succ]'(by rw [List.length_cons, hl]; exact Nat.lt_succ_self _) =
          (d₀ :: l)[0]'(by simp) := by
        have hg : (d₀ :: l)[(d₀ :: l).length - 1] = d₀ := by
          rw [← List.getLast_eq_getElem]
          exact hb
        simpa [hl] using hg
      have hrot_last : finRotate m'.succ ⟨k, hk_lt⟩ = 0 := by
        have : (⟨k, hk_lt⟩ : Fin m'.succ) = Fin.last m' := Fin.ext hkm
        rw [this, finRotate_last]
      simp only [hrot_last, Fin.val_zero]
      simpa [hkm] using hlast.symm
  rw [hget, ← hrot]
  exact Dart.ext _ _ (Prod.ext rfl (h_at (finRotate m ⟨k, hk_lt⟩)).symm)

private def cyclicallyReducedEquivNonBacktrackingDartSeq {m : ℕ} (hm : 0 < m) :
    {a : Fin m → V // G.IsCyclicallyReduced m a} ≃
      Σ d : G.Dart, G.NonBacktrackingDartSeq m d d where
  toFun := dartSeqOfCyclicallyReduced hm
  invFun := cyclicallyReducedOfDartSeq hm
  left_inv := cyclicallyReducedOfDartSeq_dartSeqOfCyclicallyReduced hm
  right_inv := dartSeqOfCyclicallyReduced_cyclicallyReducedOfDartSeq hm

variable (G)

/-- For `m ≥ 1` on a finite vertex type, the number of cyclically reduced sequences of length `m`
equals the number `N_m` of closed non-backtracking walks of length `m`
(`SimpleGraph.closedNonBacktrackingCount`). -/
theorem cyclicallyReducedCount_eq [Finite V] {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = G.closedNonBacktrackingCount m := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have htr := G.trace_hashimotoMatrix_pow (R := ℕ) hm.ne'
  rw [Nat.cast_id] at htr
  rw [cyclicallyReducedCount_def, Nat.card_congr (cyclicallyReducedEquivNonBacktrackingDartSeq hm),
    Nat.card_sigma, ← htr, Matrix.trace]
  simp_rw [Matrix.diag_apply, hashimotoMatrix_pow_apply, Nat.cast_id]

/-- For `m ≠ 0`, the trace of `B ^ m` equals the number of cyclically reduced sequences of
length `m`. -/
theorem trace_hashimotoMatrix_pow_eq_cyclicallyReducedCount [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [Semiring R] {m : ℕ} (hm : m ≠ 0) :
    (G.hashimotoMatrix R ^ m).trace = G.cyclicallyReducedCount m := by
  rw [G.trace_hashimotoMatrix_pow hm, G.cyclicallyReducedCount_eq (Nat.pos_of_ne_zero hm)]

end WalkBijection

/-! ### Minimal periods and primitive sequence counting -/

section Counting

variable {G}

private theorem isCyclicallyReduced_repeat {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (hdm : d ∣ m)
    {b : Fin d → V} :
    G.IsCyclicallyReduced m (fun i : Fin m => b ⟨i.val % d, Nat.mod_lt _ hd⟩) ↔
      G.IsCyclicallyReduced d b := by
  have hmod_rot (i : Fin m) :
      (⟨(finRotate m i).val % d, Nat.mod_lt _ hd⟩ : Fin d) =
        finRotate d ⟨i.val % d, Nat.mod_lt _ hd⟩ := by
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero d := ⟨hd.ne'⟩
    rw [finRotate_apply, finRotate_apply]
    ext
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_mod_of_dvd _ hdm, Nat.add_mod, Nat.mod_mod_of_dvd 1 hdm, ← Nat.add_mod,
      ← Nat.add_mod_mod]
  constructor
  · intro h j
    have hi := h ⟨j.val, j.isLt.trans_le (Nat.le_of_dvd hm hdm)⟩
    have hmod_j : (⟨j.val % d, Nat.mod_lt _ hd⟩ : Fin d) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simpa only [hmod_rot, hmod_j] using hi
  · intro h i
    simpa only [hmod_rot] using h ⟨i.val % d, Nat.mod_lt _ hd⟩

private theorem isCyclicallyReduced_repeat_castLE_eq {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hdm : d ∣ m) (a : {a : Fin m → V // G.IsCyclicallyReduced m a})
    (hper : Function.IsPeriodicPt (fun x : Fin m → V => x ∘ finRotate m) d a.val) (i : Fin m) :
    a.val (Fin.castLE (Nat.le_of_dvd hm hdm) ⟨i.val % d, Nat.mod_lt _ hd⟩) = a.val i := by
  have : NeZero m := ⟨hm.ne'⟩
  have hrot_iter (k : ℕ) (x : Fin m → V) :
      (fun y : Fin m → V => y ∘ finRotate m)^[k] x = x ∘ (finRotate m)^[k] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_assoc, ← Function.iterate_succ]
  have hmul := hper.mul_const (i.val / d)
  have hrot_val (n : ℕ) (x : Fin m) : ((finRotate m)^[n] x).val = (x.val + n) % m := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt x.isLt]
    | succ n ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one',
        Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hstep : (finRotate m)^[d * (i.val / d)]
      (Fin.castLE (Nat.le_of_dvd hm hdm) ⟨i.val % d, Nat.mod_lt _ hd⟩) = i := by
    ext
    rw [hrot_val, Fin.val_castLE]
    have hsum : i.val % d + d * (i.val / d) = i.val := by rw [Nat.add_comm, Nat.div_add_mod]
    rw [hsum, Nat.mod_eq_of_lt i.isLt]
  conv_lhs => rw [← hmul.eq, hrot_iter, Function.comp_apply, hstep]

private theorem isCyclicallyReduced_repeat_comp_iff {d m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hdm : d ∣ m) (b : {b : Fin d → V // G.IsCyclicallyReduced d b}) (k : ℕ) :
    (fun i : Fin m => b.val ⟨i.val % d, Nat.mod_lt _ hd⟩) ∘ (finRotate m)^[k] =
      (fun i : Fin m => b.val ⟨i.val % d, Nat.mod_lt _ hd⟩) ↔
      b.val ∘ (finRotate d)^[k] = b.val := by
  have hmod_rot (x : Fin m) :
      (⟨(finRotate m x).val % d, Nat.mod_lt _ hd⟩ : Fin d) =
        finRotate d ⟨x.val % d, Nat.mod_lt _ hd⟩ := by
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero d := ⟨hd.ne'⟩
    rw [finRotate_apply, finRotate_apply]
    ext
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_mod_of_dvd _ hdm, Nat.add_mod, Nat.mod_mod_of_dvd 1 hdm, ← Nat.add_mod,
      ← Nat.add_mod_mod]
  have hmod_rot_iter (k : ℕ) (i : Fin m) :
      (⟨((finRotate m)^[k] i).val % d, Nat.mod_lt _ hd⟩ : Fin d) =
        (finRotate d)^[k] ⟨i.val % d, Nat.mod_lt _ hd⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hmod_rot, ih]
  constructor
  · intro h
    ext j
    have hi := congrFun h ⟨j.val, j.isLt.trans_le (Nat.le_of_dvd hm hdm)⟩
    simpa only [Function.comp_apply, hmod_rot_iter, Nat.mod_eq_of_lt j.isLt] using hi
  · intro h
    ext i
    simpa only [Function.comp_apply, hmod_rot_iter] using
      congrFun h ⟨i.val % d, Nat.mod_lt _ hd⟩

private theorem isCyclicallyReduced_rot_iterate {m : ℕ} (k : ℕ)
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a}) :
    (fun x : Fin m → V => x ∘ finRotate m)^[k] a.val = a.val ∘ (finRotate m)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.comp_assoc, ← Function.iterate_succ]

private theorem isCyclicallyReduced_isPeriodicPt_length {m : ℕ}
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a}) :
    Function.IsPeriodicPt (fun x : Fin m → V => x ∘ finRotate m) m a.val := by
  have hfin : (finRotate m)^[m] = id := by
    cases m with
    | zero => rfl
    | succ n =>
      ext i
      have hcyc : (finRotate (n + 1))^[n] i = i + Fin.last n := by
        simpa [finCycle_apply] using
          (congrFun (finCycle_eq_finRotate_iterate (k := Fin.last n)) i).symm
      have hlast : Fin.last n + (1 : Fin (n + 1)) = 0 := by ext; simp [Fin.add_def]
      rw [Function.iterate_succ_apply', hcyc, finRotate_apply, add_assoc, hlast, add_zero, id_eq]
  rw [Function.IsPeriodicPt, Function.IsFixedPt, isCyclicallyReduced_rot_iterate, hfin,
    Function.comp_id]

private theorem isCyclicallyReduced_minimalPeriod_eq {m : ℕ} (hm : 0 < m)
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}) :
    Function.minimalPeriod (fun x : Fin m → V => x ∘ finRotate m) a.val = m := by
  have hper := isCyclicallyReduced_isPeriodicPt_length ⟨a.val, a.property.1⟩
  apply le_antisymm (hper.minimalPeriod_le hm)
  by_contra hlt
  have hpt := Function.iterate_minimalPeriod (f := fun x : Fin m → V => x ∘ finRotate m)
    (x := a.val)
  rw [isCyclicallyReduced_rot_iterate _ ⟨a.val, a.property.1⟩] at hpt
  exact a.property.2 _ (hper.minimalPeriod_pos hm) (not_le.mp hlt) hpt

private noncomputable def sigmaPrimitiveOfCyclicallyReduced {m : ℕ} (hm : 0 < m)
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a}) :
    Σ d : m.divisors, {b : Fin d.val → V // G.IsCyclicallyReduced d.val b ∧
      ∀ k, 0 < k → k < d.val → b ∘ (finRotate d.val)^[k] ≠ b} :=
  let rot (x : Fin m → V) : Fin m → V := x ∘ finRotate m
  have hper_m : Function.IsPeriodicPt rot m a.val := isCyclicallyReduced_isPeriodicPt_length a
  let d := Function.minimalPeriod rot a.val
  have hdm : d ∣ m := hper_m.minimalPeriod_dvd
  have hd : 0 < d := hper_m.minimalPeriod_pos hm
  let b : Fin d → V := fun j => a.val (Fin.castLE (Nat.le_of_dvd hm hdm) j)
  have hba : (fun i : Fin m => b ⟨i.val % d, Nat.mod_lt _ hd⟩) = a.val :=
    funext (isCyclicallyReduced_repeat_castLE_eq hm hd hdm a
      (Function.isPeriodicPt_minimalPeriod rot a.val))
  have hb_cr : G.IsCyclicallyReduced d b :=
    (isCyclicallyReduced_repeat hm hd hdm).mp (hba.symm ▸ a.property)
  ⟨⟨d, Nat.mem_divisors.mpr ⟨hdm, hm.ne'⟩⟩, ⟨b, hb_cr, fun k hk₀ hkd hk => by
    rw [← isCyclicallyReduced_repeat_comp_iff hm hd hdm ⟨b, hb_cr⟩ k, hba] at hk
    have hpt : Function.IsPeriodicPt rot k a.val := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, isCyclicallyReduced_rot_iterate k a]
      exact hk
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk₀.ne' hkd hpt⟩⟩

private theorem sigmaPrimitiveOfCyclicallyReduced_right_inv {m : ℕ} (hm : 0 < m)
    (p : Σ d : m.divisors, {b : Fin d.val → V // G.IsCyclicallyReduced d.val b ∧
      ∀ k, 0 < k → k < d.val → b ∘ (finRotate d.val)^[k] ≠ b}) :
    sigmaPrimitiveOfCyclicallyReduced hm
      ⟨fun i => p.snd.val ⟨i.val % p.fst.val, Nat.mod_lt _ (Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp p.fst.property).1 hm)⟩,
        (isCyclicallyReduced_repeat hm (Nat.pos_of_dvd_of_pos
          (Nat.mem_divisors.mp p.fst.property).1 hm)
          (Nat.mem_divisors.mp p.fst.property).1).mpr p.snd.property.1⟩ = p := by
  rcases p with ⟨⟨d, hd_mem⟩, ⟨b, hb_cr, hb_prim⟩⟩
  have hdm : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
  let rot (x : Fin m → V) : Fin m → V := x ∘ finRotate m
  let rep : Fin m → V := fun i => b ⟨i.val % d, Nat.mod_lt _ hd⟩
  have hrep_cr : G.IsCyclicallyReduced m rep := (isCyclicallyReduced_repeat hm hd hdm).mpr hb_cr
  have hper_m : Function.IsPeriodicPt rot m rep :=
    isCyclicallyReduced_isPeriodicPt_length ⟨rep, hrep_cr⟩
  have hper : Function.minimalPeriod rot rep = d := by
    apply le_antisymm
    · apply Function.IsPeriodicPt.minimalPeriod_le hd
      rw [Function.IsPeriodicPt, Function.IsFixedPt,
        isCyclicallyReduced_rot_iterate d ⟨rep, hrep_cr⟩,
        isCyclicallyReduced_repeat_comp_iff hm hd hdm ⟨b, hb_cr⟩ d]
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt,
        isCyclicallyReduced_rot_iterate d ⟨b, hb_cr⟩] using
        (isCyclicallyReduced_isPeriodicPt_length ⟨b, hb_cr⟩).eq
    · by_contra hlt
      have hpt := Function.iterate_minimalPeriod (f := rot) (x := rep)
      rw [isCyclicallyReduced_rot_iterate _ ⟨rep, hrep_cr⟩,
        isCyclicallyReduced_repeat_comp_iff hm hd hdm ⟨b, hb_cr⟩] at hpt
      exact hb_prim _ (hper_m.minimalPeriod_pos hm) (not_le.mp hlt) hpt
  have hfst : (⟨Function.minimalPeriod rot rep,
      Nat.mem_divisors.mpr ⟨hper_m.minimalPeriod_dvd, hm.ne'⟩⟩ : m.divisors) = ⟨d, hd_mem⟩ :=
    Subtype.ext hper
  have heq_sigma : ∀ {d₁ d₂ : m.divisors} (hd_eq : d₁ = d₂)
      (x : {f : Fin d₁.val → V // G.IsCyclicallyReduced d₁.val f ∧
        ∀ k, 0 < k → k < d₁.val → f ∘ (finRotate d₁.val)^[k] ≠ f})
      (y : {f : Fin d₂.val → V // G.IsCyclicallyReduced d₂.val f ∧
        ∀ k, 0 < k → k < d₂.val → f ∘ (finRotate d₂.val)^[k] ≠ f}),
      (∀ i : Fin d₁.val, x.val i = y.val ⟨i.val, hd_eq ▸ i.isLt⟩) →
      (⟨d₁, x⟩ : Σ t : m.divisors, {f : Fin t.val → V // G.IsCyclicallyReduced t.val f ∧
        ∀ k, 0 < k → k < t.val → f ∘ (finRotate t.val)^[k] ≠ f}) = ⟨d₂, y⟩ := by
    rintro d₁ d₂ rfl x y hxy; exact congrArg (Sigma.mk d₁) (Subtype.ext (funext hxy))
  exact heq_sigma hfst _ _ fun i => by
    have hi : i.val < d := by rw [← hper]; exact i.isLt
    simp [rep, Nat.mod_eq_of_lt hi]

private noncomputable def cyclicallyReducedEquivSigmaPrimitive {m : ℕ} (hm : 0 < m) :
    {a : Fin m → V // G.IsCyclicallyReduced m a} ≃
      Σ d : m.divisors, {b : Fin d.val → V // G.IsCyclicallyReduced d.val b ∧
        ∀ k, 0 < k → k < d.val → b ∘ (finRotate d.val)^[k] ≠ b} where
  toFun := sigmaPrimitiveOfCyclicallyReduced hm
  invFun p :=
    let d := p.fst.val
    have hdm : d ∣ m := (Nat.mem_divisors.mp p.fst.property).1
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
    ⟨fun i => p.snd.val ⟨i.val % d, Nat.mod_lt _ hd⟩,
      (isCyclicallyReduced_repeat hm hd hdm).mpr p.snd.property.1⟩
  left_inv a := by
    ext i
    have hper_m := isCyclicallyReduced_isPeriodicPt_length a
    exact isCyclicallyReduced_repeat_castLE_eq hm (hper_m.minimalPeriod_pos hm)
      hper_m.minimalPeriod_dvd a
      (Function.isPeriodicPt_minimalPeriod (fun x : Fin m → V => x ∘ finRotate m) a.val) i
  right_inv := sigmaPrimitiveOfCyclicallyReduced_right_inv hm

variable (G)

private theorem isCyclicallyReduced_primitive_comp_finRotate_iterate {m : ℕ} (hm : 0 < m)
    (a : {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}) (k : ℕ) :
    ∀ d, 0 < d → d < m → (a.val ∘ (finRotate m)^[k]) ∘ (finRotate m)^[d] ≠
      a.val ∘ (finRotate m)^[k] := by
  intro d hd₀ hdm h
  let rot (x : Fin m → V) : Fin m → V := x ∘ finRotate m
  have hper := isCyclicallyReduced_isPeriodicPt_length ⟨a.val, a.property.1⟩
  have hpt : Function.IsPeriodicPt rot d (rot^[k] a.val) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt,
      isCyclicallyReduced_rot_iterate k ⟨a.val, a.property.1⟩,
      isCyclicallyReduced_rot_iterate d ⟨a.val ∘ (finRotate m)^[k],
        a.property.1.comp_finRotate_iterate k⟩]
    exact h
  have hdvd := hpt.minimalPeriod_dvd
  rw [Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hm hper),
    isCyclicallyReduced_minimalPeriod_eq hm a] at hdvd
  exact absurd (Nat.le_of_dvd hd₀ hdvd) (not_le.mpr hdm)

private theorem card_primeCycle_fiber {m : ℕ} (hm : 0 < m) (c : G.PrimeCycle m) :
    Nat.card {x : {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} // PrimeCycle.mk G x = c} = m := by
  let S := {a : Fin m → V // G.IsCyclicallyReduced m a ∧
    ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}
  let rot (x : Fin m → V) : Fin m → V := x ∘ finRotate m
  let a₀ : S := Quotient.out c
  have ha₀ : PrimeCycle.mk G a₀ = c := Quotient.out_eq c
  have hper_a₀ : Function.IsPeriodicPt rot m a₀.val :=
    isCyclicallyReduced_isPeriodicPt_length ⟨a₀.val, a₀.property.1⟩
  have hmin_a₀ : Function.minimalPeriod rot a₀.val = m :=
    isCyclicallyReduced_minimalPeriod_eq hm a₀
  let φ : Fin m → {x : S // PrimeCycle.mk G x = c} := fun k =>
    ⟨⟨a₀.val ∘ (finRotate m)^[k.val], a₀.property.1.comp_finRotate_iterate k.val,
      isCyclicallyReduced_primitive_comp_finRotate_iterate G hm a₀ k.val⟩,
      (Quotient.sound ((primeCycleSetoid G m).symm ⟨k.val, rfl⟩)).trans ha₀⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro k₁ k₂ h
      have heq : rot^[k₁.val] a₀.val = rot^[k₂.val] a₀.val := by
        rw [isCyclicallyReduced_rot_iterate _ ⟨a₀.val, a₀.property.1⟩,
          isCyclicallyReduced_rot_iterate _ ⟨a₀.val, a₀.property.1⟩]
        exact congrArg (fun z => z.val.val) h
      have hk₁ : k₁.val < Function.minimalPeriod rot a₀.val := by rw [hmin_a₀]; exact k₁.isLt
      have hk₂ : k₂.val < Function.minimalPeriod rot a₀.val := by rw [hmin_a₀]; exact k₂.isLt
      exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk₁ hk₂).mp heq)
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := (PrimeCycle.mk_eq_mk_iff G a₀ x).mp (ha₀.trans hx.symm)
      refine ⟨⟨k % m, Nat.mod_lt k hm⟩, Subtype.ext (Subtype.ext ?_)⟩
      have hrot_mod : a₀.val ∘ (finRotate m)^[k % m] = a₀.val ∘ (finRotate m)^[k] := by
        rw [← isCyclicallyReduced_rot_iterate _ ⟨a₀.val, a₀.property.1⟩,
          ← isCyclicallyReduced_rot_iterate _ ⟨a₀.val, a₀.property.1⟩,
          hper_a₀.iterate_mod_apply k]
      exact hrot_mod.trans hk
  rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_fin]

/-- Cyclic rotation on `Fin m` acts freely on primitive cyclically reduced sequences of length
`m ≥ 1`, so every prime cycle has `m` representatives and `P_m = m * |PrimeCycle G m|`. -/
theorem primitiveCount_eq_mul_card_primeCycle {m : ℕ} (hm : 0 < m) :
    G.primitiveCount m = m * Nat.card (G.PrimeCycle m) := by
  let S := {a : Fin m → V // G.IsCyclicallyReduced m a ∧
    ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a}
  by_cases hfin : Finite (G.PrimeCycle m)
  · have : Fintype (G.PrimeCycle m) := Fintype.ofFinite _
    have (c : G.PrimeCycle m) : Finite {x : S // PrimeCycle.mk G x = c} :=
      Nat.finite_of_card_ne_zero (by rw [card_primeCycle_fiber G hm c]; exact hm.ne')
    have : Finite S := Finite.of_equiv _ (Equiv.sigmaFiberEquiv (PrimeCycle.mk G))
    have hcard : Nat.card S = ∑ c : G.PrimeCycle m, Nat.card {x : S // PrimeCycle.mk G x = c} := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv (PrimeCycle.mk G)).symm
    rw [primitiveCount_def, hcard, Finset.sum_congr rfl fun c _ => card_primeCycle_fiber G hm c,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
  · have : Infinite (G.PrimeCycle m) := not_finite_iff_infinite.mp hfin
    have : Infinite S := Infinite.of_surjective _ (PrimeCycle.mk_surjective G)
    rw [primitiveCount_def, Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite, mul_zero]

/-- The number of prime cycles of length `m ≥ 1` is `P_m / m`. -/
theorem card_primeCycle_eq_primitiveCount_div {m : ℕ} (hm : 0 < m) :
    Nat.card (G.PrimeCycle m) = G.primitiveCount m / m := by
  rw [G.primitiveCount_eq_mul_card_primeCycle hm, Nat.mul_div_cancel_left _ hm]

/-- For `m ≥ 1`, `m ∣ P_m`. -/
theorem dvd_primitiveCount {m : ℕ} (hm : 0 < m) : m ∣ G.primitiveCount m :=
  ⟨Nat.card (G.PrimeCycle m), G.primitiveCount_eq_mul_card_primeCycle hm⟩

section Finite

variable [Finite V]

/-- For `m ≥ 1` on a finite vertex type, `N_m = ∑_{d ∣ m} P_d`. -/
theorem cyclicallyReducedCount_eq_sum_divisors {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = ∑ d ∈ m.divisors, G.primitiveCount d := by
  rw [cyclicallyReducedCount_def, Nat.card_congr (cyclicallyReducedEquivSigmaPrimitive hm),
    Nat.card_sigma, ← Finset.sum_coe_sort m.divisors]
  rfl

/-- For `m ≥ 1` on a finite vertex type, `N_m = ∑_{d ∣ m} P_d` and `m ∣ P_m`. -/
theorem cyclicallyReducedCount_eq_sum_primitiveCount {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = ∑ d ∈ m.divisors, G.primitiveCount d ∧
      m ∣ G.primitiveCount m :=
  ⟨G.cyclicallyReducedCount_eq_sum_divisors hm, G.dvd_primitiveCount hm⟩

end Finite

end Counting

/-! ### Acyclic graphs -/

section Acyclic

variable {G}

private theorem isEmpty_cyclicallyReduced_of_isAcyclic (hG : G.IsAcyclic) {m : ℕ} (hm : 0 < m) :
    IsEmpty {a : Fin m → V // G.IsCyclicallyReduced m a} := by
  refine ⟨fun a => ?_⟩
  set c := G.cyclicallyReducedEquivNonBacktrackingCycle hm a
  have hpath : c.val.snd.IsPath :=
    (hG.isPath_iff_isChain_darts c.val.snd).mpr
      ((Walk.isNonBacktrackingCycle_iff c.val.snd).mp c.property.2).1
  have hsub := hG.subsingleton_path c.val.fst c.val.fst
  have heq : (⟨c.val.snd, hpath⟩ : G.Path c.val.fst c.val.fst) = Path.nil :=
    hsub.elim _ _
  have hnil : c.val.snd = Walk.nil := congrArg Subtype.val heq
  have hlen := c.property.1
  rw [hnil, Walk.length_nil] at hlen
  omega

/-- An acyclic graph has no cyclically reduced sequences of positive length. -/
theorem IsAcyclic.cyclicallyReducedCount_eq_zero (hG : G.IsAcyclic) {m : ℕ} (hm : 0 < m) :
    G.cyclicallyReducedCount m = 0 := by
  have := isEmpty_cyclicallyReduced_of_isAcyclic hG hm
  rw [cyclicallyReducedCount_def]
  exact Nat.card_of_isEmpty

/-- An acyclic graph has no primitive cyclically reduced sequences of positive length. -/
theorem IsAcyclic.primitiveCount_eq_zero (hG : G.IsAcyclic) {m : ℕ} (hm : 0 < m) :
    G.primitiveCount m = 0 := by
  have hemp := isEmpty_cyclicallyReduced_of_isAcyclic hG hm
  have : IsEmpty {a : Fin m → V // G.IsCyclicallyReduced m a ∧
      ∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a} :=
    ⟨fun ⟨a, ha, _⟩ => hemp.false ⟨a, ha⟩⟩
  rw [primitiveCount_def]
  exact Nat.card_of_isEmpty

/-- The Ihara zeta function of an acyclic finite graph is `1`. -/
theorem IsAcyclic.iharaZeta_eq_one [Finite V] (hG : G.IsAcyclic) : G.iharaZeta = 1 := by
  rw [iharaZeta_def]
  have hmk : (PowerSeries.mk fun m ↦ (G.closedNonBacktrackingCount m : ℚ) / m) = 0 := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hc : G.closedNonBacktrackingCount m = 0 := by
        rw [← G.cyclicallyReducedCount_eq (Nat.pos_of_ne_zero hm)]
        exact hG.cyclicallyReducedCount_eq_zero (Nat.pos_of_ne_zero hm)
      simp [hc]
  rw [hmk, subst_zero_eq_C_constantCoeff]
  simp

end Acyclic

/-! ### The Euler product -/

section EulerProduct

private theorem logOf_prod_invOfUnit_primitiveCount (M : ℕ) :
    logOf (∏ d ∈ Finset.Icc 1 M,
        invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d)) =
      ∑ d ∈ Finset.Icc 1 M, if hd : d = 0 then 0 else (G.primitiveCount d / d) •
        expand d hd (PowerSeries.mk fun n : ℕ => ((n : ℚ)⁻¹ : ℚ)) := by
  have hconst_inv (d : ℕ) : constantCoeff (invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1) = 1 := by
    simp [constantCoeff_invOfUnit]
  have hconst_fac : ∀ d ∈ Finset.Icc 1 M,
      constantCoeff (invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d)) = 1 := by
    intro d _; rw [map_pow, hconst_inv, one_pow]
  have hlog_inv (d : ℕ) (hd : d ≠ 0) :
      logOf (invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1) =
        expand d hd (PowerSeries.mk fun n : ℕ => ((n : ℚ)⁻¹ : ℚ)) := by
    have h1 : constantCoeff (1 - (X : ℚ⟦X⟧) ^ d) = 1 := by simp [hd]
    have hlog := logOf_mul h1 (hconst_inv d)
    rw [mul_invOfUnit _ 1 h1, logOf_one] at hlog
    have hlog1 : logOf (1 - (X : ℚ⟦X⟧) ^ d) =
        -expand d hd (PowerSeries.mk fun n : ℕ => ((n : ℚ)⁻¹ : ℚ)) := by
      have h := logOf_one_sub_C_mul_X_pow (1 : ℚ) hd
      simp only [map_one, one_mul] at h
      rw [h, ← map_neg]; congr 1; ext n; simp [smul_eq_mul]
    rw [eq_neg_of_add_eq_zero_right hlog.symm, hlog1, neg_neg]
  rw [logOf_prod hconst_fac]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := by rw [Finset.mem_Icc] at hd; omega
  have hpow : invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d) =
      ∏ _ ∈ Finset.range (G.primitiveCount d / d), invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 := by
    rw [Finset.prod_const, Finset.card_range]
  simp only [hd0, ↓reduceDIte]
  rw [hpow, logOf_prod (fun _ _ => hconst_inv d), Finset.sum_const, Finset.card_range,
    hlog_inv d hd0]

variable [Finite V]

private theorem trunc_logOf_iharaZeta_eq (M : ℕ) :
    trunc (M + 1) (logOf G.iharaZeta) = trunc (M + 1) (logOf (∏ d ∈ Finset.Icc 1 M,
      invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d))) := by
  have hP0 : constantCoeff (∏ d ∈ Finset.Icc 1 M,
      invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d)) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun d _ => by simp [constantCoeff_invOfUnit]
  rw [trunc_eq_trunc_iff]
  intro m hm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (constantCoeff_iharaZeta G),
      constantCoeff_logOf hP0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_le : m ≤ M := Nat.lt_succ_iff.mp hm
    rw [logOf_iharaZeta, coeff_mk, logOf_prod_invOfUnit_primitiveCount G M, map_sum]
    have hterm : ∀ d ∈ Finset.Icc 1 M,
        coeff m (if hd : d = 0 then (0 : ℚ⟦X⟧) else (G.primitiveCount d / d) •
          expand d hd (PowerSeries.mk fun n : ℕ => ((n : ℚ)⁻¹ : ℚ))) =
          if d ∣ m then (G.primitiveCount d : ℚ) / m else 0 := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      simp only [hd_pos.ne', ↓reduceDIte]
      rw [map_nsmul, nsmul_eq_mul, coeff_expand]
      split_ifs with hdvd
      · have hdP : d ∣ G.primitiveCount d := G.dvd_primitiveCount hd_pos
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        rw [coeff_mk, Nat.cast_div hdP hdq, Nat.cast_div hdvd hdq, inv_div]
        field_simp
      · simp
    have hfilt : (Finset.Icc 1 M).filter (· ∣ m) = m.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hdvd⟩ => ⟨hdvd, hm0⟩,
        fun ⟨hdvd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm_pos,
          (Nat.le_of_dvd hm_pos hdvd).trans hm_le⟩, hdvd⟩⟩
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, ← Finset.sum_div,
      ← Nat.cast_sum, ← G.cyclicallyReducedCount_eq_sum_divisors hm_pos,
      G.cyclicallyReducedCount_eq hm_pos]

/-- **The Euler product of the Ihara zeta function.** Modulo `u ^ (M + 1)`, the Ihara zeta
function agrees with the product `∏_{d = 1}^{M} (1 - u ^ d) ^ (- P_d / d)`, where `P_d / d` is
the number of prime cycles of length `d`. -/
theorem trunc_iharaZeta (M : ℕ) :
    PowerSeries.trunc (M + 1) G.iharaZeta =
      PowerSeries.trunc (M + 1) (∏ d ∈ Finset.Icc 1 M,
        PowerSeries.invOfUnit (1 - (PowerSeries.X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d)) := by
  set P : ℚ⟦X⟧ := ∏ d ∈ Finset.Icc 1 M,
    invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d)
  have hP0 : constantCoeff P = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun d _ => by simp [constantCoeff_invOfUnit]
  rw [← subst_exp_logOf (constantCoeff_iharaZeta G), ← subst_exp_logOf hP0, trunc_eq_trunc_iff]
  intro k hk
  rw [← coeff_trunc_comp_trunc (exp ℚ) (constantCoeff_logOf (constantCoeff_iharaZeta G)) hk hk,
    trunc_logOf_iharaZeta_eq G M, coeff_trunc_comp_trunc (exp ℚ) (constantCoeff_logOf hP0) hk hk]

/-- Modulo `u ^ (M + 1)`, the Ihara zeta function equals the Euler product over the prime cycles
of length at most `M`. -/
theorem trunc_iharaZeta_eq_prod_primeCycle (M : ℕ) :
    PowerSeries.trunc (M + 1) G.iharaZeta =
      PowerSeries.trunc (M + 1) (∏ d ∈ Finset.Icc 1 M,
        PowerSeries.invOfUnit (1 - (PowerSeries.X : ℚ⟦X⟧) ^ d) 1 ^ Nat.card (G.PrimeCycle d)) := by
  rw [G.trunc_iharaZeta M]
  refine congrArg (PowerSeries.trunc (M + 1)) (Finset.prod_congr rfl fun d hd => ?_)
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [G.card_primeCycle_eq_primitiveCount_div hd_pos]

/-- Without inverses: modulo `u ^ (M + 1)`, multiplying the Ihara zeta function by
`∏_{d = 1}^{M} (1 - u ^ d) ^ (P_d / d)` gives `1`. -/
theorem trunc_iharaZeta_mul_prod_one_sub_X_pow (M : ℕ) :
    PowerSeries.trunc (M + 1) (G.iharaZeta * ∏ d ∈ Finset.Icc 1 M,
      (1 - (PowerSeries.X : ℚ⟦X⟧) ^ d) ^ (G.primitiveCount d / d)) = 1 := by
  set Q : ℚ⟦X⟧ := ∏ d ∈ Finset.Icc 1 M,
    (1 - (X : ℚ⟦X⟧) ^ d) ^ (G.primitiveCount d / d)
  set P : ℚ⟦X⟧ := ∏ d ∈ Finset.Icc 1 M,
    invOfUnit (1 - (X : ℚ⟦X⟧) ^ d) 1 ^ (G.primitiveCount d / d)
  have hPQ : P * Q = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun d hd => ?_
    have hd0 : d ≠ 0 := by rw [Finset.mem_Icc] at hd; omega
    rw [← mul_pow, mul_comm, mul_invOfUnit _ 1 (by simp [hd0]), one_pow]
  rw [trunc_mul_eq_of_trunc_eq (G.trunc_iharaZeta M) rfl, ← trunc_mul_eq_of_trunc_eq rfl rfl, hPQ]
  simp

end EulerProduct

end SimpleGraph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import TauCeti.Combinatorics.TopologicalCombinatorics.Labelling
public import TauCeti.Combinatorics.TopologicalCombinatorics.Owners
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Combinatorics.TopologicalCombinatorics.Faces
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finset.Card
import TauCeti.GroupTheory.Perm.Fin

/-!
# Sperner's lemma on the staircase subdivision

A labelling of the grid `simplexGrid n N` by `Fin (n + 1)` is a *Sperner labelling*
(`IsSpernerLabelling`) when every grid point `x` gets a label `i` with `x i ≠ 0`. A cell of the
staircase subdivision `kuhnCells n N` is *fully labelled* (`fullyLabelledCells`) when its `n + 1`
vertices carry `n + 1` different labels. Sperner's lemma, `odd_card_fullyLabelledCells`, says that
every Sperner labelling has an odd number of fully labelled cells, so at least one. It is the
combinatorial input for fixed-point and fair-division arguments that pass to the limit over finer
and finer subdivisions.

*Sperner's lemma with owners*, `exists_close_bijective_labels`, is the form made for envy-free
division. Each of `n + 1` agents labels the grid by a Sperner labelling of its own. Then there are
`n + 1` grid points, pairwise within one step in every coordinate, one for each agent, at which
the agents choose `n + 1` different labels. It is derived from the cell form,
`exists_mem_kuhnCells_bijective_kuhnVertexByOwner`, which gives a single cell whose vertices, each
read by the labelling of the agent that owns it (`kuhnOwner`), carry different labels.

## Implementation notes

The proof counts doors, as in Su's proof for arbitrary triangulations, by induction on `n`. A
door is a face of a cell carrying exactly the labels `1, …, n`. A fully labelled cell has one door
and every other cell none or two, so the pairs of a cell and one of its doors are as many as the
fully labelled cells, modulo `2`. The face of a cell opposite one of its vertices is also a face
of a neighbouring cell, `kuhnFlip`, obtained by swapping two consecutive steps, or by rotating the
steps and moving the base point by one step. This pairing is an involution without fixed points
on the pairs whose neighbour is again a cell of the subdivision. When the neighbour leaves the
grid, the face lies on a facet `xᵢ = 0` of the simplex; for a door the Sperner condition forces
`i = 0`, and these doors correspond to the fully labelled cells of the labelling induced on the
facet `x₀ = 0`, a Sperner labelling of the subdivision of dimension `n - 1`.

## Main results

* `TauCeti.TopologicalCombinatorics.odd_card_fullyLabelledCells`: Sperner's lemma.
* `TauCeti.TopologicalCombinatorics.exists_mem_kuhnCells_bijective_kuhnVertexByOwner`: a cell
  at whose vertices the labels read by the owners' labellings are all different.
* `TauCeti.TopologicalCombinatorics.exists_close_bijective_labels`: Sperner's lemma with owners.
* `TauCeti.TopologicalCombinatorics.exists_close_bijective_label`: its case of one labelling.

## References

* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999),
  930–942, §2 for Sperner's lemma and §§3–4 for owners.
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960), 518–524.
-/

public section

open Finset
open Equiv.Perm (finRotatePowEquiv)

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ}

/-! ### Doors -/

/-- The face of the cell `c` opposite its vertex `t` is a door when it carries exactly the labels
`1, …, n`. -/
private abbrev IsDoor (lab : (Fin (n + 1) → ℤ) → Fin (n + 1))
    (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) (t : Fin (n + 1)) : Prop :=
  (univ.erase t).image (fun s => lab (kuhnVertex c.1 c.2 s)) = univ.erase 0

/-- A face is a door of the cell and of its flipped cell alike. -/
private lemma isDoor_kuhnFlip_iff {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t : Fin (n + 2)) :
    IsDoor lab (kuhnFlip c t).1 (kuhnFlip c t).2 ↔ IsDoor lab c t := by
  have h (c' : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t' : Fin (n + 2)) :
      (univ.erase t').image (fun s => lab (kuhnVertex c'.1 c'.2 s)) =
        ((univ.erase t').image (kuhnVertex c'.1 c'.2)).image lab :=
    image_image.symm
  simp only [IsDoor, h, image_erase_kuhnFlip]

/-- Counting doors cell by cell: the number of pairs of a cell and a door of it has the parity of
the number of fully labelled cells. -/
private lemma odd_card_doors_iff (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Odd #((kuhnCells n N ×ˢ univ).filter fun p => IsDoor lab p.1 p.2) ↔
      Odd #(fullyLabelledCells n N lab) := by
  rw [card_filter, sum_product, odd_sum_iff_odd_card_odd]
  simp only [← card_filter]
  refine iff_of_eq (congrArg (fun s => Odd #s) ?_)
  ext c
  rw [mem_filter, mem_fullyLabelledCells]
  exact and_congr_right'
    (odd_card_filter_image_erase_eq_iff (fun s => lab (kuhnVertex c.1 c.2 s)) 0)

/-! ### The facet `x₀ = 0` -/

/-- If the face opposite `t` lies on the facet `x₀ = 0`, then `t` is the last vertex and the last
step of the cell is `σ (Fin.last n) = 0`. -/
private lemma eq_last_of_forall_ne_eq_zero {v : Fin (n + 2) → ℤ} {σ : Equiv.Perm (Fin (n + 1))}
    (hc : (v, σ) ∈ kuhnCells (n + 1) N) {t : Fin (n + 2)}
    (h : ∀ s ≠ t, kuhnVertex v σ s 0 = 0) : t = Fin.last _ ∧ σ (Fin.last _) = 0 := by
  set p := σ⁻¹ 0
  have hp : σ p = 0 := by simp [p]
  have hstep : 1 ≤ kuhnVertex v σ p.succ 0 := by
    rw [kuhnVertex_succ, Pi.add_apply, hp, kuhnStep_apply, ite_eq_left (Fin.castSucc_zero).symm,
      ite_eq_right (Fin.succ_ne_zero _).symm]
    have := (mem_simplexGrid.1 (mem_kuhnCells_iff_forall_mem.1 hc p.castSucc)).1 0
    dsimp only at this
    omega
  have hlast : 1 ≤ kuhnVertex v σ (Fin.last _) 0 :=
    hstep.trans <| kuhnVertex_apply_le_of_forall_ne_succ (Fin.le_last _) fun k _ _ h =>
      Fin.succ_ne_zero _ h.symm
  have ht : t = Fin.last _ := by_contra fun ht => by have := h _ (Ne.symm ht); omega
  refine ⟨ht, ?_⟩
  have hpl : p.succ = Fin.last _ := by_contra fun hpl => by have := h _ (ht ▸ hpl); omega
  rw [← Fin.succ_last, Fin.succ_inj] at hpl
  rw [← hpl, hp]

/-- The labelling induced on the facet `x₀ = 0`, with labels shifted down by one. -/
private def lowerLabel (lab : (Fin (n + 2) → ℤ) → Fin (n + 2)) (y : Fin (n + 1) → ℤ) :
    Fin (n + 1) :=
  if h : lab (Fin.cons 0 y) = 0 then 0 else (lab (Fin.cons 0 y)).pred h

/-- On the facet `x₀ = 0` the induced label is the original label shifted down by one. -/
private lemma succ_lowerLabel {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab) {y : Fin (n + 1) → ℤ} (hy : y ∈ simplexGrid n N) :
    (lowerLabel lab y).succ = lab (Fin.cons 0 y) := by
  have h : lab (Fin.cons 0 y) ≠ 0 := fun h =>
    isSpernerLabelling_iff.1 hlab _ (cons_zero_mem_simplexGrid_iff.2 hy) (by simp [h])
  simp [lowerLabel, h]

/-- The labelling induced on the facet `x₀ = 0` is a Sperner labelling. -/
private lemma isSpernerLabelling_lowerLabel {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab) : IsSpernerLabelling n N (lowerLabel lab) :=
  isSpernerLabelling_iff.2 fun y hy => by
    have := isSpernerLabelling_iff.1 hlab _ (cons_zero_mem_simplexGrid_iff.2 hy)
    rwa [← succ_lowerLabel hlab hy, Fin.cons_succ] at this

/-- A step of the facet `x₀ = 0`, seen in the simplex. -/
private lemma kuhnStep_succ (j : Fin n) :
    kuhnStep j.succ = (Fin.cons 0 (kuhnStep j) : Fin (n + 2) → ℤ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [kuhnStep_apply, (Fin.succ_ne_zero _).symm]
  · simp [kuhnStep_apply]

/-- The vertices of `(cons 0 u, finRotatePowEquiv n (Fin.last n, τ))` but the last are those of
`(u, τ)`, on the facet `x₀ = 0`. -/
private lemma kuhnVertex_cons_finRotatePowEquiv_castSucc (u : Fin (n + 1) → ℤ)
    (τ : Equiv.Perm (Fin n)) (s : Fin (n + 1)) :
    kuhnVertex (Fin.cons 0 u) (finRotatePowEquiv n (Fin.last n, τ)) s.castSucc =
      Fin.cons 0 (kuhnVertex u τ s) := by
  induction s using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [← Fin.succ_castSucc, kuhnVertex_succ, ih, kuhnVertex_succ,
      Equiv.Perm.finRotatePowEquiv_last_apply_castSucc, kuhnStep_succ]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The last vertex of `(cons 0 u, finRotatePowEquiv n (Fin.last n, τ))` leaves the facet `x₀ = 0`
by the step `0`. -/
private lemma kuhnVertex_cons_finRotatePowEquiv_last (u : Fin (n + 1) → ℤ)
    (τ : Equiv.Perm (Fin n)) :
    kuhnVertex (Fin.cons 0 u) (finRotatePowEquiv n (Fin.last n, τ)) (Fin.last _) =
      Fin.cons 0 (kuhnVertex u τ (Fin.last _)) + kuhnStep 0 := by
  rw [← Fin.succ_last, kuhnVertex_succ, kuhnVertex_cons_finRotatePowEquiv_castSucc,
    Equiv.Perm.finRotatePowEquiv_apply_self]

/-! ### Sperner's lemma -/

/-- A door whose flipped cell leaves the grid lies on the facet `x₀ = 0`, opposite the last vertex
of a cell whose last step is `0`. -/
private lemma eq_last_of_isDoor_of_kuhnFlip_notMem {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab) {v : Fin (n + 2) → ℤ}
    {σ : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 2)} (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (hd : IsDoor lab (v, σ) t) (hf : (kuhnFlip (v, σ) t).1 ∉ kuhnCells (n + 1) N) :
    t = Fin.last _ ∧ σ (Fin.last _) = 0 ∧ ∀ s ≠ t, kuhnVertex v σ s 0 = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_zero_of_kuhnFlip_notMem hc hf
  -- a facet `xᵢ = 0` with `i ≠ 0` carries no label `i`, while a door carries it
  obtain rfl : i = 0 := by
    by_contra h
    have : i ∈ univ.erase 0 := mem_erase.2 ⟨h, mem_univ _⟩
    rw [← hd, mem_image] at this
    obtain ⟨s, hs, hls⟩ := this
    dsimp only at hls
    exact isSpernerLabelling_iff.1 hlab _ (mem_kuhnCells_iff_forall_mem.1 hc s)
      (by rw [hls]; exact hi s (ne_of_mem_erase hs))
  exact ⟨(eq_last_of_forall_ne_eq_zero hc hi).1, (eq_last_of_forall_ne_eq_zero hc hi).2, hi⟩

section Boundary

variable {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)} (hlab : IsSpernerLabelling (n + 1) N lab)
  {u : Fin (n + 1) → ℤ} {τ : Equiv.Perm (Fin n)}
include hlab

/-- On a fully labelled cell of the facet, the vertex labelled `0` is off the facet `x₁ = 0`, and
so is the last vertex. -/
private lemma one_le_kuhnVertex_last_zero
    (hc : (u, τ) ∈ fullyLabelledCells n N (lowerLabel lab)) :
    1 ≤ kuhnVertex u τ (Fin.last _) 0 := by
  obtain ⟨hc, hinj⟩ := mem_fullyLabelledCells.1 hc
  have hy (s : Fin (n + 1)) : kuhnVertex u τ s ∈ simplexGrid n N :=
    mem_kuhnCells_iff_forall_mem.1 hc s
  obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.1 hinj 0
  dsimp only at hs
  have h1 := isSpernerLabelling_iff.1 hlab _ (cons_zero_mem_simplexGrid_iff.2 (hy s))
  rw [← succ_lowerLabel hlab (hy s), hs, Fin.cons_succ] at h1
  have h2 := (mem_simplexGrid.1 (hy s)).1 0
  have h3 := kuhnVertex_apply_le_of_forall_ne_succ (v := u) (σ := τ) (i := 0) (Fin.le_last s)
    fun k _ _ h => Fin.succ_ne_zero _ h.symm
  omega

/-- A fully labelled cell `(u, τ)` of the facet `x₀ = 0` extends by one more vertex, off the
facet, to the cell `(cons 0 u, finRotatePowEquiv n (Fin.last n, τ))`. -/
private lemma cons_finRotatePowEquiv_mem_kuhnCells
    (hc : (u, τ) ∈ fullyLabelledCells n N (lowerLabel lab)) :
    (Fin.cons 0 u, finRotatePowEquiv n (Fin.last n, τ)) ∈ kuhnCells (n + 1) N := by
  have hlast := one_le_kuhnVertex_last_zero hlab hc
  have hy (s : Fin (n + 1)) : kuhnVertex u τ s ∈ simplexGrid n N :=
    mem_kuhnCells_iff_forall_mem.1 (mem_fullyLabelledCells.1 hc).1 s
  refine mem_kuhnCells.2 (and_comm.1 ⟨?_, fun t i => ?_⟩)
  · have := (mem_simplexGrid.1 (hy 0)).2
    rw [kuhnVertex_zero] at this
    simp [Fin.sum_cons, this]
  induction t using Fin.lastCases with
  | last =>
    rw [kuhnVertex_cons_finRotatePowEquiv_last]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [kuhnStep_apply]
    · have := (mem_simplexGrid.1 (hy (Fin.last _))).1 i
      have hne : i.succ ≠ (0 : Fin (n + 1)).castSucc := fun h =>
        Fin.succ_ne_zero i (h.trans Fin.castSucc_zero)
      rw [Pi.add_apply, Fin.cons_succ, kuhnStep_apply, ite_eq_right hne]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right fun h => hi (Fin.succ_injective _ h)]
        omega
  | cast s =>
    rw [kuhnVertex_cons_finRotatePowEquiv_castSucc]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using (mem_simplexGrid.1 (hy s)).1 i

/-- The face of `(cons 0 u, finRotatePowEquiv n (Fin.last n, τ))` on the facet `x₀ = 0` is a door
when `(u, τ)` is fully labelled. -/
private lemma isDoor_cons_finRotatePowEquiv
    (hc : (u, τ) ∈ fullyLabelledCells n N (lowerLabel lab)) :
    IsDoor lab (Fin.cons 0 u, finRotatePowEquiv n (Fin.last n, τ)) (Fin.last _) := by
  obtain ⟨hc, hinj⟩ := mem_fullyLabelledCells.1 hc
  have hy (s : Fin (n + 1)) : kuhnVertex u τ s ∈ simplexGrid n N :=
    mem_kuhnCells_iff_forall_mem.1 hc s
  ext z
  simp only [mem_image, mem_erase, mem_univ, and_true, ne_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hs
    rw [kuhnVertex_cons_finRotatePowEquiv_castSucc, ← succ_lowerLabel hlab (hy s)]
    exact Fin.succ_ne_zero _
  · intro hz
    obtain ⟨w, rfl⟩ := Fin.exists_succ_eq.2 hz
    obtain ⟨s, rfl⟩ := Finite.injective_iff_surjective.1 hinj w
    refine ⟨s.castSucc, Fin.castSucc_ne_last s, ?_⟩
    rw [kuhnVertex_cons_finRotatePowEquiv_castSucc, succ_lowerLabel hlab (hy s)]

/-- Conversely, a door opposite the last vertex of a cell `(v, σ)` with `v 0 = 0` and
`σ (Fin.last n) = 0` comes from a fully labelled cell of the facet `x₀ = 0`. -/
private lemma tail_finRotatePowEquiv_symm_mem_fullyLabelledCells {v : Fin (n + 2) → ℤ}
    {σ : Equiv.Perm (Fin (n + 1))} (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (hd : IsDoor lab (v, σ) (Fin.last _)) (hσ : σ (Fin.last _) = 0) (hv : v 0 = 0) :
    (Fin.tail v, ((finRotatePowEquiv n).symm σ).2) ∈
      fullyLabelledCells n N (lowerLabel lab) := by
  have hx (s : Fin (n + 1)) : kuhnVertex v σ s.castSucc =
      Fin.cons 0 (kuhnVertex (Fin.tail v) (((finRotatePowEquiv n).symm σ).2) s) := by
    conv_lhs => rw [← Fin.cons_self_tail v, hv, ← Equiv.Perm.finRotatePowEquiv_mk_symm_snd hσ]
    exact kuhnVertex_cons_finRotatePowEquiv_castSucc _ _ _
  have hy (s) : kuhnVertex (Fin.tail v) (((finRotatePowEquiv n).symm σ).2) s ∈ simplexGrid n N :=
    cons_zero_mem_simplexGrid_iff.1 (hx s ▸ mem_kuhnCells_iff_forall_mem.1 hc s.castSucc)
  refine mem_fullyLabelledCells.2 ⟨mem_kuhnCells_iff_forall_mem.2 hy, fun a b hab => ?_⟩
  -- a door carries `n + 1` labels on its `n + 1` vertices
  have hinj : Set.InjOn (fun s => lab (kuhnVertex v σ s))
      ((univ.erase (Fin.last (n + 1)) : Finset (Fin (n + 2))) : Set (Fin (n + 2))) := by
    have := congrArg card hd
    rw [card_erase_of_mem (mem_univ _), ← card_erase_of_mem (mem_univ (Fin.last (n + 1)))]
      at this
    exact card_image_iff.1 this
  have := congrArg Fin.succ hab
  dsimp only at this
  rw [succ_lowerLabel hlab (hy a), succ_lowerLabel hlab (hy b), ← hx, ← hx] at this
  exact Fin.castSucc_injective _ (hinj (by simp [Fin.castSucc_ne_last])
    (by simp [Fin.castSucc_ne_last]) this)

/-- The doors whose flipped cells leave the grid correspond to the fully labelled cells of the
facet `x₀ = 0`. -/
private lemma card_filter_isDoor_filter_kuhnFlip_notMem :
    #(((kuhnCells (n + 1) N ×ˢ univ).filter fun p => IsDoor lab p.1 p.2).filter
        fun p => (kuhnFlip p.1 p.2).1 ∉ kuhnCells (n + 1) N) =
      #(fullyLabelledCells n N (lowerLabel lab)) := by
  symm
  refine card_nbij'
    (fun c => ((Fin.cons 0 c.1, finRotatePowEquiv n (Fin.last n, c.2)), Fin.last _))
    (fun p => (Fin.tail p.1.1, ((finRotatePowEquiv n).symm p.1.2).2)) (fun c hc => ?_)
    (fun p hp => ?_)
    (fun c _ => by simp) (fun p hp => ?_)
  · have hc := mem_coe.1 hc
    simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true]
    refine ⟨⟨cons_finRotatePowEquiv_mem_kuhnCells hlab hc, isDoor_cons_finRotatePowEquiv hlab hc⟩,
      fun hf => ?_⟩
    -- the flipped cell has the base point `cons 0 c.1 - step 0`, with a coordinate `-1`
    have := (mem_simplexGrid.1 (mem_kuhnCells_iff_forall_mem.1 hf 0)).1 0
    simp [kuhnFlip_last, kuhnStep_apply] at this
  all_goals
    obtain ⟨⟨v, σ⟩, t⟩ := p
    simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨⟨hc, hd⟩, hf⟩ := hp
    obtain ⟨rfl, hσ, h0⟩ := eq_last_of_isDoor_of_kuhnFlip_notMem hlab hc hd hf
    have hv := h0 0 Fin.last_pos.ne
    rw [kuhnVertex_zero] at hv
  · exact mem_coe.2 (tail_finRotatePowEquiv_symm_mem_fullyLabelledCells hlab hc hd hσ hv)
  · simp only [Equiv.Perm.finRotatePowEquiv_mk_symm_snd hσ, Prod.mk.injEq, and_true]
    rw [← hv, Fin.cons_self_tail]

end Boundary

/-- The induction step of Sperner's lemma. -/
private lemma odd_card_fullyLabelledCells_succ {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab)
    (ih : Odd #(fullyLabelledCells n N (lowerLabel lab))) :
    Odd #(fullyLabelledCells (n + 1) N lab) := by
  set P := (kuhnCells (n + 1) N ×ˢ univ).filter fun p => IsDoor lab p.1 p.2
  -- flipping pairs up the doors whose flipped cells stay in the grid
  have heven : Even #(P.filter fun p => (kuhnFlip p.1 p.2).1 ∈ kuhnCells (n + 1) N) := by
    have h := sum_involution (s := P.filter fun p => (kuhnFlip p.1 p.2).1 ∈ kuhnCells (n + 1) N)
      (f := fun _ => (1 : ZMod 2)) (fun p _ => kuhnFlip p.1 p.2) (fun _ _ => rfl)
      (fun p _ _ => kuhnFlip_ne p.1 p.2) (fun p hp => ?_) (fun p _ => kuhnFlip_kuhnFlip p.1 p.2)
    · rw [sum_const, nsmul_eq_mul, mul_one] at h
      exact (ZMod.natCast_eq_zero_iff_even).1 h
    · simp only [P, mem_filter, mem_product, mem_univ, and_true] at hp ⊢
      exact ⟨⟨hp.2, (isDoor_kuhnFlip_iff _ _).2 hp.1.2⟩, by rw [kuhnFlip_kuhnFlip]; exact hp.1.1⟩
  rw [← odd_card_doors_iff, ← card_filter_add_card_filter_not (s := P)
    (fun p => (kuhnFlip p.1 p.2).1 ∈ kuhnCells (n + 1) N),
    card_filter_isDoor_filter_kuhnFlip_notMem hlab]
  exact heven.add_odd ih

/-- **Sperner's lemma** on the staircase subdivision: for every Sperner labelling of the grid
`simplexGrid n N`, the number of fully labelled cells of the staircase subdivision is odd. In
particular a fully labelled cell exists. -/
theorem odd_card_fullyLabelledCells {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    (hlab : IsSpernerLabelling n N lab) : Odd #(fullyLabelledCells n N lab) := by
  induction n with
  | zero =>
    -- the only cell is the point `(N)`, and it is fully labelled
    rw [card_eq_one.2 ⟨(fun _ => (N : ℤ), 1), ?_⟩]
    · exact odd_one
    ext ⟨v, σ⟩
    obtain rfl := Subsingleton.elim σ 1
    rw [mem_fullyLabelledCells, mem_kuhnCells_iff_forall_mem, mem_singleton, Prod.mk.injEq]
    have h0 (t : Fin 1) : t = 0 := Subsingleton.elim t 0
    constructor
    · rintro ⟨h, -⟩
      have := mem_simplexGrid.1 (h 0)
      rw [kuhnVertex_zero, Fin.sum_univ_one] at this
      exact ⟨funext fun i => by rw [h0 i]; exact this.2, rfl⟩
    · rintro ⟨rfl, -⟩
      refine ⟨fun t => ?_, fun a b _ => (h0 a).trans (h0 b).symm⟩
      rw [h0 t, kuhnVertex_zero, mem_simplexGrid]
      simp
  | succ n ih =>
    exact odd_card_fullyLabelledCells_succ hlab (ih (isSpernerLabelling_lowerLabel hlab))

/-- Given a labelling `L p` for each owner `p`, some cell of the staircase subdivision has `n + 1`
different labels when each vertex is read by the labelling of its owner. Each `L p` only needs the
Sperner condition at the grid points owned by `p`: the hypothesis is that reading every grid point
by its owner's labelling is a Sperner labelling. -/
theorem exists_mem_kuhnCells_bijective_kuhnVertexByOwner
    {L : Fin (n + 1) → (Fin (n + 1) → ℤ) → Fin (n + 1)}
    (hL : IsSpernerLabelling n N fun x => L (kuhnOwner x) x) :
    ∃ c ∈ kuhnCells n N, Function.Bijective fun p => L p (kuhnVertexByOwner c.1 c.2 p) := by
  obtain ⟨c, hc⟩ := card_pos.1 (odd_card_fullyLabelledCells hL).pos
  obtain ⟨hcell, hinj⟩ := mem_fullyLabelledCells.1 hc
  exact ⟨c, hcell, (labels_kuhnVertexByOwner_bijective_iff c.1 c.2 L).2
    (Finite.injective_iff_bijective.1 hinj)⟩

/-- **Sperner's lemma with owners.** Let `L p`, for `p : Fin (n + 1)`, be `n + 1` Sperner
labellings of the grid `simplexGrid n N`, one for each of `n + 1` agents. Then there are grid
points `x p`, one for each agent, within one step of each other in every coordinate, at which the
agents choose `n + 1` different labels: `p ↦ L p (x p)` is a bijection. For the cell and its
owner-indexed vertices, see `exists_mem_kuhnCells_bijective_kuhnVertexByOwner`. -/
theorem exists_close_bijective_labels {L : Fin (n + 1) → (Fin (n + 1) → ℤ) → Fin (n + 1)}
    (hL : ∀ p, IsSpernerLabelling n N (L p)) :
    ∃ x : Fin (n + 1) → Fin (n + 1) → ℤ, (∀ p, x p ∈ simplexGrid n N) ∧
      (∀ p q i, |x p i - x q i| ≤ 1) ∧ Function.Bijective fun p => L p (x p) := by
  obtain ⟨⟨v, σ⟩, hc, hbij⟩ :=
    exists_mem_kuhnCells_bijective_kuhnVertexByOwner <|
      isSpernerLabelling_iff.2 fun x hx => isSpernerLabelling_iff.1 (hL _) x hx
  refine ⟨kuhnVertexByOwner v σ, fun p => ?_, fun p q i => ?_, hbij⟩
  · rw [kuhnVertexByOwner_eq]
    exact mem_kuhnCells_iff_forall_mem.1 hc _
  · rw [kuhnVertexByOwner_eq, kuhnVertexByOwner_eq]
    exact abs_kuhnVertex_sub_le_one v σ _ _ i

/-- Sperner's lemma with owners for a single Sperner labelling: there are `n + 1` grid points,
within one step of each other in every coordinate, carrying all `n + 1` labels. Scaled by `1 / N`,
the points lie within `1 / N` of each other, the form used in limit arguments over finer and
finer subdivisions. -/
theorem exists_close_bijective_label {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    (hlab : IsSpernerLabelling n N lab) :
    ∃ x : Fin (n + 1) → Fin (n + 1) → ℤ, (∀ p, x p ∈ simplexGrid n N) ∧
      (∀ p q i, |x p i - x q i| ≤ 1) ∧ Function.Bijective (lab ∘ x) :=
  exists_close_bijective_labels fun _ => hlab

end TauCeti.TopologicalCombinatorics

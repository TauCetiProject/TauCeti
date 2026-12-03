/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Commutator

/-!
# Ordered factorization of upper-unitriangular matrices

`orderedProduct_bijective` and `superdiagonalOrderedProduct_bijective` give coordinates by
multiplying `transvection` factors in increasing superdiagonal distance and then row order.
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} [Ring R] {n r : ℕ}

/-- A strictly upper position whose superdiagonal distance is at least `r`. -/
abbrev SuperdiagonalPosition (n r : ℕ) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ p.1.val + r ≤ p.2.val}

private def positionKey (p : SuperdiagonalPosition n r) : ℕ ×ₗ ℕ :=
  toLex (p.val.2.val - p.val.1.val, p.val.1.val)

private theorem positionKey_injective : Function.Injective (positionKey (n := n) (r := r)) := by
  intro p q hpq
  have hrow := congrArg (fun k : ℕ ×ₗ ℕ ↦ (ofLex k).2) hpq
  have hdist := congrArg (fun k : ℕ ×ₗ ℕ ↦ (ofLex k).1) hpq
  have _hp : p.val.1.val < p.val.2.val := p.property.1
  have _hq : q.val.1.val < q.val.2.val := q.property.1
  dsimp only [positionKey, ofLex_toLex] at hrow hdist
  exact Subtype.ext (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))

/-- All strictly upper positions at distance at least `r`, in distance and then row order. -/
noncomputable def superdiagonalPositions (n r : ℕ) : List (SuperdiagonalPosition n r) :=
  Finset.univ.toList.mergeSort (fun p q ↦ decide (positionKey p ≤ positionKey q))

/-- Every eligible position occurs in `superdiagonalPositions`. -/
@[simp] theorem mem_superdiagonalPositions (p : SuperdiagonalPosition n r) :
    p ∈ superdiagonalPositions n r :=
  (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))

private abbrev entry (g : upperUnitriangularGroup (Fin n) R) (i j : Fin n) : R :=
  ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j

private abbrev factors (l : List (SuperdiagonalPosition n r)) (c : SuperdiagonalPosition n r → R) :
    upperUnitriangularGroup (Fin n) R :=
  (l.map fun p ↦ transvection p.property.1 (c p)).prod

/-- The product of `transvection` factors indexed by `superdiagonalPositions`. -/
noncomputable def orderedProduct (c : SuperdiagonalPosition n r → R) :
    upperUnitriangularGroup (Fin n) R := factors (superdiagonalPositions n r) c

/-- Expand `orderedProduct` as a list product of transvections. -/
@[simp] theorem orderedProduct_def (c : SuperdiagonalPosition n r → R) :
    orderedProduct c =
      ((superdiagonalPositions n r).map fun p ↦ transvection p.property.1 (c p)).prod := by
  simp only [orderedProduct, factors]

private theorem entry_mul_factors_of_row_lt (g : upperUnitriangularGroup (Fin n) R)
    (l : List (SuperdiagonalPosition n r)) (c : SuperdiagonalPosition n r → R) (i j : Fin n)
    (h : ∀ p ∈ l, p.val.2 = j → p.val.1 < i) :
    entry (g * factors l c) i j = entry g i j := by
  induction l generalizing g with
  | nil => simp only [factors, List.map_nil, List.prod_nil, mul_one]
  | cons p l ih =>
    simp only [factors, List.map_cons, List.prod_cons, ← mul_assoc]
    rw [ih _ (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))]
    rw [entry, coe_mul_transvection_apply]
    split_ifs with hj
    · have hz := isUpperTriangular g (h p List.mem_cons_self hj.symm)
      rw [hz, zero_mul, add_zero]
    · rw [add_zero]

private theorem entry_mul_factors_cons (g : upperUnitriangularGroup (Fin n) R)
    (p : SuperdiagonalPosition n r) (l : List (SuperdiagonalPosition n r))
    (c : SuperdiagonalPosition n r → R) (hl : ∀ q ∈ l, positionKey p < positionKey q) :
    entry (g * factors (p :: l) c) p.val.1 p.val.2 = entry g p.val.1 p.val.2 + c p := by
  have hrow (q : SuperdiagonalPosition n r) (hq : q ∈ l) (hj : q.val.2 = p.val.2) :
      q.val.1 < p.val.1 := by
    have hk : positionKey p < positionKey q := hl q hq
    have _hp : p.val.1.val < p.val.2.val := p.property.1
    have _hq : q.val.1.val < q.val.2.val := q.property.1
    have _he := congrArg Fin.val hj
    rw [Prod.Lex.lt_iff] at hk
    simp only [positionKey, ofLex_toLex] at hk
    exact Fin.lt_def.mpr (by omega)
  simp only [factors, List.map_cons, List.prod_cons, ← mul_assoc]
  rw [entry_mul_factors_of_row_lt _ l c _ _ hrow]
  simp only [entry, coe_mul_transvection_apply, ite_true, apply_diag, one_mul]

-- Starting at `g`, solve the head entry first and recurse with that transvection absorbed into `g`.
private theorem exists_coefficients (l : List (SuperdiagonalPosition n r))
    (hl : l.Pairwise (fun p q ↦ positionKey p < positionKey q))
    (g : upperUnitriangularGroup (Fin n) R)
    (a : SuperdiagonalPosition n r → R) :
    ∃ c : SuperdiagonalPosition n r → R,
      (∀ p ∈ l, entry (g * factors l c) p.val.1 p.val.2 = a p) ∧
      ∀ d : SuperdiagonalPosition n r → R,
        (∀ p ∈ l, entry (g * factors l d) p.val.1 p.val.2 = a p) →
          ∀ p ∈ l, d p = c p := by
  induction l generalizing g with
  | nil => exact ⟨0, by simp⟩
  | cons p l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hl
    let x := a p - entry g p.val.1 p.val.2
    let g' := g * transvection p.property.1 x
    obtain ⟨c, hc, huniq⟩ := ih htail g'
    let d := Function.update c p x
    have hd : d p = x := Function.update_self _ _ _
    have hmap : factors l d = factors l c := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro q hq
      simp only [d, Function.update_of_ne (ne_of_apply_ne positionKey (hhead q hq).ne')]
    have htailEntry (e : SuperdiagonalPosition n r → R) (he : e p = x) :
        g * factors (p :: l) e = g' * factors l e := by
      simp only [factors, List.map_cons, List.prod_cons, ← mul_assoc, he, g']
    refine ⟨d, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [entry_mul_factors_cons _ _ _ _ hhead, hd, add_sub_cancel]
      · rw [htailEntry d hd, hmap]
        exact hc q hq
    · intro e he q hq
      have hp := he p List.mem_cons_self
      rw [entry_mul_factors_cons _ _ _ _ hhead] at hp
      have hex : e p = x := eq_sub_of_add_eq' hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hex.trans hd.symm
      · simp only [d, Function.update_of_ne (ne_of_apply_ne positionKey (hhead q hq).ne')]
        exact huniq e (fun b hb ↦ htailEntry e hex ▸ he b (List.mem_cons_of_mem _ hb)) q hq

/-- The ordered product of transvections of distance at least `r`, valued in
`superdiagonalSubgroup r`. -/
noncomputable def superdiagonalOrderedProduct (c : SuperdiagonalPosition n r → R) :
    superdiagonalSubgroup (R := R) (n := n) r :=
  ⟨orderedProduct c, by
    rw [orderedProduct_def]
    apply Subgroup.list_prod_mem
    intro g hg
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
    exact transvection_mem_superdiagonalSubgroup p.property.1 p.property.2 (c p)⟩

/-- The underlying group element of `superdiagonalOrderedProduct` is the `orderedProduct`. -/
@[simp] theorem superdiagonalOrderedProduct_coe (c : SuperdiagonalPosition n r → R) :
    (superdiagonalOrderedProduct c).val = orderedProduct c := by
  simp only [superdiagonalOrderedProduct]

/-- `superdiagonalOrderedProduct` gives unique transvection coordinates on
`superdiagonalSubgroup r`. -/
theorem superdiagonalOrderedProduct_bijective :
    Function.Bijective (superdiagonalOrderedProduct (R := R) (n := n) (r := r)) := by
  have hperm : (superdiagonalPositions n r).Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hle : (superdiagonalPositions n r).Pairwise (fun p q ↦ positionKey p ≤ positionKey q) := by
    simpa only [superdiagonalPositions, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun (p q : SuperdiagonalPosition n r) ↦
        decide (positionKey p ≤ positionKey q))
        (fun _ _ _ ↦ by simpa only [decide_eq_true_eq] using le_trans)
        (fun _ _ ↦ by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total _ _)
        Finset.univ.toList)
  have hsorted : (superdiagonalPositions n r).Pairwise (fun p q ↦ positionKey p < positionKey q) :=
    (List.pairwise_and_iff.mpr ⟨hle, hperm.nodup_iff.mpr (Finset.nodup_toList _)⟩).imp
      (fun h ↦ h.1.lt_of_ne (positionKey_injective.ne h.2))
  have hsolve (g : superdiagonalSubgroup (R := R) (n := n) r) :=
    exists_coefficients (superdiagonalPositions n r) hsorted (1 : upperUnitriangularGroup (Fin n) R)
      (fun p ↦ entry g.val p.val.1 p.val.2)
  simp only [one_mul, ← orderedProduct_def, ← superdiagonalOrderedProduct_coe] at hsolve
  constructor
  · intro c d hcd
    obtain ⟨e, _, he⟩ := hsolve (superdiagonalOrderedProduct d)
    exact funext fun p ↦ (he c (fun q _ ↦ hcd ▸ rfl) p (mem_superdiagonalPositions p)).trans
      (he d (fun _ _ ↦ rfl) p (mem_superdiagonalPositions p)).symm
  · intro g
    obtain ⟨c, hc, _⟩ := hsolve g
    refine ⟨c, Subtype.ext (UpperUnitriangularGroup.ext fun i j hij ↦ ?_)⟩
    by_cases h : i.val + r ≤ j.val
    · exact hc ⟨(i, j), hij, h⟩ (mem_superdiagonalPositions _)
    · exact ((mem_superdiagonalSubgroup_iff r _).mp (superdiagonalOrderedProduct c).property
        i j (Nat.lt_of_not_ge h)).trans
        (((mem_superdiagonalSubgroup_iff r _).mp g.property i j (Nat.lt_of_not_ge h)).symm)

/-- The full `orderedProduct` gives unique transvection coordinates on the upper-unitriangular
group. -/
theorem orderedProduct_bijective :
    Function.Bijective (orderedProduct (R := R) (n := n) (r := 1)) := by
  have h := superdiagonalOrderedProduct_bijective (R := R) (n := n) (r := 1)
  refine ⟨fun _ _ he ↦ h.injective (Subtype.ext he), fun g ↦ ?_⟩
  have hg : g ∈ superdiagonalSubgroup (R := R) 1 := by simp
  obtain ⟨c, hc⟩ := h.surjective ⟨g, hg⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end TauCeti.UpperUnitriangularGroup

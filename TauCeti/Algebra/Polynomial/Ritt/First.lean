/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Ritt.Move
import TauCeti.FieldTheory.RatFunc.Polynomial.Engstrom

/-!
# Ritt's first theorem

Let `f` be a polynomial over a field `F` whose degree is nonzero in `F`. A complete decomposition
of `f` writes it as a composite `g₁ ∘ ⋯ ∘ gᵣ` of indecomposable polynomials. Ritt's first theorem
says that any two complete decompositions of `f` have the same length and the same degrees up to
order, and that one can pass from one to the other by finitely many Ritt moves
(`Polynomial.RittMove`), each of which changes two adjacent factors.

The hypothesis on the degree cannot be dropped. Over the field with two elements,
`X ^ 3 ∘ (X ^ 2 + X) ∘ (X ^ 2 - X) = (X ^ 4 - X ^ 3 - X ^ 2 + X) ∘ X ^ 3` has complete
decompositions of lengths `3` and `2`.

## Main results

* `Polynomial.IsCompleteDecomposition.reflTransGen_rittMove`: two complete decompositions of `f`
  are connected by Ritt moves.
* `Polynomial.ritt_first`: Ritt's first theorem.

## Implementation notes

The proof is an induction on the degree of `f`. Let `G` and `H` be the last factors of two complete
decompositions. If `F(G) = F(H)`, then `H = l ∘ G` with `l` of degree one, which can be moved to
the preceding factor. Otherwise there is no field strictly between `F(G)` or `F(H)` and `F(X)`, so
`F(G, H) = F(X)`, and by Engstrom's theorem `F(G) ∩ F(H) = F(A)` where `A = C ∘ G = D ∘ H` has
degree `deg G * deg H` and these two degrees are coprime. Engstrom's theorem also shows that `C` and
`D` are indecomposable. By induction the two decompositions can be changed so that they end in `C`,
`G` and in `D`, `H` and agree before that, and then one move interchanges the last two factors.

## References

* J. F. Ritt, *Prime and composite polynomials*, Trans. Amer. Math. Soc. 23 (1922), 51–66.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.3, Theorem 7, pp. 21–23, and
  Example 4, p. 23. The proof follows this source.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/RittFirst.lean`, is a prior formalization, along the same lines.
-/

public section

open IntermediateField Relation TauCeti.RatFunc

namespace Polynomial

variable {F : Type*} [Field F]

/-! ### Two indecomposable right components -/

/-- Let `F(G) ∩ F(H) = F(A)` with `A = C ∘ G`, let the degree of `A` be nonzero in `F`, and let `H`
be indecomposable of the same degree as `C`. Then `C` is indecomposable. -/
private theorem Indecomposable.of_adjoin_inf_eq {G H A C : F[X]} (hH : Indecomposable H)
    (hinf : F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯ =
      F⟮algebraMap F[X] (RatFunc F) A⟯)
    (hA : A = C.comp G) (hdeg : (A.natDegree : F) ≠ 0) (hCH : C.natDegree = H.natDegree) :
    Indecomposable C := by
  refine indecomposable_iff.mpr ⟨hCH ▸ hH.two_le_natDegree, fun p q hpq ↦ ?_⟩
  have hApq : A = p.comp (q.comp G) := by rw [hA, hpq, comp_assoc]
  have hA0 : A.natDegree ≠ 0 := fun h ↦ hdeg (by simp [h])
  rcases (indecomposable_iff_forall_le hH.two_le_natDegree).mp hH
    (F⟮algebraMap F[X] (RatFunc F) (q.comp G)⟯ ⊔ F⟮algebraMap F[X] (RatFunc F) H⟯) le_sup_right
    with h | h
  · -- `F(q ∘ G) ⊆ F(H)`, so `q ∘ G` is a composite with inner factor `A`, and `p` has degree one
    left
    have hmem : algebraMap F[X] (RatFunc F) (q.comp G) ∈ F⟮algebraMap F[X] (RatFunc F) A⟯ :=
      hinf ▸ IntermediateField.mem_inf.mpr ⟨algebraMap_comp_mem_adjoin q G,
        h ▸ le_sup_left (α := IntermediateField F (RatFunc F)) (mem_adjoin_simple_self F _)⟩
    obtain ⟨t, ht⟩ := (mem_adjoin_polynomial_iff _ _).mp hmem
    have h1 : (q.comp G).natDegree = t.natDegree * p.natDegree * (q.comp G).natDegree := by
      rw [mul_assoc, ← natDegree_comp, ← hApq, ← natDegree_comp, ← ht]
    rw [hApq, natDegree_comp] at hA0
    exact (Nat.eq_one_of_mul_eq_one_left
      (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (right_ne_zero_of_mul hA0))
        ((one_mul _).trans h1)).symm).le
  · -- `F(q ∘ G, H) = F(X)`, so `deg q` divides `gcd (deg (q ∘ G)) (deg H) = 1`
    right
    have hmem : algebraMap F[X] (RatFunc F) A ∈
        F⟮algebraMap F[X] (RatFunc F) (q.comp G)⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯ :=
      IntermediateField.mem_inf.mpr ⟨hApq ▸ algebraMap_comp_mem_adjoin p _,
        (IntermediateField.mem_inf.mp (hinf ▸ mem_adjoin_simple_self F _)).2⟩
    obtain ⟨-, B, -, hB, -, hBdeg⟩ := engstrom ⟨A, hdeg, hmem⟩
    rw [Set.insert_eq, adjoin_union, h] at hB
    rw [adjoin_algebraMap_eq_top_iff.mp hB.symm] at hBdeg
    refine (Nat.dvd_one.mp (hBdeg ▸ Nat.dvd_gcd ?_ ?_)).le
    · simp [natDegree_comp]
    · exact hCH ▸ hpq ▸ natDegree_dvd_natDegree_comp p q

/-- Let `u ∘ G = v ∘ H` with `G` and `H` indecomposable, `F(G) ≠ F(H)` and degree nonzero in `F`.
Then `u = w ∘ C` and `v = w ∘ D` where `C` and `D` are indecomposable, `C ∘ G = D ∘ H`, and
`deg C = deg H` and `deg D = deg G` are coprime. -/
private theorem exists_eq_comp_of_comp_eq_comp {G H u v : F[X]} (hG : Indecomposable G)
    (hH : Indecomposable H) (huv : u.comp G = v.comp H) (hdeg : ((u.comp G).natDegree : F) ≠ 0)
    (hne : F⟮algebraMap F[X] (RatFunc F) G⟯ ≠ F⟮algebraMap F[X] (RatFunc F) H⟯) :
    ∃ w C D : F[X], u = w.comp C ∧ v = w.comp D ∧ C.comp G = D.comp H ∧ Indecomposable C ∧
      Indecomposable D ∧ C.natDegree = H.natDegree ∧ D.natDegree = G.natDegree ∧
      G.natDegree.Coprime H.natDegree := by
  have hG0 : 0 < G.natDegree := two_pos.trans_le hG.two_le_natDegree
  have hH0 : 0 < H.natDegree := two_pos.trans_le hH.two_le_natDegree
  -- `F(G)` and `F(H)` are maximal, so together they generate `F(X)`
  have hsup : F⟮algebraMap F[X] (RatFunc F) G⟯ ⊔ F⟮algebraMap F[X] (RatFunc F) H⟯ = ⊤ := by
    rcases (indecomposable_iff_forall_le hG.two_le_natDegree).mp hG _ le_sup_left with h | h
    · rcases (indecomposable_iff_forall_le hH.two_le_natDegree).mp hH _ (sup_eq_left.mp h)
        with h' | h'
      · exact absurd h' hne
      · exact absurd (adjoin_algebraMap_eq_top_iff.mp h') (by have := hG.two_le_natDegree; omega)
    · exact h
  have hmem : algebraMap F[X] (RatFunc F) (u.comp G) ∈
      F⟮algebraMap F[X] (RatFunc F) G⟯ ⊓ F⟮algebraMap F[X] (RatFunc F) H⟯ :=
    IntermediateField.mem_inf.mpr
      ⟨algebraMap_comp_mem_adjoin u G, huv ▸ algebraMap_comp_mem_adjoin v H⟩
  obtain ⟨A, B, hA, hB, hAdeg, hBdeg⟩ := engstrom ⟨_, hdeg, hmem⟩
  rw [Set.insert_eq, adjoin_union, hsup] at hB
  have hcop : G.natDegree.Coprime H.natDegree :=
    hBdeg.symm.trans (adjoin_algebraMap_eq_top_iff.mp hB.symm)
  rw [hcop.lcm_eq_mul] at hAdeg
  obtain ⟨hAG, hAH⟩ := IntermediateField.mem_inf.mp (hA ▸ mem_adjoin_simple_self F _)
  obtain ⟨C, hC⟩ := (mem_adjoin_polynomial_iff G A).mp hAG
  obtain ⟨D, hD⟩ := (mem_adjoin_polynomial_iff H A).mp hAH
  obtain ⟨w, hw⟩ := (mem_adjoin_polynomial_iff A _).mp (hA ▸ hmem)
  have hA0 : (A.natDegree : F) ≠ 0 := fun h ↦
    hdeg (by rw [hw, natDegree_comp, Nat.cast_mul, h, mul_zero])
  have hCH : C.natDegree = H.natDegree := by
    rw [hC, natDegree_comp, mul_comm] at hAdeg
    exact Nat.eq_of_mul_eq_mul_left hG0 hAdeg
  have hDG : D.natDegree = G.natDegree := by
    rw [hD, natDegree_comp] at hAdeg
    exact Nat.eq_of_mul_eq_mul_right hH0 hAdeg
  refine ⟨w, C, D, comp_right_cancel ?_ hG0, comp_right_cancel ?_ hH0, hC.symm.trans hD,
    hH.of_adjoin_inf_eq hA hC hA0 hCH, hG.of_adjoin_inf_eq (inf_comm _ _ |>.trans hA) hD hA0 hDG,
    hCH, hDG, hcop⟩
  · rw [comp_assoc, ← hC, hw]
  · rw [comp_assoc, ← hD, ← huv, hw]

/-! ### Changing the last entries of complete decompositions -/

/-- Let `l` have degree one, and let `f` and `f ∘ l` have complete decompositions `hs` and `gs`.
Then `f ∘ l` has a complete decomposition which, followed by `G`, is connected by Ritt moves with
`hs` followed by `l ∘ G`. -/
private theorem exists_isCompleteDecomposition_comp_linear {f l : F[X]} (hl : l.natDegree = 1)
    {gs hs : List F[X]} (hgs : IsCompleteDecomposition (f.comp l) gs)
    (hhs : IsCompleteDecomposition f hs) (G : F[X]) :
    ∃ m : List F[X], IsCompleteDecomposition (f.comp l) m ∧
      ReflTransGen RittMove (m ++ [G]) (hs ++ [l.comp G]) := by
  rcases hs.eq_nil_or_concat' with rfl | ⟨hs, K, rfl⟩
  · -- `f = X`, so `f ∘ l = l` has degree one, its decomposition is empty and `l = X`
    obtain rfl := isCompleteDecomposition_nil_iff.mp hhs
    rw [X_comp] at hgs ⊢
    obtain rfl := hgs.eq_nil_of_natDegree_eq_one hl
    obtain rfl := isCompleteDecomposition_nil_iff.mp hgs
    exact ⟨[], hgs, by rw [X_comp]⟩
  · -- `l` is moved to the last entry `K` of the decomposition of `f`
    obtain ⟨l', hl', hll', hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
    obtain ⟨g, K, hg, hK', rfl⟩ := isCompleteDecomposition_append_iff.mp hhs
    obtain ⟨hK, rfl⟩ := isCompleteDecomposition_singleton_iff.mp hK'
    refine ⟨hs ++ [K.comp l], ?_, .single ?_⟩
    · rw [comp_assoc]
      exact hg.append (by simpa using (indecomposable_comp_iff_right hl).mpr hK)
    · simpa [comp_assoc, hll'] using RittMove.linear hs [] (K.comp l) G l' (l.comp G) hl'
        (by rw [← comp_assoc, hl'l, X_comp])

/-- Let `C ∘ G = D ∘ H` with `C` and `D` indecomposable, let `deg C = deg H` and `deg D = deg G` be
coprime, and let `w` be nonconstant. Then `w ∘ C` and `w ∘ D` have complete decompositions that
become connected by one Ritt move after appending `G` and `H`. -/
private theorem exists_isCompleteDecomposition_rittMove {w C D G H : F[X]} (hw : w.natDegree ≠ 0)
    (hC : Indecomposable C) (hD : Indecomposable D) (h : C.comp G = D.comp H)
    (hCH : C.natDegree = H.natDegree) (hDG : D.natDegree = G.natDegree)
    (hcop : G.natDegree.Coprime H.natDegree) :
    ∃ l l' : List F[X], IsCompleteDecomposition (w.comp C) l ∧
      IsCompleteDecomposition (w.comp D) l' ∧ RittMove (l ++ [G]) (l' ++ [H]) := by
  rcases eq_or_ne w.natDegree 1 with hw1 | hw1
  · -- a factor of degree one is absorbed by `C` and `D`
    refine ⟨[w.comp C], [w.comp D], by simpa [indecomposable_comp_iff_left hw1],
      by simpa [indecomposable_comp_iff_left hw1], .swap [] [] _ _ _ _ ?_ ?_ ?_ ?_⟩
    · rw [comp_assoc, h, comp_assoc]
    · rw [natDegree_comp, hw1, one_mul, hCH]
    · rw [natDegree_comp, hw1, one_mul, hDG]
    · rw [natDegree_comp, hw1, one_mul, hCH]
      exact hcop.symm
  · obtain ⟨l, hl⟩ := exists_isCompleteDecomposition (f := w) (by omega)
    refine ⟨l ++ [C], l ++ [D], hl.append (by simpa), hl.append (by simpa), ?_⟩
    simpa using RittMove.swap l [] C G D H h hCH hDG.symm (hCH ▸ hcop.symm)

/-! ### Ritt's first theorem -/

/-- Two complete decompositions of a polynomial whose degree is nonzero in the field are connected
by finitely many Ritt moves. -/
theorem IsCompleteDecomposition.reflTransGen_rittMove {f : F[X]} (hf : (f.natDegree : F) ≠ 0)
    {gs hs : List F[X]} (hg : IsCompleteDecomposition f gs) (hh : IsCompleteDecomposition f hs) :
    ReflTransGen RittMove gs hs := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f gs hs with
  | _ n ih =>
  rcases gs.eq_nil_or_concat' with rfl | ⟨gs, G, rfl⟩
  · rw [hh.eq_nil_of_natDegree_eq_one (by simp [isCompleteDecomposition_nil_iff.mp hg])]
  rcases hs.eq_nil_or_concat' with rfl | ⟨hs, H, rfl⟩
  · rw [hg.eq_nil_of_natDegree_eq_one (by simp [isCompleteDecomposition_nil_iff.mp hh])]
  obtain ⟨u, G, hgs, hG', hGf⟩ := isCompleteDecomposition_append_iff.mp hg
  obtain ⟨hG, rfl⟩ := isCompleteDecomposition_singleton_iff.mp hG'
  obtain ⟨v, H, hhs, hH', hHf⟩ := isCompleteDecomposition_append_iff.mp hh
  obtain ⟨hH, rfl⟩ := isCompleteDecomposition_singleton_iff.mp hH'
  have hf0 : f.natDegree ≠ 0 := fun h ↦ hf (by simp [h])
  -- the composite without the last factor has smaller degree, still nonzero in `F`
  have step {u E : F[X]} (hE : Indecomposable E) (hu : u.comp E = f) :
      (u.natDegree : F) ≠ 0 ∧ u.natDegree < n := by
    rw [← hu, natDegree_comp] at hf hf0 hn
    rw [Nat.cast_mul] at hf
    exact ⟨left_ne_zero_of_mul hf, hn ▸ lt_mul_right
      (Nat.pos_of_ne_zero (left_ne_zero_of_mul hf0)) hE.two_le_natDegree⟩
  obtain ⟨hgsF, hgsn⟩ := step hG hGf
  obtain ⟨hhsF, hhsn⟩ := step hH hHf
  by_cases hGH : F⟮algebraMap F[X] (RatFunc F) G⟯ = F⟮algebraMap F[X] (RatFunc F) H⟯
  · -- `H = l ∘ G` with `l` of degree one, which is moved to the preceding factor
    obtain ⟨l, hl, rfl⟩ := (adjoin_polynomial_eq_iff G H).mp hGH
    obtain rfl : u = v.comp l := comp_right_cancel
      (by rw [hGf, comp_assoc, hHf]) (two_pos.trans_le hG.two_le_natDegree)
    obtain ⟨m, hm, hmove⟩ := exists_isCompleteDecomposition_comp_linear hl hgs hhs G
    exact (RittMove.reflTransGen_append_right (ih _ hgsn hgsF hgs hm rfl) [G]).trans hmove
  · obtain ⟨w, C, D, rfl, rfl, hCD, hC, hD, hCH, hDG, hcop⟩ :=
      exists_eq_comp_of_comp_eq_comp hG hH (hGf.trans hHf.symm) (hGf ▸ hf) hGH
    have hw0 : w.natDegree ≠ 0 := fun h ↦ hgsF (by simp [natDegree_comp, h])
    obtain ⟨m, m', hm, hm', hmove⟩ :=
      exists_isCompleteDecomposition_rittMove hw0 hC hD hCD hCH hDG hcop
    exact ((RittMove.reflTransGen_append_right (ih _ hgsn hgsF hgs hm rfl) [G]).tail hmove).trans
      (RittMove.reflTransGen_append_right (ih _ hhsn hhsF hm' hhs rfl) [H])

/-- **Ritt's first theorem**: two complete decompositions of a polynomial whose degree is nonzero in
the field have the same length and the same degrees up to order, and are connected by finitely many
Ritt moves. -/
theorem ritt_first {f : F[X]} (hf : (f.natDegree : F) ≠ 0) {gs hs : List F[X]}
    (hg : IsCompleteDecomposition f gs) (hh : IsCompleteDecomposition f hs) :
    gs.length = hs.length ∧ (gs.map natDegree).Perm (hs.map natDegree) ∧
      ReflTransGen RittMove gs hs := by
  have h := hg.reflTransGen_rittMove hf hh
  have hperm : (gs.map natDegree).Perm (hs.map natDegree) := by
    clear hg hh
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans h.map_natDegree_perm
  exact ⟨by simpa using hperm.length_eq, hperm, h⟩

end Polynomial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Coxeter.TwistedCoxeterElement.Basic
public import TauCeti.GroupTheory.TwistedReduction
import TauCeti.GroupTheory.Coxeter.CoxeterElement
import TauCeti.GroupTheory.Coxeter.Parabolic.Commute
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Reduction to twisted Coxeter elements

Let `(W, S)` be a Coxeter system with finitely many simple reflections and let `e` be a permutation
of `S`. Let `j : W →* G` be a homomorphism to a group with an endomorphism `τ` that restricts to `e`
on `S`, and let `u : G`. This file studies the elements `j x * u * j y` of `G`
under `τ`-twisted conjugation by the simple reflections of `W`.

Suppose `G` has a length function `ℓ'` with `ℓ' (j x * u * j y) = ℓ x + ℓ' u - ℓ y` whenever `y⁻¹`
is minimal in its coset `y⁻¹ W_I`. Suppose moreover that `W_I` commutes with `u`, and that `I`
contains no nonempty `e`-stable union of connected components of the diagram. The main result starts
from an element `a` of `W` that lies in no proper `e`-stable standard parabolic subgroup, and
produces a reduction path from `j a * u` to `u * j c` for an `e`-twisted Coxeter element `c`.

The example to have in mind is the Iwahori–Weyl group `G` of a quasi-split reductive group: `W` is
the finite Weyl group, `τ` is the Frobenius, `u` is the translation by a dominant cocharacter and
`W_I` is the stabilizer of this cocharacter.

## Main results

* `CoxeterSystem.exists_hasReductionPath_isTwistedCoxeterElement`: the reduction path from
  `j a * u` to `u * j c`.

## Implementation notes

The proof keeps track of two words `L` and `l` without common orbits that together meet every orbit
of `e`, where `l` meets each orbit at most once, and of the element `j (π L) * u * j (π l)`.
Conjugation by the first letter `i` of `L` either removes `i` from `L`, and then appends `e i` to
`l` if the orbit of `i` is no longer represented in `L`, or it rotates `L` by moving `i` to the end
as `e i`. In the second case `e i` belongs to `I` and commutes with `π l`. If only the second case
occurs, the orbits represented in `L` form an `e`-stable union of components in `I`, which was
excluded. The assumption on `ℓ'` makes `j` injective, so `e` preserves the Coxeter matrix; this is
not a separate hypothesis.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Proposition 11.6. The argument here is a version of He's proof in which the
  reduction only uses conjugation by simple reflections of the finite Weyl group.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.3.
-/

public section

open Equiv.Perm

namespace CoxeterSystem

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {e : Equiv.Perm B} {τ : G →* G} {ℓ' : G → ℕ} {j : W →* G} {u : G} {I : Set B}

/-- If `s i * y⁻¹` is not minimal in its coset modulo `W_I`, where `y` is the product of a word `l`
without the letter `i` and `y⁻¹` is minimal, then `i ∈ I` and `s i` commutes with `y`. -/
private theorem mem_and_commute_of_not_isMinimalCosetRep {l : List B} {i : B} (hi : i ∉ l)
    (hl : cs.IsMinimalCosetRep I (cs.wordProd l)⁻¹)
    (h : ¬ cs.IsMinimalCosetRep I (cs.wordProd l * cs.simple i)⁻¹) :
    i ∈ I ∧ Commute (cs.wordProd l) (cs.simple i) := by
  rw [mul_inv_rev, inv_simple] at h
  obtain ⟨k, hk, hik⟩ := (hl.simple_mul_or_exists_eq_mul_simple cs i).resolve_left h
  -- `s i` lies in the parabolic subgroup of `k` and the letters of `l`, hence `i = k`.
  have hmem : cs.wordProd l ∈ cs.parabolic (insert k {m | m ∈ l}) :=
    cs.wordProd_mem_parabolic fun _ hm ↦ Set.mem_insert_of_mem _ hm
  have hk' := cs.simple_mem_parabolic (Set.mem_insert k {m | m ∈ l})
  have hi' : i ∈ insert k {m | m ∈ l} := cs.simple_mem_parabolic_iff.mp <| by
    rw [eq_mul_inv_of_mul_eq hik]
    exact mul_mem (mul_mem (inv_mem hmem) hk') (inv_mem (inv_mem hmem))
  obtain rfl : i = k := hi'.resolve_right hi
  exact ⟨hk, (Commute.inv_right_iff.mp hik).symm⟩

/-- The induction claim in the proof of `exists_hasReductionPath_isTwistedCoxeterElement`: the
element attached to the words `L` and `l` reduces to `u * j c` for a twisted Coxeter element `c`. -/
private def ReducesToTwistedCoxeter (e : Equiv.Perm B) (τ : G →* G) (ℓ' : G → ℕ) (j : W →* G)
    (u : G) (I : Set B) (L l : List B) : Prop :=
  ∃ l' : List B, ∃ n, l'.Pairwise (fun i k ↦ ¬ e.SameCycle i k) ∧
    (∀ i, ∃ k ∈ l', e.SameCycle i k) ∧ cs.IsMinimalCosetRep I (cs.wordProd l')⁻¹ ∧
    n + l'.length = L.length + l.length ∧
    τ.HasReductionPath ℓ' (fun i ↦ j (cs.simple i)) n
      (j (cs.wordProd L) * u * j (cs.wordProd l)) (u * j (cs.wordProd l'))

/-- The hypotheses on the words `L` and `l` under which the induction claim is proved. -/
private structure IsReductionPair (e : Equiv.Perm B) (I : Set B) (L l : List B) : Prop where
  isReduced : cs.IsReduced L
  pairwise : l.Pairwise (fun i k ↦ ¬ e.SameCycle i k)
  disjoint : ∀ i ∈ L, ∀ k ∈ l, ¬ e.SameCycle i k
  cover : ∀ i, ∃ k ∈ L ++ l, e.SameCycle i k
  isMinimalCosetRep : cs.IsMinimalCosetRep I (cs.wordProd l)⁻¹

variable {cs} {i : B} {L l : List B}

/-- The letters of a word with pairwise different orbits are distinct. -/
private theorem nodup_of_pairwise_not_sameCycle
    (hl : l.Pairwise (fun i k ↦ ¬ e.SameCycle i k)) : l.Nodup :=
  hl.imp fun h heq ↦ h (by rw [heq])

namespace IsReductionPair

/-- The letter `e i` does not occur in the second word if `i` is a letter of the first one. -/
private theorem apply_notMem (h : cs.IsReductionPair e I (i :: L) l) : e i ∉ l := fun hmem ↦
  h.disjoint i List.mem_cons_self _ hmem (sameCycle_apply_right.mpr (.refl e i))

/-- The first letter of the first word can be removed if its orbit is still represented. -/
private theorem tail (h : cs.IsReductionPair e I (i :: L) l) (hi : ∃ k ∈ L, e.SameCycle i k) :
    cs.IsReductionPair e I L l where
  isReduced := h.isReduced.drop 1
  pairwise := h.pairwise
  disjoint k hk := h.disjoint k (List.mem_cons_of_mem _ hk)
  cover k := by
    obtain ⟨m, hm, hkm⟩ := h.cover k
    obtain rfl | hm := List.mem_cons.mp hm
    · obtain ⟨m', hm', h'⟩ := hi
      exact ⟨m', List.mem_append_left _ hm', hkm.trans h'⟩
    · exact ⟨m, hm, hkm⟩
  isMinimalCosetRep := h.isMinimalCosetRep

/-- The letters of the second word still lie in pairwise different orbits after appending `e i`, for
the first letter `i` of the first word. -/
private theorem pairwise_append (h : cs.IsReductionPair e I (i :: L) l) :
    (l ++ [e i]).Pairwise (fun i k ↦ ¬ e.SameCycle i k) := by
  refine List.pairwise_append.mpr ⟨h.pairwise, List.pairwise_singleton _ _, fun k hk m hm ↦ ?_⟩
  rw [List.mem_singleton.mp hm, Equiv.Perm.sameCycle_apply_right]
  exact fun h' ↦ h.disjoint i List.mem_cons_self k hk h'.symm

/-- The first letter `i` of the first word can be moved to the end of the second word, as `e i`, if
its orbit is not represented any more and minimality is preserved. -/
private theorem append_right (h : cs.IsReductionPair e I (i :: L) l)
    (hi : ∀ k ∈ L, ¬ e.SameCycle i k)
    (hmin : cs.IsMinimalCosetRep I (cs.wordProd (l ++ [e i]))⁻¹) :
    cs.IsReductionPair e I L (l ++ [e i]) where
  isReduced := h.isReduced.drop 1
  pairwise := h.pairwise_append
  disjoint k hk m hm := by
    obtain hm | hm := List.mem_append.mp hm
    · exact h.disjoint k (List.mem_cons_of_mem _ hk) m hm
    · rw [List.mem_singleton.mp hm, sameCycle_apply_right]
      exact fun h' ↦ hi k hk h'.symm
  cover k := by
    obtain ⟨m, hm, hkm⟩ := h.cover k
    obtain rfl | hm := List.mem_cons.mp hm
    · exact ⟨e m, by simp, by simpa using hkm⟩
    · exact ⟨m, by rw [← List.append_assoc]; exact List.mem_append_left _ hm, hkm⟩
  isMinimalCosetRep := hmin

/-- The first letter `i` of the first word can be moved to its end, as `e i`, if this gives a
reduced word. -/
private theorem append_left (h : cs.IsReductionPair e I (i :: L) l)
    (hred : cs.IsReduced (L ++ [e i])) : cs.IsReductionPair e I (L ++ [e i]) l where
  isReduced := hred
  pairwise := h.pairwise
  disjoint k hk m hm := by
    obtain hk | hk := List.mem_append.mp hk
    · exact h.disjoint k (List.mem_cons_of_mem _ hk) m hm
    · rw [List.mem_singleton.mp hk, sameCycle_apply_left]
      exact h.disjoint i List.mem_cons_self m hm
  cover k := by
    obtain ⟨m, hm, hkm⟩ := h.cover k
    obtain rfl | hm := List.mem_cons.mp hm
    · exact ⟨e m, by simp, by simpa using hkm⟩
    · exact ⟨m, by simp at hm ⊢; tauto, hkm⟩
  isMinimalCosetRep := h.isMinimalCosetRep

end IsReductionPair

/-- Multiplication by the first letter removes it. -/
private theorem map_simple_mul_map_wordProd_cons (i : B) (L l : List B) :
    j (cs.simple i) * (j (cs.wordProd (i :: L)) * u * j (cs.wordProd l)) =
      j (cs.wordProd L) * u * j (cs.wordProd l) := by
  rw [cs.wordProd_cons, map_mul]
  simp only [← mul_assoc, ← map_mul, cs.simple_mul_simple_self, one_mul]

/-- Twisted conjugation by the first letter `i` of the first word moves it to the end of the second
word, as `e i`. -/
private theorem map_simple_mul_map_wordProd_cons_mul_inv
    (hτ : ∀ i, τ (j (cs.simple i)) = j (cs.simple (e i))) (i : B) (L l : List B) :
    j (cs.simple i) * (j (cs.wordProd (i :: L)) * u * j (cs.wordProd l)) *
      (τ (j (cs.simple i)))⁻¹ = j (cs.wordProd L) * u * j (cs.wordProd (l ++ [e i])) := by
  rw [map_simple_mul_map_wordProd_cons, hτ, ← map_inv, inv_simple, cs.wordProd_append,
    cs.wordProd_singleton, map_mul, mul_assoc _ (j _) (j _)]

/-- The step of the reduction that lowers the length: if `(π l * s (e i))⁻¹` is minimal in its coset
and the claim holds for the word `L`, then it holds for `i :: L`. -/
private theorem IsReductionPair.reducesToTwistedCoxeter_cons
    (hτ : ∀ i, τ (j (cs.simple i)) = j (cs.simple (e i)))
    (hℓ : ∀ x y, cs.IsMinimalCosetRep I y⁻¹ →
      ℓ' (j x * u * j y) + cs.length y = cs.length x + ℓ' u)
    (ih : ∀ l', cs.IsReductionPair e I L l' → cs.ReducesToTwistedCoxeter e τ ℓ' j u I L l')
    (h : cs.IsReductionPair e I (i :: L) l)
    (hmin : cs.IsMinimalCosetRep I (cs.wordProd (l ++ [e i]))⁻¹) :
    cs.ReducesToTwistedCoxeter e τ ℓ' j u I (i :: L) l := by
  have hmul := map_simple_mul_map_wordProd_cons (cs := cs) (j := j) (u := u) i L l
  have hconj := map_simple_mul_map_wordProd_cons_mul_inv (u := u) hτ i L l
  have hw := hℓ (cs.wordProd (i :: L)) _ h.isMinimalCosetRep
  have hsw := hℓ (cs.wordProd L) _ h.isMinimalCosetRep
  have hsws := hℓ (cs.wordProd L) _ hmin
  have hL : cs.IsReduced L := h.isReduced.drop 1
  rw [h.isReduced.eq, List.length_cons] at hw
  rw [hL.eq] at hsw hsws
  rw [(cs.isReduced_of_nodup (nodup_of_pairwise_not_sameCycle h.pairwise)).eq] at hw hsw
  rw [(cs.isReduced_of_nodup (nodup_of_pairwise_not_sameCycle h.pairwise_append)).eq,
    List.length_append, List.length_singleton] at hsws
  have h₁ : ℓ' (j (cs.simple i) * (j (cs.wordProd (i :: L)) * u * j (cs.wordProd l))) + 1 =
      ℓ' (j (cs.wordProd (i :: L)) * u * j (cs.wordProd l)) := by rw [hmul]; omega
  have h₂ : ℓ' (j (cs.simple i) * (j (cs.wordProd (i :: L)) * u * j (cs.wordProd l)) *
      (τ (j (cs.simple i)))⁻¹) + 1 =
      ℓ' (j (cs.simple i) * (j (cs.wordProd (i :: L)) * u * j (cs.wordProd l))) := by
    rw [hconj, hmul]; omega
  by_cases hi : ∃ k ∈ L, e.SameCycle i k
  · obtain ⟨l', n, hl', hcov, hl'min, hn, hpath⟩ := ih l (h.tail hi)
    exact ⟨l', n + 1, hl', hcov, hl'min, by simp only [List.length_cons]; omega,
      .mul i h₁ h₂ (by rwa [hmul])⟩
  · push Not at hi
    obtain ⟨l', n, hl', hcov, hl'min, hn, hpath⟩ := ih _ (h.append_right hi hmin)
    exact ⟨l', n, hl', hcov, hl'min, by simp at hn ⊢; omega,
      .conj_of_lt i h₁ h₂ (by rwa [hconj])⟩

/-- One step of the reduction: if the claim fails for `i :: L` and `l`, but holds for the word `L`,
then `e i` belongs to `I` and commutes with the product of `l`, and the claim also fails for the
rotated word `L ++ [e i]`. -/
private theorem IsReductionPair.rotate (hτ : ∀ i, τ (j (cs.simple i)) = j (cs.simple (e i)))
    (hℓ : ∀ x y, cs.IsMinimalCosetRep I y⁻¹ →
      ℓ' (j x * u * j y) + cs.length y = cs.length x + ℓ' u)
    (hu : ∀ i ∈ I, Commute (j (cs.simple i)) u)
    (ih : ∀ l', cs.IsReductionPair e I L l' → cs.ReducesToTwistedCoxeter e τ ℓ' j u I L l')
    (h : cs.IsReductionPair e I (i :: L) l)
    (hbad : ¬ cs.ReducesToTwistedCoxeter e τ ℓ' j u I (i :: L) l) :
    (e i ∈ I ∧ Commute (cs.wordProd l) (cs.simple (e i))) ∧
      cs.IsReductionPair e I (L ++ [e i]) l ∧
      ¬ cs.ReducesToTwistedCoxeter e τ ℓ' j u I (L ++ [e i]) l := by
  have hmin := mt (h.reducesToTwistedCoxeter_cons hτ hℓ ih) hbad
  rw [cs.wordProd_append, cs.wordProd_singleton] at hmin
  obtain ⟨heI, hcomm⟩ :=
    cs.mem_and_commute_of_not_isMinimalCosetRep h.apply_notMem h.isMinimalCosetRep hmin
  have hL : cs.IsReduced L := h.isReduced.drop 1
  have hmul := map_simple_mul_map_wordProd_cons (cs := cs) (j := j) (u := u) i L l
  -- Now `s (e i)` commutes with the product of `l` and with `u`.
  have hconj : j (cs.simple i) * (j (cs.wordProd (i :: L)) * u * j (cs.wordProd l)) *
      (τ (j (cs.simple i)))⁻¹ = j (cs.wordProd (L ++ [e i])) * u * j (cs.wordProd l) := by
    rw [map_simple_mul_map_wordProd_cons_mul_inv hτ, cs.wordProd_append, cs.wordProd_append,
      cs.wordProd_singleton, hcomm.eq, map_mul, map_mul, mul_assoc (j _) (j _) u, (hu _ heI).eq]
    simp only [mul_assoc]
  have hw := hℓ (cs.wordProd (i :: L)) _ h.isMinimalCosetRep
  have hsw := hℓ (cs.wordProd L) _ h.isMinimalCosetRep
  have hsws := hℓ (cs.wordProd (L ++ [e i])) _ h.isMinimalCosetRep
  rw [h.isReduced.eq, List.length_cons] at hw
  by_cases hdesc : cs.IsRightDescent (cs.wordProd L) (e i)
  · -- Then `e i` is a letter of `L`, and the claim for `L` gives that for `i :: L`.
    have heL : e i ∈ L := by
      by_contra hmem
      refine cs.not_isLeftDescent_wordProd_of_notMem (l := L.reverse) (by simpa using hmem) ?_
      rwa [cs.wordProd_reverse, cs.isLeftDescent_inv_iff]
    have hlen := cs.isRightDescent_iff.mp hdesc
    rw [← cs.wordProd_singleton, ← cs.wordProd_append, hL.eq] at hlen
    rw [hL.eq] at hsw
    obtain ⟨l', n, hl', hcov, hl'min, hn, hpath⟩ :=
      ih l (h.tail ⟨e i, heL, sameCycle_apply_right.mpr (.refl e i)⟩)
    exact absurd ⟨l', n + 1, hl', hcov, hl'min, by simp only [List.length_cons]; omega,
      .mul i (by rw [hmul]; omega) (by rw [hconj, hmul]; omega) (by rwa [hmul])⟩ hbad
  · have hred : cs.IsReduced (L ++ [e i]) := by
      rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton,
        cs.not_isRightDescent_iff.mp hdesc, hL.eq, List.length_append, List.length_singleton]
    refine ⟨⟨heI, hcomm⟩, h.append_left hred, fun ⟨l', n, hl', hcov, hl'min, hn, hpath⟩ ↦ hbad
      ⟨l', n, hl', hcov, hl'min, by simp at hn ⊢; omega, .conj i ?_ (by rwa [hconj])⟩⟩
    rw [hred.eq, List.length_append, List.length_singleton] at hsws
    rw [hconj]
    omega

/-- Rotating a word completely: if the claim fails for `L₁ ++ L₂` and `l`, but holds for all shorter
words, then the letters `e i` with `i ∈ L₁` belong to `I` and commute with the product of `l`, and
the claim also fails for `L₂ ++ L₁.map e`. -/
private theorem IsReductionPair.rotate_append
    (hτ : ∀ i, τ (j (cs.simple i)) = j (cs.simple (e i)))
    (hℓ : ∀ x y, cs.IsMinimalCosetRep I y⁻¹ →
      ℓ' (j x * u * j y) + cs.length y = cs.length x + ℓ' u)
    (hu : ∀ i ∈ I, Commute (j (cs.simple i)) u) {N : ℕ}
    (ih : ∀ L l, L.length < N → cs.IsReductionPair e I L l →
      cs.ReducesToTwistedCoxeter e τ ℓ' j u I L l) (L₁ : List B) :
    ∀ L₂ : List B, (L₁ ++ L₂).length = N → cs.IsReductionPair e I (L₁ ++ L₂) l →
      ¬ cs.ReducesToTwistedCoxeter e τ ℓ' j u I (L₁ ++ L₂) l →
      (∀ i ∈ L₁, e i ∈ I ∧ Commute (cs.wordProd l) (cs.simple (e i))) ∧
        cs.IsReductionPair e I (L₂ ++ L₁.map e) l ∧
        ¬ cs.ReducesToTwistedCoxeter e τ ℓ' j u I (L₂ ++ L₁.map e) l := by
  induction L₁ with
  | nil => intro L₂ _ h hbad; simpa using ⟨h, hbad⟩
  | cons i L₁ hrec =>
    intro L₂ hN h hbad
    simp only [List.cons_append, List.length_cons] at hN
    obtain ⟨hi, h', hbad'⟩ := IsReductionPair.rotate hτ hℓ hu
      (fun l' ↦ ih (L₁ ++ L₂) l' (by omega)) h hbad
    rw [List.append_assoc] at h' hbad'
    obtain ⟨hL₁, h'', hbad''⟩ := hrec (L₂ ++ [e i]) (by simp at hN ⊢; omega) h' hbad'
    exact ⟨List.forall_mem_cons.mpr ⟨hi, hL₁⟩, by simpa using h'', by simpa using hbad''⟩

/-- If the claim fails for `L` and `l`, but holds for all shorter words `L`, then every index in the
orbit of a letter of `L` belongs to `I`, and its simple reflection commutes with the product of
`l`. -/
private theorem IsReductionPair.mem_and_commute_of_sameCycle [Finite B]
    (hτ : ∀ i, τ (j (cs.simple i)) = j (cs.simple (e i)))
    (hℓ : ∀ x y, cs.IsMinimalCosetRep I y⁻¹ →
      ℓ' (j x * u * j y) + cs.length y = cs.length x + ℓ' u)
    (hu : ∀ i ∈ I, Commute (j (cs.simple i)) u)
    (ih : ∀ L' l', L'.length < L.length → cs.IsReductionPair e I L' l' →
      cs.ReducesToTwistedCoxeter e τ ℓ' j u I L' l')
    (h : cs.IsReductionPair e I L l)
    (hbad : ¬ cs.ReducesToTwistedCoxeter e τ ℓ' j u I L l) {k : B} (hk : k ∈ L)
    (hki : e.SameCycle k i) : i ∈ I ∧ Commute (cs.wordProd l) (cs.simple i) := by
  have step (n : ℕ) (hn : cs.IsReductionPair e I (L.map (e ^ n)) l ∧
      ¬ cs.ReducesToTwistedCoxeter e τ ℓ' j u I (L.map (e ^ n)) l) :=
    IsReductionPair.rotate_append hτ hℓ hu ih (L.map (e ^ n)) []
      (by simp) (by simpa using hn.1) (by simpa using hn.2)
  have hbadn (n : ℕ) : cs.IsReductionPair e I (L.map (e ^ n)) l ∧
      ¬ cs.ReducesToTwistedCoxeter e τ ℓ' j u I (L.map (e ^ n)) l := by
    induction n with
    | zero => simpa using ⟨h, hbad⟩
    | succ n hn => simpa [pow_succ', Function.comp_def] using (step n hn).2
  obtain ⟨n, hn, -, rfl⟩ := hki.exists_pow_eq''
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  simpa [pow_succ'] using (step n (hbadn n)).1 _ (List.mem_map_of_mem hk)

/-- The induction claim holds for all admissible pairs of words. -/
private theorem IsReductionPair.reducesToTwistedCoxeter [Finite B]
    (hτ : ∀ i, τ (j (cs.simple i)) = j (cs.simple (e i)))
    (hℓ : ∀ x y, cs.IsMinimalCosetRep I y⁻¹ →
      ℓ' (j x * u * j y) + cs.length y = cs.length x + ℓ' u)
    (hu : ∀ i ∈ I, Commute (j (cs.simple i)) u)
    (hI : ∀ J ⊆ I, e '' J = J → (∀ i ∈ J, ∀ k ∉ J, M i k = 2) → J = ∅)
    (h : cs.IsReductionPair e I L l) : cs.ReducesToTwistedCoxeter e τ ℓ' j u I L l := by
  induction hN : L.length using Nat.strong_induction_on generalizing L l with
  | _ N ih =>
  subst hN
  obtain rfl | hne := eq_or_ne L []
  · exact ⟨l, 0, h.pairwise, by simpa using h.cover, h.isMinimalCosetRep, by simp, by
      simpa using .refl _⟩
  by_contra hbad
  let J : Set B := {i | ∃ k ∈ L, e.SameCycle k i}
  have hJ (i) (hi : i ∈ J) : i ∈ I ∧ Commute (cs.wordProd l) (cs.simple i) :=
    have ⟨_, hk, hki⟩ := hi
    h.mem_and_commute_of_sameCycle hτ hℓ hu (fun _ _ hlt h' ↦ ih _ hlt h' rfl) hbad hk hki
  have heJ (i) : e i ∈ J ↔ i ∈ J := by simp [J]
  -- By the length formula `j` is injective, so `τ` transports commutation relations along `e`.
  have hj : Function.Injective j := (injective_iff_map_eq_one j).mpr fun x hx ↦ by
    simpa [hx, cs.length_eq_zero_iff] using hℓ x 1 (by simpa using cs.isMinimalCosetRep_one I)
  refine hne (List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦ ?_)
  refine (hI J (fun i hi ↦ (hJ i hi).1) (Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun i hi ↦ (heJ i).mpr hi) fun i hi ↦
      ⟨e.symm i, (heJ _).mp (by simpa using hi), e.apply_symm_apply i⟩) fun i hi k hk ↦ ?_).subset
        (⟨i, hi, .refl e i⟩ : i ∈ J)
  refine (cs.commute_simple_iff_of_ne (ne_of_mem_of_not_mem hi hk)).mp ?_
  -- The orbit of `k` is represented by a letter `m` of `l`.
  obtain ⟨m, hm, hkm⟩ := h.cover k
  obtain hm | hm := List.mem_append.mp hm
  · exact absurd ⟨m, hm, hkm.symm⟩ hk
  obtain ⟨n, -, -, rfl⟩ := hkm.symm.exists_pow_eq''
  clear hk hkm
  induction n generalizing i with
  | zero => exact ((cs.commute_wordProd_simple_iff_of_nodup
      (nodup_of_pairwise_not_sameCycle h.pairwise)).mp (hJ i hi).2 m hm).symm
  | succ n hn =>
    have := ((hn (e.symm i) ((heJ _).mp (by simpa using hi))).map j).map τ
    simp only [hτ, e.apply_symm_apply] at this
    simpa [pow_succ'] using this.of_map hj

variable (cs)

/-- **Reduction to a twisted Coxeter element.** Let `e` be a permutation of the simple reflections
of a Coxeter system `(W, S)` with `S` finite, let `τ` be an endomorphism of a group `G` that
restricts to `e` along `j : W →* G`, and let `u : G`, `I ⊆ S` and `ℓ' : G → ℕ` satisfy the
following.

* If `y⁻¹` is minimal in `y⁻¹ W_I`, then `ℓ' (j x * u * j y) = ℓ x + ℓ' u - ℓ y` for all `x`.
* The simple reflections in `I` commute with `u`.
* No nonempty `e`-stable subset of `I` is a union of connected components of the diagram: if
  `J ⊆ I` is `e`-stable and `M i k = 2` for all `i ∈ J` and `k ∉ J`, then `J` is empty.

If `a ∈ W` lies in no proper `e`-stable standard parabolic subgroup, there is a reduction path from
`j a * u` to `u * j c` with `ℓ a - ℓ c` multiplication steps, where `c` is an `e`-twisted Coxeter
element and `c⁻¹` is minimal in `c⁻¹ W_I`. -/
theorem exists_hasReductionPath_isTwistedCoxeterElement [Finite B]
    (hτ : ∀ i, τ (j (cs.simple i)) = j (cs.simple (e i)))
    (hℓ : ∀ x y, cs.IsMinimalCosetRep I y⁻¹ →
      ℓ' (j x * u * j y) + cs.length y = cs.length x + ℓ' u)
    (hu : ∀ i ∈ I, Commute (j (cs.simple i)) u)
    (hI : ∀ J ⊆ I, e '' J = J →
      (∀ i ∈ J, ∀ k ∉ J, M i k = 2) → J = ∅) {a : W}
    (ha : ∀ J, e '' J = J → a ∈ cs.parabolic J → J = Set.univ) :
    ∃ c n, cs.IsTwistedCoxeterElement e c ∧ cs.IsMinimalCosetRep I c⁻¹ ∧
      n + cs.length c = cs.length a ∧
      τ.HasReductionPath ℓ' (fun i ↦ j (cs.simple i)) n (j a * u) (u * j c) := by
  obtain ⟨L, hL, rfl⟩ := cs.exists_isReduced a
  have hcover : {i | ∃ k ∈ L, e.SameCycle i k} = Set.univ := by
    refine ha _ ?_ (cs.wordProd_mem_parabolic fun i hi ↦ ⟨i, hi, .refl e i⟩)
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun i hi ↦ by simpa using hi) fun i hi ↦
      ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩
  obtain ⟨l, n, hl, hcov, hmin, hn, hpath⟩ :=
    IsReductionPair.reducesToTwistedCoxeter (L := L) (l := []) hτ hℓ hu hI
      ⟨hL, List.Pairwise.nil, by simp, by simpa [Set.eq_univ_iff_forall] using hcover, by
        simpa using cs.isMinimalCosetRep_one I⟩
  refine ⟨_, n, isTwistedCoxeterElement_iff.mpr ⟨l, hl, hcov, rfl⟩, hmin, ?_, by simpa using hpath⟩
  rw [(cs.isReduced_of_nodup (nodup_of_pairwise_not_sameCycle hl)).eq, hL.eq]
  simpa using hn

end CoxeterSystem

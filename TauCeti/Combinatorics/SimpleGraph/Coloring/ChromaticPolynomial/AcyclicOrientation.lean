/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Tutte
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Orientation
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Add

/-!
# Acyclic orientations and the chromatic polynomial

Stanley's theorem: a graph `G` on `n` vertices has `(-1)^n P_G(-1)` acyclic orientations, where
`P_G` is the chromatic polynomial. In terms of the cycle matroid `M` of `G` this number is the Tutte
evaluation `T_M(2, 0)`, and the complete graph on `n` vertices has `n!` acyclic orientations.

The proof compares two recursions over the independent sets `S` of vertices. Restricting to the
vertices outside `S` is a bijection from the acyclic orientations of `G` in which every vertex of
`S` is a source onto the acyclic orientations of `G[Sᶜ]`. An acyclic orientation of a nonempty
finite graph has a source, so by inclusion–exclusion over the sets of sources the numbers `a` of
acyclic orientations satisfy `∑_S (-1)^|S| a(G[Sᶜ]) = 0`. The addition formula for the chromatic
polynomial at `0 = 1 + (-1)` is the same recursion for `(-1)^n P_G(-1)`, because `P_{G[S]}(1)` is
`1` when `S` is independent and `0` otherwise.

This is the plan of Lass's note cited below, where the two recursions are identities between
generating functions in the algebra of set functions. With `T_S` the product of the variables of the
vertices in `S`, and sums over the independent sets `S`, the generating function of `a` is the
inverse of `∑_S (-1)^|S| T_S`, and that of the values `P(k)` is the `k`-th power of `∑_S T_S`. Lass
deduces the first identity from the inversion formula of Cartier and Foata; here it is proved
directly, by the inclusion–exclusion over sets of sources.

## Main statements

* `SimpleGraph.ncard_isAcyclic_orientation`: Stanley's theorem.
* `Matroid.IsGraphicMatroid.ncard_isAcyclic_orientation`: the number of acyclic orientations is
  `T_M(2, 0)` for the cycle matroid `M`.
* `SimpleGraph.ncard_isAcyclic_orientation_top`: the complete graph on `n` vertices has `n!` acyclic
  orientations.

## References

* R. P. Stanley, *Acyclic orientations of graphs*, Discrete Math. 5 (1973), 171–178,
  Corollary 1.3.
* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, Corollary 2.3.
* J. A. Ellis-Monaghan and C. Merino, *Graph polynomials and their applications I: the Tutte
  polynomial*, arXiv:0803.3079v2, Theorem 8.
* B. Lass, *Le polynôme chromatique*, appendix (2006) to the electronic edition of P. Cartier and
  D. Foata, *Problèmes combinatoires de commutation et réarrangements*, Lecture Notes in Math. 85,
  Springer, 1969, for the plan of the proof.
-/

public section

open Finset Polynomial TauCeti.DoubledQuiver

universe u

namespace SimpleGraph

variable {V : Type u} (G : SimpleGraph V)

/-- If `S` is independent, restriction to the vertices outside `S` is a bijection from the acyclic
orientations of `G` in which every vertex of `S` is a source onto the acyclic orientations of
`G[Sᶜ]`. -/
private lemma bijOn_comap_induce_compl {S : Set V} (hS : G.IsIndepSet S) :
    Set.BijOn (Orientation.comap (Embedding.induce Sᶜ).toHom)
      {o : Orientation G | TauCeti.Quiver.IsAcyclic (OrientedQuiver G o) ∧
        ∀ d : G.Dart, d.fst ∈ S → d ∈ o}
      {o | TauCeti.Quiver.IsAcyclic (OrientedQuiver (G.induce Sᶜ) o)} := by
  classical
  refine ⟨fun o ho ↦ ?_, fun o₁ h₁ o₂ h₂ h ↦ ?_, fun o ho ↦ ?_⟩
  · exact (OrientedQuiver.map (Embedding.induce Sᶜ).toHom
      fun d hd ↦ by simpa using hd).isAcyclic_of_codomain ho.1
  · ext d
    by_cases hf : d.fst ∈ S
    · exact iff_of_true (h₁.2 d hf) (h₂.2 d hf)
    by_cases hs : d.snd ∈ S
    · exact iff_of_false ((o₁.symm_mem_iff_notMem d).1 (h₁.2 d.symm hs))
        ((o₂.symm_mem_iff_notMem d).1 (h₂.2 d.symm hs))
    simpa using SetLike.ext_iff.1 h ⟨(⟨d.fst, hf⟩, ⟨d.snd, hs⟩), d.adj⟩
  · -- Put the vertices of `S` below all others in a linear order that induces `o`.
    obtain ⟨_, rfl⟩ := (OrientedQuiver.isAcyclic_iff_exists_ofLinearOrder_eq _ o).1 ho
    let C : G.Coloring (WithBot ↥Sᶜ) :=
      Coloring.mk (fun v ↦ if h : v ∈ S then ⊥ else ((⟨v, h⟩ : ↥Sᶜ) : WithBot ↥Sᶜ)) <| by
        intro v w hvw
        by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
        · exact absurd hvw (hS hv hw hvw.ne)
        all_goals simp [hv, hw, hvw.ne]
    have hC (v : V) : C v = if h : v ∈ S then ⊥ else ((⟨v, h⟩ : ↥Sᶜ) : WithBot ↥Sᶜ) := rfl
    refine ⟨C.orientation, ⟨C.isAcyclic_orientation, fun d hd ↦ ?_⟩, ?_⟩
    · have hs : d.snd ∉ S := fun hs ↦ hS hd hs d.fst_ne_snd d.adj
      simp [hC, hd, hs]
    · ext d
      have hf : (d.fst : V) ∉ S := d.fst.property
      have hs : (d.snd : V) ∉ S := d.snd.property
      simp [hC, hf, hs]

open Classical in
/-- An acyclic orientation of a finite nonempty graph has a source, so the alternating sum over its
sets of sources vanishes. -/
private lemma sum_sources_eq_zero [Fintype V] [Nonempty V] {o : Orientation G}
    (ho : TauCeti.Quiver.IsAcyclic (OrientedQuiver G o)) :
    ∑ S ∈ {S : Finset V | G.IsIndepSet S},
      (-1 : ℤ) ^ #S * (if ∀ d : G.Dart, d.fst ∈ (S : Set V) → d ∈ o then 1 else 0) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ d : G.Dart, d.fst = m → d ∈ o := by
    obtain ⟨_, rfl⟩ := (OrientedQuiver.isAcyclic_iff_exists_ofLinearOrder_eq _ o).1 ho
    obtain ⟨m, hm⟩ := Finite.exists_min (id : V → V)
    refine ⟨m, ?_⟩
    rintro d rfl
    exact (Orientation.mem_ofLinearOrder_iff G d).2 ((hm d.snd).lt_of_ne d.fst_ne_snd)
  -- The sum runs over the subsets of the set `T` of sources, which is independent.
  let T : Finset V := {v | ∀ d : G.Dart, d.fst = v → d ∈ o}
  have hT (S : Finset V) : (G.IsIndepSet S ∧ ∀ d : G.Dart, d.fst ∈ (S : Set V) → d ∈ o) ↔
      S ∈ T.powerset := by
    rw [mem_powerset]
    refine ⟨fun h v hv ↦ mem_filter.2 ⟨mem_univ _, fun d hd ↦
      h.2 d (hd ▸ hv)⟩, fun h ↦ ⟨?_, ?_⟩⟩
    · intro v hv w hw _ hvw
      exact (o.symm_notMem_iff_mem ⟨(v, w), hvw⟩).2 ((mem_filter.1 (h hv)).2 _ rfl)
        ((mem_filter.1 (h hw)).2 _ rfl)
    · exact fun d hd ↦ (mem_filter.1 (h hd)).2 d rfl
  refine .trans ?_ (sum_powerset_neg_one_pow_card_of_nonempty (x := T)
    ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩⟩)
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_filter]
  exact sum_congr (by ext S; rw [← hT]; simp) fun _ _ ↦ rfl

open Classical in
/-- The numbers of acyclic orientations of the induced subgraphs of a finite nonempty graph satisfy
`∑_S (-1)^|S| a(G[Sᶜ]) = 0`, the sum over the independent sets `S`. -/
private lemma sum_ncard_isAcyclic_orientation_induce_compl [Fintype V] [Nonempty V] :
    ∑ S ∈ {S : Finset V | G.IsIndepSet S}, (-1 : ℤ) ^ #S *
      {o | TauCeti.Quiver.IsAcyclic (OrientedQuiver (G.induce (S : Set V)ᶜ) o)}.ncard = 0 := by
  have : Finite (Orientation G) := Finite.of_injective _ SetLike.coe_injective
  have := Fintype.ofFinite (Orientation G)
  calc
    _ = ∑ S ∈ {S : Finset V | G.IsIndepSet S},
          ∑ o : Orientation G with TauCeti.Quiver.IsAcyclic (OrientedQuiver G o),
            (-1 : ℤ) ^ #S * (if ∀ d : G.Dart, d.fst ∈ (S : Set V) → d ∈ o then 1 else 0) := by
      refine sum_congr rfl fun S hS ↦ ?_
      rw [← (G.bijOn_comap_induce_compl (mem_filter.1 hS).2).ncard_eq, ← mul_sum, sum_boole,
        filter_filter, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun o ho ↦ G.sum_sources_eq_zero (mem_filter.1 ho).2

open Classical in
/-- The addition formula at `0 = 1 + (-1)`: the values `P(-1)` of the induced subgraphs of a finite
nonempty graph satisfy `∑_S P_{G[Sᶜ]}(-1) = 0`, the sum over the independent sets `S`. -/
private lemma sum_eval_neg_one_chromaticPolynomial_induce_compl [Fintype V] [Nonempty V] :
    ∑ S ∈ {S : Finset V | G.IsIndepSet S},
      (G.induce (S : Set V)ᶜ).chromaticPolynomial.eval (-1) = 0 := by
  have h := G.eval_add_chromaticPolynomial 1 (-1)
  rw [add_neg_cancel, eval_zero_chromaticPolynomial] at h
  rw [h, sum_filter]
  simp only [eval_one_chromaticPolynomial, induce_eq_bot_iff, ite_mul, one_mul, zero_mul]
  congr! -- the instances `Fintype (G.induce S).edgeSet` of the two sides

/-- **Stanley's theorem on acyclic orientations.** A finite graph `G` on `n` vertices has
`(-1)^n P_G(-1)` acyclic orientations. The vertex type must be finite: on an infinite one a graph
with a single edge has two acyclic orientations and chromatic polynomial `0`. -/
theorem ncard_isAcyclic_orientation [Finite V] [Fintype G.edgeSet] :
    ({o : Orientation G | TauCeti.Quiver.IsAcyclic (OrientedQuiver G o)}.ncard : ℤ) =
      (-1) ^ Nat.card V * G.chromaticPolynomial.eval (-1) := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    have := Fintype.ofFinite V
    cases isEmpty_or_nonempty V with
    | inl hV =>
      have h : {o : Orientation G | TauCeti.Quiver.IsAcyclic (OrientedQuiver G o)} =
          {⟨∅, fun d ↦ isEmptyElim d.fst⟩} :=
        Set.eq_singleton_iff_unique_mem.2
          ⟨TauCeti.Quiver.isAcyclic_def.2 fun a ↦
              isEmptyElim ((OrientedQuiver.vertexEquiv G _).symm a),
            fun _ _ ↦ Orientation.ext fun d ↦ isEmptyElim d.fst⟩
      simp [h, ← hn]
    | inr hV =>
      -- The difference of the two recursions; the terms with `S` nonempty vanish by induction.
      have h := sub_eq_zero.2 <| (G.sum_ncard_isAcyclic_orientation_induce_compl).trans
        (mul_eq_zero_of_right ((-1) ^ n) G.sum_eval_neg_one_chromaticPolynomial_induce_compl).symm
      rw [mul_sum, ← sum_sub_distrib, sum_eq_single_of_mem ∅ (by simp) fun S _ hne ↦ ?_,
        sub_eq_zero, ← (G.bijOn_comap_induce_compl (by simp)).ncard_eq] at h
      · have e : G.induce ((∅ : Finset V) : Set V)ᶜ ≃g G := by
          rw [coe_empty, Set.compl_empty]
          exact induceUnivIso G
        simpa [e.chromaticPolynomial_eq] using h
      · have hcard : #S + Nat.card ↥(S : Set V)ᶜ = n := by
          rw [← hn, ← Set.ncard_coe_finset, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
        have hlt : Nat.card ↥(S : Set V)ᶜ < n := by
          have := (ne_empty_iff_nonempty.1 hne).card_pos
          omega
        rw [ih _ hlt (G.induce (S : Set V)ᶜ) rfl, ← mul_assoc, ← pow_add, hcard, sub_self]

/-- The complete graph on `n` vertices has `n!` acyclic orientations. -/
theorem ncard_isAcyclic_orientation_top [Finite V] :
    {o : Orientation (⊤ : SimpleGraph V) |
      TauCeti.Quiver.IsAcyclic (OrientedQuiver ⊤ o)}.ncard = (Nat.card V).factorial := by
  classical
  have := Fintype.ofFinite V
  have h := (⊤ : SimpleGraph V).ncard_isAcyclic_orientation
  rw [chromaticPolynomial_top, ← ascPochhammer_eval_neg_eq_descPochhammer, neg_neg,
    ascPochhammer_eval_one] at h
  exact_mod_cast h

end SimpleGraph

namespace Matroid.IsGraphicMatroid

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : Matroid (Sym2 V)}

/-- The number of acyclic orientations of a finite graph is the value `T_M(2, 0)` of the Tutte
polynomial of its cycle matroid `M`. -/
theorem ncard_isAcyclic_orientation (hM : M.IsGraphicMatroid G) :
    ({o : Orientation G | TauCeti.Quiver.IsAcyclic (OrientedQuiver G o)}.ncard : ℤ) =
      MvPolynomial.eval ![2, 0] M.tuttePolynomial := by
  classical
  have := Fintype.ofFinite V
  have hc : numComponents G.edgeSet ≤ Nat.card V :=
    Nat.le_of_add_left_le (hM.toNat_eRk_add_numComponents subset_rfl).le
  have hsign : (-1 : ℤ) ^ Nat.card V *
      ((-1) ^ (Nat.card V - numComponents G.edgeSet) * (-1) ^ numComponents G.edgeSet) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hc, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have heval : (MvPolynomial.aeval ![1 - X, 0] M.tuttePolynomial : ℤ[X]).eval (-1) =
      MvPolynomial.eval ![2, 0] M.tuttePolynomial := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
    refine congrArg (fun v ↦ MvPolynomial.aeval v M.tuttePolynomial) (_root_.funext fun i ↦ ?_)
    fin_cases i <;> simp
  rw [G.ncard_isAcyclic_orientation, hM.chromaticPolynomial_eq_tuttePolynomial]
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_X, heval]
  rw [← mul_assoc, hsign, one_mul]

end Matroid.IsGraphicMatroid

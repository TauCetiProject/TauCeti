/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Eulerian.Prescribed
public import TauCeti.Combinatorics.WeightedDigraph.Charpoly
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The BEST theorem

For a finite balanced arrow family with positive out-degrees, the number of Eulerian circuits
starting with a specified arrow is the arborescence sum at its source times the product of
`(outDegree Q v - 1)!` over all vertices. Parallel arrows keep their identities and loops are
allowed. No connectivity assumption is needed: in the disconnected case both counts vanish.

The proof partitions the departure orders in the last-exit bijection by the tree of final
arrows. Each tree contributes equally (`TauCeti.LastExitOrders.card_head_last_eq`),
and `TauCeti.card_sigma_isArborescence` counts the trees with arrow multiplicities.

By the directed matrix-tree theorem the arborescence sum is a reduced determinant of the out-degree
Laplacian of the arrow counts (`TauCeti.ArrowWalk.card_isEulerianCircuit_head_eq_det_mul`), and,
after multiplication by the number of vertices, the product of the eigenvalues of that Laplacian
other than one `0` (`TauCeti.ArrowWalk.card_mul_card_isEulerianCircuit_head_eq_prod_roots`).

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Theorem 10.2 and its proof, pp. 191–192, and Corollary 10.5, p. 194.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Corollary 5.6.7.
* The eigenvalue form is adapted from
  `EnumerativeCombinatorics.FinDigraph.numEulerianTours_eq_prod_complexEigenvalues_mul`, stated
  there over `ℂ` for connected balanced digraphs, in
  `EnumerativeCombinatorics/Digraph/LaplacianEigenvalues.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0, Copyright 2026 Colin Defant).
-/

public section

namespace TauCeti

open Finset

variable {V : Type*} {Q : V → V → Type*}
  [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]

namespace LastExitOrders

/-- Forgetting the prescribed tree is bijective: the final arrows recover both the parents
and the choices among parallel arrows. -/
private noncomputable def sigmaHeadLastEquivHead {s t : V} (e : Q s t) :
    (Σ T : (Σ p : {p : V → V // IsArborescence s p}, ∀ x : {x // x ≠ s}, Q x (p.val x)),
      {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩ ∧
        ∀ x : {x // x ≠ s}, (a.orders x).getLast? = some ⟨x, T.1.val x, T.2 x⟩}) ≃
      {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩} := by
  refine Equiv.ofBijective (fun z ↦ ⟨z.2.val, z.2.property.1⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨⟨p, hp⟩, l⟩, a, _, hl⟩ ⟨⟨⟨q, hq⟩, m⟩, b, _, hm⟩ h
    obtain rfl : a = b := congrArg Subtype.val h
    -- Both parents give the same departure orders, hence the same last-exit data.
    have hpq : p = q := congrArg parent (LastExitOrders.ext
      (a := { a with
        parent := p
        isArborescence := hp
        last := fun x hx ↦ ⟨l ⟨x, hx⟩, hl ⟨x, hx⟩⟩ })
      (b := { a with
        parent := q
        isArborescence := hq
        last := fun x hx ↦ ⟨m ⟨x, hx⟩, hm ⟨x, hx⟩⟩ }) rfl)
    subst q
    have hlm : l = m := by
      funext x
      simpa using (hl x).symm.trans (hm x)
    subst m
    rfl
  · rintro ⟨a, ha⟩
    exact ⟨⟨⟨⟨a.parent, a.isArborescence⟩, fun x ↦ (a.last x x.property).choose⟩,
      a, ha, fun x ↦ (a.last x x.property).choose_spec⟩, rfl⟩

/-- Counting last-exit orders with a fixed first arrow gives the arborescence sum times
one factorial for every vertex. Balance is needed only to turn these orders into circuits. -/
theorem card_head_eq {s t : V} (e : Q s t) :
    Nat.card {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩} =
      arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
        ∏ v, (outDegree Q v - 1).factorial := by
  rw [← Nat.card_congr (sigmaHeadLastEquivHead e), ← card_sigma_isArborescence Q s,
    ← Nat.card_eq_fintype_card, mul_comm]
  exact Nat.card_sigma_of_forall_card_eq fun T ↦ card_head_last_eq e T.1.property T.2

/-- With positive out-degree at the root, summing over its possible first departures
counts all last-exit orders. -/
theorem card_eq {s : V} (hs : 0 < outDegree Q s) :
    Nat.card (LastExitOrders Q s) = outDegree Q s *
      (arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
        ∏ v, (outDegree Q v - 1).factorial) := by
  classical
  let f : (Σ t, Q s t) → Option (Σ u v, Q u v) := fun a ↦ some ⟨s, a⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ (Function.Embedding.sigmaMk s).injective (Option.some.inj h)
  have hhead (o : LastExitOrders Q s) : (o.orders s).head? ∈ Set.range f := by
    obtain ⟨t, ⟨e⟩⟩ := (outDegree_pos_iff Q s).mp hs
    have hm : (⟨s, t, e⟩ : Σ u v, Q u v) ∈ o.orders s := by simp
    have hn := List.ne_nil_of_mem hm
    have ha := List.head?_eq_some_head hn
    have hsrc := (o.mem_orders s ((o.orders s).head hn)).mp (List.head_mem hn)
    generalize (o.orders s).head hn = a at ha hsrc
    rcases a with ⟨x, t, e⟩
    dsimp only at hsrc
    subst x
    exact ⟨⟨t, e⟩, ha.symm⟩
  let e := (Equiv.sigmaCongrLeft (β := fun a : Set.range f ↦
      {o : LastExitOrders Q s // (o.orders s).head? = a.val})
      (Equiv.ofInjective f hf)).trans
    (Equiv.sigmaSubtypeFiberEquiv (fun o : LastExitOrders Q s ↦ (o.orders s).head?)
      (fun a ↦ a ∈ Set.range f) hhead)
  rw [← Nat.card_congr e, Nat.card_sigma]
  simp only [Equiv.ofInjective_apply, f, card_head_eq, sum_const, card_univ,
    smul_eq_mul, outDegree_def]

end LastExitOrders

namespace ArrowWalk

/-- **The BEST theorem.** In a finite balanced arrow family with positive out-degrees,
the number of Eulerian circuits beginning with a specified arrow equals the number of
spanning arborescences toward its source times the product of the departure factorials. -/
theorem card_isEulerianCircuit_head_eq (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hpos : ∀ x, 0 < outDegree Q x) {s t : V} (e : Q s t) :
    Nat.card {c : ArrowWalk Q s s //
      c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} =
        arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
          ∏ v, (outDegree Q v - 1).factorial := by
  exact (Nat.card_congr (eulerianCircuitHeadEquivLastExitOrders hbal
    (fun x _ ↦ (outDegree_pos_iff Q x).mp (hpos x)) e)).trans (LastExitOrders.card_head_eq e)

/-- The total number of Eulerian circuits at a root is its out-degree times the
fixed-first-arrow count in the BEST theorem. -/
theorem card_isEulerianCircuit_eq (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hpos : ∀ x, 0 < outDegree Q x) (s : V) :
    Nat.card {c : ArrowWalk Q s s // c.IsEulerianCircuit} = outDegree Q s *
      (arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s *
        ∏ v, (outDegree Q v - 1).factorial) := by
  exact (Nat.card_congr (eulerianCircuitEquivLastExitOrders hbal
    (fun x _ ↦ (outDegree_pos_iff Q x).mp (hpos x)))).trans
      (LastExitOrders.card_eq (hpos s))

/-- The determinant form of the BEST theorem, with the reduced out-degree Laplacian
computed over the integers. -/
theorem card_isEulerianCircuit_head_eq_det_mul
    (hbal : ∀ x, inDegree Q x = outDegree Q x) (hpos : ∀ x, 0 < outDegree Q x)
    {s t : V} (e : Q s t) :
    (Nat.card {c : ArrowWalk Q s s //
      c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} : ℤ) =
        ((outLaplacian (fun u v ↦ (Fintype.card (Q u v) : ℤ))).submatrix
          ((↑) : {v // v ≠ s} → V) (↑)).det *
            ∏ v, ((outDegree Q v - 1).factorial : ℤ) := by
  rw [det_submatrix_outLaplacian, ← natCast_arborescenceSum]
  exact_mod_cast card_isEulerianCircuit_head_eq hbal hpos e

/-- **The eigenvalue form of the BEST theorem.** In a finite balanced arrow family with positive
out-degrees, suppose that the characteristic polynomial of the out-degree Laplacian of the arrow
counts splits over an integral domain `R`. Then the number of vertices times the number of Eulerian
circuits beginning with a specified arrow is the product of the eigenvalues of the Laplacian,
counted with multiplicity, with one copy of `0` removed, times the product of the departure
factorials. -/
theorem card_mul_card_isEulerianCircuit_head_eq_prod_roots {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (hbal : ∀ x, inDegree Q x = outDegree Q x) (hpos : ∀ x, 0 < outDegree Q x)
    (hsplit : (outLaplacian fun u v ↦ (Fintype.card (Q u v) : R)).charpoly.Splits)
    {s t : V} (e : Q s t) :
    (Fintype.card V : R) * Nat.card {c : ArrowWalk Q s s //
      c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} =
        ((outLaplacian fun u v ↦ (Fintype.card (Q u v) : R)).charpoly.roots.erase 0).prod *
          ∏ v, ((outDegree Q v - 1).factorial : R) := by
  have hw (v : V) : ∑ u, (Fintype.card (Q v u) : R) = ∑ u, (Fintype.card (Q u v) : R) := by
    simpa [inDegree_eq_sum, outDegree_eq_sum] using congrArg (Nat.cast : ℕ → R) (hbal v).symm
  rw [card_isEulerianCircuit_head_eq hbal hpos e,
    ← card_mul_arborescenceSum_eq_prod_roots hw hsplit s, Nat.cast_mul, natCast_arborescenceSum,
    Nat.cast_prod, mul_assoc]

end ArrowWalk

end TauCeti

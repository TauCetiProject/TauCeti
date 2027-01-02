/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CyclicAlgebra.Presentation
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.BaseChange
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The Drinfeld local model

Let `O` be a commutative ring, `O'` a finite projective commutative `O`-algebra with an endomorphism
`σ`, and let `D` be an `O`-algebra with a presentation `Π c = σ(c) Π`, `Π ^ n = π`,
`D = O' ⊕ O' Π ⊕ ⋯ ⊕ O' Π ^ (n - 1)` (`TauCeti.CyclicAlgebraPresentation`). The main case is the
maximal order `D` of the division algebra of invariant `1 / n` over a nonarchimedean local field
with ring of integers `O`, where `O'` is the ring of integers of the unramified extension of degree
`n` and `σ` is the Frobenius.

The periodic chain of the left `D`-lattices `Π ^ i D` has one lattice in a period, and its
periodicity isomorphism is given by `Π`. The associated naive local model for the Drinfeld rank
function parametrizes, over an `O`-algebra `A`, the submodules `N` of `A ⊗[O] D` stable under left
multiplication by `D`, whose quotient is finite projective of rank `n` over `A` and on which the
elements of `O'` have the same determinant polynomial as on `O'` itself. This file defines the datum
`TauCeti.AlgebraicGeometry.drinfeldDatum` of this moduli problem; the Drinfeld local model is its
scheme `(drinfeldDatum h b).scheme`.

The determinant condition for the elements of `O'` is the rank condition of Rapoport and Zink: after
a base change which splits `O'`, it says that all the summands of the quotient on which `O'` acts
through one embedding have rank one (`TauCeti.AlgebraicGeometry.isPoint_drinfeldDatum_iff_exists`).
No condition is imposed on `Π`.

## Main definitions

* `TauCeti.AlgebraicGeometry.drinfeldDatum h b`: the datum of the Drinfeld local model.

## Main results

* `TauCeti.AlgebraicGeometry.isPoint_drinfeldDatum_iff`: its points are the `D`-stable submodules
  with the prescribed determinant polynomial.
* `TauCeti.AlgebraicGeometry.isPoint_drinfeldDatum_iff_of_span_eq_top`: the points do not depend on
  the choice of the family `b` which spans `O'`.
* `TauCeti.AlgebraicGeometry.baseChange_drinfeldDatum`: the base change of the datum is the datum of
  the base change of the presentation.
* `TauCeti.AlgebraicGeometry.isProjectiveOver_drinfeldDatum_scheme`: the Drinfeld local model is
  projective over the base.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definitions 3.3 and 3.8 and §5 of
  [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), §21.7.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian MvPolynomial
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {O O' D : Type u} [CommRing O] [CommRing O'] [Algebra O O'] [Ring D] [Algebra O D]
  {σ : O' →ₐ[O] O'} {π : O} {n : ℕ} {κ : Type*} [Fintype κ]

/-- **The datum of the Drinfeld local model** of an order `D = O' ⊕ O' Π ⊕ ⋯ ⊕ O' Π ^ (n - 1)`: the
single lattice `D` with its periodicity endomorphism `Π`, the action by left multiplication of the
elements `b k` of `O'`, quotients of rank `n`, and the determinant polynomial of the `b k` on `O'`.
The family `b` is meant to generate `O'` as an `O`-module, for instance to be a basis.

This is reducible because `rank` occurs in the types of the points, and the rank has to be
recognized as `n`. -/
noncomputable abbrev drinfeldDatum [Module.Finite O O'] [Module.Projective O O']
    (h : CyclicAlgebraPresentation σ π n D) (b : κ → O') :
    NaiveModelDatum O D 1 κ Unit Empty where
  rank := n
  src _ := 0
  tgt _ := 0
  trans _ := LinearMap.mulLeft O h.gen
  act _ k := LinearMap.mulLeft O (h.ι (b k))
  left := Empty.elim
  right := Empty.elim
  form := Empty.elim
  detPoly := LinearMap.projectiveDetPoly fun k ↦ LinearMap.mulLeft O (b k)

variable [Module.Finite O O'] [Module.Projective O O'] (h : CyclicAlgebraPresentation σ π n D)
  {b : κ → O'}
  {A : Type u} [CommRing A] [Algebra O A]

/-- **The points of the Drinfeld local model.** Let the family `b` generate the `O`-algebra `O'`.
A point `N` of the Grassmannian of `A ⊗[O] D` satisfies the conditions of the Drinfeld datum exactly
when it is stable under left multiplication by `D` and the elements `b k` have the same determinant
polynomial on the quotient by `N` as on `O'`. -/
theorem isPoint_drinfeldDatum_iff (hb : Algebra.adjoin O (Set.range b) = ⊤)
    (N : Fin 1 → G(n, A ⊗[O] D; A)) :
    (drinfeldDatum h b).IsPoint N ↔
      ∃ hN : ∀ d, (N 0).toSubmodule ∈
          Module.End.invtSubmodule ((LinearMap.mulLeft O d).baseChange A),
        quotientDetPoly (N 0) (fun k ↦ LinearMap.mulLeft O (h.ι (b k))) (fun _ ↦ hN _) =
          MvPolynomial.map (algebraMap O A)
            (LinearMap.projectiveDetPoly fun k ↦ LinearMap.mulLeft O (b k)) := by
  constructor
  · intro H
    exact ⟨(h.forall_mulLeft_mem_invtSubmodule_iff hb _).2
      ⟨(Module.End.mem_invtSubmodule_iff_map_le _).2 (H.map_trans_le ()), H.mem_invtSubmodule 0⟩,
      H.quotientDetPoly_eq 0⟩
  · rintro ⟨hN, hdet⟩
    refine ⟨fun _ ↦ (Module.End.mem_invtSubmodule_iff_map_le _).1 (hN _), fun i _ ↦ ?_,
      fun a ↦ a.elim, fun i ↦ ?_⟩
    · obtain rfl := Subsingleton.elim i 0
      exact hN _
    · obtain rfl := Subsingleton.elim i 0
      exact hdet

private theorem isPoint_drinfeldDatum_of_span_eq_top {κ' : Type*} [Fintype κ'] {b' : κ' → O'}
    (hb : Submodule.span O (Set.range b) = ⊤) (hb' : Submodule.span O (Set.range b') = ⊤)
    {N : Fin 1 → G(n, A ⊗[O] D; A)} (H : (drinfeldDatum h b).IsPoint N) :
    (drinfeldDatum h b').IsPoint N := by
  obtain ⟨hN, hdet⟩ := (isPoint_drinfeldDatum_iff h (Algebra.adjoin_eq_top_of_span_eq_top hb) N).1 H
  refine (isPoint_drinfeldDatum_iff h (Algebra.adjoin_eq_top_of_span_eq_top hb') N).2 ⟨hN, ?_⟩
  -- write `b'` through `b`, and substitute in the determinant polynomials
  choose a ha using fun j ↦
    (Submodule.mem_span_range_iff_exists_fun O).1 (hb.ge (Submodule.mem_top (x := b' j)))
  have hD (j : κ') : LinearMap.mulLeft O (h.ι (b' j)) =
      ∑ k, a j k • LinearMap.mulLeft O (h.ι (b k)) := by
    ext x
    simp [← ha, Finset.sum_mul]
  have hO' (j : κ') : LinearMap.mulLeft O (b' j) = ∑ k, a j k • LinearMap.mulLeft O (b k) := by
    ext x
    simp [← ha, Finset.sum_mul]
  simp only [hD, hO']
  rw [quotientDetPoly_sum_smul (N 0) (fun k ↦ LinearMap.mulLeft O (h.ι (b k))) a fun _ ↦ hN _, hdet,
    LinearMap.projectiveDetPoly_sum_smul, MvPolynomial.map_aeval_eq_aeval_map_map]
  simp

/-- **Independence of the family.** If the families `b` and `b'` both span `O'` over `O`, then the
data `drinfeldDatum h b` and `drinfeldDatum h b'` have the same points: the determinant condition
for a spanning family gives it for all elements of `O'`. -/
theorem isPoint_drinfeldDatum_iff_of_span_eq_top {κ' : Type*} [Fintype κ'] {b' : κ' → O'}
    (hb : Submodule.span O (Set.range b) = ⊤) (hb' : Submodule.span O (Set.range b') = ⊤)
    (N : Fin 1 → G(n, A ⊗[O] D; A)) :
    (drinfeldDatum h b).IsPoint N ↔ (drinfeldDatum h b').IsPoint N :=
  ⟨isPoint_drinfeldDatum_of_span_eq_top h hb hb', isPoint_drinfeldDatum_of_span_eq_top h hb' hb⟩

/-- **Base change of the Drinfeld datum.** Extending the scalars of the datum of `D` to an
`O`-algebra `S` gives the datum of `S ⊗[O] D`, for the family `1 ⊗ b k`. -/
theorem baseChange_drinfeldDatum (b : κ → O') (S : Type u) [CommRing S] [Algebra O S] :
    (drinfeldDatum h b).baseChange S = drinfeldDatum (h.baseChange S) fun k ↦ 1 ⊗ₜ b k := by
  have hmul {E : Type u} [Ring E] [Algebra O E] (x : E) :
      (LinearMap.mulLeft O x).baseChange S = LinearMap.mulLeft S (1 ⊗ₜ[O] x : S ⊗[O] E) := by
    ext; simp
  simp only [NaiveModelDatum.baseChange, drinfeldDatum, hmul,
    ← LinearMap.projectiveDetPoly_baseChange, CyclicAlgebraPresentation.baseChange_ι,
    CyclicAlgebraPresentation.baseChange_gen, Algebra.TensorProduct.map_tmul, map_one]
  congr 1
  ext i
  exact i.elim

/-- **The Drinfeld local model is projective** over the base. -/
instance isProjectiveOver_drinfeldDatum_scheme (b : κ → O') :
    (drinfeldDatum h b).scheme.left.IsProjectiveOver O :=
  have := h.moduleFinite
  inferInstance

end TauCeti.AlgebraicGeometry

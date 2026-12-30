/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Projection.McCallum.Lifting
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Stack.Root.Analytic
import TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic

/-!
# McCallum cells described by root data

Let `F` be a finite family of real polynomials in one distinguished variable over
`MvPolynomial (Fin n) ℝ`, let `B` be a squarefree basis of `F`, and let `S ⊆ ℝⁿ` be a preconnected
analytic submanifold on which every element of the McCallum projection of `F` with respect to `B`
has constant order. By McCallum's lifting theorem the members of `B` have a common delineation over
`S`. This file draws the consequences for the description of cells by indexed root expressions, with
no delineation in the statements:

* each member of `B` has the same number of distinct real roots over every point of `S`, so a rank
  certified over one point is valid over all of them;
* each indexed root expression of a member of `B` is analytic on `S`;
* for `x ∈ S`, the set of points of `ℝⁿ⁺¹` over `S`, distinguished coordinate first, at which every
  member of `B` has the root data it has at a given `(x, t)` is a connected analytic submanifold,
  of the dimension of `S` or one more according to whether `t` is a root of a member of `B` over
  `x`, and every member of `F` has constant order and constant sign on it, provided that no member
  of `B` has a zero fiber over `S` (`TauCeti.mcCallum_cell`).

The root data of a polynomial at a height `s` are whether `s` is one of its distinct real roots and
how many of them lie below `s`; see `TauCeti.rootDataSet`. They are those of the members of `B`, not
of `F`: the cells are those of the stack of the basis, and a member of `F` may have no root on a
section of it.

## References

* S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*,
  Springer (1998), 242–268, Sections 2–3.
* E. Ábrahám, J. H. Davenport, M. England and G. Kremer, *Deciding the consistency of non-linear
  real arithmetic constraints with a conflict driven search using cylindrical algebraic
  coverings*, J. Log. Algebr. Methods Program. 119 (2021), Definition 6.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {n d : ℕ} [NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ)]
  {F B : Finset (MvPolynomial (Fin n) ℝ)[X]} {S : Set (Fin n → ℝ)}

/-- Over a preconnected analytic submanifold on which the McCallum projection is order-invariant,
each basis member has the same number of distinct real roots over every point. The zero polynomial
has none, so members with zero fibers are allowed. -/
theorem card_roots_toFinset_map_eq_of_mcCallumProjection (hB : F.IsSquarefreeBasis B)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hproj : ∀ q ∈ F.mcCallumProjection B, ∀ x ∈ S, ∀ y ∈ S, q.orderAt x = q.orderAt y)
    {b : (MvPolynomial (Fin n) ℝ)[X]} (hb : b ∈ B) {x y : Fin n → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    #(b.map (MvPolynomial.eval x)).roots.toFinset =
      #(b.map (MvPolynomial.eval y)).roots.toFinset := by
  obtain ⟨D⟩ := nonempty_delineation_of_mcCallumProjection hB hS hconn hproj
  exact (D.card_roots_toFinset ⟨b, hb⟩ ⟨x, hx⟩).trans (D.card_roots_toFinset ⟨b, hb⟩ ⟨y, hy⟩).symm

/-- Over a preconnected analytic submanifold on which the McCallum projection is order-invariant,
the `i`-th distinct real root of a basis member, in increasing order, is an analytic function. Only
the values of the ambient function `r` on the submanifold matter. -/
theorem analyticOnSubmanifold_orderEmbOfFin_roots_toFinset_map_of_mcCallumProjection
    (hB : F.IsSquarefreeBasis B) (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hproj : ∀ q ∈ F.mcCallumProjection B, ∀ x ∈ S, ∀ y ∈ S, q.orderAt x = q.orderAt y)
    {b : (MvPolynomial (Fin n) ℝ)[X]} (hb : b ∈ B) {m : ℕ}
    (hm : ∀ x : S, #(b.map (MvPolynomial.eval x.val)).roots.toFinset = m) (i : Fin m)
    {r : (Fin n → ℝ) → ℝ}
    (hr : ∀ x : S, r x = (b.map (MvPolynomial.eval x.val)).roots.toFinset.orderEmbOfFin (hm x) i) :
    AnalyticOnSubmanifold d r S := by
  obtain ⟨D⟩ := nonempty_delineation_of_mcCallumProjection hB hS hconn hproj
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  obtain rfl : m = #(D.rootIndices ⟨b, hb⟩) :=
    (hm ⟨x₀, hx₀⟩).symm.trans (D.card_roots_toFinset ⟨b, hb⟩ ⟨x₀, hx₀⟩)
  exact D.analyticOnSubmanifold_orderEmbOfFin_roots_toFinset
    (P := fun (b : B) x ↦ b.val.map (MvPolynomial.eval x)) hS
    (hS.analyticOnSubmanifold_coeff_map_eval b) hr

/-- **McCallum cells.** Let `B` be a squarefree basis of a finite family `F` of real polynomials in
one distinguished variable, and let `S ⊆ ℝⁿ` be a preconnected analytic submanifold of dimension
`d` on which every element of the McCallum projection of `F` with respect to `B` has constant order
and no member of `B` has a zero fiber. For `x ∈ S` and a height `t`, let `E` be the set of points
`v` of `ℝⁿ⁺¹` over `S`, distinguished coordinate first, at which every member of `B` has the root
data it has at `(x, t)`. Then `E` is connected, and semialgebraic when `S` is. It is an analytic
submanifold, of dimension `d` when `t` is a root of some member of `B` over `x` and of dimension
`d + 1` otherwise. Every member of `F` has constant order and constant sign on it.

The root data are those of the basis, not of the family. -/
theorem mcCallum_cell (hB : F.IsSquarefreeBasis B) (hS : IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S)
    (hfiber : ∀ b ∈ B, ∀ x ∈ S, b.map (MvPolynomial.eval x) ≠ 0)
    (hproj : ∀ q ∈ F.mcCallumProjection B, ∀ x ∈ S, ∀ y ∈ S, q.orderAt x = q.orderAt y)
    {x : Fin n → ℝ} (hx : x ∈ S) (t : ℝ) :
    let E : Set (Fin (n + 1) → ℝ) := {v | Fin.tail v ∈ S ∧ ∀ b ∈ B,
      (v 0 ∈ (b.map (MvPolynomial.eval (Fin.tail v))).roots.toFinset ↔
        t ∈ (b.map (MvPolynomial.eval x)).roots.toFinset) ∧
      #{r ∈ (b.map (MvPolynomial.eval (Fin.tail v))).roots.toFinset | r < v 0} =
        #{r ∈ (b.map (MvPolynomial.eval x)).roots.toFinset | r < t}}
    IsConnected E ∧ (IsSemialgebraic S → IsSemialgebraic E) ∧
      ((∃ b ∈ B, t ∈ (b.map (MvPolynomial.eval x)).roots.toFinset) →
        IsAnalyticSubmanifold d E) ∧
      ((∀ b ∈ B, t ∉ (b.map (MvPolynomial.eval x)).roots.toFinset) →
        IsAnalyticSubmanifold (d + 1) E) ∧
      ∀ f ∈ F, (∀ y ∈ E, ∀ y' ∈ E, ((MvPolynomial.finSuccEquiv ℝ n).symm f).orderAt y =
          ((MvPolynomial.finSuccEquiv ℝ n).symm f).orderAt y') ∧
        SignInvariant
          (fun y ↦ MvPolynomial.eval y ((MvPolynomial.finSuccEquiv ℝ n).symm f)) E := by
  intro E
  obtain ⟨D, hD⟩ := hB.exists_delineation_orderAt_eq_of_mcCallumProjection hS hconn hfiber hproj
  let P : B → (Fin n → ℝ) → ℝ[X] := fun b y ↦ b.val.map (MvPolynomial.eval y)
  -- `E` is the ambient image of the root data set of `(x, t)`, a cell of the stack
  have hE : E = cylinder S '' rootDataSet (fun b (y : S) ↦ P b y) (⟨x, hx⟩, t) := by
    ext v
    simp only [E, P, Set.mem_ofPred_eq, mem_image_cylinder, mem_rootDataSet, Subtype.forall,
      exists_prop]
  have hcell : E ∈ stackCells S D.root :=
    hE ▸ D.image_cylinder_rootDataSet_mem_stackCells (⟨x, hx⟩, t)
  refine ⟨isConnected_of_mem_stackCells ⟨⟨x, hx⟩, hconn⟩ D.continuous_root D.strictMono_root hcell,
    fun hSa ↦ (D.isSemialgebraicStack (φ := RingHom.id ℝ) hSa).isSemialgebraic hcell, ?_, ?_,
    (hD E hcell).2⟩
  · rintro ⟨b, hb, ht⟩
    rw [hE]
    exact D.isAnalyticSubmanifold_image_cylinder_rootDataSet_of_mem (P := P) hS
      (k := ⟨b, hb⟩) (hS.analyticOnSubmanifold_coeff_map_eval b) ht
  · intro ht
    rw [hE]
    exact D.isAnalyticSubmanifold_image_cylinder_rootDataSet_of_forall_notMem (P := P) hS
      fun b ↦ ht b.val b.property

end TauCeti

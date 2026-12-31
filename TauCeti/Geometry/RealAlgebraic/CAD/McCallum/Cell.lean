/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Projection.McCallum.Lifting
public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Point
import TauCeti.Geometry.RealAlgebraic.Stack.Analytic

/-!
# McCallum cells described by root data

Let `F` be a finite family of real polynomials in one distinguished variable over
`MvPolynomial (Fin n) ℝ`, let `B` be a squarefree basis of `F`, and let `S ⊆ ℝⁿ` be a preconnected
analytic submanifold of dimension `d` on which every element of the McCallum projection of `F` with
respect to `B` is order-invariant and over which no fiber of a member of `B` vanishes identically.
By McCallum's lifting theorem the basis has a delineation over `S`
(`Finset.IsSquarefreeBasis.exists_delineation_orderAt_eq_of_mcCallumProjection`). This file draws
the consequence for cells described by the roots of the members of `B`, with no delineation in the
statement (`TauCeti.mcCallum_cell`): for `x ∈ S` and a height `t`, the set of points of `ℝⁿ⁺¹` over
`S`, distinguished coordinate first, at which every member of `B` has the root data it has at
`(x, t)` is an analytic submanifold, of dimension `d` when `t` is a root of a member of `B` over `x`
and of dimension `d + 1` otherwise, and every member of `F` has constant ambient order, hence
constant sign, on it.

The root data of a univariate polynomial at a height `s` are whether `s` is one of its distinct
real roots and how many of them lie below `s`; see `TauCeti.rootDataSet`. The cell is labelled by
the members of `B`, not of `F`: a member of `F` may have no root of its own on a section. The set
is the image of a section or a sector of the delineation
(`TauCeti.Delineation.exists_rootDataSet_eq`); which cell it is depends only on the root data of
the members of `B` at `(x, t)`, so no delineation is needed to describe it.

## References

* S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*, in
  *Quantifier Elimination and Cylindrical Algebraic Decomposition*, Springer (1998), 242–268,
  Sections 2–3.
* E. Ábrahám, J. H. Davenport, M. England and G. Kremer, *Deciding the consistency of non-linear
  real arithmetic constraints with a conflict driven search using cylindrical algebraic
  coverings*, J. Log. Algebr. Methods Program. 119 (2021), Definition 6.
-/

public section

open Finset MvPolynomial Polynomial

namespace TauCeti

variable {n d : ℕ} [NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ)]
  {F B : Finset (MvPolynomial (Fin n) ℝ)[X]} {S : Set (Fin n → ℝ)}

/-- **McCallum cells.** Let `B` be a squarefree basis of a finite family `F` of real polynomials
in one distinguished variable, and let `S ⊆ ℝⁿ` be a preconnected analytic submanifold of
dimension `d` on which every element of the McCallum projection of `F` with respect to `B` is
order-invariant and over which no member of `B` has an identically vanishing fiber. For `x ∈ S`
and a height `t`, let `E` be the set of points `v` of `ℝⁿ⁺¹` over `S`, distinguished coordinate
first, at which every member of `B` has the root data it has at `(x, t)`. Then `E` is an analytic
submanifold, of dimension `d` when `t` is a root of some member of `B` over `x` (a section) and of
dimension `d + 1` otherwise (a sector), and every member of `F` has constant ambient order and
constant sign on `E`. -/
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
    ((∃ b ∈ B, t ∈ (b.map (MvPolynomial.eval x)).roots.toFinset) →
        IsAnalyticSubmanifold d E) ∧
      ((∀ b ∈ B, t ∉ (b.map (MvPolynomial.eval x)).roots.toFinset) →
        IsAnalyticSubmanifold (d + 1) E) ∧
      ∀ f ∈ F, (∀ v ∈ E, ∀ v' ∈ E, ((finSuccEquiv ℝ n).symm f).orderAt v =
          ((finSuccEquiv ℝ n).symm f).orderAt v') ∧
        SignInvariant (fun v ↦ MvPolynomial.eval v ((finSuccEquiv ℝ n).symm f)) E := by
  intro E
  obtain ⟨D, hD⟩ :=
    hB.exists_delineation_orderAt_eq_of_mcCallumProjection hS hconn hfiber hproj
  let w : S × ℝ := (⟨x, hx⟩, t)
  -- `E` is the ambient image of the root data set of `(x, t)`, a cell of the stack
  have hE : E = cylinder S '' rootDataSet
      (fun (b : B) (y : S) ↦ b.val.map (MvPolynomial.eval y.val)) w := by
    ext v
    simp only [E, w, Set.mem_ofPred_eq, mem_image_cylinder, mem_rootDataSet, Subtype.forall,
      exists_prop]
  have hw := mem_rootDataSet_self (P := fun (b : B) (y : S) ↦ b.val.map (MvPolynomial.eval y.val)) w
  refine ⟨fun ⟨b, hb, ht⟩ ↦ ?_, fun ht ↦ ?_, fun f hf ↦ hD E ?_ |>.2 f hf⟩
  · -- `t` is a root of a basis member, so `(x, t)` lies on a section
    rcases D.exists_rootDataSet_eq w with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [hE, hi]
      exact D.isAnalyticSubmanifold_sectionSet hS
        (fun (b : B) j ↦ hS.analyticOnSubmanifold_coeff_map_eval b.val j) i
    · rw [hj] at hw
      exact absurd ht ((D.mem_sectorSet_iff.1 hw ⟨b, hb⟩).1)
  · -- `t` is a root of no basis member, so `(x, t)` lies in a sector
    rcases D.exists_rootDataSet_eq w with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [hi] at hw
      obtain ⟨⟨b, hb⟩, c, rfl⟩ := D.exists_rootOrderEmb_eq i
      exact absurd (D.mem_sectionSet_rootOrderEmb_iff.1 hw).1 (ht b hb)
    · rw [hE, hj]
      exact isAnalyticSubmanifold_image_cylinder_sectorSet hS D.continuous_root
        D.strictMono_root j
  · rw [hE]
    exact D.image_cylinder_rootDataSet_mem_stackCells w

end TauCeti

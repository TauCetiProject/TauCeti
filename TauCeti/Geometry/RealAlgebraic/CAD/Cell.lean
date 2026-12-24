/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Point
import TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic

/-!
# Collins cells described by root data

Let `F` be a finite family of polynomials in one distinguished variable over
`MvPolynomial (Fin n) A`, let `φ : A →+* ℝ`, and let `S ⊆ ℝⁿ` be a preconnected set on which every
element of the Collins projection of `F` is sign-invariant after evaluation along `φ`. By Collins
delineability the fibers `p.map (MvPolynomial.eval₂Hom φ x)`, `p ∈ F`, `x ∈ S`, have a
delineation over `S`. This file draws the consequences for the description of cells by indexed
root expressions, with no delineation in the statements:

* each member has the same number of distinct real roots over every point of `S`, so a rank
  certified over one point is valid over all of them;
* each indexed root expression `x ↦ root(p.map (eval₂Hom φ x), b)` is continuous on `S`;
* for `x ∈ S`, the set of points of `ℝⁿ⁺¹` over `S`, distinguished coordinate first, at which
  every member has the root data it has at a given `(x, t)` is connected, every member of `F` is
  sign-invariant on it, and it is semialgebraic when `S` is (`TauCeti.collins_cell`). It is the
  image of a cell of the stack of any delineation of the family over `S`
  (`TauCeti.Delineation.image_cylinder_rootDataSet_mem_stackCells`), and such a delineation
  exists by `TauCeti.nonempty_delineation_of_signInvariant_collinsProjection`.

The root data of a member at `(y, s)` are whether `s` is one of its distinct real roots over `y`
and how many of them lie below `s`; see `TauCeti.rootDataSet`.

## References

* G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, Lecture Notes in Computer Science 33 (1975), 134–183.
* E. Ábrahám, J. H. Davenport, M. England and G. Kremer, *Deciding the consistency of non-linear
  real arithmetic constraints with a conflict driven search using cylindrical algebraic
  coverings*, J. Log. Algebr. Methods Program. 119 (2021), Definition 6.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {A : Type*} [CommRing A] {n : ℕ} {φ : A →+* ℝ}
  {F : Finset (MvPolynomial (Fin n) A)[X]} {S : Set (Fin n → ℝ)}

/-- Over a preconnected set `S` on which the Collins projection of `F` is sign-invariant, each
member of `F` has the same number of distinct real roots over every point of `S`. -/
theorem card_roots_toFinset_map_eq_of_signInvariant_collinsProjection (hS : IsPreconnected S)
    (h : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S)
    {p : (MvPolynomial (Fin n) A)[X]} (hp : p ∈ F) {x y : Fin n → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    #(p.map (MvPolynomial.eval₂Hom φ x)).roots.toFinset =
      #(p.map (MvPolynomial.eval₂Hom φ y)).roots.toFinset := by
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS h
  exact (D.card_roots_toFinset ⟨p, hp⟩ ⟨x, hx⟩).trans (D.card_roots_toFinset ⟨p, hp⟩ ⟨y, hy⟩).symm

/-- Over a preconnected set `S` on which the Collins projection of `F` is sign-invariant, the
`b`-th distinct real root of a member of `F`, in increasing order, is a continuous function on
`S`. -/
theorem continuous_orderEmbOfFin_roots_toFinset_map_of_signInvariant_collinsProjection
    (hS : IsPreconnected S)
    (h : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S)
    {p : (MvPolynomial (Fin n) A)[X]} (hp : p ∈ F) {m : ℕ}
    (hm : ∀ x : S, #(p.map (MvPolynomial.eval₂Hom φ x.val)).roots.toFinset = m) (b : Fin m) :
    Continuous fun x : S ↦ (p.map (MvPolynomial.eval₂Hom φ x.val)).roots.toFinset.orderEmbOfFin
      (hm x) b := by
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS h
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain rfl : m = #(D.rootIndices ⟨p, hp⟩) :=
    (hm x₀).symm.trans (D.card_roots_toFinset ⟨p, hp⟩ x₀)
  -- the indexed root is a root function of the delineation
  have hroot : (fun x : S ↦ (p.map (MvPolynomial.eval₂Hom φ x.val)).roots.toFinset.orderEmbOfFin
      (hm x) b) = D.root (D.rootOrderEmb ⟨p, hp⟩ b) :=
    funext fun x ↦ D.orderEmbOfFin_roots_toFinset ⟨p, hp⟩ x b
  rw [hroot]
  exact (D.continuous_root _).continuousAt

/-- **The cell of a point, Collins form.** Let `S ⊆ ℝⁿ` be preconnected, with every element of the
Collins projection of `F` sign-invariant on `S` after evaluation along `φ`. For `x ∈ S` and a
height `t`, the set `E` of points `v` of `ℝⁿ⁺¹` over `S`, distinguished coordinate first, at which
every member of `F` has the root data it has at `(x, t)` is connected, every member of `F` is
sign-invariant on it, and it is semialgebraic when `S` is. It is the cell containing `(x, t)` of
the stack of a delineation of the family over `S`, by
`TauCeti.Delineation.image_cylinder_rootDataSet_mem_stackCells`. -/
theorem collins_cell (hS : IsPreconnected S)
    (h : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S)
    {x : Fin n → ℝ} (hx : x ∈ S) (t : ℝ) :
    let E : Set (Fin (n + 1) → ℝ) := {v | Fin.tail v ∈ S ∧ ∀ p ∈ F,
      (v 0 ∈ (p.map (MvPolynomial.eval₂Hom φ (Fin.tail v))).roots.toFinset ↔
        t ∈ (p.map (MvPolynomial.eval₂Hom φ x)).roots.toFinset) ∧
      #{r ∈ (p.map (MvPolynomial.eval₂Hom φ (Fin.tail v))).roots.toFinset | r < v 0} =
        #{r ∈ (p.map (MvPolynomial.eval₂Hom φ x)).roots.toFinset | r < t}}
    IsConnected E ∧
      (∀ p ∈ F, SignInvariant
        (fun v ↦ (p.map (MvPolynomial.eval₂Hom φ (Fin.tail v))).eval (v 0)) E) ∧
      (IsSemialgebraic S → IsSemialgebraic E) := by
  intro E
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS h
  -- `E` is the ambient image of the root data set of `(x, t)`, a cell of the stack
  have hE : E = cylinder S '' rootDataSet
      (fun (p : F) (y : S) ↦ p.val.map (MvPolynomial.eval₂Hom φ y.val)) (⟨x, hx⟩, t) := by
    ext v
    simp only [E, Set.mem_ofPred_eq, mem_image_cylinder, mem_rootDataSet, Subtype.forall,
      exists_prop]
  have hcell := D.image_cylinder_rootDataSet_mem_stackCells (⟨x, hx⟩, t)
  rw [← hE] at hcell
  refine ⟨isConnected_of_mem_stackCells ⟨⟨x, hx⟩, hS⟩ D.continuous_root D.strictMono_root hcell,
    fun p hp ↦ D.signInvariant_of_mem_stackCells ⟨p, hp⟩ (fun y s ↦ ?_) hcell,
    fun hSa ↦ (D.isSemialgebraicStack hSa).isSemialgebraic hcell⟩
  simp only [Fin.tail_cons, Fin.cons_zero]

end TauCeti

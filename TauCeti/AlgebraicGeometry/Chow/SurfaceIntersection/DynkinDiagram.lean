/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Boundary
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Classification

/-!
# Affine Dynkin diagrams of boundaries of `(-2)`-curves

As in `TauCeti.AffineDynkinType`, the names `Aₙ`, `Dₙ`, `E₆`, `E₇` and `E₈` in this file denote the
affine diagrams, with one node more than the finite diagrams of the same name.

Let `S` be an integral projective scheme of dimension at most two over a field `k` with factorial
local rings, such as a smooth projective surface, and let `Y = Σᵢ mᵢ Dᵢ` be a nonzero effective
Weil divisor on `S` that meets each of its components trivially, `Y · Dᵢ = 0`, that is whose class
`δ = [Y]` lies in the orthogonal complement `R_∂^⊥` of its boundary lattice. Suppose that the graph
joining two components when they meet is connected, and that every component is a
`(-2)`-curve, `Dᵢ · Dᵢ = -2`. Then the intersection matrix `(Dᵢ · Dⱼ)` is the negative of the
generalized Cartan matrix of an affine simply-laced Dynkin diagram, `Aₙ`, `Dₙ`, `E₆`, `E₇` or
`E₈`, under a bijection between the components and the nodes, and the multiplicities `mᵢ` are the
marks of the diagram times their greatest common divisor. This is the combinatorial part of
Kodaira's classification of the reducible fibres of a genus-one fibration, and of the
classification of the anticanonical boundaries of rational surfaces with `K² = 0` whose
components are `(-2)`-curves (Sakai, Saito–Takebe–Terajima): on a smooth projective rational
surface, an effective anticanonical divisor `Y` with connected support and at least two components
that meets each of its components trivially has only smooth rational `(-2)`-curves as components,
by adjunction.

The diagrams split according to the shape of the boundary. For the cycles `Aₙ` with `n ≥ 2` the
graph of meeting components has a cycle, and the two components of `A₁` meet with intersection
number `2`. When distinct components meet with intersection number at most `1` and the graph of
meeting components has no cycle, so that the dual graph is a tree with simple edges, only `Dₙ`
(`n ≥ 4`), `E₆`, `E₇` and `E₈` remain. If at most nine components occur, these are the eight
diagrams `D₄`, `D₅`, `D₆`, `D₇`, `D₈`, `E₆`, `E₇` and `E₈` of the additive Okamoto–Painlevé
pairs, those of the Painlevé equations `PVI`, `PV`, `PIII` (three types), `PIV`, `PII` and `PI`.
On a rational surface with `K² = 0`, of Picard rank ten, the bound holds because the boundary
classes are linearly independent and span a negative semidefinite sublattice, whose rank the Hodge
index theorem bounds by nine.

## Main results

* `Chow.exists_affineDynkinType_primeIntersectionMatrix`: the boundary intersection matrix of a
  connected boundary of `(-2)`-curves meeting its components trivially is a negative affine
  Cartan matrix, with the multiplicities proportional to the marks.
* `Chow.exists_affineDynkinType_D_or_E_primeIntersectionMatrix`: if moreover the dual graph is a
  tree with simple edges, the diagram is `Dₙ`, `E₆`, `E₇` or `E₈`.
* `Chow.exists_affineDynkinType_mem_primeIntersectionMatrix_of_card_le`: with at most nine
  components, it is one of the eight diagrams `D₄`, …, `D₈`, `E₆`, `E₇`, `E₈`.

## References

* H. Sakai, *Rational surfaces associated with affine root systems and geometry of the Painlevé
  equations*, Comm. Math. Phys. 220 (2001), §2.
* M.-H. Saito, T. Takebe, H. Terajima, *Deformation of Okamoto–Painlevé pairs and Painlevé
  equations*, J. Algebraic Geom. 11 (2002), Proposition 1.2 and Tables 2–3.
* K. Kodaira, *On compact analytic surfaces II*, Ann. of Math. 77 (1963).
* W. Barth, K. Hulek, C. Peters, A. Van de Ven, *Compact Complex Surfaces*, §V.7.
-/

public section

open AlgebraicGeometry Finset

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **The boundary diagram of a connected boundary of `(-2)`-curves is affine.** Let `Y` be a
nonzero effective Weil divisor on an integral projective scheme of dimension at most two with
factorial local rings, meeting each of its components trivially (its class `δ` lies in `R_∂^⊥`),
whose components form a connected graph for the relation of meeting with positive intersection
number, and whose components are all `(-2)`-curves. Then the intersection matrix `(Dᵢ · Dⱼ)` of the
components is the negative of the Cartan matrix of a valid affine simply-laced Dynkin diagram `t`
under a bijection `e` between the components and the nodes, and each multiplicity of `Y` is the
mark of the corresponding node times the content `Y.content`, the greatest common divisor of the
multiplicities. -/
theorem exists_affineDynkinType_primeIntersectionMatrix (hdim : topologicalKrullDim X ≤ 2)
    {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y) (hY : Y ≠ 0)
    (hYorth : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : ∀ i j : Y.support, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧
      0 < primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j) i j)
    (hself : ∀ η ∈ Y.support, classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η) = -2) :
    ∃ t : AffineDynkinType, t.Valid ∧ ∃ e : Y.support ≃ Fin t.nodes,
      (∀ i j, primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j =
        -t.cartanMatrix (e i) (e j)) ∧
        ∀ i : Y.support, Y i = Y.content * t.marks (e i) := by
  have : Nonempty Y.support := (Finsupp.support_nonempty_iff.mpr hY).to_subtype
  rw [← WeilDivisor.natCast_univ_gcd_natAbs_support_eq_content]
  exact Matrix.exists_affineDynkinType_gcd_mul_marks_of_mulVec_eq_zero
    (fun i j ↦ (primeIntersectionMatrix_isSymm k _).apply j i)
    (fun i ↦ (primeIntersectionMatrix_apply k _ i i).trans (hself i.val i.property))
    (fun i j hij ↦ primeIntersectionMatrix_nonneg_of_ne k _ hdim Subtype.val_injective hij)
    hconn (fun η ↦ (hY₀ η.val).lt_of_ne' (Finsupp.mem_support_iff.mp η.property))
    (primeIntersectionMatrix_mulVec_eq_zero k hdim hYorth)

/-- **Tree-shaped boundaries of `(-2)`-curves are of type `D` or `E`.** In the situation of
`Chow.exists_affineDynkinType_primeIntersectionMatrix`, suppose moreover that distinct components
meet with intersection number at most `1` and that the diagram of the intersection matrix, the
graph joining two components when they meet, has no cycle. Then the affine diagram of the boundary
is `Dₙ` with `n ≥ 4`, `E₆`, `E₇` or `E₈`. -/
theorem exists_affineDynkinType_D_or_E_primeIntersectionMatrix
    (hdim : topologicalKrullDim X ≤ 2) {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y) (hY : Y ≠ 0)
    (hYorth : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : ∀ i j : Y.support, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧
      0 < primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j) i j)
    (hself : ∀ η ∈ Y.support, classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η) = -2)
    (hle : ∀ η ∈ Y.support, ∀ η' ∈ Y.support, η ≠ η' →
      classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
        (LineBundleClass.primeDivisorClass η') ≤ 1)
    (hacyc : (diagramGraph
      (primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X))).IsAcyclic) :
    ∃ t : AffineDynkinType, ((∃ n, 4 ≤ n ∧ t = .D n) ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) ∧
      ∃ e : Y.support ≃ Fin t.nodes,
        (∀ i j, primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j =
          -t.cartanMatrix (e i) (e j)) ∧
        ∀ i : Y.support, Y i = Y.content * t.marks (e i) := by
  have : Nonempty Y.support := (Finsupp.support_nonempty_iff.mpr hY).to_subtype
  rw [← WeilDivisor.natCast_univ_gcd_natAbs_support_eq_content]
  exact Matrix.exists_affineDynkinType_D_or_E_of_mulVec_eq_zero
    (fun i j ↦ (primeIntersectionMatrix_isSymm k _).apply j i)
    (fun i ↦ (primeIntersectionMatrix_apply k _ i i).trans (hself i.val i.property))
    (fun i j hij ↦ primeIntersectionMatrix_nonneg_of_ne k _ hdim Subtype.val_injective hij)
    hconn (fun η ↦ (hY₀ η.val).lt_of_ne' (Finsupp.mem_support_iff.mp η.property))
    (primeIntersectionMatrix_mulVec_eq_zero k hdim hYorth)
    (fun i j hij ↦ (primeIntersectionMatrix_apply k _ i j).trans_le
      (hle i.val i.property j.val j.property (Subtype.val_injective.ne hij))) hacyc

/-- **The eight affine boundary diagrams.** In the situation of
`Chow.exists_affineDynkinType_D_or_E_primeIntersectionMatrix`, if `Y` has at most nine components
then its affine diagram is one of the eight diagrams `D₄`, `D₅`, `D₆`, `D₇`, `D₈`, `E₆`, `E₇`
and `E₈`. -/
theorem exists_affineDynkinType_mem_primeIntersectionMatrix_of_card_le
    (hdim : topologicalKrullDim X ≤ 2) {Y : SchemeWeilDivisor X} (hY₀ : 0 ≤ Y) (hY : Y ≠ 0)
    (hYorth : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : ∀ i j : Y.support, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧
      0 < primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j) i j)
    (hself : ∀ η ∈ Y.support, classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η) = -2)
    (hle : ∀ η ∈ Y.support, ∀ η' ∈ Y.support, η ≠ η' →
      classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
        (LineBundleClass.primeDivisorClass η') ≤ 1)
    (hacyc : (diagramGraph
      (primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X))).IsAcyclic)
    (hcard : #Y.support ≤ 9) :
    ∃ t ∈ ({.D 4, .D 5, .D 6, .D 7, .D 8, .E6, .E7, .E8} : Finset AffineDynkinType),
      ∃ e : Y.support ≃ Fin t.nodes,
        (∀ i j, primeIntersectionMatrix k (Subtype.val : Y.support → CodimensionOnePoint X) i j =
          -t.cartanMatrix (e i) (e j)) ∧
        ∀ i : Y.support, Y i = Y.content * t.marks (e i) := by
  obtain ⟨t, ht, e, he⟩ :=
    exists_affineDynkinType_D_or_E_primeIntersectionMatrix k hdim hY₀ hY hYorth hconn hself hle
      hacyc
  refine ⟨t, ?_, e, he⟩
  -- The bijection `e` counts the nodes of `t` as components of `Y`.
  have hnodes : t.nodes ≤ 9 := by
    have := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_fin] at this
    omega
  rcases ht with ⟨n, hn, rfl⟩ | rfl | rfl | rfl
  · have : n ≤ 8 := by simp at hnodes; omega
    interval_cases n <;> simp
  all_goals simp

end TauCeti.AlgebraicGeometry.Chow

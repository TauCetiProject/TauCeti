/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Galois
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.GeometricModel
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PointAction
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic

/-!
# Realizing the absolute root datum on a geometric Borel pair

`AbsoluteRootData` computes the based Galois action using a maximal torus over the
ground field. To compare with a local group by scalar extension one also wants a
Borel pair over the algebraic closure on which to read off this action. The pair
need not descend. For each Galois element a single inner conjugation must return
the Borel subgroup and induce the prescribed action on every point of its torus.

The canonical comparison with another absolute root datum carries its action to the
same action on the geometric torus whenever the comparison is inner at the chosen
Galois element. This includes an inner twist and in particular a change of rational
maximal torus in one group.

See Buzzard–Gee, _The conjectural connections between automorphic representations
and Galois representations_, §2.1.
-/

public section

open CategoryTheory

universe u v w z

namespace TauCeti

variable {k : Type u} [Field k]

/-- The coordinate algebra of a reductive group is smooth over its base field. -/
instance ReductiveCommHopfAlgCat.smooth (G : ReductiveCommHopfAlgCat.{u} k) :
    Algebra.Smooth k G.obj.obj :=
  G.property.smooth

/-- An absolute root datum together with a geometric Borel pair realizing its base.
The action is the one computed from the rational torus of `datum`. The geometric
torus in the pair need not be the scalar extension of that rational torus. -/
structure GeometricAbsoluteRootData (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- A model of the geometric fiber. -/
  fiber : CommHopfAlgCat.GeometricModel G.obj.obj
  /-- Indices for the absolute roots and their corresponding coroots. -/
  index : Type v
  /-- The character lattice of the geometric maximal torus. -/
  character : Type w
  /-- The cocharacter lattice paired with the absolute character lattice. -/
  cocharacter : Type z
  [charAdd : AddCommGroup character]
  [cocharAdd : AddCommGroup cocharacter]
  /-- The absolute based root datum with its rational maximal torus. -/
  datum : AbsoluteRootData G.obj index character cocharacter
  /-- The dimension of the maximal torus, including the central directions. -/
  rank : ℕ
  /-- The chosen split maximal torus over the algebraic closure. -/
  torus : SplitMaximalTorus (AlgebraicClosure k) fiber.obj rank
  /-- The ideal defining the geometric Borel subgroup. -/
  borel : HopfIdeal (AlgebraicClosure k) fiber.obj
  /-- The chosen subgroup is a Borel. -/
  isBorel : borel.IsBorelOver (AlgebraicClosure k) fiber.obj
  /-- The geometric torus lies in the Borel subgroup. -/
  borel_le_torus : borel ≤ torus.definingIdeal
  /-- The realization of the based root datum on the geometric torus. -/
  model : torus.RootModel borel datum.base
  /-- For each Galois element a single inner automorphism recovers both the chosen Borel
  and the prescribed action on the chosen torus. -/
  compatible : ∀ σ : Field.absoluteGaloisGroup k,
    let U := CommHopfAlgCat.quotientPointsSubgroup fiber.obj borel
      (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k))
    ∃ g : WithConv (fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ U ↔
        g * fiber.identify.geometricAction σ x * g⁻¹ ∈ U) ∧
      ∀ t, g * fiber.identify.geometricAction σ (model.torusPoints t) * g⁻¹ =
        model.torusPoints (datum.galoisAction.torusPointAction σ t)

namespace GeometricAbsoluteRootData

attribute [instance] charAdd cocharAdd

variable {G : ReductiveCommHopfAlgCat.{u} k} (A : GeometricAbsoluteRootData.{u, v, w, z} G)

/-- If the scalar conjugate of the comparison differs by an inner automorphism at
`σ`, the same conjugator of the geometric Borel pair works on all torus points after
transport through the canonical based equivalence. -/
theorem exists_conj_geometricAction_of_scalarConj_eq
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
    (σ : Field.absoluteGaloisGroup k) {u : GaloisPoints k H.obj (AlgebraicClosure k)}
    (hσ : e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso u).hom).hom) :
    let U := CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel
      (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k))
    let f := (D.comparison A.datum e).weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom
    ∃ g : WithConv (A.fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ U ↔
        g * A.fiber.identify.geometricAction σ x * g⁻¹ ∈ U) ∧
      ∀ t : Multiplicative X →* (AlgebraicClosure k)ˣ,
        g * A.fiber.identify.geometricAction σ (A.model.torusPoints (t.comp f)) * g⁻¹ =
          A.model.torusPoints ((D.galoisAction.torusPointAction σ t).comp f) := by
  obtain ⟨g, hg, ht⟩ := A.compatible σ
  refine ⟨g, hg, fun t ↦ ?_⟩
  rw [ht, MonoidHom.torusPointAction_comp_weightEquiv_symm D.galoisAction A.datum.galoisAction
    (D.comparison A.datum e) σ (D.autCongr_comparison_galoisAction A.datum hσ)]

/-- The canonical based equivalence transports the Galois action of an inner form to the
one read on the geometric Borel pair. The same conjugator works for every torus point.
Taking the identity twist allows an arbitrary change of rational maximal torus. -/
theorem exists_conj_geometricAction_of_isInnerTwist
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
    (h : GaloisPoints.IsInnerTwist e) (σ : Field.absoluteGaloisGroup k) :
    let U := CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.borel
      (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k))
    let f := (D.comparison A.datum e).weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom
    ∃ g : WithConv (A.fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ U ↔
        g * A.fiber.identify.geometricAction σ x * g⁻¹ ∈ U) ∧
      ∀ t : Multiplicative X →* (AlgebraicClosure k)ˣ,
        g * A.fiber.identify.geometricAction σ (A.model.torusPoints (t.comp f)) * g⁻¹ =
          A.model.torusPoints ((D.galoisAction.torusPointAction σ t).comp f) := by
  obtain ⟨u, hu⟩ := GaloisPoints.isInnerTwist_iff.mp h σ
  exact A.exists_conj_geometricAction_of_scalarConj_eq D σ hu

end GeometricAbsoluteRootData

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Galois
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PointAction
public import TauCeti.Algebra.AlgebraicGroup.Reductive.GeometricModel

/-!
# Realizing the absolute root datum on a geometric Borel pair

`AbsoluteRootData` computes the based Galois action using a maximal torus over the
ground field. To compare with a local group by scalar extension one also wants a
Borel pair over the algebraic closure on which to read off this action. The pair
need not descend. For each Galois element a single inner conjugation must return
the Borel subgroup and induce the prescribed action on every point of its torus.

The canonical comparison with another absolute root datum carries its action to the
same action on the geometric torus. This works for an inner twist, in particular
for two choices of rational maximal torus in one group.

See Buzzard–Gee, _The conjectural connections between automorphic representations
and Galois representations_, §2.1.
-/

public section

open CategoryTheory

universe u v w z

namespace TauCeti

variable {k : Type u} [Field k]

/-- An absolute root datum together with a geometric pinning realizing its base.
The action is the one computed from the rational torus of `datum`. The geometric
torus in the pinning need not be the scalar extension of that rational torus. -/
structure GeometricAbsoluteRootData (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- A model of the geometric fiber. -/
  fiber : G.GeometricModel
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
  /-- The geometric pinning specifying the torus and Borel subgroup. -/
  pinning : Pinning (AlgebraicClosure k) fiber.obj rank
  /-- The realization of the based root datum on the pinned torus. -/
  model : pinning.torus.RootModel pinning.borel datum.base
  /-- For each Galois element a single inner automorphism recovers both the chosen Borel
  and the prescribed action on the chosen torus. -/
  compatible : ∀ σ : Field.absoluteGaloisGroup k,
    ∃ g : WithConv (fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ pinning.borelPoints ↔
        g * fiber.identify.geometricAction σ x * g⁻¹ ∈ pinning.borelPoints) ∧
      ∀ t, g * fiber.identify.geometricAction σ (model.torusPoints t) * g⁻¹ =
        model.torusPoints (datum.galoisAction.torusPointAction σ t)

namespace GeometricAbsoluteRootData

attribute [instance] charAdd cocharAdd

variable {G : ReductiveCommHopfAlgCat.{u} k} (A : GeometricAbsoluteRootData.{u, v, w, z} G)

/-- The canonical based equivalence transports the Galois action of an inner form to the
one read on the geometric Borel pair. The same conjugator works for every torus point.
Taking the identity twist allows an arbitrary change of rational maximal torus. -/
theorem exists_conj_geometricAction_of_isInnerTwist
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
    (h : GaloisPoints.IsInnerTwist e) (σ : Field.absoluteGaloisGroup k) :
    let f := (D.comparison A.datum e).weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom
    ∃ g : WithConv (A.fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ A.pinning.borelPoints ↔
        g * A.fiber.identify.geometricAction σ x * g⁻¹ ∈ A.pinning.borelPoints) ∧
      ∀ t : Multiplicative X →* (AlgebraicClosure k)ˣ,
        g * A.fiber.identify.geometricAction σ (A.model.torusPoints (t.comp f)) * g⁻¹ =
          A.model.torusPoints ((D.galoisAction.torusPointAction σ t).comp f) := by
  obtain ⟨g, hg, ht⟩ := A.compatible σ
  refine ⟨g, hg, fun t ↦ ?_⟩
  rw [ht, MonoidHom.torusPointAction_comp_weightEquiv_symm D.galoisAction A.datum.galoisAction
    (D.comparison A.datum e) σ (DFunLike.congr_fun
      (D.autCongr_comparison_comp_galoisAction A.datum h) σ)]

end GeometricAbsoluteRootData

end TauCeti

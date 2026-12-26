/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.RepresentationTheory.Smooth.CentralCharacter.Points
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Cardinality
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Schur's lemma and central characters over local fields and finite adeles

The general results on the points of an algebraic group, for complex representations of `G(F)` with
`F` a nonarchimedean local field and of `G(𝔸_{K,f})` with `K` a number field. The hypothesis on the
ring `R` in which points are taken, second countability, is found by instance search for both `F`
and `𝔸_{K,f}`.
-/

public section

open IsDedekindDomain NumberField TauCeti TauCeti.CommHopfAlgCat ValuativeRel

namespace Representation.IsIrreducible

universe u

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : _root_.CommHopfAlgCat.{u} F} [Algebra.FiniteType F H]

/-- **Schur's lemma for the points of an algebraic group.** Every intertwining endomorphism of an
irreducible smooth complex representation of `G(F)` is a scalar. -/
example (ρ : Representation ℂ (WithConv (H →ₐ[F] F)) V) [ρ.IsIrreducible] [ρ.IsSmooth] :
    Function.Bijective (algebraMap ℂ (IntertwiningMap ρ ρ)) :=
  algebraMap_intertwiningMap_bijective_of_isSmooth_of_separableSpace

/-- An irreducible smooth complex representation of `G(F)` has a smooth central character on
`Z(F)`. -/
example (ρ : Representation ℂ (WithConv (H →ₐ[F] F)) V) [ρ.IsIrreducible] [ρ.IsSmooth] :
    ∃! ω : centerPointsSubgroup H (CommAlgCat.of F F) →* ℂˣ, IsSmoothCharacter ω ∧
      ∀ (z : centerPointsSubgroup H (CommAlgCat.of F F)) (v : V),
        ρ (z : WithConv (H →ₐ[F] F)) v = ω z • v :=
  existsUnique_character_centerPointsSubgroup

/-- An irreducible smooth complex representation of `GL₂(F)` has a smooth central character on
`Fˣ`. -/
example (ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin 2) F) V) [ρ.IsIrreducible]
    [ρ.IsSmooth] : ∃! ω : Fˣ →* ℂˣ, IsSmoothCharacter ω ∧
      ∀ (a : Fˣ) (v : V), ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) a) v = ω a • v :=
  existsUnique_character_scalar

end LocalField

section FiniteAdeles

variable {K : Type*} [Field K] [NumberField K] {H : _root_.CommHopfAlgCat.{u} K}
  [Algebra.FiniteType K H]

/-- An irreducible smooth complex representation of `G(𝔸_{K,f})` has a smooth central character on
`Z(𝔸_{K,f})`. -/
example (ρ : Representation ℂ (AdelicPoints.FiniteAdelicPoints (𝓞 K) K H) V) [ρ.IsIrreducible]
    [ρ.IsSmooth] :
    ∃! ω : centerPointsSubgroup H (CommAlgCat.of K (FiniteAdeleRing (𝓞 K) K)) →* ℂˣ,
      IsSmoothCharacter ω ∧
        ∀ (z : centerPointsSubgroup H (CommAlgCat.of K (FiniteAdeleRing (𝓞 K) K))) (v : V),
          ρ (z : AdelicPoints.FiniteAdelicPoints (𝓞 K) K H) v = ω z • v :=
  existsUnique_character_centerPointsSubgroup

end FiniteAdeles

end Representation.IsIrreducible

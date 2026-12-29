/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.CartanFamily
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra
public import TauCeti.LinearAlgebra.RootSystem.Dominance.Monoid
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiniteSemisimple

/-!
# Reductivity of the group of a rigid neutral Tannakian category

Let `K` be a field, `C` an essentially small abelian `K`-linear braided monoidal category with
left duals, and `ω : C ⥤ ModuleCat K` a `K`-linear, exact and faithful braided monoidal functor
with finite-dimensional values, so that `C` is equivalent to the finite comodules over the
commutative Hopf algebra `B = ω.ReconstructionCoalgebra`
(`TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra`). This file reads reductivity of the
affine group scheme `Spec B` on `C`.

The group is linearly reductive exactly when `C` is a finite semisimple category, over every field
(`CategoryTheory.Functor.isLinearlyReductive_reconstructionCoalgebra_iff`). In characteristic zero
a geometrically connected group of finite type is reductive exactly when `C` is finite semisimple
(`CategoryTheory.Functor.reductive_reconstructionCoalgebra_iff`). This is Deligne–Milne, Proposition
2.23.

Finite type and connectedness can be read off from the simple objects of `C` when these are indexed
by weights: suppose that `C` has a Cartan family `S : M → C` (`TauCeti.IsCartanFamily`), that is,
the `S μ` are the simple objects of `C`, every object is a finite direct sum of simple objects, and
`S (μ + ν)` is a constituent of `S μ ⊗ S ν`. If `M` is finitely generated and the multiples of
every nonzero element of `M` are pairwise distinct, then in characteristic zero the group is
reductive. The monoid of dominant weights of a root pairing over `ℤ` with finitely generated weight
lattice has both properties, so a neutral Tannakian category whose simple objects are indexed by
dominant weights in this way is the category of representations of a reductive group
(`CategoryTheory.Functor.reductive_reconstructionCoalgebra_of_dominantWeights`). For the Satake
category of a reductive group, with the intersection cohomology sheaves indexed by dominant
coweights, this is how the dual group is shown to be reductive. The indexing root pairing is only
used through its monoid of dominant weights: it is not claimed that it is the root datum of the
group.

## Main results

* `CategoryTheory.Functor.isLinearlyReductive_reconstructionCoalgebra_iff`: linear reductivity is
  finite semisimplicity.
* `CategoryTheory.Functor.reductive_reconstructionCoalgebra_iff`: reductivity is finite
  semisimplicity, for a connected group of finite type in characteristic zero.
* `CategoryTheory.Functor.finiteType_reconstructionCoalgebra_of_isCartanFamily`,
  `CategoryTheory.Functor.geometricallyConnected_reconstructionCoalgebra_of_isCartanFamily` and
  `CategoryTheory.Functor.reductive_reconstructionCoalgebra_of_isCartanFamily`: finite type,
  geometric connectedness and reductivity from a Cartan family.
* `CategoryTheory.Functor.reductive_reconstructionCoalgebra_of_dominantWeights`: the case of simple
  objects indexed by the dominant weights of a root pairing.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Propositions 2.20 and 2.23 and Corollary 2.22.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VI.11.1.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

universe w v u

-- An abelian category has finite biproducts; Mathlib keeps this a local instance. Over a field
-- every module is flat, so finite comodules form an abelian category.
attribute [local instance] Abelian.hasFiniteBiproducts Module.Flat.of_isSemisimpleRing

namespace CategoryTheory.Functor

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]

/-- **Linear reductivity is semisimplicity.** The coalgebra of an abelian category with a fibre
functor is linearly reductive exactly when the category is finite semisimple. The tensor product
plays no role. -/
theorem isLinearlyReductive_reconstructionCoalgebra_iff :
    Coalgebra.IsLinearlyReductive.{u, u, u} K ω.ReconstructionCoalgebra ↔
      IsFiniteSemisimpleCategory C :=
  Coalgebra.isLinearlyReductive_iff_isFiniteSemisimpleCategory.trans
    (IsFiniteSemisimpleCategory.iff_of_equivalence ω.reconstructionEquivalence).symm

variable [MonoidalCategory C] [BraidedCategory C] [ω.Braided] [LeftRigidCategory C]

/-- **Reductivity is semisimplicity.** If the group of a rigid neutral Tannakian category over a
field of characteristic zero is of finite type and geometrically connected, then it is reductive
exactly when the category is finite semisimple (Deligne–Milne, Proposition 2.23). -/
theorem reductive_reconstructionCoalgebra_iff [CharZero K]
    [Algebra.FiniteType K ω.ReconstructionCoalgebra]
    (h : geometricallyConnectedCommHopfAlgProperty K
      (CommHopfAlgCat.of K ω.ReconstructionCoalgebra)) :
    reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K ω.ReconstructionCoalgebra) ↔
      IsFiniteSemisimpleCategory C :=
  (reductiveCommHopfAlgProperty_iff_linearlyReductive _ h).trans <|
    (linearlyReductiveCommHopfAlgProperty_iff K _).trans
      ω.isLinearlyReductive_reconstructionCoalgebra_iff

variable {M : Type*} {S : M → C}

/-- If the simple objects of a rigid neutral Tannakian category form a Cartan family indexed by a
finitely generated `M`, its group is of finite type. -/
theorem finiteType_reconstructionCoalgebra_of_isCartanFamily [Add M] [IsAddFG M]
    (hS : IsCartanFamily S) : Algebra.FiniteType K ω.ReconstructionCoalgebra :=
  (hS.map_equivalence ω.reconstructionEquivalence).finiteType

/-- If the simple objects of a rigid neutral Tannakian category form a Cartan family indexed by
`M`, and the multiples of every nonzero element of `M` are pairwise distinct, its group is
geometrically connected. -/
theorem geometricallyConnected_reconstructionCoalgebra_of_isCartanFamily [AddMonoid M]
    (hS : IsCartanFamily S) (hM : ∀ μ : M, μ ≠ 0 → Function.Injective fun n : ℕ ↦ n • μ) :
    geometricallyConnectedCommHopfAlgProperty K (CommHopfAlgCat.of K ω.ReconstructionCoalgebra) :=
  (hS.map_equivalence ω.reconstructionEquivalence).geometricallyConnected hM

/-- **Reductivity from the weights.** Suppose that the simple objects of a rigid neutral Tannakian
category over a field of characteristic zero form a Cartan family indexed by a finitely generated
`M` in which the multiples of every nonzero element are pairwise distinct. Then its group is a
reductive group. -/
theorem reductive_reconstructionCoalgebra_of_isCartanFamily [CharZero K] [AddMonoid M] [IsAddFG M]
    (hS : IsCartanFamily S) (hM : ∀ μ : M, μ ≠ 0 → Function.Injective fun n : ℕ ↦ n • μ) :
    reductiveCommHopfAlgProperty K ⟨CommHopfAlgCat.of K ω.ReconstructionCoalgebra,
      ω.finiteType_reconstructionCoalgebra_of_isCartanFamily hS⟩ :=
  have := ω.finiteType_reconstructionCoalgebra_of_isCartanFamily hS
  (ω.reductive_reconstructionCoalgebra_iff
    (ω.geometricallyConnected_reconstructionCoalgebra_of_isCartanFamily hS hM)).2
    hS.isFiniteSemisimpleCategory

/-- **Simple objects indexed by dominant weights.** Suppose that the simple objects of a rigid
neutral Tannakian category over a field of characteristic zero form a Cartan family indexed by the
dominant weights of a root pairing over `ℤ` with finitely generated weight lattice. Then its group
is a reductive group. For dominant coweights, apply this to `P.flip` and `b.flip`. -/
theorem reductive_reconstructionCoalgebra_of_dominantWeights [CharZero K] {ι X Y : Type*}
    [AddCommGroup X] [Module.Finite ℤ X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y) (b : P.Base)
    {S : P.dominantWeights b → C} (hS : IsCartanFamily S) :
    reductiveCommHopfAlgProperty K ⟨CommHopfAlgCat.of K ω.ReconstructionCoalgebra,
      ω.finiteType_reconstructionCoalgebra_of_isCartanFamily hS⟩ :=
  ω.reductive_reconstructionCoalgebra_of_isCartanFamily hS
    fun _ ↦ P.nsmul_left_injective_dominantWeights b

end CategoryTheory.Functor

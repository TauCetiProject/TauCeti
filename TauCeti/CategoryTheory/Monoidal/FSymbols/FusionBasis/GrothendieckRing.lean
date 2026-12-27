/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.GrothendieckGroup
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction

/-!
# The split Grothendieck ring of a category with a fusion basis

Let `R` be a commutative semiring that satisfies the strong rank condition, for instance a
nontrivial commutative ring. Let `S` be a split simple family in an `R`-linear monoidal category
`C` whose tensor product is additive, with a fusion basis for the fusion rules `N`
(`TauCeti.FusionBasis`). The classes `[S a]` are a `ℤ`-basis of the split Grothendieck ring
`TauCeti.SplitK0 C` (`TauCeti.IsSplitSimpleFamily.splitK0Basis`), and its structure constants are
the fusion multiplicities: `[S a] * [S b] = ∑ c, N_{ab}^c • [S c]` for a finite set of labels, with
`[S u] = 1`.

## Main results

* `TauCeti.FusionBasis.splitK0Basis_unit`: the class of `S u` is `1`.
* `TauCeti.FusionBasis.splitK0Basis_repr_splitK0Basis_mul_splitK0Basis`: the coordinates of
  `[S a] * [S b]` are the fusion multiplicities.
* `TauCeti.FusionBasis.splitK0Basis_mul_splitK0Basis`: `[S a] * [S b]` as a sum over the labels.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Section 4.5, for the
  Grothendieck ring of a multitensor category over a field.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u' t

namespace TauCeti

namespace FusionBasis

variable {R : Type w} [CommSemiring R] [StrongRankCondition R] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [EssentiallySmall.{t} C] [MonoidalCategory C] {ι : Type u'} {S : ι → C} {N : FusionRules ι}
  (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

include φ

/-- The class of the simple object of the unit label is the unit of the split Grothendieck ring. -/
theorem splitK0Basis_unit :
    hS.splitK0Basis N.unit = (1 : SplitK0.{t} C) := by
  rw [hS.splitK0Basis_apply, SplitK0.one_def, SplitK0.of_congr φ.unitIso]

variable [MonoidalPreadditive C]

/-- The coordinates of a product of two basis vectors are the fusion multiplicities. -/
theorem splitK0Basis_repr_splitK0Basis_mul_splitK0Basis (a b c : ι) :
    hS.splitK0Basis.repr (hS.splitK0Basis a * hS.splitK0Basis b : SplitK0.{t} C) c =
      N.N a b c := by
  rw [hS.splitK0Basis_apply, hS.splitK0Basis_apply, SplitK0.of_mul_of, hS.splitK0Basis_repr_of',
    φ.finrank_hom]

/-- **The structure constants of the split Grothendieck ring are the fusion multiplicities.** -/
theorem splitK0Basis_mul_splitK0Basis [Fintype ι] (a b : ι) :
    (hS.splitK0Basis a * hS.splitK0Basis b : SplitK0.{t} C) =
      ∑ c, (N.N a b c : ℤ) • hS.splitK0Basis c := by
  rw [← hS.splitK0Basis.sum_repr (hS.splitK0Basis a * hS.splitK0Basis b)]
  simp only [φ.splitK0Basis_repr_splitK0Basis_mul_splitK0Basis hS]

end FusionBasis

end TauCeti

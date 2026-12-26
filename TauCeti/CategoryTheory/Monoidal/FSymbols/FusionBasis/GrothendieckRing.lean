/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.GrothendieckGroup
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear

/-!
# The split Grothendieck ring of a fusion basis and of the model of F-symbols

Let `S` be a split simple family in a linear monoidal category with a fusion basis for the fusion
rules `N` (`TauCeti.FusionBasis`). The classes `[S a]` are a `ℤ`-basis of the split
Grothendieck ring `TauCeti.SplitK0 C`, and its structure constants are the fusion multiplicities:
`[S a] * [S b] = ∑ c, N_{ab}^c • [S c]`, with `[S u] = 1`.

For F-symbols `P` over a nontrivial commutative ring, this describes the split Grothendieck ring of
the model: it is the free `ℤ`-module on the labels with structure constants `N`, and does not depend
on the F-matrices. The coordinate of the class of an object at the label `a` is the number of its
basis vectors in grade `a`. Over the zero ring, every object of the model is zero and the ring is
trivial.

## Main definitions

* `TauCeti.FSymbols.Model.splitK0Basis`: the classes of the simple objects, as a basis of the split
  Grothendieck ring of the model.

## Main results

* `TauCeti.FusionBasis.splitK0Basis_mul_splitK0Basis`: the structure constants, for any
  fusion basis of a split simple family.
* `TauCeti.FSymbols.Model.splitK0Basis_mul_splitK0Basis`: the same for the model.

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
theorem splitK0Basis_repr_mul (a b c : ι) :
    hS.splitK0Basis.repr (hS.splitK0Basis a * hS.splitK0Basis b : SplitK0.{t} C) c =
      N.N a b c := by
  rw [hS.splitK0Basis_apply, hS.splitK0Basis_apply, SplitK0.of_mul_of, hS.splitK0Basis_repr_of',
    φ.finrank_hom]

/-- **The structure constants of the split Grothendieck ring are the fusion multiplicities.** -/
theorem splitK0Basis_mul_splitK0Basis [Fintype ι] (a b : ι) :
    (hS.splitK0Basis a * hS.splitK0Basis b : SplitK0.{t} C) =
      ∑ c, (N.N a b c : ℤ) • hS.splitK0Basis c := by
  rw [← hS.splitK0Basis.sum_repr (hS.splitK0Basis a * hS.splitK0Basis b)]
  simp only [φ.splitK0Basis_repr_mul hS]

end FusionBasis

namespace FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  (P : FSymbols R N)

section Nontrivial

variable [Nontrivial R]

/-- **The classes of the simple objects are a basis of the split Grothendieck ring of the
model.** -/
def splitK0Basis : Module.Basis ι ℤ (SplitK0.{max u v} (Model P.toPreFSymbols)) :=
  (isSplitSimpleFamily_simple (P := P.toPreFSymbols)).splitK0Basis

/-- The basis vector of the label `a` is the class of `simple a`. -/
@[simp]
theorem splitK0Basis_apply (a : ι) :
    splitK0Basis P a = SplitK0.of (simple P.toPreFSymbols a) :=
  isSplitSimpleFamily_simple.splitK0Basis_apply a

/-- The coordinate at `a` of the class of `X` is the number of basis vectors of `X` in grade `a`. -/
@[simp]
theorem splitK0Basis_repr_of (X : Model P.toPreFSymbols) (a : ι) :
    (splitK0Basis P).repr (SplitK0.of X) a = Fintype.card (X.basis a) := by
  rw [splitK0Basis, IsSplitSimpleFamily.splitK0Basis_repr_of, (simpleHomEquiv X a).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

/-- The basis vector of the unit label is `1`. -/
theorem splitK0Basis_unit : splitK0Basis P N.unit = 1 :=
  P.standardFusionBasis.splitK0Basis_unit isSplitSimpleFamily_simple

/-- The coordinates of a product of two basis vectors are the fusion multiplicities. -/
theorem splitK0Basis_repr_mul (a b c : ι) :
    (splitK0Basis P).repr (splitK0Basis P a * splitK0Basis P b) c = N.N a b c :=
  P.standardFusionBasis.splitK0Basis_repr_mul isSplitSimpleFamily_simple a b c

/-- **The split Grothendieck ring of the model has the fusion multiplicities as its structure
constants**, in the basis of the classes of the simple objects. -/
theorem splitK0Basis_mul_splitK0Basis (a b : ι) :
    splitK0Basis P a * splitK0Basis P b = ∑ c, (N.N a b c : ℤ) • splitK0Basis P c :=
  P.standardFusionBasis.splitK0Basis_mul_splitK0Basis isSplitSimpleFamily_simple a b

end Nontrivial

/-- Over the zero ring, the split Grothendieck ring of the model is trivial. -/
instance [Subsingleton R] : Subsingleton (SplitK0.{max u v} (Model P.toPreFSymbols)) := by
  have h (x : SplitK0.{max u v} (Model P.toPreFSymbols)) : x = 0 := by
    induction x using SplitK0.induction_on with
    | zero => rfl
    | of X =>
      exact SplitK0.of_eq_zero_of_isZero ((IsZero.iff_id_eq_zero X).2 (Subsingleton.elim _ _))
    | add x y hx hy => rw [hx, hy, add_zero]
    | neg x hx => rw [hx, neg_zero]
  exact ⟨fun x y ↦ (h x).trans (h y).symm⟩

end FSymbols.Model

end TauCeti

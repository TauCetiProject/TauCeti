/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
import TauCeti.CategoryTheory.Monoidal.Rigid.SplitSimpleFamily

/-!
# Rigidity in terms of the extracted F-symbols

Let `S` be a split simple family with a fusion basis `φ` in a monoidal `R`-linear category `C`. If
the labels have an involution `a ↦ ā` for which the unit occurs exactly once in `ā ⊗ a` and the
zigzag scalars of the extracted F-symbols are units (`TauCeti.FSymbols.IsDuality`), then `C` is
rigid. Conversely, over a semiring with the strong rank condition, such as a nontrivial commutative
ring, such an involution exists as soon as every member `S a` has a right dual, because this dual is
isomorphic to some `S ā`.

The second direction needs a condition on `R`. Over the zero ring all morphisms are zero, so every
category is rigid, but the fusion rules with labels `{1, a}` and `a·a = a` have no such involution.

## Main definitions

* `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasis`: an involution as above gives duals.

## Main results

* `TauCeti.FusionBasis.exists_isDuality`: right duals of the members give an involution as above.
* `TauCeti.FusionBasis.nonempty_rigidCategory_iff`: the criterion for `C` to be rigid.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Proposition 4.8.1,
  p. 76, for the duals of simple objects over a field.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u'

namespace TauCeti

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
variable {ι : Type u'} [Fintype ι] [DecidableEq ι] {S : ι → C} {N : FusionRules ι}
variable (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- **A category with a fusion basis is rigid** if the labels have an involution `bar` for which the
unit occurs exactly once in `bar a ⊗ a` and the zigzag scalars of the extracted F-symbols are units.
The right and the left dual of `S a` are `S (bar a)`, with the standard pairings
`TauCeti.FSymbols.IsDuality.pairing`; the duals of the other objects come from
`TauCeti.IsSplitSimpleFamily.rigidCategory`. -/
@[instance_reducible]
def FSymbols.IsDuality.rigidCategoryOfFusionBasis {bar : ι → ι}
    (h : (φ.fSymbols hS).IsDuality bar) : RigidCategory C :=
  let _ (a : ι) : HasRightDual (S a) :=
    { rightDual := S (bar a)
      exact := h.pairing φ hS rfl rfl }
  let _ (a : ι) : HasLeftDual (S a) :=
    { leftDual := S (bar a)
      exact := h.pairing φ hS rfl (h.involutive a) }
  hS.rigidCategory

namespace FusionBasis

variable [StrongRankCondition R]

/-- **Duals give an involution of the labels.** Over a semiring with the strong rank condition, if
every member of the split simple family has a right dual, then the labels have an involution `bar`
for which the unit occurs exactly once in `bar a ⊗ a` and the zigzag scalars of the extracted
F-symbols are units. -/
theorem exists_isDuality [∀ a, HasRightDual (S a)] :
    ∃ bar, (φ.fSymbols hS).IsDuality bar := by
  choose bar e using fun a ↦ (hS.existsUnique_nonempty_iso_of_exactPairing a (S a)ᘁ).exists
  let _ (a : ι) : ExactPairing (S a) (S (bar a)) := exactPairingCongrRight (e a).some.symm
  refine ⟨bar, fun a ↦ ?_,
    fun a ↦ φ.N_dual_self_unit_eq_one_of_exactPairing (R := R) a (bar a),
    fun a i k ↦ (φ.nonempty_exactPairing_iff hS i k).1 ⟨inferInstance⟩⟩
  -- `Hom(S a ⊗ S (bar a), S u) ≃ Hom(S a, S (bar (bar a)))`, and the first module has rank `1`.
  by_contra hne
  let l := (Linear.homCongr R (Iso.refl (S a ⊗ S (bar a))) φ.unitIso.symm).trans
    ((tensorRightHomLinearEquiv R (S a) (S (bar a)) (S (bar (bar a))) (𝟙_ C)).trans
      (Linear.homCongr R (Iso.refl (S a)) (λ_ (S (bar (bar a))))))
  have h := φ.finrank_hom (R := R) a (bar a) N.unit
  rw [l.finrank_eq, hS.finrank_hom_of_ne (Ne.symm hne),
    φ.N_self_dual_unit_eq_one_of_exactPairing hS a (bar a)] at h
  exact zero_ne_one h

/-- **Rigidity in terms of F-symbols.** Over a semiring with the strong rank condition, such as a
nontrivial commutative ring, a category with a fusion basis of a split simple family is rigid if and
only if the labels have an involution `a ↦ ā` such that the unit occurs exactly once in `ā ⊗ a` and
the entry `F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]` of the extracted F-symbols is a unit. -/
theorem nonempty_rigidCategory_iff :
    Nonempty (RigidCategory C) ↔ ∃ bar, (φ.fSymbols hS).IsDuality bar :=
  ⟨fun ⟨_⟩ ↦ φ.exists_isDuality hS, fun ⟨_, h⟩ ↦ ⟨h.rigidCategoryOfFusionBasis φ hS⟩⟩

end FusionBasis

end TauCeti

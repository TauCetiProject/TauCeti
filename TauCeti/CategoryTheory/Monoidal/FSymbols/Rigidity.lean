/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.CategoryTheory.Monoidal.Rigid.SplitSimpleFamily

/-!
# Rigidity in terms of the extracted F-symbols

Let `S` be a split simple family with a fusion basis `φ` in a monoidal `R`-linear category `C`. If
the labels have an involution `a ↦ ā` for which the unit occurs exactly once in `ā ⊗ a` and the
zigzag scalars of the extracted F-symbols are units (`TauCeti.FSymbols.IsDuality`), then `C` is
rigid. Conversely, over a nontrivial commutative semiring such an involution exists as soon as every
member `S a` has a right dual, because this dual is isomorphic to some `S ā`.

The second direction needs `R` to be nontrivial. Over the zero ring all morphisms are zero, so every
category is rigid, but the fusion rules with labels `{1, a}` and `a·a = a` have no such involution.

## Main definitions

* `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasis`: an involution as above gives duals.
* `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisRightDualIso` and
  `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisLeftDualIso`: the duals of `S a` obtained in
  this way are isomorphic to `S ā`, compatibly with the standard pairings.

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

namespace FSymbols.IsDuality

variable {bar : ι → ι} (h : (φ.fSymbols hS).IsDuality bar)

/-- **A category with a fusion basis is rigid** if the labels have an involution `bar` for which the
unit occurs exactly once in `bar a ⊗ a` and the zigzag scalars of the extracted F-symbols are units.
The standard pairings `TauCeti.FSymbols.IsDuality.pairing` make `S (bar a)` a right and a left dual
of `S a`, and `TauCeti.IsSplitSimpleFamily.rigidCategory` builds the duals of all objects from
these. So the chosen duals of `S a` are not `S (bar a)` itself, but isomorphic to it, by
`TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisRightDualIso` and
`TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisLeftDualIso`. -/
@[instance_reducible]
def rigidCategoryOfFusionBasis : RigidCategory C :=
  let _ (a : ι) : HasRightDual (S a) :=
    { rightDual := S (bar a)
      exact := h.pairing φ hS rfl rfl }
  let _ (a : ι) : HasLeftDual (S a) :=
    { leftDual := S (bar a)
      exact := h.pairing φ hS rfl (h.involutive a) }
  hS.rigidCategory

/-- The right dual of `S a` in `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasis` is isomorphic
to `S (bar a)`. -/
def rigidCategoryOfFusionBasisRightDualIso (a : ι) :
    ((h.rigidCategoryOfFusionBasis φ hS).rightDual (S a)).rightDual ≅ S (bar a) :=
  rightDualIso ((h.rigidCategoryOfFusionBasis φ hS).rightDual (S a)).exact
    (h.pairing φ hS rfl rfl)

/-- The isomorphism `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisRightDualIso` carries the
evaluation of the chosen right dual of `S a` to that of the standard pairing. -/
@[reassoc]
theorem rigidCategoryOfFusionBasisRightDualIso_hom_whiskerRight_evaluation (a : ι) :
    (h.rigidCategoryOfFusionBasisRightDualIso φ hS a).hom ▷ S a ≫
        @ExactPairing.evaluation _ _ _ (S a) (S (bar a)) (h.pairing φ hS rfl rfl) =
      @ExactPairing.evaluation _ _ _ (S a) _
        ((h.rigidCategoryOfFusionBasis φ hS).rightDual (S a)).exact :=
  ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _

/-- The isomorphism `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisRightDualIso` carries the
coevaluation of the chosen right dual of `S a` to that of the standard pairing. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rigidCategoryOfFusionBasisRightDualIso_hom (a : ι) :
    @ExactPairing.coevaluation _ _ _ (S a) _
          ((h.rigidCategoryOfFusionBasis φ hS).rightDual (S a)).exact ≫
        S a ◁ (h.rigidCategoryOfFusionBasisRightDualIso φ hS a).hom =
      @ExactPairing.coevaluation _ _ _ (S a) (S (bar a)) (h.pairing φ hS rfl rfl) :=
  ExactPairing.coevaluation_comp_whiskerLeft_rightDualIso_hom _ _

/-- The left dual of `S a` in `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasis` is isomorphic
to `S (bar a)`. -/
def rigidCategoryOfFusionBasisLeftDualIso (a : ι) :
    ((h.rigidCategoryOfFusionBasis φ hS).leftDual (S a)).leftDual ≅ S (bar a) :=
  leftDualIso ((h.rigidCategoryOfFusionBasis φ hS).leftDual (S a)).exact
    (h.pairing φ hS rfl (h.involutive a))

/-- The isomorphism `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisLeftDualIso` carries the
evaluation of the chosen left dual of `S a` to that of the standard pairing of `S (bar a)` and
`S a`. -/
@[reassoc]
theorem whiskerLeft_rigidCategoryOfFusionBasisLeftDualIso_hom_evaluation (a : ι) :
    S a ◁ (h.rigidCategoryOfFusionBasisLeftDualIso φ hS a).hom ≫
        @ExactPairing.evaluation _ _ _ (S (bar a)) (S a)
          (h.pairing φ hS rfl (h.involutive a)) =
      @ExactPairing.evaluation _ _ _ _ (S a)
        ((h.rigidCategoryOfFusionBasis φ hS).leftDual (S a)).exact :=
  ExactPairing.whiskerLeft_leftDualIso_hom_evaluation _ _

/-- The isomorphism `TauCeti.FSymbols.IsDuality.rigidCategoryOfFusionBasisLeftDualIso` carries the
coevaluation of the chosen left dual of `S a` to that of the standard pairing of `S (bar a)` and
`S a`. -/
@[reassoc]
theorem coevaluation_comp_rigidCategoryOfFusionBasisLeftDualIso_hom_whiskerRight (a : ι) :
    @ExactPairing.coevaluation _ _ _ _ (S a)
          ((h.rigidCategoryOfFusionBasis φ hS).leftDual (S a)).exact ≫
        (h.rigidCategoryOfFusionBasisLeftDualIso φ hS a).hom ▷ S a =
      @ExactPairing.coevaluation _ _ _ (S (bar a)) (S a)
        (h.pairing φ hS rfl (h.involutive a)) :=
  ExactPairing.coevaluation_comp_leftDualIso_hom_whiskerRight _ _

end FSymbols.IsDuality

namespace FusionBasis

variable [Nontrivial R]

/-- **Duals give an involution of the labels.** Over a nontrivial commutative semiring, if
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

/-- **Rigidity in terms of F-symbols.** Over a nontrivial commutative semiring, a
category with a fusion basis of a split simple family is rigid if and only if the labels have an
involution `a ↦ ā` such that the unit occurs exactly once in `ā ⊗ a` and the entry
`F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]` of the extracted F-symbols is a unit. -/
theorem nonempty_rigidCategory_iff :
    Nonempty (RigidCategory C) ↔ ∃ bar, (φ.fSymbols hS).IsDuality bar :=
  ⟨fun ⟨_⟩ ↦ φ.exists_isDuality hS, fun ⟨_, h⟩ ↦ ⟨h.rigidCategoryOfFusionBasis φ hS⟩⟩

end FusionBasis

end TauCeti

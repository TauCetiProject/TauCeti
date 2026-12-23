/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.CharacterGroup
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.NaturalScalar
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal automorphisms of the identity functor of the model of F-symbols

A natural automorphism of the identity functor of the model category of F-symbols is given by its
scalars `η : ι → Rˣ` on the simple objects (`TauCeti.FSymbols.Model.naturalAutEquiv`). It is
monoidal if and only if `η c = η a * η b` whenever the fusion multiplicity `N_{ab}^c` is not zero.
So the group of monoidal automorphisms of the identity functor is
`TauCeti.FusionRules.characterGroup`, which depends only on the fusion rules and on `R`.

## Main definitions

* `TauCeti.FSymbols.Model.monoidalAutEquiv`: the isomorphism of groups between the monoidal
  automorphisms of the identity functor and `TauCeti.FusionRules.characterGroup`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), Proposition 4.14.3, p. 84, over a field.

The classification by scalars and the construction of the automorphism from its scalars are adapted
from `TauCeti.VecTwisted.monoidalAutCharacterEquiv`
(`TauCeti.CategoryTheory.GradedObject.VecTwisted.MonoidalAut`), the analogous statement for graded
modules with an associator twisted by a 3-cocycle.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Matrix
open scoped Kronecker

universe u v

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N}

/-- The tensor product of the components of `α` at `X` and `Y` multiplies the summand of the grades
`a` and `b` by the product of the scalars of `α` at `a` and `b`. -/
private theorem app_tensorHom_app_apply
    (α : 𝟭 (Model P.toPreFSymbols) ⟶ 𝟭 (Model P.toPreFSymbols)) (X Y : Model P.toPreFSymbols)
    (c : ι) : (α.app X ⊗ₘ α.app Y) c =
      diagonal fun p : Σ a b, X.basis a × Y.basis b × Fin (N.N a b c) ↦
        naturalScalar α p.1 * naturalScalar α p.2.1 := by
  refine (tensorHom_apply (X₁ := X) (Y₁ := X) (X₂ := Y) (Y₂ := Y) _ _ c).trans ?_
  simp only [app_apply_eq_diagonal, ← diagonal_one, diagonal_kronecker_diagonal, mul_one,
    blockDiagonal'_diagonal]

private theorem isMonoidal_iff (α : Aut (𝟭 (Model P.toPreFSymbols))) :
    NatTrans.IsMonoidal α.asIso.hom ↔ naturalAutEquiv _ α ∈ N.characterGroup R := by
  simp only [FusionRules.mem_characterGroup, Units.ext_iff, Units.val_mul,
    naturalAutEquiv_apply_val]
  -- On `X ⊗ Y`, in grade `c`, both sides of the tensor axiom are diagonal matrices.
  have key (X Y : Model P.toPreFSymbols) (c : ι) :
      α.asIso.hom.app (X ⊗ Y) c = (α.asIso.hom.app X ⊗ₘ α.asIso.hom.app Y) c ↔
        ∀ p : Σ a b, X.basis a × Y.basis b × Fin (N.N a b c),
          naturalScalar α.asIso.hom c =
            naturalScalar α.asIso.hom p.1 * naturalScalar α.asIso.hom p.2.1 := by
    rw [app_tensorHom_app_apply, app_apply_eq_diagonal]
    exact diagonal_eq_diagonal_iff
  refine ⟨fun h a b c hc ↦ ?_, fun h ↦ .of_tensor _ fun X Y ↦ ?_⟩
  · have ht := h.tensor (simple P.toPreFSymbols a) (simple P.toPreFSymbols b)
    rw [Functor.LaxMonoidal.id_μ] at ht
    have ht' := (Category.id_comp _).symm.trans (ht.trans (Category.comp_id _))
    exact (key _ _ c).1 (congrFun ht' c) ⟨a, b, default, default, ⟨0, Nat.pos_of_ne_zero hc⟩⟩
  · rw [Functor.LaxMonoidal.id_μ]
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact funext fun c ↦ (key X Y c).2 fun ⟨a, b, _, _, i⟩ ↦ h a b c (Fin.pos i).ne'

/-- A natural automorphism of the identity functor that is monoidal, as a monoidal automorphism. -/
private def autOfIsMonoidal (α : Aut (𝟭 (Model P.toPreFSymbols)))
    (h : NatTrans.IsMonoidal α.asIso.hom) :
    Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols))) :=
  -- The instance argument of `isoMk` is stated for `(LaxMonoidalFunctor.of (𝟭 _)).toFunctor`,
  -- whose lax monoidal structure is that of `𝟭 _` only up to unfolding, so it is given explicitly.
  .of (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ α.asIso (by exact h))

private theorem forgetAut_autOfIsMonoidal (α : Aut (𝟭 (Model P.toPreFSymbols)))
    (h : NatTrans.IsMonoidal α.asIso.hom) :
    LaxMonoidalFunctor.forgetAut _ (autOfIsMonoidal α h) = α :=
  Aut.ext (Iso.ext (LaxMonoidalFunctor.forgetAut_apply_asIso_hom _ _))

/-- **The monoidal automorphisms of the identity functor of the model of F-symbols** are the
families `η : ι → Rˣ` with `η c = η a * η b` whenever `N_{ab}^c ≠ 0`. An automorphism corresponds to
its scalars on the simple objects. -/
def monoidalAutEquiv :
    Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols))) ≃* N.characterGroup R where
  toFun u := ⟨naturalAutEquiv _ (LaxMonoidalFunctor.forgetAut _ u),
    (isMonoidal_iff _).1 inferInstance⟩
  invFun η := autOfIsMonoidal ((naturalAutEquiv _).symm η.val)
    ((isMonoidal_iff _).2 (by rw [MulEquiv.apply_symm_apply]; exact η.property))
  left_inv u := LaxMonoidalFunctor.forgetAut_injective _ <|
    (forgetAut_autOfIsMonoidal _ _).trans ((naturalAutEquiv _).symm_apply_apply _)
  right_inv η := Subtype.ext <|
    (congrArg _ (forgetAut_autOfIsMonoidal _ _)).trans ((naturalAutEquiv _).apply_symm_apply η.val)
  map_mul' u v := Subtype.ext (by simp only [map_mul, Subgroup.coe_mul])

/-- The family of a monoidal automorphism of the identity functor is given by its scalars. -/
@[simp]
theorem monoidalAutEquiv_apply_val
    (u : Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols)))) (a : ι) :
    ((monoidalAutEquiv u).val a : R) =
      naturalScalar (LaxMonoidalFunctor.forgetAut _ u).asIso.hom a :=
  naturalAutEquiv_apply_val _ a

/-- The monoidal automorphism given by a family `η` has the scalars `η`. -/
@[simp]
theorem naturalScalar_monoidalAutEquiv_symm (η : N.characterGroup R) (a : ι) :
    naturalScalar (LaxMonoidalFunctor.forgetAut _
      ((monoidalAutEquiv (P := P)).symm η)).asIso.hom a = η.val a := by
  rw [← monoidalAutEquiv_apply_val, MulEquiv.apply_symm_apply]

end TauCeti.FSymbols.Model

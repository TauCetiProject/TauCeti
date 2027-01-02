/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Grading.Universal
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Linear.Automorphism
import TauCeti.CategoryTheory.Preadditive.Schur

/-!
# Characters of the universal grading group from monoidal automorphisms

Let `C` be a `k`-linear monoidal category over a field `k`, with `k`-bilinear tensor product, in
which every endomorphism of a simple object is a scalar. This holds for example if `C` has kernels,
`k` is algebraically closed and the endomorphism spaces of simple objects are finite-dimensional
(`TauCeti.bijective_algebraMap_end_of_simple`). A monoidal natural automorphism of the identity
then acts on every simple object by a nonzero scalar. Naturality and monoidality imply that these
scalars multiply along tensor constituents, so they extend to a character of the universal grading
group. In a finite semisimple category the character determines the automorphism, since natural
transformations out of an additive functor are determined on simple objects.

`TauCeti.monoidalAutCharacter` is this group homomorphism, and
`TauCeti.monoidalAutCharacter_injective` proves its injectivity. The computation rule
`TauCeti.monoidalAutCharacter_degree_smul_id` describes its value on the degree of any simple
object, without referring to the chosen representatives of simple classes. Surjectivity
holds too, and is proved in `TauCeti/CategoryTheory/Monoidal/Grading/Classification.lean`.

Apart from the condition on endomorphisms of simple objects, no kernels, rigidity, simplicity of the
tensor unit, finiteness of the set of simple classes, or characteristic assumption is needed.

## References

* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*,
  Selecta Math. **16** (2010), §2.3
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.14
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {k : Type*} [Field k]

section Character

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [Linear k C]
  (hS : ∀ (X : C) [Simple X], Function.Surjective (algebraMap k (End X)))

/-- The scalar by which a monoidal automorphism of the identity acts on a simple object `X`: the
component of the automorphism at `X`, as a unit of `k`. -/
private def simpleAutScalar (X : C) [Simple X] : Aut (LaxMonoidalFunctor.of (𝟭 C)) →* kˣ :=
  (Aut.unitsEquivAut (End.bijective_algebraMap_of_simple (hS X))).symm.toMonoidHom.comp
    ((((evaluation C C).obj X).mapAut (𝟭 C)).comp (LaxMonoidalFunctor.forgetAut (𝟭 C)))

private theorem simpleAutScalar_smul_id (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X : C) [Simple X] :
    (simpleAutScalar hS X a : k) • 𝟙 X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app X :=
  -- The evaluation functor at `X` sends a natural automorphism to its component at `X`.
  Aut.unitsEquivAut_symm_apply_smul_id (End.bijective_algebraMap_of_simple (hS X))
    (((evaluation C C).obj X).mapAut (𝟭 C) (LaxMonoidalFunctor.forgetAut (𝟭 C) a))

private theorem simpleAutScalar_eq_of_iso (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y) :
    simpleAutScalar hS X a = simpleAutScalar hS Y a := by
  apply Units.ext
  apply smul_left_injective k (CategoryTheory.id_ne_zero X)
  have h := (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.naturality e.hom
  simp only [Functor.id_map] at h
  rw [← simpleAutScalar_smul_id hS a X,
    ← simpleAutScalar_smul_id hS a Y] at h
  apply (cancel_mono e.hom).1
  simpa using h.symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

private theorem simpleAutScalar_tensor (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (S T U : SimpleClasses C) (f : U.repr ⟶ S.repr ⊗ T.repr) (hf : f ≠ 0) :
    simpleAutScalar hS U.repr a =
      simpleAutScalar hS S.repr a *
        simpleAutScalar hS T.repr a := by
  apply Units.ext
  apply smul_left_injective k hf
  let α := (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom
  have ht := NatTrans.IsMonoidal.tensor (τ := α) S.repr T.repr
  simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id] at ht
  have h := α.naturality f
  simp only [Functor.id_map] at h
  rw [ht, ← simpleAutScalar_smul_id hS a S.repr,
    ← simpleAutScalar_smul_id hS a T.repr,
    ← simpleAutScalar_smul_id hS a U.repr] at h
  simpa [tensorHom_def, smul_smul, mul_comm] using h.symm

/-- If every endomorphism of a simple object is a scalar, a monoidal natural automorphism of the
identity gives a character of the universal grading group: on the degree of a simple object it is
the scalar by which the automorphism acts. -/
def monoidalAutCharacter : Aut (LaxMonoidalFunctor.of (𝟭 C)) →*
    (universalGradingGroup C →* kˣ) where
  toFun a := universalGradingGroup.lift (fun S ↦ simpleAutScalar hS S.repr a)
    (simpleAutScalar_tensor hS a)
  map_one' := universalGradingGroup.hom_ext fun S ↦ by simp
  map_mul' a b := universalGradingGroup.hom_ext fun S ↦ by simp

/-- The character on the universal degree of a simple object recovers the component of the
monoidal automorphism at that object. -/
@[simp]
theorem monoidalAutCharacter_degree_smul_id (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X : C) [Simple X] :
    (monoidalAutCharacter hS a
        (universalGradingGroup.degree (SimpleClasses.classOf X)) : k) • 𝟙 X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app X := by
  have h := simpleAutScalar_eq_of_iso hS a (SimpleClasses.classOfReprIso X)
  simp only [monoidalAutCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
    universalGradingGroup.lift_degree, h, simpleAutScalar_smul_id]

/-- The value of the character on the degree of a simple object `X` is `c` exactly when the
automorphism acts on `X` as multiplication by `c`. -/
theorem monoidalAutCharacter_degree_eq_iff (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X : C) [Simple X] (c : kˣ) :
    monoidalAutCharacter hS a (universalGradingGroup.degree (SimpleClasses.classOf X)) = c ↔
      (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app X = (c : k) • 𝟙 X := by
  rw [← monoidalAutCharacter_degree_smul_id hS a X, Units.ext_iff]
  exact ((smul_left_injective k (CategoryTheory.id_ne_zero X)).eq_iff).symm

end Character

section Semisimple

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C]
  (hS : ∀ (X : C) [Simple X], Function.Surjective (algebraMap k (End X)))

/-- In a finite semisimple category in which every endomorphism of a simple object is a scalar, the
character of the universal grading group determines a monoidal natural automorphism of the
identity. -/
theorem monoidalAutCharacter_injective :
    Function.Injective (monoidalAutCharacter hS) := by
  intro a b hab
  apply LaxMonoidalFunctor.forgetAut_injective (𝟭 C)
  apply Aut.ext
  apply Iso.ext
  apply natTrans_ext_of_simple
  intro X _
  rw [← monoidalAutCharacter_degree_smul_id hS a X,
    ← monoidalAutCharacter_degree_smul_id hS b X, hab]

end Semisimple

end TauCeti

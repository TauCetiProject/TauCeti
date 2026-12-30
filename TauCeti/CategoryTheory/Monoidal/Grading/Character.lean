/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Grading.Universal
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Characters of the universal grading group from monoidal automorphisms

Let `C` be a `k`-linear monoidal category over a field `k`, with `k`-bilinear tensor
product, in which every endomorphism of a simple object is a scalar. This holds for example if `k`
is algebraically closed and the endomorphism spaces of simple objects are finite-dimensional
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

No kernels, rigidity, simplicity of the tensor unit, finiteness of the set of simple classes, or
characteristic assumption is needed.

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

omit [MonoidalCategory C] in
include hS in
private theorem bijective_algebraMap (X : C) [Simple X] :
    Function.Bijective (algebraMap k (End X)) :=
  End.bijective_algebraMap_iff.2 ⟨hS X, Simple.not_isZero X⟩

/-- The scalar by which a monoidal automorphism of the identity acts on a simple object. -/
private def simpleAutScalar (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) [Simple X] : kˣ :=
  (Units.mapEquiv (RingEquiv.ofBijective _ (bijective_algebraMap hS X)).toMulEquiv).symm
    ((Aut.unitsEndEquivAut X).symm
      (Aut.of ((LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.app X)))

private theorem simpleAutScalar_smul_id (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X : C) [Simple X] :
    (simpleAutScalar hS a X : k) • 𝟙 X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app X := by
  have h := congrArg Units.val ((Units.mapEquiv
    (RingEquiv.ofBijective _ (bijective_algebraMap hS X)).toMulEquiv).apply_symm_apply
      ((Aut.unitsEndEquivAut X).symm
        (Aut.of ((LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.app X))))
  rw [← End.algebraMap_asHom]
  exact congrArg End.asHom h

private theorem simpleAutScalar_eq_iff (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X : C) [Simple X] (c : kˣ) : simpleAutScalar hS a X = c ↔
      (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app X = (c : k) • 𝟙 X := by
  rw [← simpleAutScalar_smul_id hS a X, Units.ext_iff]
  exact ((smul_left_injective k (CategoryTheory.id_ne_zero X)).eq_iff).symm

private theorem simpleAutScalar_mul (a b : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X : C) [Simple X] :
    simpleAutScalar hS (a * b) X = simpleAutScalar hS a X * simpleAutScalar hS b X := by
  rw [simpleAutScalar_eq_iff, map_mul, Aut.mul_asIso, Iso.trans_hom, NatTrans.comp_app,
    ← simpleAutScalar_smul_id hS a X, ← simpleAutScalar_smul_id hS b X]
  simp [smul_smul]

private theorem simpleAutScalar_eq_of_iso (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y) :
    simpleAutScalar hS a X = simpleAutScalar hS a Y := by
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
    simpleAutScalar hS a U.repr =
      simpleAutScalar hS a S.repr *
        simpleAutScalar hS a T.repr := by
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
  toFun a := universalGradingGroup.lift (fun S ↦ simpleAutScalar hS a S.repr)
    (simpleAutScalar_tensor hS a)
  map_one' := by
    apply universalGradingGroup.hom_ext
    intro S
    rw [universalGradingGroup.lift_degree, one_apply, simpleAutScalar_eq_iff, map_one]
    simp
  map_mul' a b := by
    apply universalGradingGroup.hom_ext
    intro S
    simpa only [universalGradingGroup.lift_degree, mul_apply] using
      simpleAutScalar_mul hS a b S.repr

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

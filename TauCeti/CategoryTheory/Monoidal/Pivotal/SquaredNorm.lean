/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.CategoryTheory.Monoidal.Rigid.Linear
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Sewing
public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Semisimple.Rigid
import TauCeti.CategoryTheory.Semisimple.EndRing

/-!
# Squared norms of objects, without a pivotal structure

In a right rigid monoidal category a morphism `b : X ⟶ Xᘁᘁ` can be closed up into a loop with the
coevaluation of `X` and the evaluation of `Xᘁ`, giving the scalar

`doubleDualTrace b = η_ X Xᘁ ≫ b ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ : 𝟙_ C ⟶ 𝟙_ C`.

When `b` is the component `φ_X` of a pivotal structure this is the right dimension of `X`, and the
left dimension of `X` is `doubleDualTrace (φ_X⁻¹)ᘁ`. For an arbitrary isomorphism
`a : X ≅ Xᘁᘁ`, Etingof, Nikshych and Ostrik define the *squared norm*

`squaredNorm a = doubleDualTrace a.hom ≫ doubleDualTrace (a.inv)ᘁ`,

which needs no pivotal structure. If the endomorphisms of `X` are the scalars of a commutative
ring `R`, in the sense that `algebraMap R (End X)` is surjective, then any two isomorphisms
`X ≅ Xᘁᘁ` differ by a scalar `r` with inverse `s`, the two factors scale by `r` and `s`, and the
squared norm does not depend on the isomorphism. For an object with more endomorphisms it does
depend on `a`: for `X = k²` in finite-dimensional vector spaces, the canonical isomorphism
`X ≅ Xᘁᘁ` gives `2 · 2 = 4`, and its composite with `diag(1, 2)` gives `3 · 3/2 = 9/2`. For the
component `φ_X` of a pivotal structure the squared norm is `leftDim X ≫ rightDim X`, so for an
object with scalar endomorphisms this product is the same for every pivotal structure.

In a finite semisimple category with simple unit over an algebraically closed field, both
factors of the squared norm of a simple object `X` with finite-dimensional endomorphisms are
invertible: the coevaluation of `X` is a split monomorphism, and Schur's lemma makes every
retraction a scalar multiple of the evaluation `b ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ` of the exact pairing
transported along `b`. So the squared norm of a simple object is invertible.

Since every isomorphism `X ≅ Xᘁᘁ` of a simple object is a nonzero multiple of a given one, and
`doubleDualTrace a.invᘁ` scales inversely to `a`, there is exactly one isomorphism with
`doubleDualTrace a.invᘁ = 𝟙 (𝟙_ C)`: the *normalized* one. Transporting the pairing of `Xᘁ` with
`Xᘁᘁ` along it exhibits `X` as a right dual of `Xᘁ` whose evaluation, closed up with the
coevaluation of `X`, is the squared norm. Normalized evaluations are the weights of the counit of
the left adjunction for induction into the Drinfeld centre.

Summed over the representatives of the simple classes, the squared norms give the global dimension
`normGlobalDim C a = ∑ S, squaredNorm (a S)` with no pivotal structure chosen, only a family of
isomorphisms `a S : S ≅ Sᘁᘁ`; such families exist in a finite semisimple rigid category with
simple unit by `TauCeti.nonempty_iso_rightDual_rightDual`. Over a commutative semiring `R`, if
`algebraMap R (End S.repr)` is surjective for each simple representative, it does not depend on
the family, and it is the global dimension `TauCeti.globalDim C` of every pivotal structure on
`C`. The algebraically closed field case with finite-dimensional endomorphisms of simple objects
is derived from this scalar-endomorphism condition by `TauCeti.normGlobalDim_congr` and
`TauCeti.normGlobalDim_eq_globalDim`.

## Main declarations

* `TauCeti.doubleDualTrace`: the trace of a morphism `X ⟶ Xᘁᘁ`, additive and `R`-linear, and
  cyclic by `TauCeti.doubleDualTrace_comm`;
* `TauCeti.squaredNorm`: the squared norm of `X` with respect to `a : X ≅ Xᘁᘁ`;
* `TauCeti.squaredNorm_congr`: the squared norm of an object whose endomorphisms are scalars
  does not depend on the isomorphism;
* `TauCeti.rightTrace_eq_doubleDualTrace`, `TauCeti.leftTrace_eq_doubleDualTrace` and
  `TauCeti.squaredNorm_pivotalIsoApp`: comparison with the traces and dimensions of a pivotal
  structure;
* `TauCeti.isIso_doubleDualTrace`, `TauCeti.isIso_doubleDualTrace_rightAdjointMate` and
  `TauCeti.squaredNorm_ne_zero`: nonvanishing for simple objects, from Schur's lemma for an
  exact pairing with a member with scalar endomorphisms
  (`TauCeti.comp_evaluation_ne_zero_of_surjective_right` and
  `TauCeti.comp_evaluation_ne_zero_of_surjective_left`);
* `TauCeti.normalizedDoubleDualIso` and `TauCeti.normalizedExactPairing`: for a simple object
  `X`, the isomorphism `a : X ≅ Xᘁᘁ` normalized by `doubleDualTrace a.invᘁ = 𝟙 (𝟙_ C)`, unique by
  `TauCeti.eq_normalizedDoubleDualIso`, and the
  pairing of `Xᘁ` and `X` transported along it (`TauCeti.normalizedExactPairing_evaluation` and
  `TauCeti.normalizedExactPairing_coevaluation`), whose two closed loops are `𝟙 (𝟙_ C)` and the
  squared norm of `X`;
* `TauCeti.squaredNorm_rightDual_comparison` and
  `TauCeti.squaredNorm_normalizedDoubleDualIso_rightDual`: for a simple object with
  finite-dimensional endomorphisms, a comparison and the normalized comparison on its right dual
  have the stated squared-norm identities; the induced inverse mate preserves squared norm
  unconditionally by `CategoryTheory.Iso.squaredNorm_rightAdjointMate_symm`;
* `TauCeti.normalizedDoubleDualIso_rightDual_hom_of_trace` and its inverse version identify the
  normalized comparison on a right dual from the trace scalar of a comparison on the object;
* `TauCeti.normalizedDoubleDualIso_unit`: the normalized comparison on the tensor unit is the
  monoidal unit comparison of the double-right-dual functor;
* `TauCeti.normGlobalDim`: the global dimension as a sum of squared norms, independent of the
  isomorphisms by `TauCeti.normGlobalDim_congr_of_surjective` and equal to the pivotal global
  dimension by `TauCeti.normGlobalDim_eq_globalDim_of_surjective` under the scalar-endomorphism
  condition; `TauCeti.normGlobalDim_congr` and `TauCeti.normGlobalDim_eq_globalDim` derive the
  algebraically closed field case;
* `TauCeti.sum_coevaluation_comp_normalizedExactPairing_evaluation`: the coevaluations followed
  by the normalized evaluations, summed over the simple classes, give `globalDim C`.
* `TauCeti.eq_zero_of_forall_doubleDualTrace_comp_eq_zero` and its left-argument analogue:
  the double-dual trace pairing is nondegenerate on arbitrary objects in a finite semisimple
  rigid preadditive category. Their proof adapts the pivotal analogue
  `TauCeti.exists_rightTrace_comp_ne_zero` from `Pivotal.Nondegenerate`.

## References

* P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. **162** (2005),
  [arXiv:math/0203060](https://arxiv.org/abs/math/0203060), Proposition 2.1 and Definition 2.2
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.21
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C]

/-- The *trace* `η_ X Xᘁ ≫ b ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ` of a morphism `b : X ⟶ Xᘁᘁ` in a right rigid
monoidal category, closed up with the coevaluation of `X` and the evaluation of `Xᘁ`. -/
noncomputable def doubleDualTrace {X : C} (b : X ⟶ (Xᘁ : C)ᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ : C) ≫ b ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

/-- The defining formula of `TauCeti.doubleDualTrace`. -/
theorem doubleDualTrace_def {X : C} (b : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace b = η_ X (Xᘁ : C) ≫ b ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
  (rfl)

/-- **Cyclicity**: for `f : X ⟶ Y` and `b : Y ⟶ Xᘁᘁ`, the trace of `f ≫ b` is the trace of
`b ≫ fᘁᘁ`. -/
theorem doubleDualTrace_comm {X Y : C} (f : X ⟶ Y) (b : Y ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (f ≫ b) = doubleDualTrace (b ≫ (fᘁ)ᘁ) := by
  rw [doubleDualTrace_def, doubleDualTrace_def, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc]
  -- Slide `f` around the loop: at the coevaluation `f ▷ Xᘁ` becomes `Y ◁ fᘁ`, which passes `b`
  -- and reaches the evaluation of `Xᘁ` as `fᘁᘁ ▷ Yᘁ`.
  rw [← coevaluation_comp_rightAdjointMate_assoc, whisker_exchange_assoc,
    ← rightAdjointMate_comp_evaluation]

/-- The trace of the right adjoint mate of `b : Xᘁᘁ ⟶ X` closes `b` up with the coevaluation of
`Xᘁ` and the evaluation of `X`. -/
theorem doubleDualTrace_rightAdjointMate {X : C} (b : (Xᘁ : C)ᘁ ⟶ X) :
    doubleDualTrace (bᘁ) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ b ≫ ε_ X (Xᘁ : C) := by
  rw [doubleDualTrace_def, rightAdjointMate_comp_evaluation]

/-- The trace of zero is zero. -/
@[simp]
theorem doubleDualTrace_zero [HasZeroMorphisms C] (X : C) :
    doubleDualTrace (0 : X ⟶ (Xᘁ : C)ᘁ) = 0 := by
  simp [doubleDualTrace_def]

/-- A unit endomorphism acting from the left factors out of the double-dual trace. -/
theorem doubleDualTrace_scalar_whiskerRight_comp {X : C}
    (a : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom ≫ f) =
      a ≫ doubleDualTrace f := by
  rw [doubleDualTrace_def, doubleDualTrace_def]
  simpa only [comp_whiskerRight, Category.assoc] using
    comp_leftScalar_whiskerRight_assoc a (η_ X Xᘁ)
      (f ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))

/-- A unit endomorphism acting from the right factors out of the inverse double-dual trace. -/
theorem doubleDualTrace_rightAdjointMate_comp_whiskerLeft_scalar {X : C}
    (g : (Xᘁ : C)ᘁ ⟶ X) (a : 𝟙_ C ⟶ 𝟙_ C) :
    doubleDualTrace ((g ≫ (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom)ᘁ) =
      doubleDualTrace (gᘁ) ≫ a := by
  rw [doubleDualTrace_rightAdjointMate, doubleDualTrace_rightAdjointMate,
    whiskerLeft_comp, Category.assoc, whiskerLeft_rightScalar_comp]
  simp only [Category.assoc]

end RightRigid

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Compatible double-dual inverse maps have the same trace on isomorphic objects. -/
theorem doubleDualTrace_rightAdjointMate_eq_of_iso
    {X Y : C} (e : X ≅ Y) (b : (Xᘁ : C)ᘁ ⟶ X) (c : (Yᘁ : C)ᘁ ⟶ Y)
    (h : e.homᘁᘁ ≫ c = b ≫ e.hom) :
    doubleDualTrace (bᘁ) = doubleDualTrace (cᘁ) := by
  have hb : b = e.homᘁᘁ ≫ c ≫ e.inv := by
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hb]
  simp only [comp_rightAdjointMate, Category.assoc]
  rw [doubleDualTrace_comm]
  simp only [← Category.assoc, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id,
    Category.id_comp]

end CategoryTheory.Iso

namespace CategoryTheory.NatTrans

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The endomorphism trace induced by a natural transformation from the identity to the double
right dual. No invertibility, pivotal structure, or monoidal compatibility is assumed. -/
@[expose]
noncomputable def doubleDualTrace (a : 𝟭 C ⟶ doubleRightDualFunctor C)
    {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  TauCeti.doubleDualTrace (f ≫ a.app X)

/-- The defining equation of the trace induced by a natural double-dual comparison. -/
theorem doubleDualTrace_def (a : 𝟭 C ⟶ doubleRightDualFunctor C) {X : C} (f : X ⟶ X) :
    a.doubleDualTrace f = TauCeti.doubleDualTrace (f ≫ a.app X) :=
  rfl

/-- The trace induced by a natural double-dual comparison is cyclic. -/
theorem doubleDualTrace_comm (a : 𝟭 C ⟶ doubleRightDualFunctor C)
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    a.doubleDualTrace (f ≫ g) = a.doubleDualTrace (g ≫ f) := by
  rw [doubleDualTrace_def, doubleDualTrace_def]
  let aX : X ⟶ (Xᘁ : C)ᘁ := a.app X
  let aY : Y ⟶ (Yᘁ : C)ᘁ := a.app Y
  change TauCeti.doubleDualTrace ((f ≫ g) ≫ aX) =
    TauCeti.doubleDualTrace ((g ≫ f) ≫ aY)
  have h := a.naturality f
  rw [Functor.id_map, TauCeti.doubleRightDualFunctor_map] at h
  change f ≫ aY = aX ≫ fᘁᘁ at h
  calc
    _ = TauCeti.doubleDualTrace (f ≫ (g ≫ aX)) := by rw [Category.assoc]
    _ = TauCeti.doubleDualTrace ((g ≫ aX) ≫ fᘁᘁ) :=
      TauCeti.doubleDualTrace_comm f (g ≫ aX)
    _ = TauCeti.doubleDualTrace (g ≫ (aX ≫ fᘁᘁ)) := by rw [Category.assoc]
    _ = TauCeti.doubleDualTrace (g ≫ (f ≫ aY)) := by rw [h]
    _ = _ := by rw [Category.assoc]

/-- The trace induced by a natural double-dual comparison is invariant under conjugation. -/
theorem doubleDualTrace_conj (a : 𝟭 C ⟶ doubleRightDualFunctor C)
    {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    a.doubleDualTrace (e.hom ≫ f ≫ e.inv) = a.doubleDualTrace f := by
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    a.doubleDualTrace_comm e.hom (f ≫ e.inv)

end CategoryTheory.NatTrans

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C]

/-- Taking the right adjoint mate twice preserves the double-dual trace. -/
@[simp]
theorem doubleDualTrace_rightAdjointMate_rightAdjointMate
    {X : C} (b : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (bᘁᘁ) = doubleDualTrace b := by
  simpa using (doubleDualTrace_comm b (𝟙 ((Xᘁ : C)ᘁ))).symm

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The trace is additive. -/
@[simp]
theorem doubleDualTrace_add {X : C} (b c : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (b + c) = doubleDualTrace b + doubleDualTrace c := by
  simp [doubleDualTrace_def]

/-- The trace commutes with finite sums. -/
@[simp]
theorem doubleDualTrace_sum {ι : Type*} {X : C} (s : Finset ι) (b : ι → (X ⟶ (Xᘁ : C)ᘁ)) :
    doubleDualTrace (∑ i ∈ s, b i) = ∑ i ∈ s, doubleDualTrace (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The trace commutes with negation. -/
@[simp]
theorem doubleDualTrace_neg {X : C} (b : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (-b) = -doubleDualTrace b :=
  eq_neg_of_add_eq_zero_left (by rw [← doubleDualTrace_add, neg_add_cancel, doubleDualTrace_zero])

/-- The trace commutes with subtraction. -/
@[simp]
theorem doubleDualTrace_sub {X : C} (b c : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (b - c) = doubleDualTrace b - doubleDualTrace c := by
  rw [sub_eq_add_neg, doubleDualTrace_add, doubleDualTrace_neg, sub_eq_add_neg]

/-- The trace is `R`-linear in an `R`-linear monoidal category. -/
@[simp]
theorem doubleDualTrace_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] {X : C}
    (r : R) (b : X ⟶ (Xᘁ : C)ᘁ) : doubleDualTrace (r • b) = r • doubleDualTrace b := by
  simp [doubleDualTrace_def]

end Linear

/-- The *squared norm* `Tr(a) · Tr((a⁻¹)ᘁ)` of an object `X` with respect to an isomorphism
`a : X ≅ Xᘁᘁ` (Etingof–Nikshych–Ostrik, *On fusion categories*, Definition 2.2). For a pivotal
isomorphism it is `leftDim X ≫ rightDim X` (`TauCeti.squaredNorm_pivotalIsoApp`), and when the
endomorphisms of `X` are scalars it does not depend on `a` (`TauCeti.squaredNorm_congr`). -/
noncomputable def squaredNorm {X : C} (a : X ≅ (Xᘁ : C)ᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  doubleDualTrace a.hom ≫ doubleDualTrace (a.invᘁ)

/-- The defining formula of `TauCeti.squaredNorm`. -/
theorem squaredNorm_def {X : C} (a : X ≅ (Xᘁ : C)ᘁ) :
    squaredNorm a = doubleDualTrace a.hom ≫ doubleDualTrace (a.invᘁ) :=
  (rfl)

/-- **The squared norm does not depend on the isomorphism** `X ≅ Xᘁᘁ` when every endomorphism
of `X` is a scalar of a commutative ring `R`: two such isomorphisms differ by a scalar `r`, their
inverses by its inverse `s`, and the two factors of the squared norm scale by `r` and `s`. -/
theorem squaredNorm_congr (R : Type w) [CommSemiring R] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] {X : C}
    (hX : Function.Surjective (algebraMap R (End X))) (a b : X ≅ (Xᘁ : C)ᘁ) :
    squaredNorm a = squaredNorm b := by
  have hscalar (f : X ⟶ X) : ∃ r : R, f = r • 𝟙 X := by
    obtain ⟨r, hr⟩ := hX (End.of f)
    refine ⟨r, ?_⟩
    simpa [End.algebraMap_asHom] using (congrArg End.asHom hr).symm
  obtain ⟨r, hr⟩ := hscalar (b.hom ≫ a.inv)
  obtain ⟨s, hs⟩ := hscalar (a.hom ≫ b.inv)
  have hb : b.hom = r • a.hom := by
    rw [← Category.comp_id b.hom, ← a.inv_hom_id, ← Category.assoc, hr, Linear.smul_comp,
      Category.id_comp]
  have hb' : b.inv = s • a.inv := by
    rw [← Category.id_comp b.inv, ← a.inv_hom_id, Category.assoc, hs, Linear.comp_smul,
      Category.comp_id]
  -- The scalars `r` and `s` are inverse to each other on `X`, so `(r * s) • a.hom = a.hom`.
  have hrs : (r * s) • a.hom = a.hom := by
    have h : (r • 𝟙 X) ≫ (s • 𝟙 X) = 𝟙 X := by
      rw [← hr, ← hs, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h
    rw [← Category.id_comp a.hom, ← Linear.smul_comp, h]
  -- Pull both scalars out of the squared norm of `b`, then absorb their product into `a.hom`.
  rw [squaredNorm_def, squaredNorm_def, hb, hb']
  simp only [rightAdjointMate_smul, doubleDualTrace_smul, Linear.comp_smul, Linear.smul_comp,
    smul_smul]
  rw [← Linear.smul_comp, ← doubleDualTrace_smul, mul_comm, hrs]

end RightRigid

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

/-- The comparison induced on the right dual has the same squared norm. -/
@[simp] theorem squaredNorm_rightAdjointMate_symm
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (a : X ≅ (Xᘁ : C)ᘁ) : squaredNorm a.symm.rightAdjointMate = squaredNorm a := by
  rw [squaredNorm_def, Iso.rightAdjointMate_hom, Iso.rightAdjointMate_inv,
    doubleDualTrace_rightAdjointMate_rightAdjointMate, squaredNorm_def, scalar_comm]
  simp only [Iso.symm_hom, Iso.symm_inv]

end CategoryTheory.Iso

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit comparison of the double-dual functor has unit trace. -/
@[simp] theorem doubleDualTrace_doubleRightDualFunctor_ε
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    doubleDualTrace (ε (doubleRightDualFunctor C)) = 𝟙 (𝟙_ C) := by
  -- The double-dual functor unit has an opaque functor-object codomain. Unfold
  -- the trace and unit map at their concrete iterated-dual carrier before pairing.
  erw [doubleDualTrace_def, doubleRightDualFunctor_ε]
  -- Move the right mate across evaluation and cancel the chosen right-dual transport.
  erw [comp_whiskerRight, Category.assoc, ExactPairing.rightMate_comp_evaluation,
    ← whisker_exchange_assoc, ExactPairing.rightDualIso_inv_whiskerRight_evaluation,
    ← Category.assoc, ExactPairing.coevaluation_comp_whiskerLeft_rightDualIso_hom]
  -- The remaining coevaluation/evaluation are the canonical unit pairing.
  erw [ExactPairing.unit_coevaluation, ExactPairing.unit_evaluation, Iso.inv_hom_id]

/-- The mate of the inverse unit comparison also has unit trace. -/
@[simp] theorem doubleDualTrace_rightAdjointMate_doubleRightDualFunctor_η
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    doubleDualTrace (@rightAdjointMate C _ _ _ _
      (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _)
      (η (doubleRightDualFunctor C))) = 𝟙 (𝟙_ C) := by
  -- The mate uses the explicitly selected RightRigidCategory dual instances.
  -- Expand its trace and the inverse unit comparison at the concrete carrier.
  erw [doubleDualTrace_rightAdjointMate, doubleRightDualFunctor_η]
  -- Expose the mate next to coevaluation using a uniform left-associated normal form.
  erw [MonoidalCategory.whiskerLeft_comp]
  simp only [← Category.assoc]
  erw [ExactPairing.coevaluation_comp_rightMate]
  -- Restore the right-associated normal form, then cancel the chosen dual transport.
  simp only [Category.assoc]
  erw [← whisker_exchange_assoc, ExactPairing.rightDualIso_inv_whiskerRight_evaluation]
  simp only [← Category.assoc]
  erw [ExactPairing.coevaluation_comp_whiskerLeft_rightDualIso_hom]
  -- Close the remaining canonical unit pairing.
  erw [ExactPairing.unit_coevaluation, ExactPairing.unit_evaluation, Iso.inv_hom_id]

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

/-- The right trace of `f : X ⟶ X` is the trace of `f` followed by the pivotal isomorphism. -/
theorem rightTrace_eq_doubleDualTrace {X : C} (f : X ⟶ X) :
    rightTrace f = doubleDualTrace (f ≫ (pivotalIsoApp X).hom) := by
  rw [rightTrace_eq_pivotalIsoApp, doubleDualTrace_def, comp_whiskerRight, Category.assoc]

/-- The left trace of `f : X ⟶ X` is the trace of the right adjoint mate of the inverse pivotal
isomorphism followed by `f`. -/
theorem leftTrace_eq_doubleDualTrace {X : C} (f : X ⟶ X) :
    leftTrace f = doubleDualTrace (((pivotalIsoApp X).inv ≫ f)ᘁ) := by
  rw [leftTrace_eq_pivotalIsoApp, doubleDualTrace_rightAdjointMate,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The trace of the pivotal isomorphism `φ_X` is the right dimension of `X`. -/
@[simp]
theorem doubleDualTrace_pivotalIsoApp_hom (X : C) :
    doubleDualTrace (pivotalIsoApp X).hom = rightDim X := by
  rw [← rightTrace_id, rightTrace_eq_doubleDualTrace, Category.id_comp]

/-- The trace of the right adjoint mate of `φ_X⁻¹` is the left dimension of `X`. -/
@[simp]
theorem doubleDualTrace_rightAdjointMate_pivotalIsoApp_inv (X : C) :
    doubleDualTrace ((pivotalIsoApp X).invᘁ) = leftDim X := by
  rw [← leftTrace_id, leftTrace_eq_doubleDualTrace, Category.comp_id]

/-- **Comparison with a pivotal structure**: the squared norm of `X` with respect to the pivotal
isomorphism `φ_X` is `leftDim X ≫ rightDim X`. -/
@[simp]
theorem squaredNorm_pivotalIsoApp (X : C) :
    squaredNorm (pivotalIsoApp X) = leftDim X ≫ rightDim X := by
  rw [squaredNorm_def, doubleDualTrace_pivotalIsoApp_hom,
    doubleDualTrace_rightAdjointMate_pivotalIsoApp_inv, scalar_comm]

end Pivotal

section Simple

variable (k : Type*) [Field k] [IsAlgClosed k]
variable [Abelian C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
variable {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]

include k in
/-- In a finite semisimple category with simple unit over an algebraically closed field, the
trace of an isomorphism `b : X ⟶ Xᘁᘁ` out of a simple object with finite-dimensional
endomorphisms is invertible. -/
theorem isIso_doubleDualTrace [RightRigidCategory C] (b : X ⟶ (Xᘁ : C)ᘁ) [IsIso b] :
    IsIso (doubleDualTrace b) := by
  -- `X` is a right dual of `Xᘁ` through `b`, with evaluation `b ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ`.
  let := exactPairingCongrRight (X := (Xᘁ : C)) (asIso b)
  have := isIso_of_hom_simple <| comp_evaluation_ne_zero_of_surjective_right (X := (Xᘁ : C))
    (bijective_algebraMap_end_of_simple k X).2
    (coevaluation_ne_zero (Y := (Xᘁ : C)) (Simple.not_isZero X))
  rwa [exactPairingCongrRight_evaluation, asIso_hom, ← doubleDualTrace_def] at this

include k in
/-- In a finite semisimple category with simple unit over an algebraically closed field, the
trace of the right adjoint mate of an isomorphism `b : Xᘁᘁ ⟶ X` into a simple object with
finite-dimensional endomorphisms is invertible. -/
theorem isIso_doubleDualTrace_rightAdjointMate [RigidCategory C] (b : (Xᘁ : C)ᘁ ⟶ X) [IsIso b] :
    IsIso (doubleDualTrace (bᘁ)) := by
  -- `X` is a right dual of `Xᘁ` through `b⁻¹`, with coevaluation `η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ b`.
  let := exactPairingCongrRight (X := (Xᘁ : C)) (asIso b).symm
  have := isIso_of_hom_simple <| comp_evaluation_ne_zero_of_surjective_left (X := X)
    (Y := (Xᘁ : C)) (bijective_algebraMap_end_of_simple k X).2
    (coevaluation_ne_zero (Y := X) (Simple.not_isZero (Xᘁ : C)))
  rwa [exactPairingCongrRight_coevaluation, Iso.symm_inv, asIso_hom, Category.assoc,
    ← doubleDualTrace_rightAdjointMate] at this

include k in
/-- In a finite semisimple category with simple unit over an algebraically closed field, the
squared norm of a simple object with finite-dimensional endomorphisms is invertible. -/
theorem isIso_squaredNorm [RigidCategory C] (a : X ≅ (Xᘁ : C)ᘁ) : IsIso (squaredNorm a) := by
  have := isIso_doubleDualTrace k a.hom
  have := isIso_doubleDualTrace_rightAdjointMate k a.inv
  rw [squaredNorm_def]
  infer_instance

include k in
/-- In a finite semisimple category with simple unit over an algebraically closed field, the
squared norm of a simple object with finite-dimensional endomorphisms is nonzero. -/
theorem squaredNorm_ne_zero [RigidCategory C] (a : X ≅ (Xᘁ : C)ᘁ) : squaredNorm a ≠ 0 :=
  (isIso_iff_ne_zero _).mp (isIso_squaredNorm k a)

end Simple

section RightDualComparison

variable (R : Type*) [CommSemiring R]
variable [Abelian C] [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
  [RightRigidCategory C] [IsFiniteSemisimpleCategory C]

/-- The scalar in the trace of a double-dual isomorphism is nonzero when the source has scalar
endomorphisms and is nonzero. The tensor unit need not be simple. -/
theorem doubleDualTrace_scalar_ne_zero (X : C)
    (hX : Function.Surjective (algebraMap R (End X))) (hX0 : ¬ IsZero X)
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : R) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    γ ≠ 0 := by
  let := exactPairingCongrRight (X := (Xᘁ : C)) a
  have htrace : doubleDualTrace a.hom ≠ 0 := by
    have h := comp_evaluation_ne_zero_of_surjective_right (X := (Xᘁ : C)) hX
      (coevaluation_ne_zero (Y := (Xᘁ : C)) hX0)
    rwa [exactPairingCongrRight_evaluation, ← doubleDualTrace_def] at h
  intro h
  apply htrace
  rw [hγ, h, zero_smul]

omit [IsFiniteSemisimpleCategory C] in
/-- Every double-dual comparison on a simple right dual has the same squared norm as
any comparison on the original object when its endomorphisms are scalars. -/
theorem squaredNorm_rightDual_comparison (X : C)
    (hX : Function.Surjective (algebraMap R (End X)))
    (a : X ≅ (Xᘁ : C)ᘁ) (b : (Xᘁ : C) ≅ ((Xᘁ : C)ᘁ : C)ᘁ) :
    squaredNorm b = squaredNorm a := by
  calc
    squaredNorm b = squaredNorm a.symm.rightAdjointMate :=
      squaredNorm_congr R (surjective_algebraMap_end_left_iff_right.1 hX) _ _
    _ = squaredNorm a := a.squaredNorm_rightAdjointMate_symm

end RightDualComparison

section Normalized

variable (k : Type*) [Field k] [IsAlgClosed k]
variable [Abelian C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

include k in
private theorem exists_iso_doubleDualTrace_rightAdjointMate_inv_eq_id (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] :
    ∃ a : X ≅ (Xᘁ : C)ᘁ, doubleDualTrace (a.invᘁ) = 𝟙 (𝟙_ C) := by
  obtain ⟨a⟩ := nonempty_iso_rightDual_rightDual X
  have hiso := isIso_doubleDualTrace_rightAdjointMate k a.inv
  obtain ⟨γ, hγ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace (a.invᘁ))
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hγ
    exact (isIso_iff_ne_zero _).mp hiso hγ.symm
  -- Rescale `a` so that the trace of the mate of its inverse becomes one.
  refine ⟨{ hom := γ • a.hom
            inv := γ⁻¹ • a.inv
            hom_inv_id := by simp [smul_smul, hγ0]
            inv_hom_id := by simp [smul_smul, hγ0] }, ?_⟩
  simp [rightAdjointMate_smul, ← hγ, smul_smul, hγ0]

/-- The **normalized isomorphism** `X ≅ Xᘁᘁ` of a simple object `X`: the trace
`doubleDualTrace a.invᘁ` of the right adjoint mate of its inverse is `𝟙 (𝟙_ C)`
(`TauCeti.doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv`). Any isomorphism
`X ≅ Xᘁᘁ` is a scalar multiple of it, and rescaling it changes this trace, so the normalization
pins it down. -/
noncomputable def normalizedDoubleDualIso (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    X ≅ (Xᘁ : C)ᘁ :=
  (exists_iso_doubleDualTrace_rightAdjointMate_inv_eq_id k X).choose

/-- The trace of the right adjoint mate of the inverse of the normalized isomorphism `X ≅ Xᘁᘁ` is
the identity of the unit. -/
@[simp]
theorem doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] :
    doubleDualTrace ((normalizedDoubleDualIso k X).invᘁ) = 𝟙 (𝟙_ C) :=
  (exists_iso_doubleDualTrace_rightAdjointMate_inv_eq_id k X).choose_spec

/-- **Uniqueness of the normalized isomorphism**: an isomorphism `a : X ≅ Xᘁᘁ` of a simple object
with `doubleDualTrace a.invᘁ = 𝟙 (𝟙_ C)` is `TauCeti.normalizedDoubleDualIso k X`. -/
theorem eq_normalizedDoubleDualIso {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (a : X ≅ (Xᘁ : C)ᘁ) (ha : doubleDualTrace (a.invᘁ) = 𝟙 (𝟙_ C)) :
    a = normalizedDoubleDualIso k X := by
  obtain ⟨s, hinv⟩ := exists_eq_smul_inv_of_simple k (normalizedDoubleDualIso k X) a.inv
  rw [hinv, rightAdjointMate_smul, doubleDualTrace_smul,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv] at ha
  rw [smul_left_injective k (id_ne_zero (𝟙_ C)) (ha.trans (one_smul k _).symm), one_smul] at hinv
  exact Iso.ext ((Iso.inv_eq_inv _ _).mp hinv)

/-- The **normalized exact pairing** of `Xᘁ` and a simple object `X`: the pairing of `Xᘁ` with its
right dual `Xᘁᘁ`, transported along `TauCeti.normalizedDoubleDualIso k X`. Closing up its
coevaluation with the evaluation of `X` gives `𝟙 (𝟙_ C)`
(`TauCeti.normalizedExactPairing_coevaluation_comp_evaluation`). -/
@[instance_reducible]
noncomputable def normalizedExactPairing (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    ExactPairing Xᘁ X :=
  exactPairingCongrRight (normalizedDoubleDualIso k X)

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙_ C` of `TauCeti.normalizedExactPairing k X`. -/
@[reassoc]
theorem normalizedExactPairing_evaluation (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    @ExactPairing.evaluation C _ _ Xᘁ X (normalizedExactPairing k X) =
      (normalizedDoubleDualIso k X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
  exactPairingCongrRight_evaluation _

/-- The coevaluation `𝟙_ C ⟶ Xᘁ ⊗ X` of `TauCeti.normalizedExactPairing k X`. -/
@[reassoc]
theorem normalizedExactPairing_coevaluation (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    @ExactPairing.coevaluation C _ _ Xᘁ X (normalizedExactPairing k X) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ (normalizedDoubleDualIso k X).inv :=
  exactPairingCongrRight_coevaluation _

/-- Closing up the coevaluation of `TauCeti.normalizedExactPairing k X` with the evaluation of
`X` gives the identity of the unit. -/
@[simp]
theorem normalizedExactPairing_coevaluation_comp_evaluation (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] :
    @ExactPairing.coevaluation C _ _ Xᘁ X (normalizedExactPairing k X) ≫ ε_ X Xᘁ = 𝟙 (𝟙_ C) := by
  rw [normalizedExactPairing_coevaluation, Category.assoc,
    ← doubleDualTrace_rightAdjointMate,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv]

/-- Closing up the coevaluation of `X` with the evaluation of `TauCeti.normalizedExactPairing k X`
gives the squared norm of `X`. -/
@[simp]
theorem coevaluation_comp_normalizedExactPairing_evaluation (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] :
    η_ X Xᘁ ≫ @ExactPairing.evaluation C _ _ Xᘁ X (normalizedExactPairing k X) =
      squaredNorm (normalizedDoubleDualIso k X) := by
  rw [normalizedExactPairing_evaluation, squaredNorm_def,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv, Category.comp_id,
    doubleDualTrace_def]

/-- Normalized comparisons on a simple object and its right dual have the same squared norm. -/
@[simp] theorem squaredNorm_normalizedDoubleDualIso_rightDual (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] :
    squaredNorm (normalizedDoubleDualIso k (Xᘁ : C)) =
      squaredNorm (normalizedDoubleDualIso k X) :=
  squaredNorm_rightDual_comparison k X (bijective_algebraMap_end_of_simple k X).2 _ _

/-- The forward traces of normalized comparisons agree on a simple object and its right dual. -/
@[simp] theorem doubleDualTrace_normalizedDoubleDualIso_rightDual (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] :
    doubleDualTrace (normalizedDoubleDualIso k (Xᘁ : C)).hom =
      doubleDualTrace (normalizedDoubleDualIso k X).hom := by
  have h := squaredNorm_normalizedDoubleDualIso_rightDual k X
  rw [squaredNorm_def, squaredNorm_def,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv,
    Category.comp_id, Category.comp_id] at h
  exact h

/-- The trace scalar of a comparison rescales its inverse mate to the normalized comparison
on the right dual. -/
theorem normalizedDoubleDualIso_rightDual_hom_of_trace (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    (normalizedDoubleDualIso k (Xᘁ : C)).hom = γ • a.invᘁ := by
  have hγ0 := doubleDualTrace_scalar_ne_zero k X
    (bijective_algebraMap_end_of_simple k X).2 (Simple.not_isZero X) a γ hγ
  let b : (Xᘁ : C) ≅ ((Xᘁ : C)ᘁ : C)ᘁ :=
    { hom := γ • a.invᘁ
      inv := γ⁻¹ • a.homᘁ
      hom_inv_id := by
        simp [← comp_rightAdjointMate, smul_smul, hγ0]
      inv_hom_id := by
        simp [← comp_rightAdjointMate, smul_smul, hγ0] }
  have hb : b = normalizedDoubleDualIso k (Xᘁ : C) := by
    apply eq_normalizedDoubleDualIso k
    -- The local isomorphism has explicitly chosen scalar-rescaled inverse data.
    change doubleDualTrace ((γ⁻¹ • a.homᘁ)ᘁ) = _
    simp [rightAdjointMate_smul, hγ,
      smul_smul, hγ0]
  exact (congrArg Iso.hom hb).symm

/-- The inverse normalized comparison on the right dual has the reciprocal trace scalar. -/
theorem normalizedDoubleDualIso_rightDual_inv_of_trace (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    (normalizedDoubleDualIso k (Xᘁ : C)).inv = γ⁻¹ • a.homᘁ := by
  have hγ0 := doubleDualTrace_scalar_ne_zero k X
    (bijective_algebraMap_end_of_simple k X).2 (Simple.not_isZero X) a γ hγ
  apply (cancel_mono (normalizedDoubleDualIso k (Xᘁ : C)).hom).1
  rw [Iso.inv_hom_id, normalizedDoubleDualIso_rightDual_hom_of_trace k X a γ hγ]
  simp [← comp_rightAdjointMate, smul_smul, hγ0]

/-- At the unit, the normalized comparison is the double-dual unit isomorphism. -/
@[simp] theorem normalizedDoubleDualIso_unit :
    normalizedDoubleDualIso k (𝟙_ C) = Functor.Monoidal.εIso (doubleRightDualFunctor C) := by
  symm
  apply eq_normalizedDoubleDualIso k
  simpa only [Functor.Monoidal.εIso_inv] using
    doubleDualTrace_rightAdjointMate_doubleRightDualFunctor_η (C := C)

/-- On the right dual of the unit, the normalized forward comparison is the mate of the unit
inverse. This also normalizes the leftover factor in fourth-dual unit components. -/
@[simp] theorem normalizedDoubleDualIso_rightDual_unit_hom :
    (normalizedDoubleDualIso k
      (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))).hom =
      @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual _) (Functor.OplaxMonoidal.η (doubleRightDualFunctor C)) := by
  -- Use the same right-rigid chosen dual of the unit as the explicit statement.
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  have h := normalizedDoubleDualIso_rightDual_hom_of_trace k (𝟙_ C)
      (Functor.Monoidal.εIso (doubleRightDualFunctor C)) 1
      (by simp only [Functor.Monoidal.εIso_hom, doubleDualTrace_doubleRightDualFunctor_ε,
        one_smul])
  simp only [Functor.Monoidal.εIso_inv, one_smul] at h
  exact h

/-- On the right dual of the unit, the normalized inverse comparison is the mate of the unit
map. This makes the simple-object and unit routes for fourth-dual simplification agree. -/
@[simp] theorem normalizedDoubleDualIso_rightDual_unit_inv :
    (normalizedDoubleDualIso k
      (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))).inv =
      @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual _) (Functor.LaxMonoidal.ε (doubleRightDualFunctor C)) := by
  -- Use the same right-rigid chosen dual of the unit as the explicit statement.
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  have h := normalizedDoubleDualIso_rightDual_inv_of_trace k (𝟙_ C)
      (Functor.Monoidal.εIso (doubleRightDualFunctor C)) 1
      (by simp only [Functor.Monoidal.εIso_hom, doubleDualTrace_doubleRightDualFunctor_ε,
        one_smul])
  simp only [Functor.Monoidal.εIso_hom, inv_one, one_smul] at h
  exact h

end Normalized

section GlobalDim

variable (C) [Preadditive C] [Fintype (SimpleClasses C)]

/-- The *global dimension* `∑ S, squaredNorm (a S)` of a right rigid preadditive category with
finitely many simple classes, with respect to a family of isomorphisms `a S : S ≅ Sᘁᘁ` for the
chosen representatives `S` of the simple classes (Etingof–Nikshych–Ostrik, *On fusion
categories*, Definition 2.2). Under the hypotheses of `TauCeti.normGlobalDim_congr` it does not
depend on `a`, and it is the global dimension of every pivotal structure
(`TauCeti.normGlobalDim_eq_globalDim`). -/
noncomputable def normGlobalDim [RightRigidCategory C]
    (a : ∀ S : SimpleClasses C, S.repr ≅ ((S.repr)ᘁ : C)ᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  ∑ S : SimpleClasses C, squaredNorm (a S)

/-- The defining formula of `TauCeti.normGlobalDim`. -/
theorem normGlobalDim_def [RightRigidCategory C]
    (a : ∀ S : SimpleClasses C, S.repr ≅ ((S.repr)ᘁ : C)ᘁ) :
    normGlobalDim C a = ∑ S : SimpleClasses C, squaredNorm (a S) :=
  (rfl)

section ScalarRepresentatives

variable (R : Type*) [CommSemiring R] [MonoidalPreadditive C] [Linear R C]
  [MonoidalLinear R C]
  (hscalar : ∀ S : SimpleClasses C, Function.Surjective (algebraMap R (End S.repr)))

include R hscalar in
/-- Explicit scalar endomorphisms suffice to make the intrinsic global dimension independent
of the double-dual comparisons. -/
theorem normGlobalDim_congr_of_surjective [RightRigidCategory C]
    (a b : ∀ S : SimpleClasses C, S.repr ≅ ((S.repr)ᘁ : C)ᘁ) :
    normGlobalDim C a = normGlobalDim C b := by
  rw [normGlobalDim_def, normGlobalDim_def]
  exact Finset.sum_congr rfl fun S _ ↦ squaredNorm_congr R (hscalar S) (a S) (b S)

include R hscalar in
/-- With scalar endomorphisms on the simple representatives, the intrinsic and pivotal
global dimensions agree over a commutative semiring. -/
theorem normGlobalDim_eq_globalDim_of_surjective [RigidCategory C] [PivotalCategory C]
    (a : ∀ S : SimpleClasses C, S.repr ≅ ((S.repr)ᘁ : C)ᘁ) :
    normGlobalDim C a = globalDim C := by
  rw [normGlobalDim_congr_of_surjective C R hscalar a (fun S ↦ pivotalIsoApp S.repr),
    normGlobalDim_def, globalDim_eq_sum_leftDim_comp_rightDim]
  simp only [squaredNorm_pivotalIsoApp]

end ScalarRepresentatives

variable (k : Type*) [Field k] [IsAlgClosed k] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] [HasKernels C] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

include k in
/-- **The global dimension does not depend on the isomorphisms** `S ≅ Sᘁᘁ`, over an algebraically
closed field when the endomorphisms of each simple object are finite-dimensional. -/
theorem normGlobalDim_congr [RightRigidCategory C]
    (a b : ∀ S : SimpleClasses C, S.repr ≅ ((S.repr)ᘁ : C)ᘁ) :
    normGlobalDim C a = normGlobalDim C b :=
  normGlobalDim_congr_of_surjective C k
    (fun S ↦ (bijective_algebraMap_end_of_simple k S.repr).2) a b

include k in
/-- **Comparison with the pivotal global dimension**: for every pivotal structure, the global
dimension `∑ S, squaredNorm (a S)` is `TauCeti.globalDim C`, over an algebraically closed field
when the endomorphisms of each simple object are finite-dimensional. -/
theorem normGlobalDim_eq_globalDim [RigidCategory C] [PivotalCategory C]
    (a : ∀ S : SimpleClasses C, S.repr ≅ ((S.repr)ᘁ : C)ᘁ) :
    normGlobalDim C a = globalDim C := by
  exact normGlobalDim_eq_globalDim_of_surjective C k
    (fun S ↦ (bijective_algebraMap_end_of_simple k S.repr).2) a

end GlobalDim

section TracePairing

variable [Abelian C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]

/-- In a finite semisimple right-rigid category, every nonzero morphism has a partner
whose composite has nonzero double-dual trace. -/
theorem exists_doubleDualTrace_comp_ne_zero {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ b : Y ⟶ (Xᘁ : C)ᘁ, doubleDualTrace (f ≫ b) ≠ 0 := by
  let m : 𝟙_ C ⟶ Y ⊗ Xᘁ := η_ X Xᘁ ≫ f ▷ Xᘁ
  have hm : m ≠ 0 := by
    intro hm
    apply hf
    apply ExactPairing.leftHom_ext (Y := Xᘁ)
    change m = η_ X Xᘁ ≫ (0 : X ⟶ Y) ▷ Xᘁ
    rw [hm]
    simp
  obtain ⟨g, hg⟩ := IsVonNeumannRegularCategory.exists_comp_comp_eq_self m
  have hmg : m ≫ g ≠ 0 := by
    intro h
    apply hm
    rw [← hg, ← Category.assoc, h, zero_comp]
  obtain ⟨b, hb⟩ :=
    TauCeti.ExactPairing.exists_eq_whiskerRight_comp_evaluation (X := (Xᘁ : C)ᘁ) g
  refine ⟨b, ?_⟩
  simpa only [m, hb, doubleDualTrace_def, comp_whiskerRight, Category.assoc] using hmg

/-- The double-dual trace pairing is nondegenerate in its first argument on arbitrary objects
of a finite semisimple right-rigid category. -/
theorem eq_zero_of_forall_doubleDualTrace_comp_eq_zero_left {X Y : C}
    (f : X ⟶ Y) (hf : ∀ b : Y ⟶ (Xᘁ : C)ᘁ, doubleDualTrace (f ≫ b) = 0) : f = 0 := by
  by_contra h
  obtain ⟨b, hb⟩ := exists_doubleDualTrace_comp_ne_zero h
  exact hb (hf b)

/-- The double-dual trace pairing is nondegenerate in its second argument on arbitrary objects
of a finite semisimple right-rigid category. -/
theorem eq_zero_of_forall_doubleDualTrace_comp_eq_zero {X Y : C}
    (b : Y ⟶ (Xᘁ : C)ᘁ) (hb : ∀ f : X ⟶ Y, doubleDualTrace (f ≫ b) = 0) : b = 0 := by
  apply eq_zero_of_forall_doubleDualTrace_comp_eq_zero_left
  intro c
  let d : (Yᘁ : C) ⟶ (Xᘁ : C) :=
    @leftAdjointMate C _ _ _ _ hasLeftDualRightDual hasLeftDualRightDual
      c
  let f : X ⟶ Y :=
    @leftAdjointMate C _ _ _ _ hasLeftDualRightDual hasLeftDualRightDual d
  have hfd : fᘁ = d :=
    @rightAdjointMate_leftAdjointMate C _ _ _ _ hasLeftDualRightDual hasLeftDualRightDual d
  have hdc : dᘁ = c :=
    @rightAdjointMate_leftAdjointMate C _ _ _ _ hasLeftDualRightDual hasLeftDualRightDual c
  have hf : fᘁᘁ = c := by
    rw [hfd, hdc]
  have h := hb f
  rwa [doubleDualTrace_comm, hf] at h

variable [MonoidalPreadditive C]

/-- All double-dual trace pairings determine a morphism into a double right dual. -/
theorem eq_of_forall_doubleDualTrace_comp_eq {X Y : C} (b c : Y ⟶ (Xᘁ : C)ᘁ)
    (h : ∀ f : X ⟶ Y, doubleDualTrace (f ≫ b) = doubleDualTrace (f ≫ c)) : b = c := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_doubleDualTrace_comp_eq_zero
  intro f
  rw [Preadditive.comp_sub, doubleDualTrace_sub, h, sub_self]

/-- All double-dual trace pairings determine a morphism between arbitrary objects. -/
theorem eq_of_forall_doubleDualTrace_comp_eq_left {X Y : C} (f g : X ⟶ Y)
    (h : ∀ b : Y ⟶ (Xᘁ : C)ᘁ, doubleDualTrace (f ≫ b) = doubleDualTrace (g ≫ b)) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_doubleDualTrace_comp_eq_zero_left
  intro b
  rw [Preadditive.sub_comp, doubleDualTrace_sub, h, sub_self]

end TracePairing

end TauCeti

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (k : Type*) [Field k] [IsAlgClosed k] [Abelian C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
  [Fintype (SimpleClasses C)]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- Summed over the simple classes, the coevaluation of each representative followed by its
normalized evaluation is `globalDim C`. -/
theorem sum_coevaluation_comp_normalizedExactPairing_evaluation :
    (∑ S : SimpleClasses C,
      η_ S.repr (S.reprᘁ : C) ≫
        @ExactPairing.evaluation C _ _ (S.reprᘁ : C) S.repr
          (normalizedExactPairing k S.repr)) = globalDim C := by
  simp only [coevaluation_comp_normalizedExactPairing_evaluation]
  rw [← normGlobalDim_def C (fun S : SimpleClasses C ↦ normalizedDoubleDualIso k S.repr)]
  exact normGlobalDim_eq_globalDim C k (fun S ↦ normalizedDoubleDualIso k S.repr)


end TauCeti

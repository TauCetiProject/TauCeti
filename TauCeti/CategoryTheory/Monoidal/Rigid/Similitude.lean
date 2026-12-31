/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Scalar
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Action.Pretransitive

/-!
# Similitudes between exact pairings

A similitude identifies two pairs of dual objects, scaling the evaluation by an automorphism of
the tensor unit. This describes changes of frames in two bundles in perfect duality. The multiplier
is part of the data even when the objects are zero.

For an isomorphism on the first factor of the evaluation and a multiplier, there is exactly one
compatible isomorphism on the second factor. It is the left mate of the inverse, scaled by the
multiplier. We use the explicit pairings of `ExactPairing.leftMate` so the two dualities can be
chosen independently. Strong monoidal functors transport all three components.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X X' Y Y' Z Z' : C}

/-- A pair of isomorphisms scaling the evaluation by a specified invertible scalar.
The first factor in the evaluation is the right member of the exact pairing. -/
structure Similitude (P : ExactPairing X' X) (Q : ExactPairing Y' Y) where
  /-- The isomorphism on the first factor of the evaluation. -/
  fst : X ≅ Y
  /-- The isomorphism on the second factor of the evaluation. -/
  snd : X' ≅ Y'
  /-- The scalar by which the evaluation changes. -/
  multiplier : Aut (𝟙_ C)
  /-- Compatibility with evaluation. -/
  pairing : (fst.hom ⊗ₘ snd.hom) ≫ ε_ Y' Y = ε_ X' X ≫ multiplier.asIso.hom

namespace Similitude

variable {P : ExactPairing X' X} {Q : ExactPairing Y' Y} {R : ExactPairing Z' Z}

/-- The first isomorphism and multiplier determine a similitude. -/
@[ext]
theorem ext {f g : P.Similitude Q} (h : f.fst = g.fst)
    (hc : f.multiplier = g.multiplier) : f = g := by
  have he := f.pairing.trans ((congrArg (fun c : Aut (𝟙_ C) ↦ ε_ X' X ≫ c.asIso.hom)
    hc).trans g.pairing.symm)
  rw [h, tensorHom_def_assoc, tensorHom_def_assoc, cancel_epi] at he
  have hs : f.snd = g.snd := Iso.ext (leftDualHom_ext (Y := Y) he)
  cases f
  cases g
  congr

/-- Complete a first isomorphism to a similitude with a prescribed multiplier. -/
def ofIso (P : ExactPairing X' X) (Q : ExactPairing Y' Y) (e : X ≅ Y) (c : Aut (𝟙_ C)) :
    P.Similitude Q where
  fst := e
  snd := (@Iso.leftAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ e).symm ≪≫
    (scalarRightAut Y' c).asIso
  multiplier := c
  pairing := by
    let : HasLeftDual X := ⟨X'⟩
    let : HasLeftDual Y := ⟨Y'⟩
    rw [Iso.trans_hom, Iso.symm_hom, Iso.leftAdjointMate_inv,
      scalarRightAut_apply_asIso_hom, ← tensorHom_comp_whiskerLeft, Category.assoc]
    rw [End.whiskerLeft_scalarRightHom c.toEnd Y Y',
      End.scalarRightHom_naturality c.toEnd (ε_ Y' Y), scalarRightHom_tensorUnit]
    exact Iso.hom_tensorHom_leftAdjointMate_inv_comp_evaluation_assoc e c.asIso.hom

@[simp]
theorem ofIso_fst (e : X ≅ Y) (c : Aut (𝟙_ C)) : (ofIso P Q e c).fst = e := (rfl)

@[simp]
theorem ofIso_multiplier (e : X ≅ Y) (c : Aut (𝟙_ C)) : (ofIso P Q e c).multiplier = c := (rfl)

/-- The inverse transpose formula for the second isomorphism, including the scalar. -/
theorem snd_hom (f : P.Similitude Q) :
    f.snd.hom = leftMate Q P f.fst.inv ≫ (scalarRightHom Y' f.multiplier.toEnd).asHom := by
  let : HasLeftDual X := ⟨X'⟩
  let : HasLeftDual Y := ⟨Y'⟩
  have h : f = ofIso P Q f.fst f.multiplier := ext rfl rfl
  refine (congrArg (fun g ↦ g.snd.hom) h).trans ?_
  rw [ofIso, Iso.trans_hom, Iso.symm_hom, Iso.leftAdjointMate_inv,
    scalarRightAut_apply_asIso_hom]
  exact congrArg (· ≫ (scalarRightHom Y' f.multiplier.toEnd).asHom)
    (leftAdjointMate_eq_leftMate f.fst.inv)

/-- The second component of a completed similitude is the scaled inverse transpose. -/
@[simp]
theorem ofIso_snd_hom (e : X ≅ Y) (c : Aut (𝟙_ C)) :
    (ofIso P Q e c).snd.hom = leftMate Q P e.inv ≫ (scalarRightHom Y' c.toEnd).asHom := by
  rw [snd_hom, ofIso_fst, ofIso_multiplier]

/-- Composition of similitudes, in diagrammatic order. -/
def trans (f : P.Similitude Q) (g : Q.Similitude R) : P.Similitude R where
  fst := f.fst ≪≫ g.fst
  snd := f.snd ≪≫ g.snd
  multiplier := g.multiplier * f.multiplier
  pairing := by
    rw [Iso.trans_hom, Iso.trans_hom, ← tensorHom_comp_tensorHom, Category.assoc, g.pairing,
      ← Category.assoc, f.pairing, Category.assoc, Aut.mul_asIso, Iso.trans_hom]

@[simp]
theorem trans_fst (f : P.Similitude Q) (g : Q.Similitude R) :
    (f.trans g).fst = f.fst ≪≫ g.fst := (rfl)

@[simp]
theorem trans_snd (f : P.Similitude Q) (g : Q.Similitude R) :
    (f.trans g).snd = f.snd ≪≫ g.snd := (rfl)

@[simp]
theorem trans_multiplier (f : P.Similitude Q) (g : Q.Similitude R) :
    (f.trans g).multiplier = g.multiplier * f.multiplier := (rfl)

variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- Transport a similitude by a strong monoidal functor, using its unit comparison for the
multiplier. -/
def map (f : P.Similitude Q) (F : C ⥤ D) [F.Monoidal] :
    (F.mapExactPairing X' X).Similitude (F.mapExactPairing Y' Y) where
  fst := F.mapIso f.fst
  snd := F.mapIso f.snd
  multiplier := (Functor.Monoidal.εIso F).symm.conjAut (F.mapAut _ f.multiplier)
  pairing := by
    rw [Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapExactPairing_evaluation,
      Functor.mapExactPairing_evaluation, Functor.LaxMonoidal.μ_natural_assoc,
      ← F.map_comp_assoc, f.pairing]
    simp only [F.map_comp, Functor.mapIso_hom, Iso.conjAut_apply, Iso.trans_hom, Iso.symm_hom,
      Iso.symm_inv, Functor.mapAut_apply_asIso,
      Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv, Category.assoc,
      Functor.Monoidal.η_ε_assoc]

variable (f : P.Similitude Q) (F : C ⥤ D) [F.Monoidal]

@[simp]
theorem map_fst : (f.map F).fst = F.mapIso f.fst := (rfl)

@[simp]
theorem map_snd : (f.map F).snd = F.mapIso f.snd := (rfl)

@[simp]
theorem map_multiplier : (f.map F).multiplier =
    (Functor.Monoidal.εIso F).symm.conjAut (F.mapAut _ f.multiplier) := (rfl)

/-- Transport preserves composition, including the product of multipliers. -/
@[simp]
theorem map_trans (g : Q.Similitude R) : (f.trans g).map F = (f.map F).trans (g.map F) := by
  apply ext <;> simp [Functor.mapIso_trans]

section Action

open MulOpposite

/-- Change frames on the right by precomposing with the similitude specified by an
automorphism and a multiplier. -/
instance : SMul (Aut X × Aut (𝟙_ C))ᵐᵒᵖ (P.Similitude Q) where
  smul a f := (ofIso P P a.unop.1.asIso a.unop.2).trans f

variable (a : (Aut X × Aut (𝟙_ C))ᵐᵒᵖ)

@[simp]
theorem smul_fst : (a • f).fst = a.unop.1.asIso ≪≫ f.fst :=
  (trans_fst _ _).trans (by rw [ofIso_fst])

@[simp]
theorem smul_multiplier : (a • f).multiplier = f.multiplier * a.unop.2 :=
  (trans_multiplier _ _).trans (by rw [ofIso_multiplier])

/-- Precomposition is a right action. -/
instance : MulAction (Aut X × Aut (𝟙_ C))ᵐᵒᵖ (P.Similitude Q) where
  one_smul g := by
    apply ext <;> simp
  mul_smul b c g := by
    apply ext <;> simp [mul_assoc]

/-- On the second frame the group acts by the inverse transpose times the multiplier. -/
@[simp]
theorem smul_snd_hom : (a • f).snd.hom =
    leftMate P P a.unop.1.asIso.inv ≫ (scalarRightHom X' a.unop.2.toEnd).asHom ≫ f.snd.hom := by
  have h : (a • f).snd = (ofIso P P a.unop.1.asIso a.unop.2).snd ≪≫ f.snd :=
    trans_snd _ _
  rw [h, Iso.trans_hom, ofIso_snd_hom, Category.assoc]

/-- A choice of similitude identifies all similitudes with the product of the automorphism
group of the first factor and the invertible scalars. -/
def trivialization : (Aut X × Aut (𝟙_ C)) ≃ P.Similitude Q where
  toFun b := op b • f
  invFun g := (Aut.of (g.fst ≪≫ f.fst.symm), f.multiplier⁻¹ * g.multiplier)
  left_inv b := by
    apply Prod.ext
    · apply Aut.ext
      apply Iso.ext
      simp
    · simp
  right_inv g := by
    apply ext
    · apply Iso.ext
      simp
    · simp

@[simp]
theorem trivialization_apply (b : Aut X × Aut (𝟙_ C)) :
    f.trivialization b = op b • f := (rfl)

/-- The trivialization intertwines right multiplication with change of frames. -/
theorem trivialization_mul (b c : Aut X × Aut (𝟙_ C)) :
    f.trivialization (b * c) = op c • f.trivialization b := by
  rw [trivialization_apply, op_mul, mul_smul, trivialization_apply]

@[simp]
theorem trivialization_symm_apply (g : P.Similitude Q) :
    f.trivialization.symm g =
      (Aut.of (g.fst ≪≫ f.fst.symm), f.multiplier⁻¹ * g.multiplier) := (rfl)

/-- The change of frames action is free, including when the first factor is zero. -/
instance : IsCancelSMul (Aut X × Aut (𝟙_ C))ᵐᵒᵖ (P.Similitude Q) where
  right_cancel' _ _ g h := unop_injective (g.trivialization.injective h)

/-- Two similitudes with the same source and target differ by a change of frames. -/
instance : MulAction.IsPretransitive (Aut X × Aut (𝟙_ C))ᵐᵒᵖ (P.Similitude Q) where
  exists_smul_eq g h := ⟨op (g.trivialization.symm h), g.trivialization.apply_symm_apply h⟩

end Action

end Similitude

end CategoryTheory.ExactPairing

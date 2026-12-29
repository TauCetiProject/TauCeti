/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Conj

/-!
# Isomorphisms between two objects form a torsor under automorphisms

For objects `X` and `Y` of a category, the automorphism group `Aut Y` acts on the isomorphisms
`X ≅ Y` by postcomposition. As in the group structure of `Aut Y`, whose multiplication agrees with
function composition, `σ • e` is `e` followed by `σ`, so this is a left action. It is free and
transitive: for isomorphisms `e₁ e₂ : X ≅ Y` the automorphism `e₁.symm ≪≫ e₂` of `Y` is the unique
automorphism carrying `e₁` to `e₂` (`CategoryTheory.Iso.existsUnique_smul_eq`). When `X` and `Y`
are isomorphic, `X ≅ Y` is therefore a torsor under `Aut Y` (`CategoryTheory.Aut.instTorsorIso`).

Symmetrically, `(Aut X)ᵐᵒᵖ` acts on `X ≅ Y` by precomposition, `op σ • e = σ ≪≫ e`; this action
commutes with the action of `Aut Y` and is also simply transitive
(`CategoryTheory.Iso.existsUnique_op_smul_eq`).

Both actions are free (`CategoryTheory.Aut.instIsCancelSMulIso`,
`CategoryTheory.Aut.instIsCancelSMulOpIso`), and they are compatible with the groupoid
operations: `Iso.refl`, `Iso.symm` and `Iso.trans` (`CategoryTheory.Aut.smul_iso_symm`,
`CategoryTheory.Iso.trans_smul`, and their precomposition counterparts).

Conjugation by an isomorphism `e : X ≅ Y`, which identifies `Aut X` with `Aut Y`, is compatible
with these actions: `e.conjAut σ` acts on `e` as `σ` acts on `e` by precomposition
(`CategoryTheory.Iso.conjAut_smul`), and conjugation by a translate of `e` is conjugation by `e`
composed with an inner automorphism (`CategoryTheory.Iso.conjAut_smul_iso`,
`CategoryTheory.Iso.conjAut_op_smul_iso`).

For the geometric fibre functors of a Galois category, these isomorphisms are the paths between
base points, and these are the simply transitive actions of the fundamental groups at the two
endpoints on paths.

## Main definitions

* `CategoryTheory.Aut.instMulActionIso`: the action of `Aut Y` on `X ≅ Y` by postcomposition.
* `CategoryTheory.Aut.instTorsorIso`: if `X ≅ Y` is nonempty, it is a torsor under `Aut Y`.
* `CategoryTheory.Aut.instMulActionOpIso`: the action of `(Aut X)ᵐᵒᵖ` on `X ≅ Y` by
  precomposition.

## Main results

* `CategoryTheory.Iso.existsUnique_smul_eq`: the action of `Aut Y` on `X ≅ Y` is simply
  transitive.
* `CategoryTheory.Iso.existsUnique_op_smul_eq`: the action of `(Aut X)ᵐᵒᵖ` on `X ≅ Y` is simply
  transitive.
* `CategoryTheory.Iso.conjAut_smul`: conjugation by `e` is compatible with the actions on `e`.
* `CategoryTheory.Iso.conjAut_eq_conj`: conjugations by two isomorphisms `X ≅ Y` differ by an inner
  automorphism of `Aut Y`.
* `CategoryTheory.Iso.eq_smul_of_hom_eq_map`: the action of `Aut Y` on `X ≅ Y` is compatible with
  functors, followed by composition on both sides.
-/

public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C}

namespace Aut

/-! ### Postcomposition by `Aut Y` -/

/-- The automorphism group `Aut Y` acts on isomorphisms `X ≅ Y` by postcomposition: `σ • e` is
`e` followed by `σ`. -/
instance instSMulIso : SMul (Aut Y) (X ≅ Y) where
  smul σ e := e ≪≫ σ.asIso

theorem smul_iso_def (σ : Aut Y) (e : X ≅ Y) : σ • e = e ≪≫ σ.asIso :=
  rfl

@[simp]
theorem smul_iso_hom (σ : Aut Y) (e : X ≅ Y) : (σ • e).hom = e.hom ≫ σ.asIso.hom :=
  rfl

@[simp]
theorem smul_iso_inv (σ : Aut Y) (e : X ≅ Y) : (σ • e).inv = σ.asIso.inv ≫ e.inv :=
  rfl

/-- Postcomposition is a left action of `Aut Y` on `X ≅ Y`, because the multiplication of `Aut Y`
agrees with function composition. -/
instance instMulActionIso : MulAction (Aut Y) (X ≅ Y) where
  one_smul e := by ext; simp
  mul_smul σ τ e := by ext; simp

/-- The action of `Aut Y` on `X ≅ Y` by postcomposition is free. -/
instance instIsCancelSMulIso : IsCancelSMul (Aut Y) (X ≅ Y) where
  left_cancel' σ e₁ e₂ h := by
    ext
    exact (cancel_mono σ.asIso.hom).1 (by simpa using congrArg Iso.hom h)
  right_cancel' σ τ e h := by
    ext1
    ext
    exact (cancel_epi e.hom).1 (by simpa using congrArg Iso.hom h)

@[simp]
theorem smul_iso_refl (σ : Aut Y) : σ • Iso.refl Y = σ.asIso := by
  ext; simp

/-- The automorphism `e₁ /ₛ e₂` of `Y` carrying `e₂` to `e₁`, namely `e₂.symm ≪≫ e₁`. -/
instance instSDivIso : SDiv (Aut Y) (X ≅ Y) where
  sdiv e₁ e₂ := .of (e₂.symm ≪≫ e₁)

end Aut

namespace Iso

@[simp]
theorem trans_smul {Z : C} (e : X ≅ Y) (σ : Aut Z) (f : Y ≅ Z) :
    e ≪≫ (σ • f) = σ • (e ≪≫ f) := by
  ext; simp

theorem sdiv_def (e₁ e₂ : X ≅ Y) : (e₁ /ₛ e₂ : Aut Y) = .of (e₂.symm ≪≫ e₁) :=
  rfl

@[simp]
theorem sdiv_asIso (e₁ e₂ : X ≅ Y) : (e₁ /ₛ e₂ : Aut Y).asIso = e₂.symm ≪≫ e₁ :=
  rfl

@[simp]
theorem sdiv_smul (e₁ e₂ : X ≅ Y) : (e₁ /ₛ e₂ : Aut Y) • e₂ = e₁ := by
  ext; simp

end Iso

namespace Aut

@[simp]
theorem smul_sdiv_iso (σ : Aut Y) (e : X ≅ Y) : (σ • e) /ₛ e = σ := by
  ext1; ext; simp

/-- **When `X` and `Y` are isomorphic, `X ≅ Y` is a torsor under `Aut Y`**, acting by
postcomposition. -/
instance instTorsorIso [Nonempty (X ≅ Y)] : Torsor (Aut Y) (X ≅ Y) where
  toMulAction := instMulActionIso
  toSDiv := instSDivIso
  sdiv_smul' := Iso.sdiv_smul
  smul_sdiv' := smul_sdiv_iso

instance instIsPretransitiveIso : MulAction.IsPretransitive (Aut Y) (X ≅ Y) :=
  ⟨fun e₁ e₂ ↦ ⟨e₂ /ₛ e₁, e₂.sdiv_smul e₁⟩⟩

/-! ### Precomposition by `Aut X` -/

/-- The opposite of the automorphism group `Aut X` acts on isomorphisms `X ≅ Y` by
precomposition: `op σ • e` is `σ` followed by `e`. -/
instance instSMulOpIso : SMul (Aut X)ᵐᵒᵖ (X ≅ Y) where
  smul σ e := σ.unop.asIso ≪≫ e

theorem op_smul_iso_def (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : σ • e = σ.unop.asIso ≪≫ e :=
  rfl

@[simp]
theorem op_smul_iso_hom (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : (σ • e).hom = σ.unop.asIso.hom ≫ e.hom :=
  rfl

@[simp]
theorem op_smul_iso_inv (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : (σ • e).inv = e.inv ≫ σ.unop.asIso.inv :=
  rfl

/-- Precomposition is a left action of `(Aut X)ᵐᵒᵖ` on `X ≅ Y`. -/
instance instMulActionOpIso : MulAction (Aut X)ᵐᵒᵖ (X ≅ Y) where
  one_smul e := by ext; simp
  mul_smul σ τ e := by ext; simp

/-- The action of `(Aut X)ᵐᵒᵖ` on `X ≅ Y` by precomposition is free. -/
instance instIsCancelSMulOpIso : IsCancelSMul (Aut X)ᵐᵒᵖ (X ≅ Y) where
  left_cancel' σ e₁ e₂ h := by
    ext
    exact (cancel_epi σ.unop.asIso.hom).1 (by simpa using congrArg Iso.hom h)
  right_cancel' σ τ e h := by
    apply MulOpposite.unop_injective
    ext1
    ext
    exact (cancel_mono e.hom).1 (by simpa using congrArg Iso.hom h)

@[simp]
theorem op_smul_iso_refl (σ : (Aut X)ᵐᵒᵖ) : σ • Iso.refl X = σ.unop.asIso := by
  ext; simp

@[simp]
theorem op_smul_iso_trans {Z : C} (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) (f : Y ≅ Z) :
    (σ • e) ≪≫ f = σ • (e ≪≫ f) := by
  ext; simp

/-- Taking inverses exchanges postcomposition by `σ` with precomposition by `σ⁻¹`. -/
@[simp]
theorem smul_iso_symm (σ : Aut Y) (e : X ≅ Y) :
    (σ • e).symm = MulOpposite.op σ⁻¹ • e.symm := by
  ext; simp

/-- Taking inverses exchanges precomposition by `σ` with postcomposition by `σ⁻¹`. -/
@[simp]
theorem op_smul_iso_symm (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : (σ • e).symm = σ.unop⁻¹ • e.symm := by
  ext; simp

/-- Postcomposing `e` with an automorphism of `Y` is precomposing `f` with it. -/
theorem smul_iso_trans {Z : C} (σ : Aut Y) (e : X ≅ Y) (f : Y ≅ Z) :
    (σ • e) ≪≫ f = e ≪≫ (MulOpposite.op σ • f) := by
  ext; simp

instance instSMulCommClassIso : SMulCommClass (Aut Y) (Aut X)ᵐᵒᵖ (X ≅ Y) where
  smul_comm σ τ e := by ext; simp

instance instSMulCommClassOpIso : SMulCommClass (Aut X)ᵐᵒᵖ (Aut Y) (X ≅ Y) :=
  .symm _ _ _

instance instIsPretransitiveOpIso : MulAction.IsPretransitive (Aut X)ᵐᵒᵖ (X ≅ Y) :=
  ⟨fun e₁ e₂ ↦ ⟨.op (.of (e₂ ≪≫ e₁.symm)), by ext; simp⟩⟩

end Aut

namespace Iso

/-- **The action of `Aut Y` on `X ≅ Y` is simply transitive**: any two isomorphisms `X ≅ Y` differ
by a unique automorphism of `Y`. -/
theorem existsUnique_smul_eq (e₁ e₂ : X ≅ Y) : ∃! σ : Aut Y, σ • e₁ = e₂ := by
  refine ⟨e₂ /ₛ e₁, e₂.sdiv_smul e₁, fun σ h ↦ ?_⟩
  rw [← h, Aut.smul_sdiv_iso]

/-- **The action of `(Aut X)ᵐᵒᵖ` on `X ≅ Y` is simply transitive**: any two isomorphisms `X ≅ Y`
differ by a unique automorphism of `X`. -/
theorem existsUnique_op_smul_eq (e₁ e₂ : X ≅ Y) :
    ∃! σ : Aut X, MulOpposite.op σ • e₁ = e₂ := by
  refine ⟨.of (e₂ ≪≫ e₁.symm), by ext; simp, fun σ h ↦ ?_⟩
  ext1
  ext
  simp [← h]

/-- Conjugation by `e : X ≅ Y` is compatible with the actions on `e`: the automorphism
`e.conjAut σ` of `Y` acts on `e` by postcomposition as the automorphism `σ` of `X` acts on `e` by
precomposition. -/
theorem conjAut_smul (e : X ≅ Y) (σ : Aut X) : e.conjAut σ • e = MulOpposite.op σ • e := by
  ext
  simp [Iso.conjAut_apply]

/-- Conjugation by `σ • e` is conjugation by `e` followed by conjugation by `σ` in `Aut Y`. -/
theorem conjAut_smul_iso (σ : Aut Y) (e : X ≅ Y) (τ : Aut X) :
    (σ • e).conjAut τ = σ * e.conjAut τ * σ⁻¹ := by
  ext1
  ext
  simp [Iso.conjAut_apply]

/-- Conjugations by two isomorphisms `e₁` and `e₂` from `X` to `Y` differ by conjugation by the
automorphism `e₂ /ₛ e₁` of `Y`. -/
theorem conjAut_eq_conj (e₁ e₂ : X ≅ Y) (τ : Aut X) :
    e₂.conjAut τ = (e₂ /ₛ e₁) * e₁.conjAut τ * (e₂ /ₛ e₁)⁻¹ := by
  rw [← conjAut_smul_iso, sdiv_smul]

/-- Conjugation by `op σ • e` is conjugation by `σ` in `Aut X` followed by conjugation by `e`. -/
theorem conjAut_op_smul_iso (σ : Aut X) (e : X ≅ Y) (τ : Aut X) :
    (MulOpposite.op σ • e).conjAut τ = e.conjAut (σ * τ * σ⁻¹) := by
  ext1
  ext
  simp [Iso.conjAut_apply]

/-- **Functors and translates.** Let `ψ` and `ψ'` be the images under a functor `F` of `φ : X ≅ Y`
and of its translate `σ • φ`, both composed with `κ` on the left and `c` on the right. Then `ψ'` is
the translate of `ψ` by the conjugate `τ` along `c` of the image of `σ`. -/
theorem eq_smul_of_hom_eq_map {D : Type*} [Category* D] (F : C ⥤ D) {φ : X ≅ Y} {σ : Aut Y}
    {Z W : D} {κ : Z ⟶ F.obj X} {c : F.obj Y ≅ W} {ψ ψ' : Z ≅ W} {τ : Aut W}
    (hψ : ψ.hom = κ ≫ F.map φ.hom ≫ c.hom) (hψ' : ψ'.hom = κ ≫ F.map (σ • φ).hom ≫ c.hom)
    (hτ : τ.asIso = c.symm ≪≫ F.mapIso σ.asIso ≪≫ c) : ψ' = τ • ψ := by
  ext
  simp [hψ, hψ', hτ]

end Iso

end CategoryTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Over
import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# Extension equivalences parametrized by cocycles

Fixing one equivalence identifies all equivalences of the two extensions with
multiplicative 1-cocycles. With the identity as reference this gives the
automorphism description, with composition corresponding to pointwise product.
-/

public section

open groupCohomology

namespace GroupExtension.InducesAction

variable {Γ B E E' : Type*} [Group Γ] [CommGroup B] [Group E] [Group E']
  [MulDistribMulAction Γ B] {S : GroupExtension B E Γ} {T : GroupExtension B E' Γ}

/-- The cocycle comparing two fixed equivalences is unique. -/
private theorem existsUnique_twist (hT : T.InducesAction) (f g : S.Equiv T) :
    ∃! u : {u : Γ → B // IsMulCocycle₁ u},
      ∀ e, g e = T.inl (u.val (S.rightHom e)) * f e := by
  exact hT.exists_unique_cocycle_of_comp_inl_eq f.toMulEquiv.toMonoidHom
    g.toMulEquiv.toMonoidHom (S := S)
    (MonoidHom.ext fun b ↦ (f.map_inl b).trans (g.map_inl b).symm)
    (MonoidHom.ext f.rightHom_map) (MonoidHom.ext g.rightHom_map)

/-- Twisting preserves the two maps in the extension diagram. -/
private theorem exists_twist (hT : T.InducesAction) (f : S.Equiv T)
    (u : {u : Γ → B // IsMulCocycle₁ u}) :
    ∃ g : S.Equiv T, ∀ e, g e = T.inl (u.val (S.rightHom e)) * f e := by
  obtain ⟨φ, hi, hr, hφ⟩ := hT.exists_hom_of_isMulCocycle₁ f.toMulEquiv.toMonoidHom
    (S := S) (MonoidHom.ext f.rightHom_map) u.property
  exact ⟨Equiv.ofMonoidHom φ (hi.trans (MonoidHom.ext f.map_inl)) hr, hφ⟩

/-- Relative to a fixed equivalence, all equivalences are parametrized by cocycles.
For automorphisms take the reference equivalence to be `GroupExtension.Equiv.refl S`. -/
noncomputable def equivCocycles (hT : T.InducesAction) (f : S.Equiv T) :
    S.Equiv T ≃ {u : Γ → B // IsMulCocycle₁ u} where
  toFun g := (hT.existsUnique_twist f g).exists.choose
  invFun u := (hT.exists_twist f u).choose
  left_inv g := by
    apply DFunLike.ext
    intro e
    exact ((hT.exists_twist f _).choose_spec e).trans
      ((hT.existsUnique_twist f g).exists.choose_spec e).symm
  right_inv u := by
    exact (hT.existsUnique_twist f _).unique (hT.existsUnique_twist f _).exists.choose_spec
      (hT.exists_twist f u).choose_spec

/-- Evaluate the equivalence obtained by twisting the reference map by a cocycle. -/
@[simp]
theorem equivCocycles_symm_apply (hT : T.InducesAction) (f : S.Equiv T)
    (u : {u : Γ → B // IsMulCocycle₁ u}) (e : E) :
    (hT.equivCocycles f).symm u e = T.inl (u.val (S.rightHom e)) * f e :=
  (hT.exists_twist f u).choose_spec e

/-- The cocycle on a quotient element is determined by the two values on any lift. -/
@[simp]
theorem inl_equivCocycles_apply (hT : T.InducesAction) (f g : S.Equiv T) (e : E) :
    T.inl ((hT.equivCocycles f g).val (S.rightHom e)) = g e / f e := by
  rw [eq_div_iff_mul_eq']
  exact ((hT.existsUnique_twist f g).exists.choose_spec e).symm

/-- The cocycle of the reference equivalence itself is trivial. -/
@[simp]
theorem equivCocycles_self_apply (hT : T.InducesAction) (f : S.Equiv T) (γ : Γ) :
    (hT.equivCocycles f f).val γ = 1 := by
  obtain ⟨e, rfl⟩ := S.rightHom_surjective γ
  apply T.inl_injective
  rw [inl_equivCocycles_apply, div_self', map_one]

/-- Composing equivalences and their reference maps multiplies the cocycles pointwise. -/
theorem equivCocycles_trans_apply {E'' : Type*} [Group E''] {U : GroupExtension B E'' Γ}
    (hU : U.InducesAction) (hT : T.InducesAction) (f₀ f : S.Equiv T) (g₀ g : T.Equiv U) (γ : Γ) :
    (hU.equivCocycles (f₀.trans g₀) (f.trans g)).val γ =
      (hT.equivCocycles f₀ f).val γ * (hU.equivCocycles g₀ g).val γ := by
  obtain ⟨e, rfl⟩ := S.rightHom_surjective γ
  apply U.inl_injective
  have hf := g.map_inl ((hT.equivCocycles f₀ f).val (S.rightHom e))
  rw [inl_equivCocycles_apply, map_div] at hf
  have hg := hU.inl_equivCocycles_apply g₀ g (f₀ e)
  rw [f₀.rightHom_map] at hg
  rw [map_mul, inl_equivCocycles_apply, ← hf, hg, div_mul_div_cancel]
  rw [Equiv.trans_apply, Equiv.trans_apply]

/-- Composition of extension automorphisms relative to the identity reference. -/
theorem equivCocycles_refl_trans_apply (hS : S.InducesAction) (f g : S.Equiv S) (γ : Γ) :
    (hS.equivCocycles (Equiv.refl S) (f.trans g)).val γ =
      (hS.equivCocycles (Equiv.refl S) f).val γ *
      (hS.equivCocycles (Equiv.refl S) g).val γ :=
  hS.equivCocycles_trans_apply hS (Equiv.refl S) f (Equiv.refl S) g γ

end GroupExtension.InducesAction

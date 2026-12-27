/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Period.Basic

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Every sympathetic Vector Space embeds into a module over `B_dR⁺`

A sympathetic Vector Space has nonpositive curvature
(`TauCeti.SympatheticVectorSpace.hasNonpositiveCurvature`) if it embeds into the period Vector Space
of a finitely generated module over `B_dR⁺(C)`. This example shows that an embedding into some
Vector Space with an action of `B_dR⁺` is a much weaker property, and in fact no condition at all:
every Vector Space `W` embeds into `Λ ↦ B_dR⁺(Λ) ⊗ W(Λ)`, the tensor product being taken over `ℚ_p`,
and this Vector Space carries a natural structure of module over `B_dR⁺`.
-/

public section

universe u v

open CategoryTheory TauCeti.Huber
open scoped TensorProduct

namespace TauCeti.SympatheticVectorSpace

open SympatheticAlgebra

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [NormedAlgebra ℚ_[p] C]

/-- **Every sympathetic Vector Space embeds into a module over `B_dR⁺`**: for every `W` there are a
monomorphism `W ⟶ W'` and structures of `B_dR⁺(Λ)`-module on the spaces `W'(Λ)` which extend the
`ℚ_p`-linear structures and are compatible with the maps `W'(Λ) → W'(Λ')`. -/
theorem exists_mono_bDeRhamPlus_module (W : SympatheticVectorSpace.{u, v} p C) :
    ∃ (W' : SympatheticVectorSpace.{u, v} p C)
      (_ : ∀ Λ : SympatheticAlgebra.{u, v} p C,
        Module (BDeRhamPlus (powerBoundedSubring Λ) p) (W'.obj Λ)) (i : W ⟶ W'),
      Mono i ∧
        (∀ Λ : SympatheticAlgebra.{u, v} p C,
          IsScalarTower ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p) (W'.obj Λ)) ∧
        ∀ ⦃Λ Λ' : SympatheticAlgebra.{u, v} p C⦄ (f : Λ ⟶ Λ')
          (b : BDeRhamPlus (powerBoundedSubring Λ) p) (x : W'.obj Λ),
          (W'.map f).hom (b • x) = bDeRhamPlusMap p (powerBoundedMap f) b • (W'.map f).hom x := by
  let W' : SympatheticVectorSpace.{u, v} p C :=
    { obj Λ := ModuleCat.of ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p ⊗[ℚ_[p]] W.obj Λ)
      map f := ModuleCat.ofHom
        (TensorProduct.map (bDeRhamPlusMapₐ p (powerBoundedMap f)).toLinearMap (W.map f).hom)
      map_id Λ := by simp
      map_comp f g := by
        simp [powerBoundedMap_comp, bDeRhamPlusMapₐ_comp, TensorProduct.map_comp] }
  let i : W ⟶ W' :=
    { app Λ := ModuleCat.ofHom
        (TensorProduct.mk ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p) (W.obj Λ) 1)
      naturality Λ Λ' f := by ext x; simp [W'] }
  have (Λ : SympatheticAlgebra.{u, v} p C) : Mono (i.app Λ) := by
    have : Nontrivial (BDeRhamPlus (powerBoundedSubring Λ) p) :=
      (bDeRhamPlusResidue (powerBoundedSubring Λ) p Λ).domain_nontrivial
    exact (ModuleCat.mono_iff_injective _).mpr
      (Module.FaithfullyFlat.tensorProduct_mk_injective (W.obj Λ))
  refine ⟨W', fun Λ : SympatheticAlgebra.{u, v} p C ↦ inferInstanceAs
      (Module _ (BDeRhamPlus (powerBoundedSubring Λ) p ⊗[ℚ_[p]] W.obj Λ)), i,
    NatTrans.mono_of_mono_app i, fun Λ : SympatheticAlgebra.{u, v} p C ↦ inferInstanceAs
      (IsScalarTower ℚ_[p] _ (BDeRhamPlus (powerBoundedSubring Λ) p ⊗[ℚ_[p]] W.obj Λ)),
    fun Λ Λ' f b x ↦ ?_⟩
  refine TensorProduct.inductionOn x (fun c w ↦ ?_) fun x y hx hy ↦ ?_
  · simp [W', TensorProduct.smul_tmul']
  · rw [smul_add, map_add, map_add, smul_add, hx, hy]

end TauCeti.SympatheticVectorSpace

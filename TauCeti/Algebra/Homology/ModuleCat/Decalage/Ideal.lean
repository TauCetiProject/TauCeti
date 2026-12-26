/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PowerFiltration
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Décalage for an invertible ideal

For an invertible ideal `I`, the autoequivalence of tensoring with `I` has inverse
given by tensoring with its dual. Integer powers give the filtration
`C ⊗ I^n`. Multiplication by the ideal defines the transition, injective on all
levels if the terms of `C` have no `I`-torsion. The resulting diagonal décalage
uses no generator, even in negative degrees.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R] (I : Ideal R) [Module.Invertible R I]

/-- Tensoring with an invertible ideal, with inverse given by the dual ideal. -/
@[expose]
noncomputable def idealTwist : ModuleCat.{u} R ≌ ModuleCat.{u} R :=
  tensorRightEquivalenceOfIso (L := ModuleCat.of R I) (M := ModuleCat.of R (Module.Dual R I))
    ((TensorProduct.comm R I (Module.Dual R I)).trans
      (Module.Invertible.linearEquiv R I)).toModuleIso
    (Module.Invertible.linearEquiv R I).toModuleIso

/-- The natural map from the twist to the identity, induced by `I ↪ R`. -/
@[expose]
noncomputable def idealTwistMul : (idealTwist I).functor ⟶ 𝟭 (ModuleCat.{u} R) :=
  (tensoringRight (ModuleCat.{u} R)).map (ModuleCat.ofHom I.subtype) ≫
    (rightUnitorNatIso _).hom

lemma idealTwistMul_tmul (X : ModuleCat.{u} R) (x : X) (a : I) :
    (idealTwistMul I).app X (x ⊗ₜ[R] a) = (a : R) • x := by
  change ((X ◁ ModuleCat.ofHom I.subtype) ≫ (ρ_ X).hom) (x ⊗ₜ[R] a) = _
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  rfl

lemma smul_eq_idealTwistMul_tmul (X : ModuleCat.{u} R) (a : I) (x : X ⊗[R] I) :
    (a : R) • x = (idealTwistMul I).app X x ⊗ₜ[R] a := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => erw [smul_add, hx, hy, map_add, add_tmul]
  | tmul x b =>
    erw [idealTwistMul_tmul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul]
    congr 1
    exact Subtype.ext (mul_comm (a : R) (b : R))

lemma mono_idealTwistMul (X : ModuleCat.{u} R) (hX : Submodule.torsionBySet R X I = ⊥) :
    Mono ((idealTwistMul I).app X) := by
  rw [ModuleCat.mono_iff_injective]
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  change (x : X ⊗[R] I) = 0
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  erw [map_zero]
  change LinearMap.tensorComponent (M := X) φ x ∈ (⊥ : Submodule R X)
  rw [← hX, Submodule.mem_torsionBySet_iff]
  intro a
  erw [← map_smul, smul_eq_idealTwistMul_tmul, hx, zero_tmul, map_zero]

variable {C D K : CochainComplex (ModuleCat.{u} R) ℤ}
  (hC : ∀ n, Submodule.torsionBySet R (C.X n) I = ⊥)
  (hD : ∀ n, Submodule.torsionBySet R (D.X n) I = ⊥)
  (hK : ∀ n, Submodule.torsionBySet R (K.X n) I = ⊥)

/-- The tensor-power filtration, without a choice of generator. -/
noncomputable abbrev idealFiltration : DecalageFiltration.{u} R :=
  DecalageFiltration.powers (idealTwist I) (idealTwistMul I)
    (fun i ↦ mono_idealTwistMul I (C.X i) (hC i))

/-- BMS1 Definition 6.2 on termwise ideal-torsion-free complexes of modules. -/
noncomputable abbrev idealDecalage : CochainComplex (ModuleCat.{u} R) ℤ :=
  (idealFiltration I hC).decalage

/-- The induced cochain map on ideal décalages. -/
noncomputable abbrev idealDecalageMap (φ : C ⟶ D) : idealDecalage I hC ⟶ idealDecalage I hD :=
  DecalageFiltration.powersMap (idealTwist I) (idealTwistMul I)
    (fun i ↦ mono_idealTwistMul I (C.X i) (hC i))
    (fun i ↦ mono_idealTwistMul I (D.X i) (hD i)) φ

lemma idealDecalageMap_id : idealDecalageMap I hC hC (𝟙 C) = 𝟙 _ :=
  DecalageFiltration.powersMap_id _ _ _

lemma idealDecalageMap_comp (φ : C ⟶ D) (ψ : D ⟶ K) :
    idealDecalageMap I hC hK (φ ≫ ψ) =
      idealDecalageMap I hC hD φ ≫ idealDecalageMap I hD hK ψ :=
  DecalageFiltration.powersMap_comp _ _ _ _ _ _ _

instance quasiIso_idealDecalageMap (φ : C ⟶ D) [QuasiIso φ] :
    QuasiIso (idealDecalageMap I hC hD φ) :=
  DecalageFiltration.quasiIso_powersMap _ _ _ _ _

end CochainComplex

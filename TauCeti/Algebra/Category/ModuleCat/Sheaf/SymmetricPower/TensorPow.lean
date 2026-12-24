/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# From tensor powers to symmetric powers of a sheaf of modules

Let `R` be a sheaf of commutative rings on a small site and `M` a sheaf of `R`-modules.
Multiplying `n` factors in `Sym¹ M ≅ M` gives a morphism

`SheafOfModules.tensorPowToSymmetricPower M n : M^{⊗n} ⟶ Symⁿ M`

from the tensor power `TauCeti.tensorPow M n` (nested to the right) to the `n`-th symmetric power.
It is defined by recursion along `M^{⊗(n + 1)} = M ⊗ M^{⊗n}`, starting from the unit
`R ≅ Sym⁰ M`. It is natural in `M` (`SheafOfModules.tensorPowToSymmetricPower_naturality`), and it
carries the block decomposition `M^{⊗i} ⊗ M^{⊗j} ≅ M^{⊗(j + i)}` of tensor powers
(`TauCeti.tensorPowAddIso`) to the multiplication `Symⁱ M ⊗ Symʲ M ⟶ Symⁱ⁺ʲ M` of symmetric powers
(`SheafOfModules.tensorPowAddIso_hom_comp_tensorPowToSymmetricPower`). For an invertible sheaf on a
scheme it is an isomorphism, which identifies the tensor powers of a line bundle with its symmetric
powers (`TauCeti/AlgebraicGeometry/LineBundle/SymmetricPower.lean`).
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {R : Sheaf J CommRingCat.{u}}

namespace SheafOfModules

/-- The multiplication `M^{⊗n} ⟶ Symⁿ M` of `n` factors in `Sym¹ M ≅ M`: in degree zero the unit
`R ≅ Sym⁰ M`, and in degree `n + 1` the composite `M ⊗ M^{⊗n} ⟶ Sym¹ M ⊗ Symⁿ M ⟶ Sym¹⁺ⁿ M`. -/
def tensorPowToSymmetricPower (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (n : ℕ) → TauCeti.tensorPow M n ⟶ (symmetricPower R n).obj M
  | 0 => (symmetricPowerZeroIso R).inv.app M
  | n + 1 => ((symmetricPowerOneIso R).inv.app M ⊗ₘ tensorPowToSymmetricPower M n) ≫
      symmetricPowerMul M 1 n ≫
        eqToHom (congrArg (fun k ↦ (symmetricPower R k).obj M) (add_comm 1 n))

/-- In degree zero, `M^{⊗0} ⟶ Sym⁰ M` is the unit `R ≅ Sym⁰ M`. -/
theorem tensorPowToSymmetricPower_zero (M : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorPowToSymmetricPower M 0 = (symmetricPowerZeroIso R).inv.app M :=
  (rfl)

/-- In degree `n + 1`, `M^{⊗(n + 1)} ⟶ Symⁿ⁺¹ M` multiplies the first factor, in `Sym¹ M ≅ M`,
with the image of the remaining `n` factors. -/
theorem tensorPowToSymmetricPower_succ (M : SheafOfModules.{u} (ringCatSheaf R)) (n : ℕ) :
    tensorPowToSymmetricPower M (n + 1) =
      ((symmetricPowerOneIso R).inv.app M ⊗ₘ tensorPowToSymmetricPower M n) ≫
        symmetricPowerMul M 1 n ≫
          eqToHom (congrArg (fun k ↦ (symmetricPower R k).obj M) (add_comm 1 n)) :=
  (rfl)

/-- A change of degree in the second factor commutes with multiplication. -/
@[reassoc]
private theorem whiskerLeft_eqToHom_comp_symmetricPowerMul
    (M : SheafOfModules.{u} (ringCatSheaf R)) (i : ℕ) {a b : ℕ} (h : a = b) :
    (symmetricPower R i).obj M ◁ eqToHom (congrArg (fun k ↦ (symmetricPower R k).obj M) h) ≫
        symmetricPowerMul M i b =
      symmetricPowerMul M i a ≫
        eqToHom (congrArg (fun k ↦ (symmetricPower R k).obj M) (congrArg (i + ·) h)) := by
  subst h
  simp

/-- A change of degree in the first factor commutes with multiplication. -/
@[reassoc]
private theorem eqToHom_whiskerRight_comp_symmetricPowerMul
    (M : SheafOfModules.{u} (ringCatSheaf R)) (j : ℕ) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (fun k ↦ (symmetricPower R k).obj M) h) ▷ (symmetricPower R j).obj M ≫
        symmetricPowerMul M b j =
      symmetricPowerMul M a j ≫
        eqToHom (congrArg (fun k ↦ (symmetricPower R k).obj M) (congrArg (· + j) h)) := by
  subst h
  simp

/-- The multiplication `M^{⊗n} ⟶ Symⁿ M` is natural in `M`. -/
@[reassoc]
theorem tensorPowToSymmetricPower_naturality {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (φ : M ⟶ N) (n : ℕ) :
    TauCeti.tensorPowMap φ n ≫ tensorPowToSymmetricPower N n =
      tensorPowToSymmetricPower M n ≫ (symmetricPower R n).map φ := by
  induction n with
  | zero =>
    rw [TauCeti.tensorPowMap_zero, tensorPowToSymmetricPower_zero,
      tensorPowToSymmetricPower_zero, ← (symmetricPowerZeroIso R).inv.naturality φ]
    simp
  | succ n ih =>
    have h₁ := (symmetricPowerOneIso R).inv.naturality φ
    rw [Functor.id_map] at h₁
    rw [TauCeti.tensorPowMap_succ, tensorPowToSymmetricPower_succ, tensorPowToSymmetricPower_succ,
      tensorHom_comp_tensorHom_assoc, h₁, ih, ← tensorHom_comp_tensorHom_assoc,
      symmetricPowerMul_naturality_assoc,
      eqToHom_naturality (fun k ↦ (symmetricPower R k).map φ) (add_comm 1 n)]
    simp only [Category.assoc]

/-- **Multiplicativity.** The multiplication `M^{⊗n} ⟶ Symⁿ M` carries the block decomposition
`M^{⊗i} ⊗ M^{⊗j} ≅ M^{⊗(j + i)}` of tensor powers to the multiplication
`Symⁱ M ⊗ Symʲ M ⟶ Symⁱ⁺ʲ M` of symmetric powers. -/
theorem tensorPowAddIso_hom_comp_tensorPowToSymmetricPower
    (M : SheafOfModules.{u} (ringCatSheaf R)) (i j : ℕ) :
    (TauCeti.tensorPowAddIso M i j).hom ≫ tensorPowToSymmetricPower M (j + i) =
      (tensorPowToSymmetricPower M i ⊗ₘ tensorPowToSymmetricPower M j) ≫
        symmetricPowerMul M i j ≫
          eqToHom (congrArg (fun k ↦ (symmetricPower R k).obj M) (add_comm i j)) := by
  induction i with
  | zero =>
    rw [TauCeti.tensorPowAddIso_zero, tensorHom_def', Category.assoc,
      tensorPowToSymmetricPower_zero, symmetricPowerMul_one_mul_assoc, leftUnitor_naturality_assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  | succ i ih =>
    -- `M^{⊗(j + (i + 1))}` is `M ⊗ M^{⊗(j + i)}` by definition of addition.
    change _ ≫ tensorPowToSymmetricPower M (j + i + 1) = _
    rw [TauCeti.tensorPowAddIso_succ_hom, tensorPowToSymmetricPower_succ M (j + i),
      tensorPowToSymmetricPower_succ M i, Category.assoc, whiskerLeft_comp_tensorHom_assoc, ih,
      ← tensorHom_comp_whiskerLeft, ← tensorHom_comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc,
      whiskerLeft_eqToHom_comp_symmetricPowerMul_assoc M 1 (add_comm i j),
      eqToHom_whiskerRight_comp_symmetricPowerMul_assoc M j (add_comm 1 i),
      ← associator_naturality_assoc, symmetricPowerMul_assoc_assoc]
    simp only [eqToHom_trans]

end SheafOfModules

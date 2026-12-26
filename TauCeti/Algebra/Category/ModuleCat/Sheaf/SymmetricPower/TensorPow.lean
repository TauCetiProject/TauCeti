/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.CategoryTheory.Monoidal.Epi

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
(`SheafOfModules.tensorPowAddIso_hom_comp_tensorPowToSymmetricPower`). It is an epimorphism
(`SheafOfModules.epi_tensorPowToSymmetricPower`), because the symmetric algebra is generated in
degree one and tensoring with a sheaf of modules, a left adjoint, preserves epimorphisms. For an
invertible sheaf on a scheme it is an isomorphism, which identifies the tensor powers of a line
bundle with its symmetric powers (`TauCeti/AlgebraicGeometry/LineBundle/SymmetricPower.lean`).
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
@[simp]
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
@[reassoc]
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
    -- `M^{⊗(j + 0)} ⟶ Symʲ⁺⁰ M` is `M^{⊗j} ⟶ Symʲ M`, since `j + 0` reduces to `j`.
    rfl
  | succ i ih =>
    -- `M^{⊗(j + (i + 1))}` is `M ⊗ M^{⊗(j + i)}` by definition of addition.
    change _ ≫ tensorPowToSymmetricPower M (j + i + 1) = _
    -- Peel off the first factor on both sides and apply the induction hypothesis to the rest.
    rw [TauCeti.tensorPowAddIso_succ_hom, tensorPowToSymmetricPower_succ M (j + i),
      tensorPowToSymmetricPower_succ M i, Category.assoc, whiskerLeft_comp_tensorHom_assoc, ih]
    -- Split the tensor products of composites into whiskerings.
    rw [← tensorHom_comp_whiskerLeft, ← tensorHom_comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    simp only [Category.assoc]
    -- Move the changes of degree past the multiplications, then use associativity.
    rw [whiskerLeft_eqToHom_comp_symmetricPowerMul_assoc M 1 (add_comm i j),
      eqToHom_whiskerRight_comp_symmetricPowerMul_assoc M j (add_comm 1 i),
      ← associator_naturality_assoc, symmetricPowerMul_assoc_assoc]
    simp only [eqToHom_trans]

/-- The multiplication `M^{⊗n} ⟶ Symⁿ M` is an epimorphism: the symmetric algebra is generated in
degree one, and tensor products of epimorphisms of sheaves of modules are epimorphisms. -/
instance epi_tensorPowToSymmetricPower (M : SheafOfModules.{u} (ringCatSheaf R)) (n : ℕ) :
    Epi (tensorPowToSymmetricPower M n) := by
  induction n with
  | zero =>
    rw [tensorPowToSymmetricPower_zero]
    infer_instance
  | succ n ih =>
    rw [tensorPowToSymmetricPower_succ]
    infer_instance

end SheafOfModules

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.TensorProduct

/-!
# Eigensheaves for the integer powers of a unit

Let `φ` be an endomorphism of a sheaf of commutative rings `B` on a site, let `ι : A ⟶ B` be a
morphism with `ι ≫ φ = ι`, and let `a` be a unit of the global sections of `A`. For an integer `n`,
write `𝒪(n)` for the eigensheaf of the eigenvalue `aⁿ`: the sheaf of `A`-modules of sections `s` of
`B` with

```text
φ s = aⁿ * s.
```

Suppose that `ι` is the inclusion of the sheaf of `φ`-invariant sections. If `a` has local
eigenunits, that is, if locally `B` has a unit `u` with `φ u = a * u`, then so has
every `aⁿ`, and the general results on products of eigensheaves say that `𝒪(n)` depends on `n` like
the powers of a line bundle: `𝒪(0) = A`, multiplication of sections is an isomorphism
`𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, and `𝒪(-n)` is the dual of `𝒪(n)`. Each `𝒪(n)` is invertible by
`TauCeti.SheafOfModules.isInvertible_eigensheaf`.

The Frobenius twists `𝒪(n)` on the Fargues–Fontaine curves are of this form, with `φ` the Frobenius
of the covering space and `a` a uniformizer of the coefficient field.

## Main definitions

* `TauCeti.SheafOfModules.zpowEigensheaf`: the eigensheaf `𝒪(n)` for `aⁿ`.

The remaining definitions assume that `A` is the sheaf of `φ`-invariant sections, and all but the
first of them that `a` has local eigenunits.

* `TauCeti.SheafOfModules.zpowEigensheafZeroIso`: `A ≅ 𝒪(0)`.
* `TauCeti.SheafOfModules.zpowEigensheafTensorIso`: `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, the multiplication of
  sections by `coe_zpowEigensheafTensorIso_hom_app_forget_μ_app_tmul`.
* `TauCeti.SheafOfModules.zpowEigensheafTensorNegIso`: `𝒪(n) ⊗ 𝒪(-n) ≅ A`.
* `TauCeti.SheafOfModules.zpowEigensheafDualIso`: the dual of `𝒪(n)` is `𝒪(-n)`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite

namespace TauCeti

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules (unit)

section General

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {A B : Sheaf J CommRingCat.{u}} {ι : A ⟶ B} {φ : B ⟶ B} {T : C}

/-- **The eigensheaf for `aⁿ`**, for a unit `a` and an integer `n`: the sheaf of `A`-modules of
sections `s` of `B` with `φ s = aⁿ * s`. -/
abbrev zpowEigensheaf (hφ : ι ≫ φ = ι) (hT : IsTerminal T) (a : (A.obj.obj (op T))ˣ) (n : ℤ) :
    _root_.SheafOfModules.{u} (ringCatSheaf A) :=
  eigensheaf.{u} ι φ hφ hT ↑(a ^ n)

variable (hfix : IsFixedSubsheaf ι φ) (hT : IsTerminal T) (a : (A.obj.obj (op T))ˣ)

/-- The eigensheaf for `a⁰` is the sheaf of rings `A`, when that is the sheaf of `φ`-invariant
sections. -/
def zpowEigensheafZeroIso : unit (ringCatSheaf A) ≅ zpowEigensheaf hfix.comp_eq hT a 0 :=
  unitIsoEigensheafOne.{u} hfix.comp_eq hT hfix ≪≫
    eigensheafCongr.{u} ι φ _ hT (by rw [zpow_zero, Units.val_one])

variable {hfix hT a}

/-- `zpowEigensheafZeroIso` is the morphism `ι : A ⟶ B` on sections. -/
-- Not `@[simp]`: the module of sections is over the ring `(ringCatSheaf A).obj.obj U`, which `simp`
-- rewrites to `A.obj.obj U`, so the `simpNF` linter rejects the left-hand side. The same
-- holds for the lemmas below that evaluate a morphism on sections.
theorem coe_zpowEigensheafZeroIso_hom_app {U : Cᵒᵖ} (r : A.obj.obj U) :
    eigensheaf.coe ((zpowEigensheafZeroIso hfix hT a).hom.val.app U r) = ι.hom.app U r :=
  -- the composite isomorphism is evaluated on sections one map at a time, by definition
  (coe_eigensheafCongr_hom_app.{u} _ _).trans (coe_unitIsoEigensheafOne_hom_app _ r)

/-- The inverse of `zpowEigensheafZeroIso` sends an invariant section of `B` to the section of `A`
it comes from. -/
theorem app_zpowEigensheafZeroIso_inv_app {U : Cᵒᵖ}
    (s : (zpowEigensheaf hfix.comp_eq hT a 0).val.obj U) :
    ι.hom.app U ((zpowEigensheafZeroIso hfix hT a).inv.val.app U s) = eigensheaf.coe s :=
  -- the composite isomorphism is evaluated on sections one map at a time, by definition
  (app_unitIsoEigensheafOne_inv_app.{u} _ _).trans (coe_eigensheafCongr_inv_app.{u} _ s)

end General

section TensorProduct

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {A B : Sheaf J CommRingCat.{u}} {ι : A ⟶ B} {φ : B ⟶ B} {hfix : IsFixedSubsheaf ι φ} {T : C}
  {hT : IsTerminal T} {a : (A.obj.obj (op T))ˣ}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (ha : HasLocalEigenunits ι φ hT (a : A.obj.obj (op T)))

variable (hfix) in
/-- **Exponents add under tensor products**: when `A` is the sheaf of `φ`-invariant sections and `a`
has local eigenunits, multiplication of sections is an isomorphism from the tensor product of the
eigensheaves for `aᵐ` and `aⁿ` to the eigensheaf for `aᵐ⁺ⁿ`. -/
def zpowEigensheafTensorIso (m n : ℤ) :
    zpowEigensheaf hfix.comp_eq hT a m ⊗ zpowEigensheaf hfix.comp_eq hT a n ≅
      zpowEigensheaf hfix.comp_eq hT a (m + n) :=
  eigensheafTensorIso.{u} hfix.comp_eq _ hfix (ha.zpow m) ≪≫
    eigensheafCongr.{u} ι φ _ hT (by rw [zpow_add, Units.val_mul])

/-- `zpowEigensheafTensorIso` is the multiplication of eigensections for `aᵐ` and `aⁿ`, followed by
the identification of `aᵐ * aⁿ` with `aᵐ⁺ⁿ`. -/
theorem zpowEigensheafTensorIso_hom (m n : ℤ) : (zpowEigensheafTensorIso hfix ha m n).hom =
    eigensheafMul.{u} ι φ hfix.comp_eq hT ↑(a ^ m) ↑(a ^ n) ≫
      (eigensheafCongr.{u} ι φ _ hT (by rw [zpow_add, Units.val_mul])).hom := by
  rw [zpowEigensheafTensorIso, Iso.trans_hom, eigensheafTensorIso_hom.{u}]

/-- **`zpowEigensheafTensorIso` multiplies sections**: the image of an elementary tensor `s ⊗ t` of
sections is sent to `s * t`. -/
theorem coe_zpowEigensheafTensorIso_hom_app_forget_μ_app_tmul {m n : ℤ} {U : Cᵒᵖ}
    (s : (zpowEigensheaf hfix.comp_eq hT a m).val.obj U)
    (t : (zpowEigensheaf hfix.comp_eq hT a n).val.obj U) :
    eigensheaf.coe ((zpowEigensheafTensorIso hfix ha m n).hom.val.app U
      ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf A))
        (zpowEigensheaf hfix.comp_eq hT a m) (zpowEigensheaf hfix.comp_eq hT a n)).app U
          (s ⊗ₜ[A.obj.obj U] t))) =
      eigensheaf.coe s * eigensheaf.coe t :=
  have h₁ (x : (zpowEigensheaf hfix.comp_eq hT a m ⊗
      zpowEigensheaf hfix.comp_eq hT a n).val.obj U) :
      eigensheaf.coe.{u} ((zpowEigensheafTensorIso hfix ha m n).hom.val.app U x) =
        eigensheaf.coe.{u} ((eigensheafMul.{u} ι φ hfix.comp_eq hT ↑(a ^ m) ↑(a ^ n)).val.app
          U x) := by
    rw [zpowEigensheafTensorIso_hom]
    -- the composite is evaluated on sections one morphism at a time, by definition
    exact coe_eigensheafCongr_hom_app.{u} _ _
  (h₁ _).trans (coe_eigensheafMul_app_forget_μ_app_tmul _ _ _ _ s t)

variable (hfix) in
/-- When `A` is the sheaf of `φ`-invariant sections and `a` has local eigenunits, multiplication of
sections is an isomorphism from the tensor product of the eigensheaves for `aⁿ` and `a⁻ⁿ` to the
sheaf of rings `A`. -/
def zpowEigensheafTensorNegIso (n : ℤ) :
    zpowEigensheaf hfix.comp_eq hT a n ⊗ zpowEigensheaf hfix.comp_eq hT a (-n) ≅
      unit (ringCatSheaf A) :=
  eigensheafTensorUnitIso.{u} hfix.comp_eq (by rw [zpow_neg, Units.mul_inv]) hfix (ha.zpow n)

/-- **`zpowEigensheafTensorNegIso` multiplies sections**: the image of an elementary tensor `s ⊗ t`
of sections is sent to the section of `A` whose image in `B` is `s * t`. -/
theorem app_zpowEigensheafTensorNegIso_hom_app_forget_μ_app_tmul {n : ℤ} {U : Cᵒᵖ}
    (s : (zpowEigensheaf hfix.comp_eq hT a n).val.obj U)
    (t : (zpowEigensheaf hfix.comp_eq hT a (-n)).val.obj U) :
    ι.hom.app U ((zpowEigensheafTensorNegIso hfix ha n).hom.val.app U
      ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf A))
        (zpowEigensheaf hfix.comp_eq hT a n) (zpowEigensheaf hfix.comp_eq hT a (-n))).app U
          (s ⊗ₜ[A.obj.obj U] t))) =
      eigensheaf.coe s * eigensheaf.coe t :=
  app_eigensheafTensorUnitIso_hom_app_forget_μ_app_tmul _ _ _ s t

variable (hfix) in
/-- **The dual of the eigensheaf for `aⁿ` is the eigensheaf for `a⁻ⁿ`**, when `A` is the sheaf of
`φ`-invariant sections and `a` has local eigenunits. -/
def zpowEigensheafDualIso (n : ℤ) :
    (zpowEigensheaf hfix.comp_eq hT a n).dual ≅ zpowEigensheaf hfix.comp_eq hT a (-n) :=
  eigensheafDualIso.{u} hfix.comp_eq (by rw [zpow_neg, Units.mul_inv]) hfix (ha.zpow n)

/-- The duality between the eigensheaves for `aⁿ` and `a⁻ⁿ` is given by multiplication of
sections. -/
@[simp]
theorem zpowEigensheafDualIso_inv (n : ℤ) : (zpowEigensheafDualIso hfix ha n).inv =
    MonoidalClosed.curry (zpowEigensheafTensorNegIso hfix ha n).hom :=
  eigensheafDualIso_inv.{u} _ _ _

end TensorProduct

end SheafOfModules

end

end TauCeti

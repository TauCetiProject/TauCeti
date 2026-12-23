/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.CrossedProduct
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Cyclic
import TauCeti.NumberTheory.LocalField.Frobenius.Basic

/-!
# The local invariant of the endomorphism algebra of a standard block

Let `K` be a nonarchimedean local field with uniformizer `π`. This file proves that the local
invariant of the endomorphism algebra of the standard block `D(s,r)` is `-s/r` mod `ℤ`, which
normalizes the Brauer classes of isoclinic isocrystals against their slopes.

The sign depends on the following conventions. The automorphism `σ` restricts to arithmetic
Frobenius on the field fixed by `σ ^ r`, the endomorphism `Π` of `D(s,r)` satisfies
`Π x = σ(x) Π` and `Π ^ r = π ^ (-s)`, and `D(s,r)` has slope `s/r`. The checks `D(-1,3) ↦ 1/3`
and `D(1,3) ↦ -1/3` guard the sign relative to these definitions. The integers `s` and `r` need
not be coprime.

The hypothesis on the field fixed by `σ ^ r`, namely that it is an unramified extension `F` of `K`
of degree `r` on which `σ` is arithmetic Frobenius, is an input. It holds when `L = F` and `σ` is
arithmetic Frobenius. The case where `L` is the completion of the maximal unramified extension of
`K` is not proved here.

## Main results

* `TauCeti.FiniteIsocrystal.invMap_brauerGroupEquivBr_mk_end_standardBlock`: the invariant of
  `End D(s,r)` is `-s/r`.

The hypotheses on the fixed field hold for `L = F` by
`TauCeti.exists_fixedField_frobeniusAlgEquiv_pow_algEquiv`; the last example of the file uses this.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7 and Proposition 8.2.8.
* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
-/

public section

noncomputable section

open CategoryTheory IntermediateField ValuativeRel

namespace TauCeti.FiniteIsocrystal

open ClassFieldTheory

attribute [local instance] finite_of_valuativeExtension IsUnramified.isGalois

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F] [IsUnramified K F]
variable {π : Kˣ}

section FixedField

variable {L : Type} [Field L] [Algebra K L] {σ : L ≃ₐ[K] L} {r : ℕ}
  (e : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[K] F)

/-- The endomorphism algebra of the standard block `D(s,r)` over `L`, for the automorphism `σ` and
the image in `L` of the unit `π` of `K`. -/
local notation "End_D(" s ", " r ")" =>
  End (standardBlock σ (IsUnit.ne_zero (IsUnit.map (algebraMap K L) (Units.isUnit π))) s r)

/-- **The local invariant of `End D(s,r)` is `-s/r`.** Let `π` be a uniformizer of `K`, let `σ`
be a `K`-automorphism of `L`, and let `e` identify the field `E_r` fixed by `σ ^ r` with an
unramified extension `F` of `K` of degree `r`, such that `σ` is arithmetic Frobenius on `E_r`. Then
the Brauer class of the endomorphism algebra of `D(s,r)` has invariant `-s/r` mod `ℤ`.

Under these hypotheses `End D(s,r)` is a central simple algebra, by
`isSimpleRing_end_standardBlock`, `isCentral_end_standardBlock` and
`finiteDimensional_end_standardBlock`. These facts are instance arguments, so that the theorem
applies to the class formed with any proofs of them.

The sign is relative to these conventions: arithmetic Frobenius, the inverse shift `Π` with
`Π x = σ(x) Π` and `Π ^ r = π ^ (-s)`, and slope `s/r` for `D(s,r)`. -/
theorem invMap_brauerGroupEquivBr_mk_end_standardBlock (hπ : IsUniformizer K π) (s : ℤ)
    [IsSimpleRing End_D(s, r)] [Algebra.IsCentral K End_D(s, r)] [FiniteDimensional K End_D(s, r)]
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = r) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K End_D(s, r))))) =
      ((-s / r : ℚ) : AddCircle (1 : ℚ)) := by
  rw [mk_end_standardBlock_eq_crossedProductClass (mem_zpowers_frobeniusAlgEquiv K F) hr e hσ
      (π ^ (-s)) (by rw [Units.val_zpow_eq_zpow_val, map_zpow₀]) (σ.commutes (π : K)),
    invMap_brauerGroupEquivBr_crossedProductClass_cyclic_frobeniusAlgEquiv, map_zpow,
    (isUniformizer_def π).1 hπ, hr]
  simp

/-- Sign check: the endomorphism algebra of `D(-1,3)` has invariant `1/3`. -/
example (hπ : IsUniformizer K π)
    [IsSimpleRing End_D(-1, 3)] [Algebra.IsCentral K End_D(-1, 3)]
    [FiniteDimensional K End_D(-1, 3)] (e : fixedField (Subgroup.zpowers (σ ^ 3)) ≃ₐ[K] F)
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = 3) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K End_D(-1, 3))))) =
      ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using invMap_brauerGroupEquivBr_mk_end_standardBlock e hπ (-1) hσ hr

/-- Sign check: the endomorphism algebra of `D(1,3)` has invariant `-1/3`. -/
example (hπ : IsUniformizer K π)
    [IsSimpleRing End_D(1, 3)] [Algebra.IsCentral K End_D(1, 3)]
    [FiniteDimensional K End_D(1, 3)] (e : fixedField (Subgroup.zpowers (σ ^ 3)) ≃ₐ[K] F)
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = 3) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K End_D(1, 3))))) =
      ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using invMap_brauerGroupEquivBr_mk_end_standardBlock e hπ 1 hσ hr

end FixedField

/-- The endomorphism algebra of the standard block `D(s,r)` over `F`, for arithmetic Frobenius and
the image in `F` of the unit `π` of `K`. -/
local notation "End_F(" s ", " r ")" =>
  End (standardBlock (frobeniusAlgEquiv (K := K) (L := F))
    (IsUnit.ne_zero (IsUnit.map (algebraMap K F) (Units.isUnit π))) s r)

/-- All hypotheses of `invMap_brauerGroupEquivBr_mk_end_standardBlock` hold for the coefficient
field `F` with its arithmetic Frobenius, including the central simple structure. -/
example {r : ℕ} (hr : Module.finrank K F = r) (hπ : IsUniformizer K π) (s : ℤ) :
    ∃ (_ : IsSimpleRing End_F(s, r)) (_ : Algebra.IsCentral K End_F(s, r))
      (_ : FiniteDimensional K End_F(s, r)),
      invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K End_F(s, r))))) =
        ((-s / r : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨e, he⟩ := exists_fixedField_frobeniusAlgEquiv_pow_algEquiv K (L := F) hr
  have := e.symm.toLinearEquiv.finiteDimensional
  have := IsGalois.of_algEquiv e.symm
  have : NeZero r := ⟨hr ▸ Module.finrank_pos.ne'⟩
  have hg := Subgroup.mem_zpowers_apply_of_surjective e.symm.autCongr.surjective
    (mem_zpowers_frobeniusAlgEquiv K F)
  have ho : orderOf (e.symm.autCongr (frobeniusAlgEquiv (K := K) (L := F))) = r := by
    rw [e.symm.autCongr.orderOf_eq, orderOf_frobeniusAlgEquiv,
      IsUnramified.inertiaDegree_eq_finrank, hr]
  have hτ (x : fixedField (Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F) ^ r))) :
      (e.symm.autCongr (frobeniusAlgEquiv (K := K) (L := F)) x : F) =
        frobeniusAlgEquiv (K := K) (L := F) x := by
    simpa [AlgEquiv.autCongr_apply] using he x
  have hσπ := (frobeniusAlgEquiv (K := K) (L := F)).commutes (π : K)
  have hπ0 := (π.isUnit.map (algebraMap K F)).ne_zero
  have := isSimpleRing_end_standardBlock (hπ := hπ0) (s := s) _ hg ho hτ hσπ
  have := isCentral_end_standardBlock (hπ := hπ0) (s := s) _ hg ho hτ hσπ
  have := finiteDimensional_end_standardBlock (hπ := hπ0) (s := s) (r := r) hσπ
  exact ⟨inferInstance, inferInstance, inferInstance,
    invMap_brauerGroupEquivBr_mk_end_standardBlock e hπ s he hr⟩

end TauCeti.FiniteIsocrystal

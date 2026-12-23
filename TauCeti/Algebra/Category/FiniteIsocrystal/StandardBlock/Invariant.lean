/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.CrossedProduct
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Cyclic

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
* `TauCeti.FiniteIsocrystal.exists_fixedField_frobeniusAlgEquiv_pow_algEquiv`: the hypotheses on
  the fixed field hold for `L = F`.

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

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F] [FiniteDimensional K F]
  [IsGalois K F] [IsUnramified K F]

section FixedField

variable {L : Type} [Field L] [Algebra K L] {σ : L ≃ₐ[K] L} {r : ℕ}
  (e : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[K] F)

/-- Arithmetic Frobenius of `F`, transported to the field fixed by `σ ^ r`, has order `r`. -/
private theorem orderOf_autCongr_frobeniusAlgEquiv (hr : Module.finrank K F = r) :
    orderOf (e.symm.autCongr (frobeniusAlgEquiv (K := K) (L := F))) = r := by
  rw [e.symm.autCongr.orderOf_eq, orderOf_frobeniusAlgEquiv, IsUnramified.inertiaDegree_eq_finrank,
    hr]

/-- Arithmetic Frobenius of `F`, transported to the field fixed by `σ ^ r`, generates the
automorphism group of this field over `K`. -/
private theorem mem_zpowers_autCongr_frobeniusAlgEquiv
    (τ : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[K] fixedField (Subgroup.zpowers (σ ^ r))) :
    τ ∈ Subgroup.zpowers (e.symm.autCongr (frobeniusAlgEquiv (K := K) (L := F))) :=
  Subgroup.mem_zpowers_apply_of_surjective e.symm.autCongr.surjective
    (mem_zpowers_frobeniusAlgEquiv K F) τ

/-- If `e` identifies `σ` with arithmetic Frobenius of `F`, then `σ` restricts to the transported
Frobenius on the field fixed by `σ ^ r`. -/
private theorem coe_autCongr_frobeniusAlgEquiv
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    (e.symm.autCongr (frobeniusAlgEquiv (K := K) (L := F)) x : L) = σ x := by
  simpa [AlgEquiv.autCongr_apply] using hσ x

/-- **The local invariant of `End D(s,r)` is `-s/r`.** Let `π` be a uniformizer of `K`, let `σ`
be a `K`-automorphism of `L`, and let `e` identify the field `E_r` fixed by `σ ^ r` with a finite
unramified Galois extension `F` of `K` of degree `r`, such that `σ` is arithmetic Frobenius on
`E_r`. Then the Brauer class of the endomorphism algebra of `D(s,r)` has invariant `-s/r` mod `ℤ`.

Under these hypotheses `End D(s,r)` is a central simple algebra, by
`isSimpleRing_end_standardBlock`, `isCentral_end_standardBlock` and
`finiteDimensional_end_standardBlock`. These facts are instance arguments, so that the theorem
applies to the class formed with any proofs of them.

The sign is relative to these conventions: arithmetic Frobenius, the inverse shift `Π` with
`Π x = σ(x) Π` and `Π ^ r = π ^ (-s)`, and slope `s/r` for `D(s,r)`. -/
theorem invMap_brauerGroupEquivBr_mk_end_standardBlock {π : Kˣ} (hπ : IsUniformizer K π)
    (hπ0 : algebraMap K L π ≠ 0) (s : ℤ)
    [IsSimpleRing (End (standardBlock σ hπ0 s r))]
    [Algebra.IsCentral K (End (standardBlock σ hπ0 s r))]
    [FiniteDimensional K (End (standardBlock σ hπ0 s r))]
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = r) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.mk (CSA.of K (End (standardBlock σ hπ0 s r)))))) =
      ((-s / r : ℚ) : AddCircle (1 : ℚ)) := by
  have : NeZero r := ⟨hr ▸ Module.finrank_pos.ne'⟩
  have : FiniteDimensional K (fixedField (Subgroup.zpowers (σ ^ r))) :=
    e.symm.toLinearEquiv.finiteDimensional
  have : IsGalois K (fixedField (Subgroup.zpowers (σ ^ r))) := IsGalois.of_algEquiv e.symm
  have hg := mem_zpowers_autCongr_frobeniusAlgEquiv e
  have f : CrossedProduct (TwoCocycle.cyclic hg (π ^ (-s))) ≃ₐ[K] End (standardBlock σ hπ0 s r) :=
    standardBlockCrossedProductEquiv _ hg (orderOf_autCongr_frobeniusAlgEquiv e hr)
      (coe_autCongr_frobeniusAlgEquiv e hσ) (π ^ (-s))
      (by rw [Units.val_zpow_eq_zpow_val, map_zpow₀]) (σ.commutes _)
  have hclass : BrauerGroup.mk (CSA.of K (End (standardBlock σ hπ0 s r))) =
      BrauerGroup.crossedProductClass
        (TwoCocycle.cyclic (mem_zpowers_frobeniusAlgEquiv K F) (π ^ (-s))) := by
    rw [BrauerGroup.crossedProductClass_eq_of_algEquiv _ (TwoCocycle.cyclic hg (π ^ (-s))) e.symm
        fun x y ↦ (TwoCocycle.cyclic_toFun_autCongr _ e.symm hg _ x y).symm,
      BrauerGroup.crossedProductClass_def]
    exact BrauerGroup.mk_eq_mk_of_algEquiv f.symm
  rw [hclass, invMap_brauerGroupEquivBr_crossedProductClass_cyclic_frobeniusAlgEquiv,
    map_zpow, (isUniformizer_def π).1 hπ, hr]
  simp

/-- Sign check: the endomorphism algebra of `D(-1,3)` has invariant `1/3`. -/
example {π : Kˣ} (hπ : IsUniformizer K π) (hπ0 : algebraMap K L π ≠ 0)
    [IsSimpleRing (End (standardBlock σ hπ0 (-1) 3))]
    [Algebra.IsCentral K (End (standardBlock σ hπ0 (-1) 3))]
    [FiniteDimensional K (End (standardBlock σ hπ0 (-1) 3))]
    (e : fixedField (Subgroup.zpowers (σ ^ 3)) ≃ₐ[K] F)
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = 3) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.mk (CSA.of K (End (standardBlock σ hπ0 (-1) 3)))))) =
      ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using invMap_brauerGroupEquivBr_mk_end_standardBlock e hπ hπ0 (-1) hσ hr

/-- Sign check: the endomorphism algebra of `D(1,3)` has invariant `-1/3`. -/
example {π : Kˣ} (hπ : IsUniformizer K π) (hπ0 : algebraMap K L π ≠ 0)
    [IsSimpleRing (End (standardBlock σ hπ0 1 3))]
    [Algebra.IsCentral K (End (standardBlock σ hπ0 1 3))]
    [FiniteDimensional K (End (standardBlock σ hπ0 1 3))]
    (e : fixedField (Subgroup.zpowers (σ ^ 3)) ≃ₐ[K] F)
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = 3) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.mk (CSA.of K (End (standardBlock σ hπ0 1 3)))))) =
      ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using invMap_brauerGroupEquivBr_mk_end_standardBlock e hπ hπ0 1 hσ hr

end FixedField

/-- The hypotheses of `invMap_brauerGroupEquivBr_mk_end_standardBlock` on the fixed field hold when
the coefficient field is `F` itself and `σ` is its arithmetic Frobenius: then `σ ^ r = 1`, and the
field it fixes is all of `F`. -/
theorem exists_fixedField_frobeniusAlgEquiv_pow_algEquiv {r : ℕ}
    (hr : Module.finrank K F = r) :
    ∃ e : fixedField (Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F) ^ r)) ≃ₐ[K] F,
      ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : F) =
        frobeniusAlgEquiv (K := K) (L := F) x := by
  have hσ : frobeniusAlgEquiv (K := K) (L := F) ^ r = 1 := by
    rw [← hr, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have htop : fixedField (Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F) ^ r)) = ⊤ := by
    rw [hσ, Subgroup.zpowers_one_eq_bot, fixedField_bot]
  let e := (equivOfEq htop).trans topEquiv
  have he (x) : e x = (x : F) := by simp [e]
  refine ⟨e, fun x ↦ ?_⟩
  rw [← he (e.symm _), AlgEquiv.apply_symm_apply, he]

/-- All hypotheses of `invMap_brauerGroupEquivBr_mk_end_standardBlock` hold for the coefficient
field `F` with its arithmetic Frobenius, including the central simple structure. -/
example {r : ℕ} (hr : Module.finrank K F = r) {π : Kˣ} (hπ : IsUniformizer K π)
    (hπ0 : algebraMap K F π ≠ 0) (s : ℤ) :
    ∃ (_ : IsSimpleRing (End (standardBlock (frobeniusAlgEquiv (K := K) (L := F)) hπ0 s r)))
      (_ : Algebra.IsCentral K
        (End (standardBlock (frobeniusAlgEquiv (K := K) (L := F)) hπ0 s r)))
      (_ : FiniteDimensional K
        (End (standardBlock (frobeniusAlgEquiv (K := K) (L := F)) hπ0 s r))),
      invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.mk (CSA.of K
          (End (standardBlock (frobeniusAlgEquiv (K := K) (L := F)) hπ0 s r)))))) =
        ((-s / r : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨e, he⟩ := exists_fixedField_frobeniusAlgEquiv_pow_algEquiv (K := K) (F := F) hr
  have := e.symm.toLinearEquiv.finiteDimensional
  have := IsGalois.of_algEquiv e.symm
  have : NeZero r := ⟨hr ▸ Module.finrank_pos.ne'⟩
  have hg := mem_zpowers_autCongr_frobeniusAlgEquiv e
  have ho := orderOf_autCongr_frobeniusAlgEquiv e hr
  have hτ := coe_autCongr_frobeniusAlgEquiv e he
  have hσπ := (frobeniusAlgEquiv (K := K) (L := F)).commutes (π : K)
  have := isSimpleRing_end_standardBlock (hπ := hπ0) (s := s) _ hg ho hτ hσπ
  have := isCentral_end_standardBlock (hπ := hπ0) (s := s) _ hg ho hτ hσπ
  have := finiteDimensional_end_standardBlock (hπ := hπ0) (s := s) (r := r) hσπ
  exact ⟨inferInstance, inferInstance, inferInstance,
    invMap_brauerGroupEquivBr_mk_end_standardBlock e hπ hπ0 s he hr⟩

end TauCeti.FiniteIsocrystal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.CrossedProduct
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.CrossedProduct.BrauerClass
import TauCeti.Algebra.CrossedProduct.Comparison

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

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockEndCSA`: the endomorphism algebra of `D(s,r)`, bundled as
  a central simple algebra over `K`.

## Main results

* `TauCeti.ClassFieldTheory.invMap_crossedProductClass_cyclic_frobeniusAlgEquiv`: the invariant
  of the cyclic algebra `(F/K, Frob, b)` of an unramified extension `F/K` is `v(b)/[F:K]`.
* `TauCeti.FiniteIsocrystal.invMap_standardBlockEndCSA`: the invariant of `End D(s,r)` is `-s/r`.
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

namespace TauCeti

open ContCohomology

namespace ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F] [FiniteDimensional K F]
  [IsGalois K F] [IsUnramified K F]

/-- **The invariant of an unramified cyclic algebra.** Let `F/K` be a finite unramified Galois
extension of nonarchimedean local fields and `b ∈ Kˣ`. The local invariant of the crossed product
of the cyclic cocycle of `b` at arithmetic Frobenius is `v(b)/[F:K]`, where `v` is the normalized
valuation of `K`. -/
theorem invMap_crossedProductClass_cyclic_frobeniusAlgEquiv
    (hφ : ∀ x, x ∈ Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F))) (b : Kˣ) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.crossedProductClass (TwoCocycle.cyclic hφ b)))) =
      (((normalizedValuation K b).toAdd / Module.finrank K F : ℚ) : AddCircle (1 : ℚ)) := by
  let ι : F →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e : F ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K ι.fieldRange := e.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := IsGalois.of_algEquiv e
  have hg : ∀ x, x ∈ Subgroup.zpowers (e.autCongr (frobeniusAlgEquiv (K := K) (L := F))) := by
    intro x
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hφ (e.autCongr.symm x))
    exact Subgroup.mem_zpowers_iff.2 ⟨n, by rw [← map_zpow, hn, MulEquiv.apply_symm_apply]⟩
  have hres (g : AbsoluteGaloisGroup K) :
      AlgEquiv.restrictNormalHom ι.fieldRange g = e.autCongr (ι.restrictNormalHom g) := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    have he : e.autCongr (ι.restrictNormalHom g) (e y) = e (ι.restrictNormalHom g y) := by
      simp [AlgEquiv.autCongr_apply]
    rw [AlgEquiv.restrictNormalHom_apply, he]
    -- the coercion of `e y` into `Kˢ` is `ι y` by definition
    exact congrArg Subtype.val (ι.restrictNormalHom_commutes g y).symm
  -- Move the cocycle to the image of `F` in the separable closure.
  rw [BrauerGroup.crossedProductClass_eq_of_algEquiv (TwoCocycle.cyclic hφ b)
    (TwoCocycle.cyclic hg b) e fun x y ↦ (TwoCocycle.cyclic_toFun_autCongr hφ e hg b x y).symm]
  have hinfl : brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.crossedProductClass (TwoCocycle.cyclic hg b))) =
      relBrInfl K F ι (TwoCocycle.cyclic hφ b).cohomologyClass := by
    rw [brauerGroupEquivBr_apply, brauerExplicitH2Equiv_crossedProductClass,
      TwoCocycle.inflateH2_def, TwoCocycle.cohomologyClass_def, relBrInfl_H2π]
    refine congrArg (unitsRepH2Equiv K) (congrArg (H2pi _ _) (Subtype.ext (funext ?_)))
    rintro ⟨g, h⟩
    rw [TwoCocycle.coe_inflateZ2, relBrCocycle_apply, embeddedUnitsEquivInvariants_apply]
    refine Additive.toMul.injective ?_
    rw [toMul_coe_embeddedUnitsInvariants, toMul_ofMul, TwoCocycle.inflate_toFun, hres, hres,
      TwoCocycle.cyclic_toFun_autCongr hφ e hg, TwoCocycle.coe_toCocycles₂]
    exact Units.ext rfl
  rw [hinfl, invMap_relBrInfl_unramified, TwoCocycle.cohomologyClass_cyclic,
    ← unramifiedClass_eq_cyclicClass, unramifiedInv_unramifiedClass]

end ClassFieldTheory

namespace FiniteIsocrystal

open ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F] [FiniteDimensional K F]
  [IsGalois K F] [IsUnramified K F]

section FixedField

variable {L : Type} [Field L] [Algebra K L] {σ : L ≃ₐ[K] L} {r : ℕ}
  (e : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[K] F)

/-- Arithmetic Frobenius of `F`, transported to the field fixed by `σ ^ r`, generates its
automorphism group over `K`. -/
private theorem mem_zpowers_autCongr_frobenius
    (x : fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[K] fixedField (Subgroup.zpowers (σ ^ r))) :
    x ∈ Subgroup.zpowers (e.symm.autCongr (frobeniusAlgEquiv (K := K) (L := F))) := by
  have h : e.symm.autCongr.symm x ∈ Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F)) := by
    rw [zpowers_frobeniusAlgEquiv]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
  exact Subgroup.mem_zpowers_iff.2 ⟨n, by rw [← map_zpow, hn, MulEquiv.apply_symm_apply]⟩

/-- The cyclic presentation of `End D(s,r)`, read at the arithmetic Frobenius of `F`. -/
private def crossedProductEquivEnd (π : Kˣ) (hπ0 : algebraMap K L π ≠ 0) (s : ℤ) [NeZero r]
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = r) :
    CrossedProduct (TwoCocycle.cyclic (mem_zpowers_autCongr_frobenius e) (π ^ (-s))) ≃ₐ[K]
      End (standardBlock σ hπ0 s r) :=
  standardBlockCrossedProductEquiv _ (mem_zpowers_autCongr_frobenius e)
    (by rw [e.symm.autCongr.orderOf_eq, orderOf_eq_card_of_forall_mem_zpowers fun x ↦ by
          rw [zpowers_frobeniusAlgEquiv]; exact Subgroup.mem_top x,
        IsGalois.card_aut_eq_finrank, hr])
    (fun x ↦ by simpa [AlgEquiv.autCongr_apply] using hσ x) (π ^ (-s))
    (by rw [Units.val_zpow_eq_zpow_val, map_zpow₀]) (σ.commutes _)

/-- **The endomorphism algebra of `D(s,r)` as a central simple algebra** over `K`, when `e`
identifies the field fixed by `σ ^ r` with an unramified extension `F` of `K` of degree `r` and
`σ` with arithmetic Frobenius. The integers `s` and `r` need not be coprime. -/
def standardBlockEndCSA (π : Kˣ) (hπ0 : algebraMap K L π ≠ 0) (s : ℤ) [NeZero r]
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = r) : CSA K :=
  have : FiniteDimensional K (fixedField (Subgroup.zpowers (σ ^ r))) :=
    e.symm.toLinearEquiv.finiteDimensional
  have : IsGalois K (fixedField (Subgroup.zpowers (σ ^ r))) := IsGalois.of_algEquiv e.symm
  let f := crossedProductEquivEnd e π hπ0 s hσ hr
  have : IsSimpleRing (End (standardBlock σ hπ0 s r)) :=
    IsSimpleRing.of_ringEquiv f.toRingEquiv inferInstance
  have : Algebra.IsCentral K (End (standardBlock σ hπ0 s r)) :=
    Algebra.IsCentral.of_algEquiv K _ _ f
  have : FiniteDimensional K (End (standardBlock σ hπ0 s r)) := f.toLinearEquiv.finiteDimensional
  CSA.of K (End (standardBlock σ hπ0 s r))

/-- The algebra underlying `standardBlockEndCSA` is the endomorphism algebra of `D(s,r)`. -/
def standardBlockEndCSAEquiv (π : Kˣ) (hπ0 : algebraMap K L π ≠ 0) (s : ℤ) [NeZero r]
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = r) :
    standardBlockEndCSA e π hπ0 s hσ hr ≃ₐ[K] End (standardBlock σ hπ0 s r) :=
  AlgEquiv.refl

/-- **The local invariant of `End D(s,r)` is `-s/r`.** Let `π` be a uniformizer of `K`, let `σ`
be a `K`-automorphism of `L`, and let `e` identify the field `E_r` fixed by `σ ^ r` with a finite
unramified Galois extension `F` of `K` of degree `r`, such that `σ` is arithmetic Frobenius on
`E_r`. Then the Brauer class of the endomorphism algebra of `D(s,r)` has invariant `-s/r` mod `ℤ`.

The sign is relative to these conventions: arithmetic Frobenius, the inverse shift `Π` with
`Π x = σ(x) Π` and `Π ^ r = π ^ (-s)`, and slope `s/r` for `D(s,r)`. -/
theorem invMap_standardBlockEndCSA {π : Kˣ} (hπ : IsUniformizer K π)
    (hπ0 : algebraMap K L π ≠ 0) (s : ℤ) [NeZero r]
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = r) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.mk (standardBlockEndCSA e π hπ0 s hσ hr)))) =
      ((-s / r : ℚ) : AddCircle (1 : ℚ)) := by
  have : FiniteDimensional K (fixedField (Subgroup.zpowers (σ ^ r))) :=
    e.symm.toLinearEquiv.finiteDimensional
  have : IsGalois K (fixedField (Subgroup.zpowers (σ ^ r))) := IsGalois.of_algEquiv e.symm
  have hφ : ∀ x, x ∈ Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F)) := fun x ↦ by
    rw [zpowers_frobeniusAlgEquiv]
    exact Subgroup.mem_top x
  have hg := mem_zpowers_autCongr_frobenius (K := K) (F := F) e
  have hclass : BrauerGroup.mk (standardBlockEndCSA e π hπ0 s hσ hr) =
      BrauerGroup.crossedProductClass (TwoCocycle.cyclic hφ (π ^ (-s))) := by
    rw [BrauerGroup.crossedProductClass_eq_of_algEquiv (TwoCocycle.cyclic hφ (π ^ (-s)))
        (TwoCocycle.cyclic hg (π ^ (-s))) e.symm
        fun x y ↦ (TwoCocycle.cyclic_toFun_autCongr hφ e.symm hg _ x y).symm,
      BrauerGroup.crossedProductClass_def]
    exact BrauerGroup.mk_eq_mk_of_algEquiv
      ((standardBlockEndCSAEquiv e π hπ0 s hσ hr).trans
        (crossedProductEquivEnd e π hπ0 s hσ hr).symm)
  rw [hclass, invMap_crossedProductClass_cyclic_frobeniusAlgEquiv, map_zpow,
    (isUniformizer_def π).1 hπ, hr]
  simp

/-- Sign check: the endomorphism algebra of `D(-1,3)` has invariant `1/3`. -/
example {π : Kˣ} (hπ : IsUniformizer K π) (hπ0 : algebraMap K L π ≠ 0)
    (e : fixedField (Subgroup.zpowers (σ ^ 3)) ≃ₐ[K] F)
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = 3) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.mk (standardBlockEndCSA e π hπ0 (-1) hσ hr)))) =
      ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using invMap_standardBlockEndCSA e hπ hπ0 (-1) hσ hr

/-- Sign check: the endomorphism algebra of `D(1,3)` has invariant `-1/3`. -/
example {π : Kˣ} (hπ : IsUniformizer K π) (hπ0 : algebraMap K L π ≠ 0)
    (e : fixedField (Subgroup.zpowers (σ ^ 3)) ≃ₐ[K] F)
    (hσ : ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : L) = σ x)
    (hr : Module.finrank K F = 3) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul
        (BrauerGroup.mk (standardBlockEndCSA e π hπ0 1 hσ hr)))) =
      ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using invMap_standardBlockEndCSA e hπ hπ0 1 hσ hr

end FixedField

/-- The hypotheses of `invMap_standardBlockEndCSA` hold when the coefficient field is `F` itself
and `σ` is its arithmetic Frobenius: then `σ ^ r = 1`, and the field it fixes is all of `F`. -/
theorem exists_fixedField_frobeniusAlgEquiv_pow_algEquiv {r : ℕ}
    (hr : Module.finrank K F = r) :
    ∃ e : fixedField (Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F) ^ r)) ≃ₐ[K] F,
      ∀ x, (e.symm (frobeniusAlgEquiv (K := K) (L := F) (e x)) : F) =
        frobeniusAlgEquiv (K := K) (L := F) x := by
  have hσ : frobeniusAlgEquiv (K := K) (L := F) ^ r = 1 := by
    rw [← hr, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have htop : fixedField (Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := F) ^ r)) = ⊤ := by
    rw [hσ, Subgroup.zpowers_one_eq_bot, fixedField_bot]
  exact ⟨(equivOfEq htop).trans topEquiv, fun x ↦ rfl⟩

end FiniteIsocrystal

end TauCeti

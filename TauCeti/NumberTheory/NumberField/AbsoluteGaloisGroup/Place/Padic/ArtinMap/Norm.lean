/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension

/-!
# Norm functoriality in the decomposition group

Adapted from the use of `localArtin_localNorm` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain NumberField ValuativeRel
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

private def separableClosureToAlgebraicClosure (K : Type) [Field K] [CharZero K] :
    SeparableClosure K ≃ₐ[K] AlgebraicClosure K :=
  AlgEquiv.ofBijective (separableClosure K (AlgebraicClosure K)).val
    ⟨Subtype.val_injective, fun x ↦
      ⟨⟨x, (Algebra.IsSeparable.isSeparable K x)⟩, rfl⟩⟩

variable (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
  [FiniteDimensional K L] [ValuativeRel K] [ValuativeRel L]
  [TopologicalSpace K] [TopologicalSpace L] [IsNonarchimedeanLocalField K]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L]

/-- Norm functoriality read through any identification of algebraic closures over the base.
Two identifications differ by a base Galois automorphism, whose conjugation is trivial on
the abelianization. -/
theorem geometricArtinMap_norm_of_intertwines
    (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (he : ∀ x : K, e (algebraMap L (AlgebraicClosure L) (algebraMap K L x)) =
      algebraMap K (AlgebraicClosure K) x)
    (y : Lˣ) (τ : Field.absoluteGaloisGroup L) (σ : Field.absoluteGaloisGroup K)
    (hτσ : ∀ x, (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ) (e x) =
      e ((show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from τ) x))
    (hy : (τ : Field.absoluteGaloisGroupAbelianization L) = geometricArtinMap L y) :
    (σ : Field.absoluteGaloisGroupAbelianization K) =
      geometricArtinMap K (Algebra.normUnits K y) := by
  let aK := separableClosureToAlgebraicClosure K
  let aL := separableClosureToAlgebraicClosure L
  let i : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let f := (aL.toRingEquiv.symm.trans (separableClosureRingEquiv K L i)).trans aK.toRingEquiv
  have hf (x : K) :
      f (algebraMap L (AlgebraicClosure L) (algebraMap K L x)) =
        algebraMap K (AlgebraicClosure K) x := by
    change aK (separableClosureRingEquiv K L i
      (aL.symm (algebraMap L (AlgebraicClosure L) (algebraMap K L x)))) = _
    rw [aL.symm.commutes, separableClosureRingEquiv_algebraMap, i.commutes, aK.commutes]
  let g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
    AlgEquiv.ofCommutes (f.symm.trans e) fun x ↦ by
      have hx : f.symm (algebraMap K (AlgebraicClosure K) x) =
          algebraMap L (AlgebraicClosure L) (algebraMap K L x) :=
        f.symm_apply_eq.mpr (hf x).symm
      exact (congrArg e hx).trans (he x)
  have haK (z : SeparableClosure K) : aK z = (z : AlgebraicClosure K) := rfl
  have haL (z : SeparableClosure L) : aL z = (z : AlgebraicClosure L) := rfl
  let τK : Field.absoluteGaloisGroup K := absoluteGaloisGroupExtend K L i τ
  let τK' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := τK
  let τ' : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := τ
  let σ' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
  have hact (z : AlgebraicClosure L) :
      τK' (f z) = f (τ' z) := by
    obtain ⟨w, rfl⟩ := aL.surjective z
    have hfw (w : SeparableClosure L) :
        f (aL w) = aK (separableClosureRingEquiv K L i w) := by
      change aK (separableClosureRingEquiv K L i (aL.symm (aL w))) = _
      rw [aL.symm_apply_apply]
    calc
      τK' (f (aL w)) = τK' (aK (separableClosureRingEquiv K L i w)) := congrArg τK' (hfw w)
      _ = aK (separableClosureRingEquiv K L i (absoluteGaloisGroupRestrictEquiv L τ w)) := by
        rw [haK, haK, ← coe_absoluteGaloisGroupRestrictEquiv_apply K]
        exact congrArg Subtype.val
          (absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L i τ w)
      _ = _ := by
        rw [← hfw, haL, haL]
        exact congrArg f (coe_absoluteGaloisGroupRestrictEquiv_apply L τ' w)
  have hcomm : σ' * g = g * τK' := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := f.surjective z
    change σ' (e (f.symm (f x))) = e (f.symm (τK' (f x)))
    rw [hact, f.symm_apply_apply, f.symm_apply_apply, hτσ]
  let q : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroupAbelianization K :=
    QuotientGroup.mk' _
  let gG : Field.absoluteGaloisGroup K := g
  have hb : q (σ * gG) = q (gG * τK) := congrArg q hcomm
  rw [map_mul, map_mul, mul_comm (q gG)] at hb
  exact (mul_right_cancel hb).trans (geometricArtinMap_norm L i y τ hy)

end TauCeti.ClassFieldTheory

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable (E F : Type) {Ω : Type*} [Field E] [Field F] [NumberField E] [NumberField F]
  [Field Ω] [Algebra E F] [Algebra E Ω] [Algebra F Ω] [IsScalarTower E F Ω]
  [Normal E Ω] [Normal F Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
  (e : Ω →+* PadicAlgCl p)

local notation "v" => RingHom.padicPrime (RingHom.comp e (algebraMap E Ω)) p
local notation "w" => RingHom.padicPrime (RingHom.comp e (algebraMap F Ω)) p
local notation "Eᵥ" => HeightOneSpectrum.adicCompletion E v
local notation "F𝓌" => HeightOneSpectrum.adicCompletion F w
local notation "A" => ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e

omit [Normal E Ω] [Normal F Ω] [IsAlgClosed Ω] in
/-- The places induced by one embedding of the ambient field into the local algebraic closure
lie over one another. -/
theorem induced_padicPrime_liesOver :
    Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal v) := by
  have hv : ValuationSubring.LiesOver A v :=
    ValuationSubring.liesOver_comap_integerValuationSubring p e rfl
  have hw : ValuationSubring.LiesOver A w :=
    ValuationSubring.liesOver_comap_integerValuationSubring p e rfl
  have huv : (w).under (𝓞 E) = v :=
    ValuationSubring.LiesOver.unique A (hw.under (K := E)) hv
  exact ⟨(congrArg HeightOneSpectrum.asIdeal huv).symm⟩

/-- The local Artin symbol of a norm from the completion upstairs is the restriction of
the upstairs symbol, in the abelianization of the decomposition group downstairs. -/
theorem geometricArtinMapAt_norm (y : F𝓌ˣ) (t : ValuationSubring.decompositionSubgroup F A)
    (ht : geometricArtinMapAt F e y = (t : TopologicalAbelianization _)) :
    let _ : Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal v) :=
    induced_padicPrime_liesOver E F e
    geometricArtinMapAt E e (Algebra.normUnits Eᵥ y) =
      (⟨t.val.restrictScalars E,
        (ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff A t.val).2 t.property⟩ :
        ValuationSubring.decompositionSubgroup E A) := by
  let _ : Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal v) :=
    induced_padicPrime_liesOver E F e
  let _ : ValuativeExtension Eᵥ F𝓌 := ValuativeExtension.of_continuous_algebraMap (by
    rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    exact (v).continuous_adicCompletionExtension E F w)
  let s : ValuationSubring.decompositionSubgroup E A := ⟨t.val.restrictScalars E,
    (ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff A t.val).2 t.property⟩
  let jE := absoluteGaloisGroupEquivDecompositionSubgroup E e
  let jF := absoluteGaloisGroupEquivDecompositionSubgroup F e
  let σG : Field.absoluteGaloisGroup Eᵥ := jE.symm s
  let τG : Field.absoluteGaloisGroup F𝓌 := jF.symm t
  let σ : AlgebraicClosure Eᵥ ≃ₐ[Eᵥ] AlgebraicClosure Eᵥ := σG
  let τ : AlgebraicClosure F𝓌 ≃ₐ[F𝓌] AlgebraicClosure F𝓌 := τG
  have hσ : jE σG = s := jE.apply_symm_apply s
  have hτ : jF τG = t := jF.apply_symm_apply t
  have hy : (τG : Field.absoluteGaloisGroupAbelianization F𝓌) =
      ClassFieldTheory.geometricArtinMap F𝓌 y := by
    apply jF.topologicalAbelianizationCongr.injective
    rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk, hτ,
      ← geometricArtinMapAt_apply, ht]
  let ιE := algebraicClosureEquiv E e
  let ιF := algebraicClosureEquiv F e
  let α : AlgebraicClosure F𝓌 ≃+* AlgebraicClosure Eᵥ :=
    ιF.toRingEquiv.trans ιE.toRingEquiv.symm
  have hcompletion :
      ((e.comp (algebraMap F Ω)).adicCompletionExtension p).comp (algebraMap Eᵥ F𝓌) =
        (e.comp (algebraMap E Ω)).adicCompletionExtension p := by
    apply RingHom.eq_adicCompletionExtension_of_continuous
    · exact ((e.comp (algebraMap F Ω)).continuous_adicCompletionExtension p).comp
        (by
          rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
          exact (v).continuous_adicCompletionExtension E F w)
    · intro x
      change ((e.comp (algebraMap F Ω)).adicCompletionExtension p)
        (algebraMap Eᵥ F𝓌 (algebraMap E Eᵥ x)) = e (algebraMap E Ω x)
      rw [HeightOneSpectrum.algebraMap_adicCompletionExtension_algebraMap,
        ← RingHom.coe_adicCompletionAlgHom]
      exact ((e.comp (algebraMap F Ω)).adicCompletionAlgHom_algebraMap p
        (algebraMap E F x)).trans (congrArg e (IsScalarTower.algebraMap_apply E F Ω x).symm)
  have hα (x : Eᵥ) : α (algebraMap F𝓌 (AlgebraicClosure F𝓌) (algebraMap Eᵥ F𝓌 x)) =
      algebraMap Eᵥ (AlgebraicClosure Eᵥ) x := by
    apply ιE.injective
    change ιE (ιE.symm (ιF _)) = ιE _
    rw [ιE.apply_symm_apply]
    simp only [ιF, ιE, algebraicClosureEquiv_algebraMap, RingHom.coe_adicCompletionAlgHom]
    exact (RingHom.comp_apply _ _ _).symm.trans (DFunLike.congr_fun hcompletion x)
  let σp : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := decompositionSubgroupEquiv E e s
  let τp : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := decompositionSubgroupEquiv F e t
  have hp : (σp : PadicAlgCl p → PadicAlgCl p) = τp :=
    (e.denseRange_padicAlgCl).equalizer (AlgEquiv.continuous_padicAlgCl _)
      (AlgEquiv.continuous_padicAlgCl _) (funext fun x ↦ by
        simp only [Function.comp_apply, σp, τp, decompositionSubgroupEquiv_apply_apply]
        rfl)
  have hατ (z : AlgebraicClosure F𝓌) : σ (α z) = α (τ z) := by
    apply ιE.injective
    change ιE (σ (ιE.symm (ιF z))) = ιE (ιE.symm (ιF (τ z)))
    rw [ιE.apply_symm_apply]
    calc
      _ = σp (ιF z) := by
        dsimp only [σp]
        rw [← hσ, coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
        exact (AlgEquiv.restrictScalarsAutCongr_apply_apply _ ιE σ (ιF z)).symm
      _ = τp (ιF z) := congrFun hp _
      _ = _ := by
        dsimp only [τp]
        rw [← hτ, coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
        exact (AlgEquiv.restrictScalarsAutCongr_apply_apply _ ιF τ (ιF z)).trans
          (congrArg (fun x ↦ ιF (τ x)) (ιF.symm_apply_apply z))
  change geometricArtinMapAt E e (Algebra.normUnits Eᵥ y) = (s : TopologicalAbelianization _)
  rw [geometricArtinMapAt_eq_mk E e
    (ClassFieldTheory.geometricArtinMap_norm_of_intertwines Eᵥ F𝓌 α hα y τG σG hατ hy), hσ]

end TauCeti.PadicAlgCl

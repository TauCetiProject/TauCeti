/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.LocalProperties.Semilocal
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Local equations of effective Cartier ideals over finite morphisms

An effective Cartier ideal has a single regular equation above an affine neighborhood of
each point of the target of a finite morphism.

Reference: The Stacks Project, Tag 0BUT.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct Pointwise

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} {I : X.IdealSheafData}

private theorem exists_principal_map_at_basePrime (hI : I.IsEffectiveCartier)
    (f : X ⟶ Y) [IsFinite f] (U : Y.affineOpens)
    (p : Ideal Γ(Y, U)) [p.IsPrime] :
    letI := (f.app U.val).hom.toAlgebra
    let B := Localization.AtPrime p ⊗[Γ(Y, U)] Γ(X, f ⁻¹ᵁ U.val)
    letI : Algebra Γ(X, f ⁻¹ᵁ U.val) B := Algebra.TensorProduct.rightAlgebra
    ∃ a : B, (I.ideal ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩).map
      (algebraMap Γ(X, f ⁻¹ᵁ U.val) B) = Ideal.span {a} := by
  let R := Γ(Y, U)
  let A := Γ(X, f ⁻¹ᵁ U.val)
  let : Algebra R A := (f.app U.val).hom.toAlgebra
  let : Module.Finite R A := f.finite_app U.val U.property
  let B := Localization.AtPrime p ⊗[R] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) B :=
    IsLocalization.tensorRight (Localization.AtPrime p) p.primeCompl
  have : Finite (MaximalSpectrum B) :=
    TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite (Localization.AtPrime p)
  let V : X.affineOpens := ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩
  let ψ : A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  have : Flat (Spec.map ψ) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat B (Algebra.algebraMapSubmonoid A p.primeCompl)))
  have : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  have hcart := hI.comap (Spec.map ψ ≫ V.property.fromSpec)
  rw [I.comap_SpecMap_fromSpec_eq_ofIdealTop V.property ψ] at hcart
  exact Ideal.exists_eq_span_singleton_of_finite_maximalSpectrum _ fun q _ ↦
    let ⟨a, _, ha⟩ := hcart.exists_map_algebraMap_eq_span_singleton q
    ⟨a, ha⟩

/-- An effective Cartier ideal has a regular equation on the inverse image of some affine
neighborhood of every point of the target of a finite morphism. -/
theorem IsEffectiveCartier.exists_principal_preimage (hI : I.IsEffectiveCartier)
    (f : X ⟶ Y) [IsFinite f] (y : Y) :
    ∃ U : Y.affineOpens, y ∈ U.val ∧
      ∃ a : Γ(X, f ⁻¹ᵁ U.val), IsSMulRegular Γ(X, f ⁻¹ᵁ U.val) a ∧
        I.ideal ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩ = Ideal.span {a} := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  let R := Γ(Y, U)
  let A := Γ(X, f ⁻¹ᵁ U)
  let : Algebra R A := (f.app U).hom.toAlgebra
  let : Module.Finite R A := f.finite_app U hU
  let p := (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  let B := Localization.AtPrime p ⊗[R] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) B :=
    IsLocalization.tensorRight (Localization.AtPrime p) p.primeCompl
  let V : X.affineOpens := ⟨f ⁻¹ᵁ U, hU.preimage f⟩
  obtain ⟨a, ha⟩ := exists_principal_map_at_basePrime hI f ⟨U, hU⟩ p
  obtain ⟨b, hb, hspan⟩ := (I.ideal V).exists_mem_map_eq_span_singleton
    (Algebra.algebraMapSubmonoid A p.primeCompl) ha
  obtain ⟨r, hr, hmul⟩ := Ideal.exists_mem_mul_mem_of_map_le_algebra p.primeCompl (hI.fg_ideal V)
    (hspan.le.trans_eq (by rw [Ideal.map_span, Set.image_singleton]))
  let W := Y.affineBasicOpen (U := ⟨U, hU⟩) r
  have hyW : y ∈ W.val := (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hy⟩ r).mpr hr
  let a' : A := f.app U r
  have hW : f ⁻¹ᵁ W.val = X.basicOpen a' := f.preimage_basicOpen r
  let hWV : f ⁻¹ᵁ W.val ≤ V.val := f.preimage_mono (Y.basicOpen_le r)
  let ψ := (X.presheaf.map (homOfLE hWV).op).hom
  have hu : IsUnit (ψ a') := (X.isUnit_res_iff_le_basicOpen hWV a').mpr hW.le
  have hmap : I.ideal ⟨f ⁻¹ᵁ W.val, W.property.preimage f⟩ = Ideal.span {ψ b} := by
    rw [← I.map_ideal hWV]
    refine Ideal.map_eq_span_singleton_of_isUnit ψ hb ?_ hu
    rintro x hx
    obtain ⟨b', hb', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact hmul b' hb'
  exact ⟨W, hyW, ψ b, hI.isSMulRegular_of_ideal_eq_span_singleton hmap, hmap⟩

end AlgebraicGeometry.Scheme.IdealSheafData

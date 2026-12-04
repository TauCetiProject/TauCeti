/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FiniteMorphism
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Norm.Basic

/-!
# Norms of effective Cartier ideals along finite locally free morphisms

Along finite locally free morphisms the norm of an effective Cartier ideal is effective
Cartier, and the norm carries products of effective Cartier ideals to products.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} {I : X.IdealSheafData}

/-- The norm of an effective Cartier ideal along a finite locally free morphism is
effective Cartier. -/
theorem IsEffectiveCartier.normIdeal (hI : I.IsEffectiveCartier) (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] : (I.normIdeal f).IsEffectiveCartier :=
  I.isEffectiveCartier_normIdeal_of_cover f (hI.exists_principal_preimage f)

/-- The norm of a product of effective Cartier ideals is the product of their norms. -/
theorem IsEffectiveCartier.normIdeal_mul (hI : I.IsEffectiveCartier) {J : X.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    (I * J).normIdeal f = I.normIdeal f * J.normIdeal f := by
  apply I.normIdeal_mul_of_cover J f
  intro y
  obtain ⟨U, hyU, a, _, ha⟩ := hI.exists_principal_preimage f y
  obtain ⟨V, hyV, b, _, hb⟩ := hJ.exists_principal_preimage f y
  obtain ⟨W, hW, hyW, hWUV⟩ := exists_isAffineOpen_mem_and_subset
    (x := y) (U := U.val ⊓ V.val) ⟨hyU, hyV⟩
  let U' : X.affineOpens := ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩
  let V' : X.affineOpens := ⟨f ⁻¹ᵁ V.val, V.property.preimage f⟩
  let W' : X.affineOpens := ⟨f ⁻¹ᵁ W, hW.preimage f⟩
  have hWU : W'.val ≤ U'.val := f.preimage_mono (hWUV.trans inf_le_left)
  have hWV : W'.val ≤ V'.val := f.preimage_mono (hWUV.trans inf_le_right)
  have ha' := I.ideal_eq_span_singleton_of_le (U := U') (V := W') hWU ha
  have hb' := J.ideal_eq_span_singleton_of_le (U := V') (V := W') hWV hb
  exact ⟨⟨W, hW⟩, hyW, _, _, ha', hb'⟩

end AlgebraicGeometry.Scheme.IdealSheafData

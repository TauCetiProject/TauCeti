/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.RepresentationTheory.Compact.CoefficientReconstruction
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Reconstructing algebraic modular forms from their scalar coefficients

At compact infinity, a continuous automorphic function fixed by the right convolution for a
unit matrix coefficient determines an algebraic modular form. The inverse takes a vector-valued
Haar integral on each archimedean slice. A finite right level of the scalar function is still
a level of the reconstructed form. No volume formula for the adelic quotient is needed.

This is the reconstruction in `New.Space.toAlgForm` in
`Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh); see also Gross,
*Algebraic modular forms*.
-/

public section

open MeasureTheory Module NumberField Representation
open scoped InnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  [CompactSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

local notation "H" => infiniteAdelicUnitaryGroup E s
local notation "Gf" => finiteAdelicUnitaryGroup E ι
local notation "G" => adelicUnitaryGroup E s
local notation "infPart" => adelicUnitaryGroup.infinitePart E s
local notation "finPart" => adelicUnitaryGroup.finitePart E s
local notation "ofInf" => adelicUnitaryGroup.ofInfinite E s
local notation "ofFin" => adelicUnitaryGroup.ofFinite E s

/-- The coefficient of `v` on each archimedean slice recovers the original vector-valued
function by a Haar integral when `v` is a unit vector. -/
theorem _root_.ContRepresentation.finrank_smul_integral_adelicFunction_smul
    (π : ContRepresentation ℂ H W) (hπ : Continuous π) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) (v : W) (φ : Gf → W) (g : Gf) :
    (finrank ℂ W : ℂ) • (∫ z, adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap
      φ (ofFin g * ofInf z) • π z v ∂haarProb H) = ⟪v, v⟫_ℂ • φ g := by
  simpa only [adelicFunction_apply, map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, ContRepresentation.toRepresentation_apply, ← hu.inner_map_left] using
    π.finrank_smul_integral_inner_smul hπ hu hi v (φ g)

private theorem integral_coefficient_mul_eq (π : ContRepresentation ℂ H W)
    (hπ : Continuous π) (hu : π.IsUnitary) (v : W) {F : G → ℂ} (hF : Continuous F) (g : G) :
    (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) =
      ⟪π (infPart g) v,
        (finrank ℂ W : ℂ) • (∫ z, F (ofFin (finPart g) * ofInf z) • π z v ∂haarProb H)⟫_ℂ := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have heq (z : H) : g * ofInf z = ofFin (finPart g) * ofInf (infPart g * z) := by
    apply Subtype.ext
    apply Prod.ext <;> simp [adelicUnitaryGroup.coe_ofFinite, adelicUnitaryGroup.coe_ofInfinite,
      adelicUnitaryGroup.coe_infinitePart, adelicUnitaryGroup.coe_finitePart]
  have hc := hF.comp ((adelicUnitaryGroup.continuous_ofInfinite s).const_mul (ofFin (finPart g)))
  rw [inner_smul_right]
  exact congrArg ((finrank ℂ W : ℂ) * ·) (by
    simpa only [heq, Function.comp_apply] using π.integral_inner_mul_eq_inner_integral hπ hu v
      (hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact) (infPart g))

private theorem existsUnique_algebraicModularForm_of_coefficient_convolution_eq
    (V : FramedHermitianSpace E s) (π : ContRepresentation ℂ H W) (hπ : Continuous π)
    (hu : π.IsUnitary) (hi : Representation.IsIrreducible π.toRepresentation)
    {v : W} (hv : ‖v‖ = 1) {F : G → ℂ} (hF : Continuous F)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup Gf) (hK : ∀ k ∈ K, ∀ g, F (g * ofFin k) = F g)
    (hfix : ∀ g, (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) = F g) :
    ∃! φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ.val.val = F := by
  let φ (g : Gf) := (finrank ℂ W : ℂ) • (∫ z, F (ofFin g * ofInf z) • π z v ∂haarProb H)
  have he (g : G) : F g = ⟪π (infPart g) v, φ (finPart g)⟫_ℂ :=
    (hfix g).symm.trans (integral_coefficient_mul_eq π hπ hu v hF g)
  have hinj : Function.Injective (fun w : W ↦ fun z : H ↦ ⟪π z v, w⟫_ℂ) := by
    intro x y h
    have hvv : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
    simpa only [π.finrank_smul_integral_inner_smul hπ hu hi, hvv, one_smul] using
      congrArg (fun f : H → ℂ ↦ (finrank ℂ W : ℂ) • ∫ z, f z • π z v ∂haarProb H) h
  -- Compare the scalar functions at archimedean arguments differing by the rational action.
  have hcov : φ ∈ coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation) := by
    refine (V.mem_coindV_finiteRationalEmbedding_iff _).2 fun γ hγ g ↦ hinj ?_
    funext z
    have h := hΓ γ hγ (ofFin g * ofInf ((infPart γ)⁻¹ * z))
    rw [he (γ * _), he (ofFin g * ofInf ((infPart γ)⁻¹ * z))] at h
    simpa only [map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
      adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
      adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one, mul_inv_cancel_left,
      hu.inner_map_right, ContRepresentation.toRepresentation_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
  have hφK (k : K) (g : Gf) : φ (g * k) = φ g := by
    apply hinj
    funext z
    have h := hK k k.property (ofFin g * ofInf z)
    rw [he (_ * ofFin _), he (ofFin g * ofInf z)] at h
    simpa only [map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
      adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
      adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one] using h
  refine ⟨⟨⟨φ, hcov⟩, ?_⟩, ?_, ?_⟩
  · exact (V.mem_algebraicModularFormsOfLevel_iff _).2
      ⟨(V.mem_algebraicModularForms_iff _).2 ⟨K, fun k hk g ↦ hφK ⟨k, hk⟩ g⟩,
        fun k g ↦ by simpa only [MonoidHom.one_apply, one_smul] using hφK ⟨k, k.property⟩ g⟩
  · funext g
    simpa only [adelicFunction_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      ContRepresentation.toRepresentation_apply, ← hu.inner_map_left] using (he g).symm
  · intro ψ hψ
    apply Subtype.ext
    apply Subtype.ext
    funext g
    apply hinj
    funext z
    have h := congrFun hψ (ofFin g * ofInf z)
    rw [he] at h
    simpa only [adelicFunction_apply, map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
      adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
      adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, ContRepresentation.toRepresentation_apply, ← hu.inner_map_left] using h

/-- At compact infinity, a continuous scalar function invariant under the rational points
and an open finite level comes from a unique algebraic modular form of that level exactly
when right convolution with the normalized diagonal coefficient of `v` fixes it. The inverse
on each finite point is the Haar integral of `F(z, g) • π(z)v` times the coefficient dimension. -/
theorem coefficient_convolution_eq_iff_existsUnique_algebraicModularForm
    (V : FramedHermitianSpace E s) (π : ContRepresentation ℂ H W) (hπ : Continuous π)
    (hu : π.IsUnitary) (hi : Representation.IsIrreducible π.toRepresentation)
    {v : W} (hv : ‖v‖ = 1) {F : G → ℂ} (hF : Continuous F)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup Gf) (hK : ∀ k ∈ K, ∀ g, F (g * ofFin k) = F g) :
    (∀ g, (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) = F g) ↔
    ∃! φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ.val.val = F := by
  refine ⟨existsUnique_algebraicModularForm_of_coefficient_convolution_eq
    V π hπ hu hi hv hF hΓ K hK, fun ⟨φ, hφ, _⟩ g ↦ ?_⟩
  have hvv : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  rw [integral_coefficient_mul_eq π hπ hu v hF, ← hφ,
    π.finrank_smul_integral_adelicFunction_smul hπ hu hi, hvv, one_smul]
  simp only [adelicFunction_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    ContRepresentation.toRepresentation_apply, hu.inner_map_left]

end TauCeti.FramedHermitianSpace

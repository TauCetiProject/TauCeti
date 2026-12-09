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

At compact infinity, an automorphic function fixed by the right convolution for a unit matrix
coefficient determines an algebraic modular form. The inverse, `adelicReconstruction`, takes a
vector-valued Haar integral on each archimedean slice. A finite right level of the scalar
function is still a level of the reconstructed form. The scalar function only has to be
integrable on each archimedean slice.

## Main results

* `ContRepresentation.adelicReconstruction`: the vector-valued function on the finite adelic
  points recovered from a scalar function by Haar integration on archimedean slices.
* `ContRepresentation.adelicReconstruction_adelicFunction` and
  `ContRepresentation.adelicFunction_adelicReconstruction`: for a unit coefficient vector it is a
  left inverse of `adelicFunction`, and a right inverse on the functions fixed by the coefficient
  convolution.
* `TauCeti.FramedHermitianSpace.exists_val_eq_adelicReconstruction`: such a function, invariant
  under the rational points and an open level, is the reconstruction of a form of that level.
* `TauCeti.FramedHermitianSpace.coefficient_convolution_eq_iff_existsUnique_algebraicModularForm`:
  a scalar function invariant under the rational points and an open level comes from a unique
  algebraic modular form of that level exactly when the coefficient convolution fixes it.

## Provenance

This is the reconstruction in `New.Space.toAlgForm` in
`Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh) (Apache 2.0, Copyright
2026 Anthropic, PBC); see also Gross, *Algebraic modular forms*. The statements and proofs
started from TauCetiProject/TauCeti#50868 by sqrt-of-2.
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

omit [CompactSpace H] [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℂ W] in
/-- The scalar coefficient of `φ` with `v` at `g` is the matrix coefficient
`⟪π(g_∞) v, φ(g_f)⟫`. -/
theorem _root_.ContRepresentation.adelicFunction_innerSL_apply (π : ContRepresentation ℂ H W)
    (hu : π.IsUnitary) (v : W) (φ : Gf → W) (g : G) :
    adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ g =
      ⟪π (infPart g) v, φ (finPart g)⟫_ℂ := by
  simp only [adelicFunction_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    ContRepresentation.toRepresentation_apply, ← hu.inner_map_left]

omit [CompactSpace H] [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℂ W] in
/-- On the slice through a finite point `g`, the scalar coefficient of `φ` with `v` is the
matrix coefficient `z ↦ ⟪π z v, φ g⟫`. -/
theorem _root_.ContRepresentation.adelicFunction_innerSL_ofFinite_mul_ofInfinite
    (π : ContRepresentation ℂ H W) (hu : π.IsUnitary) (v : W) (φ : Gf → W) (g : Gf) (z : H) :
    adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ (ofFin g * ofInf z) =
      ⟪π z v, φ g⟫_ℂ := by
  simp only [π.adelicFunction_innerSL_apply hu, map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one]

omit [CompactSpace H] [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℂ W] in
/-- For a nonzero vector `v`, taking scalar coefficients with `v` is injective: on each
archimedean slice they are the coefficients against the orbit of `v`. -/
theorem _root_.ContRepresentation.adelicFunction_innerSL_injective
    (π : ContRepresentation ℂ H W) (hu : π.IsUnitary) [π.toRepresentation.IsIrreducible]
    {v : W} (hv : v ≠ 0) :
    Function.Injective (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap :
      (Gf → W) → G → ℂ) := by
  intro φ ψ h
  funext g
  refine Representation.inner_orbit_right_injective π.toRepresentation hv (funext fun z ↦ ?_)
  simpa only [π.adelicFunction_innerSL_ofFinite_mul_ofInfinite hu,
    ContRepresentation.toRepresentation_apply] using congrFun h (ofFin g * ofInf z)

/-- The function on the finite adelic points reconstructed from a scalar function `F` and a
coefficient vector `v`: at `g`, the Haar integral of `F(g, z) • π(z)v` over the archimedean
slice, times the coefficient dimension. -/
noncomputable def _root_.ContRepresentation.adelicReconstruction (π : ContRepresentation ℂ H W)
    (v : W) (F : G → ℂ) (g : Gf) : W :=
  (finrank ℂ W : ℂ) • ∫ z, F (ofFin g * ofInf z) • π z v ∂haarProb H

omit [FiniteDimensional ℂ W] in
theorem _root_.ContRepresentation.adelicReconstruction_apply (π : ContRepresentation ℂ H W)
    (v : W) (F : G → ℂ) (g : Gf) :
    π.adelicReconstruction v F g =
      (finrank ℂ W : ℂ) • ∫ z, F (ofFin g * ofInf z) • π z v ∂haarProb H := by
  rw [ContRepresentation.adelicReconstruction]

/-- The coefficient of `v` on each archimedean slice recovers the original vector-valued
function by a Haar integral. -/
theorem _root_.ContRepresentation.finrank_smul_integral_adelicFunction_smul
    (π : ContRepresentation ℂ H W) (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) (v : W) (φ : Gf → W) (g : Gf) :
    (finrank ℂ W : ℂ) • (∫ z, adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap
      φ (ofFin g * ofInf z) • π z v ∂haarProb H) = ⟪v, v⟫_ℂ • φ g := by
  simpa only [π.adelicFunction_innerSL_ofFinite_mul_ofInfinite hu] using
    π.finrank_smul_integral_inner_smul hπ hu hi v (φ g)

/-- For a unit vector `v`, `adelicReconstruction` inverts taking scalar coefficients with `v`. -/
theorem _root_.ContRepresentation.adelicReconstruction_adelicFunction
    (π : ContRepresentation ℂ H W) (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) {v : W} (hv : ‖v‖ = 1)
    (φ : Gf → W) :
    π.adelicReconstruction v (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ) =
      φ := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  funext g
  simpa only [ContRepresentation.adelicReconstruction_apply, hvv, one_smul] using
    π.finrank_smul_integral_adelicFunction_smul hπ hu hi v φ g

private theorem integral_coefficient_mul_eq (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary) (v : W) {F : G → ℂ}
    (hF : ∀ g : Gf, Integrable (fun z ↦ F (ofFin g * ofInf z)) (haarProb H)) (g : G) :
    (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) =
      ⟪π (infPart g) v, π.adelicReconstruction v F (finPart g)⟫_ℂ := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have heq (z : H) : g * ofInf z = ofFin (finPart g) * ofInf (infPart g * z) := by
    apply Subtype.ext
    apply Prod.ext <;> simp [adelicUnitaryGroup.coe_ofFinite, adelicUnitaryGroup.coe_ofInfinite,
      adelicUnitaryGroup.coe_infinitePart, adelicUnitaryGroup.coe_finitePart]
  rw [ContRepresentation.adelicReconstruction_apply, inner_smul_right]
  exact congrArg ((finrank ℂ W : ℂ) * ·) (by
    simpa only [heq] using π.integral_inner_mul_eq_inner_integral hu
      (hπ v).aestronglyMeasurable_of_compactSpace (hF (finPart g)) (infPart g))

/-- If right convolution with the normalized diagonal coefficient of `v` fixes `F`, then `F` is
the scalar coefficient with `v` of its reconstruction. -/
theorem _root_.ContRepresentation.adelicFunction_adelicReconstruction
    (π : ContRepresentation ℂ H W) (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (v : W) {F : G → ℂ} (hF : ∀ g : Gf, Integrable (fun z ↦ F (ofFin g * ofInf z)) (haarProb H))
    (hfix : ∀ g, (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) = F g) :
    adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap (π.adelicReconstruction v F) =
      F := by
  funext g
  rw [π.adelicFunction_innerSL_apply hu, ← integral_coefficient_mul_eq π hπ hu v hF g, hfix]

/-- **Reconstruction gives an algebraic modular form.** If right convolution with the normalized
diagonal coefficient of a unit vector `v` fixes `F`, and `F` is invariant under the rational
points and the open level `K`, then the reconstruction of `F` is an algebraic modular form of
level `K`. -/
theorem exists_val_eq_adelicReconstruction (V : FramedHermitianSpace E s)
    (π : ContRepresentation ℂ H W) (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) {v : W} (hv : ‖v‖ = 1) {F : G → ℂ}
    (hF : ∀ g : Gf, Integrable (fun z ↦ F (ofFin g * ofInf z)) (haarProb H))
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup Gf) (hK : ∀ k ∈ K, ∀ g, F (g * ofFin k) = F g)
    (hfix : ∀ g, (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) = F g) :
    ∃ φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      φ.val.val = π.adelicReconstruction v F := by
  let φ := π.adelicReconstruction v F
  have hφ := π.adelicFunction_adelicReconstruction hπ hu v hF hfix
  have he (g : G) : F g = ⟪π (infPart g) v, φ (finPart g)⟫_ℂ := by
    rw [← π.adelicFunction_innerSL_apply hu, hφ]
  have := hi
  have hv₀ : v ≠ 0 := by rw [← norm_ne_zero_iff, hv]; exact one_ne_zero
  have hinj := Representation.inner_orbit_right_injective π.toRepresentation hv₀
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
  -- Right translation by the level fixes `F`, hence fixes `φ` by injectivity of coefficients.
  have hφK (k : K) : (fun g ↦ φ (g * k)) = φ := by
    refine π.adelicFunction_innerSL_injective hu hv₀ (funext fun g ↦ ?_)
    rw [← adelicFunction_mul_ofFinite, hφ, hK k k.property]
  refine ⟨⟨⟨φ, hcov⟩, (V.mem_algebraicModularFormsOfLevel_iff _).2
    ⟨(V.mem_algebraicModularForms_iff _).2 ⟨K, fun k hk g ↦ congrFun (hφK ⟨k, hk⟩) g⟩,
      fun k g ↦ by
        simpa only [MonoidHom.one_apply, one_smul] using congrFun (hφK ⟨k, k.property⟩) g⟩⟩,
    rfl⟩

/-- At compact infinity, a scalar function invariant under the rational points and an open
finite level, and integrable on archimedean slices, comes from a unique algebraic modular form
of that level exactly when right convolution with the normalized diagonal coefficient of `v`
fixes it. The form is `π.adelicReconstruction v F` (`exists_val_eq_adelicReconstruction`). -/
theorem coefficient_convolution_eq_iff_existsUnique_algebraicModularForm
    (V : FramedHermitianSpace E s) (π : ContRepresentation ℂ H W)
    (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) {v : W} (hv : ‖v‖ = 1) {F : G → ℂ}
    (hF : ∀ g : Gf, Integrable (fun z ↦ F (ofFin g * ofInf z)) (haarProb H))
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup Gf) (hK : ∀ k ∈ K, ∀ g, F (g * ofFin k) = F g) :
    (∀ g, (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) = F g) ↔
    ∃! φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ.val.val = F := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_val_eq_adelicReconstruction V π hπ hu hi hv hF hΓ K hK hfix
    refine ⟨φ, ?_, fun ψ hψ ↦ ?_⟩
    · beta_reduce
      rw [hφ, π.adelicFunction_adelicReconstruction hπ hu v hF hfix]
    -- A form with the same scalar coefficients is its own reconstruction.
    refine Subtype.ext (Subtype.ext ?_)
    rw [hφ, ← π.adelicReconstruction_adelicFunction hπ hu hi hv ψ.val.val, hψ]
  · rintro ⟨φ, hφ, -⟩ g
    rw [integral_coefficient_mul_eq π hπ hu v hF, ← hφ,
      π.adelicReconstruction_adelicFunction hπ hu hi hv, ← π.adelicFunction_innerSL_apply hu]

end TauCeti.FramedHermitianSpace

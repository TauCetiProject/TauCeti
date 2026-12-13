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

Fix a finite-dimensional, strongly continuous, irreducible unitary representation `π` of the
compact archimedean unitary group and a unit vector `v`. At compact infinity, an automorphic
function fixed by right convolution with the normalized coefficient of `v` determines an
algebraic modular form. The inverse, `adelicReconstruction`, takes a vector-valued integral
against the Haar probability measure on each archimedean slice. It needs the scalar function to
be integrable on each archimedean slice and the orbit of `v` to be almost everywhere strongly
measurable. A finite right level of the scalar function is still a level of the reconstructed
form.

## Main results

* `ContRepresentation.adelicReconstruction`: the vector-valued function on the finite adelic
  points recovered from a scalar function by Haar integration on archimedean slices.
* `ContRepresentation.adelicReconstruction_adelicFunction` and
  `ContRepresentation.adelicFunction_adelicReconstruction`: for a strongly continuous,
  irreducible unitary `π` and a unit vector it is a left inverse of `adelicFunction`; for a
  unitary `π`, a measurable orbit and slice-integrable functions it is a right inverse on the
  functions fixed by the coefficient convolution.
* `TauCeti.FramedHermitianSpace.exists_val_eq_adelicReconstruction`: for such a function,
  invariant under the rational points and an open level, the reconstruction is the underlying
  function of a form of that level.
* `TauCeti.FramedHermitianSpace.coefficient_convolution_eq_iff_existsUnique_algebraicModularForm`:
  for a strongly continuous, irreducible unitary `π` and a unit vector `v`, a scalar function
  integrable on archimedean slices and invariant under the
  rational points and an open level comes from a unique algebraic modular form of that level
  exactly when the coefficient convolution fixes it.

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
/-- For a unitary representation `π`, the scalar coefficient of `φ` with `v` at `g` is the matrix
coefficient `⟪π(g_∞) v, φ(g_f)⟫`. -/
theorem _root_.ContRepresentation.adelicFunction_innerSL_apply (π : ContRepresentation ℂ H W)
    (hu : π.IsUnitary) (v : W) (φ : Gf → W) (g : G) :
    adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ g =
      ⟪π (infPart g) v, φ (finPart g)⟫_ℂ := by
  simp only [adelicFunction_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    ContRepresentation.toRepresentation_apply, ← hu.inner_map_left]

omit [CompactSpace H] [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℂ W] in
/-- For an irreducible unitary `π` and a nonzero vector `v`, taking scalar coefficients with `v`
is injective. -/
theorem _root_.ContRepresentation.adelicFunction_innerSL_injective
    (π : ContRepresentation ℂ H W) (hu : π.IsUnitary) [hi : π.toRepresentation.IsIrreducible]
    {v : W} (hv : v ≠ 0) :
    Function.Injective (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap :
      (Gf → W) → G → ℂ) := by
  intro φ ψ h
  funext g
  refine Representation.inner_orbit_right_injective π.toRepresentation hv (funext fun z ↦ ?_)
  simpa only [π.adelicFunction_innerSL_apply hu, map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one,
    ContRepresentation.toRepresentation_apply] using congrFun h (ofFin g * ofInf z)

/-- The function on the finite adelic points reconstructed from a scalar function `F` and a
coefficient vector `v`: at `g`, the integral of `F(g, z) • π(z)v` against the Haar probability
measure of the archimedean slice, times the coefficient dimension. -/
noncomputable def _root_.ContRepresentation.adelicReconstruction (π : ContRepresentation ℂ H W)
    (v : W) (F : G → ℂ) (g : Gf) : W :=
  (finrank ℂ W : ℂ) • ∫ z, F (ofFin g * ofInf z) • π z v ∂haarProb H

omit [FiniteDimensional ℂ W] in
theorem _root_.ContRepresentation.adelicReconstruction_apply (π : ContRepresentation ℂ H W)
    (v : W) (F : G → ℂ) (g : Gf) :
    π.adelicReconstruction v F g =
      (finrank ℂ W : ℂ) • ∫ z, F (ofFin g * ofInf z) • π z v ∂haarProb H := by
  rw [ContRepresentation.adelicReconstruction]

/-- For a finite-dimensional, strongly continuous, irreducible unitary representation `π` and a
unit vector `v`, `adelicReconstruction` inverts taking scalar coefficients with `v`. -/
theorem _root_.ContRepresentation.adelicReconstruction_adelicFunction
    (π : ContRepresentation ℂ H W) (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) {v : W} (hv : ‖v‖ = 1)
    (φ : Gf → W) :
    π.adelicReconstruction v (adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ) =
      φ := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  funext g
  simpa only [ContRepresentation.adelicReconstruction_apply, π.adelicFunction_innerSL_apply hu,
    map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one, hvv, one_smul] using
    π.finrank_smul_integral_inner_smul hπ hu hi v (φ g)

private theorem integral_coefficient_mul_eq (π : ContRepresentation ℂ H W) (hu : π.IsUnitary)
    {v : W} (hvm : AEStronglyMeasurable (fun z ↦ π z v) (haarProb H)) {F : G → ℂ}
    (hF : ∀ g : Gf, Integrable (fun z ↦ F (ofFin g * ofInf z)) (haarProb H)) (g : G) :
    (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) =
      ⟪π (infPart g) v, π.adelicReconstruction v F (finPart g)⟫_ℂ := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have heq (z : H) : g * ofInf z = ofFin (finPart g) * ofInf (infPart g * z) := by
    conv_lhs => rw [← adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart g]
    rw [map_mul, mul_assoc]
  rw [ContRepresentation.adelicReconstruction_apply, inner_smul_right]
  exact congrArg ((finrank ℂ W : ℂ) * ·) (by
    simpa only [heq] using π.integral_inner_mul_eq_inner_integral hu hvm (hF (finPart g))
      (infPart g))

/-- Let `π` be unitary, the orbit of `v` almost everywhere strongly measurable, and `F`
integrable on each archimedean slice. If right convolution with the kernel `z ↦ d ⟪v, π z v⟫`
(`d` the dimension of `W`, integrals against the Haar probability measure) fixes `F`, then `F`
is the scalar coefficient with `v` of its reconstruction. For a unit vector `v` this
kernel is the normalized diagonal coefficient. -/
theorem _root_.ContRepresentation.adelicFunction_adelicReconstruction
    (π : ContRepresentation ℂ H W) (hu : π.IsUnitary) {v : W}
    (hvm : AEStronglyMeasurable (fun z ↦ π z v) (haarProb H)) {F : G → ℂ}
    (hF : ∀ g : Gf, Integrable (fun z ↦ F (ofFin g * ofInf z)) (haarProb H))
    (hfix : ∀ g, (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) = F g) :
    adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap (π.adelicReconstruction v F) =
      F := by
  funext g
  rw [π.adelicFunction_innerSL_apply hu, ← integral_coefficient_mul_eq π hu hvm hF g, hfix]

/-- **Reconstruction gives an algebraic modular form.** Let `π` be irreducible and unitary. If
right convolution with the kernel `z ↦ d ⟪v, π z v⟫` (`d` the dimension of `W`) for a nonzero
vector `v` with almost everywhere strongly measurable orbit fixes `F`, `F` is integrable on each
archimedean slice, and `F` is invariant under the rational points and the open level `K`, then
the reconstruction of `F` is the underlying function of an algebraic modular form of level `K`.
Integrals are against the Haar probability measure. -/
theorem exists_val_eq_adelicReconstruction (V : FramedHermitianSpace E s)
    (π : ContRepresentation ℂ H W) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) {v : W} (hv : v ≠ 0)
    (hvm : AEStronglyMeasurable (fun z ↦ π z v) (haarProb H)) {F : G → ℂ}
    (hF : ∀ g : Gf, Integrable (fun z ↦ F (ofFin g * ofInf z)) (haarProb H))
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup Gf) (hK : ∀ k ∈ K, ∀ g, F (g * ofFin k) = F g)
    (hfix : ∀ g, (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * ofInf z) ∂haarProb H) = F g) :
    ∃ φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      φ.val.val = π.adelicReconstruction v F := by
  let φ := π.adelicReconstruction v F
  have hφ := π.adelicFunction_adelicReconstruction hu hvm hF hfix
  -- Compare the scalar functions at archimedean arguments differing by the rational action.
  have hcov : φ ∈ coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation) := by
    refine (V.mem_coindV_finiteRationalEmbedding_iff _).2 fun γ hγ g ↦
      Representation.inner_orbit_right_injective π.toRepresentation (hi := hi) hv ?_
    funext z
    have h := hΓ γ hγ (ofFin g * ofInf ((infPart γ)⁻¹ * z))
    rw [← hφ] at h
    simp only [π.adelicFunction_innerSL_apply hu, map_mul, adelicUnitaryGroup.infinitePart_ofFinite,
      adelicUnitaryGroup.infinitePart_ofInfinite, adelicUnitaryGroup.finitePart_ofFinite,
      adelicUnitaryGroup.finitePart_ofInfinite, one_mul, mul_one] at h
    rw [← map_mul, ← map_mul, mul_inv_cancel_left, map_mul, mul_apply_eq_comp,
      ← hu.inner_map_right] at h
    simpa only [ContRepresentation.toRepresentation_apply] using h
  -- Right translation by the level fixes `F`, hence fixes `φ` by injectivity of coefficients.
  have hφK (k : K) : (fun g ↦ φ (g * k)) = φ := by
    refine π.adelicFunction_innerSL_injective (hi := hi) hu hv (funext fun g ↦ ?_)
    rw [← adelicFunction_mul_ofFinite, hφ, hK k k.property]
  refine ⟨⟨⟨φ, hcov⟩, ?_⟩, rfl⟩
  rw [V.algebraicModularFormsOfLevel_one_of_isOpen π.toRepresentation K.isOpen',
    mem_weightSpace_coind_comp_subtype_iff]
  exact fun k g ↦ by simpa only [MonoidHom.one_apply, one_smul] using congrFun (hφK k) g

/-- At compact infinity, let `π` be a strongly continuous, irreducible unitary representation and
`v` a unit vector, with integrals against the Haar probability measure.
A scalar function invariant under the rational points and an open finite level, and integrable
on archimedean slices, comes from a unique algebraic modular form of that level exactly when
right convolution with the normalized diagonal coefficient `z ↦ d ⟪v, π z v⟫` of `v` fixes it.
The form is `π.adelicReconstruction v F` (`exists_val_eq_adelicReconstruction`). -/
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
  have hvm := (hπ v).aestronglyMeasurable_of_compactSpace (μ := haarProb H)
  have hv₀ : v ≠ 0 := by rw [← norm_ne_zero_iff, hv]; exact one_ne_zero
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_val_eq_adelicReconstruction V π hu hi hv₀ hvm hF hΓ K hK hfix
    refine ⟨φ, ?_, fun ψ hψ ↦ ?_⟩
    · beta_reduce
      rw [hφ, π.adelicFunction_adelicReconstruction hu hvm hF hfix]
    -- A form with the same scalar coefficients is its own reconstruction.
    refine Subtype.ext (Subtype.ext ?_)
    rw [hφ, ← π.adelicReconstruction_adelicFunction hπ hu hi hv ψ.val.val, hψ]
  · rintro ⟨φ, hφ, -⟩ g
    rw [integral_coefficient_mul_eq π hu hvm hF, ← hφ,
      π.adelicReconstruction_adelicFunction hπ hu hi hv, ← π.adelicFunction_innerSL_apply hu]

end TauCeti.FramedHermitianSpace

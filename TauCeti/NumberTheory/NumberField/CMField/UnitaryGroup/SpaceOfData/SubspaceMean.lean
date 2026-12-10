/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.IsotropicMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Subspace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData

/-!
# Means of invariant forms over the adelic points of an isotropic subspace

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`, and
let `Z` be a subspace of `E^ι` that is isotropic for `J`. Its adelic points `Z(𝔸)` modulo its
rational points `Z(E)` form a compact group (`Submodule.compactSpace_adelicPoints_quotient`). In
the coordinates `x⁻¹ a = V.frameCoords.symm a` the adelic Heisenberg datum `β_s` is trivial on
`Z(𝔸)` (`TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_frameCoords_symm_eq_one`), so for a
bounded form `Λ` on the space of data `𝒮(V)` with `Λ (ϱ (x⁻¹ γ) f) = Λ f` for `γ ∈ Z`, the mean
`Λ₀ f` of `Λ (ϱ (x⁻¹ a) f)` over `a ∈ Z(𝔸) / Z(E)` is again a bounded form, invariant under the
operators `ϱ (x⁻¹ a)` for all `a ∈ Z(𝔸)` when the measure is right-invariant (for instance the
Haar probability).

## Main definitions

* `TauCeti.FramedHermitianSpace.subspaceMean`: the mean `Λ₀` of an invariant form over
  `Z(𝔸) / Z(E)`, a bounded form on the space of data.

## Main results

* `TauCeti.FramedHermitianSpace.norm_subspaceMean_le`: `‖Λ₀‖ ≤ ν(Z(𝔸) / Z(E)) ‖Λ‖`.
* `TauCeti.FramedHermitianSpace.subspaceMean_apply_dataHeisenbergRep`: for a right-invariant
  measure, `Λ₀ (ϱ (x⁻¹ a) f) = Λ₀ f` for `a ∈ Z(𝔸)`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 253-412 (`New.Space.ratPoints`,
`New.Space.compactSpace_adelicPoints_quotient`, `New.Space.subspaceMean`,
`New.Space.exists_eq_subspaceMean`, `New.Space.subspaceMean_rho`). There the adelic points carry
the factor `x⁻¹`; here they are Tau Ceti's `Submodule.adelicPoints`, the factor `x⁻¹` is
`FramedHermitianSpace.frameCoords.symm`, the isotropy of `Z(𝔸)` in these coordinates is in
`AdelicFrame/Subspace.lean`, the mean is taken for any finite measure on the quotient, and the
analytic part is `TauCeti.HeisenbergDatum.Representation.isotropicMean`.
-/

public section
noncomputable section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {Φ : CMType E} (W : WeilData Φ) {Z : Submodule E (ι → E)}
  (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) {ℓ : W.spaceOfData s →L[ℂ] ℂ}
  (hℓ : ∀ γ ∈ Z, ∀ f, ℓ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = ℓ f)
  [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  [OpensMeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [IsFiniteMeasure ν]

include hZ hℓ in
/-- The **mean of an invariant form over the adelic points of an isotropic subspace**: for `Z`
isotropic for the form of `J`, a bounded form `Λ` on the space of data with
`Λ (ϱ (x⁻¹ γ) f) = Λ f` for `γ ∈ Z`, and a finite measure `ν` on `Z(𝔸) / Z(E)`, the bounded form
`f ↦ ∫ Λ (ϱ (x⁻¹ a) f) dν(a)`, the integrand being evaluated at a representative `a` of each
class. -/
def subspaceMean : W.spaceOfData s →L[ℂ] ℂ :=
  (W.dataHeisenbergRep s).isotropicMean (Γ := Z.rationalPoints) (ℓ := ℓ)
    (φ := V.adelicPointsFrameCoords Z) ν
    (fun a b ↦ by
      rw [adelicPointsFrameCoords_apply, adelicPointsFrameCoords_apply]
      exact V.adelicHeisenbergDatum_frameCoords_symm_eq_one _ _ hZ a.property b.property)
    (fun γ hγ f ↦ by
      obtain ⟨z, hz, h⟩ := Submodule.mem_rationalPoints_iff.1 hγ
      rw [adelicPointsFrameCoords_apply, ← h]
      simpa [rationalVectors_eq_frameCoords_symm, Function.comp_def] using hℓ z hz f)

/-- The mean of an invariant form over `Z(𝔸) / Z(E)` is the integral of `Λ (ϱ (x⁻¹ a) f)`. -/
@[simp]
theorem subspaceMean_apply (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν f =
      ∫ q, ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (Quotient.out q : Z.adelicPoints)) f)
        ∂ν := by
  simp only [← adelicPointsFrameCoords_apply]
  exact HeisenbergDatum.Representation.isotropicMean_apply _ _ _ _ f

/-- The mean of an invariant form over `Z(𝔸) / Z(E)` has norm at most `ν(Z(𝔸) / Z(E)) ‖Λ‖`. -/
theorem norm_subspaceMean_le : ‖V.subspaceMean W hZ hℓ ν‖ ≤ ν.real Set.univ * ‖ℓ‖ :=
  HeisenbergDatum.Representation.norm_isotropicMean_le _ _ _ _

/-- For a right-invariant measure on `Z(𝔸) / Z(E)`, such as the Haar probability, the mean `Λ₀`
of an invariant form satisfies `Λ₀ (ϱ (x⁻¹ a) f) = Λ₀ f` for every adelic point `a` of `Z`. -/
theorem subspaceMean_apply_dataHeisenbergRep [MeasurableAdd (Z.adelicPoints ⧸ Z.rationalPoints)]
    [ν.IsAddRightInvariant] {a : ι → 𝔸[E]} (ha : a ∈ Z.adelicPoints) (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν (W.dataHeisenbergRep s (V.frameCoords.symm a) f) =
      V.subspaceMean W hZ hℓ ν f := by
  rw [← V.adelicPointsFrameCoords_apply Z ⟨a, ha⟩]
  exact HeisenbergDatum.Representation.isotropicMean_apply_map _ _ _ _ _ f

end TauCeti.FramedHermitianSpace

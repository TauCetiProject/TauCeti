/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.IsotropicMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Subspace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Means of invariant forms over the adelic points of an isotropic subspace

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`, and
let `Z` be a subspace of `E^ι` that is isotropic for `J`. Its adelic points `Z(𝔸)` modulo its
rational points `Z(E)` form a compact group (`Submodule.compactSpace_adelicPoints_quotient`). In
the coordinates `x⁻¹ a = V.frameCoords.symm a` the adelic Heisenberg datum `β_s` is trivial on
`Z(𝔸)` (`TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one`), so
for a bounded form `Λ` on the space of data `𝒮(V)` with `Λ (ϱ (x⁻¹ γ) f) = Λ f` for `γ ∈ Z` and
a finite measure on `Z(𝔸) / Z(E)` for a measurable structure in which open sets are measurable,
the mean `Λ₀ f` of `Λ (ϱ (x⁻¹ a) f)` over `a ∈ Z(𝔸) / Z(E)` is again a bounded form. When the
translations of `Z(𝔸) / Z(E)` are measurable and the measure is right-invariant (for instance the
Haar probability), `Λ₀` is invariant under the operators `ϱ (x⁻¹ a)` for all `a ∈ Z(𝔸)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.subspaceMean`: the mean `Λ₀` of an invariant form over
  `Z(𝔸) / Z(E)`, a bounded form on the space of data.

## Main results

* `TauCeti.FramedHermitianSpace.integrable_apply_dataHeisenbergRep_out`: the integrand
  `Λ (ϱ (x⁻¹ a) f)` of the mean, `a` a representative of each class, is integrable.
* `TauCeti.FramedHermitianSpace.apply_dataHeisenbergRep_out_mk`: the integrand at the class of
  an adelic point `a` is `Λ (ϱ (x⁻¹ a) f)`.
* `TauCeti.FramedHermitianSpace.apply_dataHeisenbergRep_frameCoords_symm_algebraMap_comp_add`:
  `Λ (ϱ (x⁻¹ (γ + a)) f) = Λ (ϱ (x⁻¹ a) f)` for `γ ∈ Z` and `a ∈ Z(𝔸)`.
* `TauCeti.FramedHermitianSpace.norm_subspaceMean_le`: `‖Λ₀‖ ≤ ν(Z(𝔸) / Z(E)) ‖Λ‖`.
* `TauCeti.FramedHermitianSpace.subspaceMean_apply_dataHeisenbergRep`: for measurable
  translations and a right-invariant measure, `Λ₀ (ϱ (x⁻¹ a) f) = Λ₀ f` for `a ∈ Z(𝔸)`.
* `TauCeti.FramedHermitianSpace.subspaceMean_eq_integral_comp`: for a homomorphism `g` from `A` onto
  `Z(𝔸)` that maps `N` into `Z(E)`, `Λ₀ f` is the mean of `Λ (ϱ (x⁻¹ g(b)) f)` over `b ∈ A / N`.
* `TauCeti.FramedHermitianSpace.norm_sub_subspaceMean_apply_le`: for a probability measure,
  `|(Λ - Λ₀) f|` is at most any bound of the differences `|Λ f - Λ (ϱ (x⁻¹ a) f)|`, `a ∈ Z(𝔸)`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 253-412 (`New.Space.ratPoints`,
`New.Space.compactSpace_adelicPoints_quotient`, `New.Space.subspaceMean`,
`New.Space.exists_eq_subspaceMean`, `New.Space.subspaceMean_rho`) and lines 575-584 (the
mean-of-differences step `h_as_mean`, `h_shifts` in the proof of
`New.Space.exists_norm_sub_subspaceMean_le`, which is `norm_sub_subspaceMean_apply_le` here).
There the adelic points carry the factor `x⁻¹`; here they are Tau Ceti's `Submodule.adelicPoints`,
the factor `x⁻¹` is `FramedHermitianSpace.frameCoords.symm`, the isotropy of `Z(𝔸)` in these
coordinates is in `AdelicFrame/Subspace.lean`, the mean is taken for any finite measure on the
quotient for a measurable structure in which open sets are measurable, and the analytic part is
`TauCeti.HeisenbergDatum.Representation.isotropicMean`.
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

include hℓ in
/-- The invariance of `Λ` under the rational points, in the form taken by
`HeisenbergDatum.Representation.isotropicMean`. -/
private theorem apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem {γ : Z.adelicPoints}
    (hγ : γ ∈ Z.rationalPoints) (f : W.spaceOfData s) :
    ℓ (W.dataHeisenbergRep s (V.adelicPointsFrameCoords Z γ) f) = ℓ f := by
  obtain ⟨z, hz, h⟩ := Submodule.mem_rationalPoints_iff.1 hγ
  rw [adelicPointsFrameCoords_apply, ← h]
  simpa [rationalVectors_eq_frameCoords_symm, Function.comp_def] using hℓ z hz f

include hZ hℓ in
/-- The integrand of the mean over `Z(𝔸) / Z(E)` at the class of an adelic point `a` of `Z` is
`Λ (ϱ (x⁻¹ a) f)`, whichever representative of the class is chosen. -/
theorem apply_dataHeisenbergRep_out_mk (a : Z.adelicPoints) (f : W.spaceOfData s) :
    ℓ (W.dataHeisenbergRep s
        (V.frameCoords.symm (Quotient.out (a : Z.adelicPoints ⧸ Z.rationalPoints) :
          Z.adelicPoints)) f) =
      ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a) f) := by
  simp only [← adelicPointsFrameCoords_apply]
  exact QuotientAddGroup.apply_out_mk
    (f := fun b ↦ ℓ (W.dataHeisenbergRep s (V.adelicPointsFrameCoords Z b) f))
    (fun b _ hγ ↦ (W.dataHeisenbergRep s).apply_map_add_of_mem
      (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
      (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ) f b hγ) a

include hZ hℓ in
/-- An invariant form does not see the rational part of a translation along `Z(𝔸)`:
`Λ (ϱ (x⁻¹ (γ + a)) f) = Λ (ϱ (x⁻¹ a) f)` for `γ ∈ Z` and an adelic point `a` of `Z`. -/
theorem apply_dataHeisenbergRep_frameCoords_symm_algebraMap_comp_add {γ : ι → E} (hγ : γ ∈ Z)
    {a : ι → 𝔸[E]} (ha : a ∈ Z.adelicPoints) (f : W.spaceOfData s) :
    ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (algebraMap E 𝔸[E] ∘ γ + a)) f) =
      ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a) f) := by
  rw [add_comm]
  simpa only [adelicPointsFrameCoords_apply, Submodule.coe_add] using
    (W.dataHeisenbergRep s).apply_map_add_of_mem
      (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
      (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ) f ⟨a, ha⟩
      (γ := ⟨algebraMap E 𝔸[E] ∘ γ, Submodule.algebraMap_comp_mem_adelicPoints hγ⟩)
      (Submodule.mem_rationalPoints_iff.mpr ⟨γ, hγ, rfl⟩)

variable [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  [OpensMeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints))

section IsFiniteMeasure

variable [IsFiniteMeasure ν]

include hZ hℓ in
/-- The **mean of an invariant form over the adelic points of an isotropic subspace**: for `Z`
isotropic for the form of `J`, a bounded form `Λ` on the space of data with
`Λ (ϱ (x⁻¹ γ) f) = Λ f` for `γ ∈ Z`, and a finite measure `ν` on `Z(𝔸) / Z(E)`, for a
measurable structure in which open sets are measurable, the bounded form
`f ↦ ∫ Λ (ϱ (x⁻¹ a) f) dν(a)`, the integrand being evaluated at a representative `a` of each
class. -/
def subspaceMean : W.spaceOfData s →L[ℂ] ℂ :=
  (W.dataHeisenbergRep s).isotropicMean (Γ := Z.rationalPoints) (ℓ := ℓ)
    (φ := V.adelicPointsFrameCoords Z) ν
    (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
    (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ)

include hZ hℓ in
/-- The integrand `q ↦ Λ (ϱ (x⁻¹ a) f)` of the mean over `Z(𝔸) / Z(E)`, `a` the representative
of `q`, is integrable for a finite measure. -/
theorem integrable_apply_dataHeisenbergRep_out (f : W.spaceOfData s) :
    Integrable (fun q : Z.adelicPoints ⧸ Z.rationalPoints ↦
      ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (Quotient.out q : Z.adelicPoints)) f)) ν := by
  simpa only [adelicPointsFrameCoords_apply] using
    (W.dataHeisenbergRep s).integrable_apply_map_out (φ := V.adelicPointsFrameCoords Z) ν
      (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
      (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ) f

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

/-- For measurable translations of `Z(𝔸) / Z(E)` and a right-invariant measure, such as the Haar
probability, the mean `Λ₀` of an invariant form satisfies `Λ₀ (ϱ (x⁻¹ a) f) = Λ₀ f` for every
adelic point `a` of `Z`. -/
theorem subspaceMean_apply_dataHeisenbergRep [MeasurableAdd (Z.adelicPoints ⧸ Z.rationalPoints)]
    [ν.IsAddRightInvariant] {a : ι → 𝔸[E]} (ha : a ∈ Z.adelicPoints) (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν (W.dataHeisenbergRep s (V.frameCoords.symm a) f) =
      V.subspaceMean W hZ hℓ ν f := by
  rw [← V.adelicPointsFrameCoords_apply Z ⟨a, ha⟩]
  exact HeisenbergDatum.Representation.isotropicMean_apply_map _ _ _ _ _ f

end IsFiniteMeasure

/-- **Changing variables in the mean.** Let `g` be a continuous homomorphism from a topological
group `A` onto `Z(𝔸)` that maps a subgroup `N` into `Z(E)`. For right-invariant probability measures
on `Z(𝔸) / Z(E)` and on `A / N`, the mean of `Λ (ϱ (x⁻¹ a) f)` over `a ∈ Z(𝔸) / Z(E)` is the mean of
`Λ (ϱ (x⁻¹ g(b)) f)` over `b ∈ A / N`, the integrand being evaluated at a representative `b` of each
class. -/
theorem subspaceMean_eq_integral_comp {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {N : AddSubgroup A} [MeasurableSpace (A ⧸ N)] [BorelSpace (A ⧸ N)]
    [BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints)] [IsProbabilityMeasure ν]
    [ν.IsAddRightInvariant] (μ : Measure (A ⧸ N)) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    {g : A →+ Z.adelicPoints} (hg : Continuous g) (hsurj : Function.Surjective g)
    (hN : N ≤ Z.rationalPoints.comap g) (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν f =
      ∫ q : A ⧸ N, ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (g q.out)) f) ∂μ := by
  -- `φ : A / N → Z(𝔸) / Z(E)` is the homomorphism induced by `g`.
  let φ := QuotientAddGroup.map N Z.rationalPoints g hN
  have hφ : Continuous φ := QuotientAddGroup.continuous_map N Z.rationalPoints g hg hN
  have hφs : Function.Surjective φ := QuotientAddGroup.map_surjective_of_surjective _ _ _
    (QuotientAddGroup.mk_surjective.comp hsurj) hN
  rw [subspaceMean_apply, ← Measure.integral_comp_eq_of_isAddRightInvariant μ ν φ hφ.measurable hφs
    (V.integrable_apply_dataHeisenbergRep_out W hZ hℓ ν f).aestronglyMeasurable]
  congr with q
  have hq : φ q = (g q.out : Z.adelicPoints ⧸ Z.rationalPoints) := by
    conv_lhs => rw [← QuotientAddGroup.out_eq' q]
    exact QuotientAddGroup.map_mk _ _ _ hN _
  rw [hq, V.apply_dataHeisenbergRep_out_mk W hZ hℓ]

/-- For a probability measure, the difference `Λ - Λ₀` between an invariant form and its mean is
bounded at `f` by any bound `B` of the norms `‖Λ f - Λ (ϱ (x⁻¹ a) f)‖`, `a ∈ Z(𝔸)`: the complex
number `(Λ - Λ₀) f` is the mean of the complex differences `Λ f - Λ (ϱ (x⁻¹ a) f)`, so its norm is
at most the mean of their norms. -/
theorem norm_sub_subspaceMean_apply_le [IsProbabilityMeasure ν] (f : W.spaceOfData s) {B : ℝ}
    (hB : ∀ a ∈ Z.adelicPoints,
      ‖ℓ f - ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a) f)‖ ≤ B) :
    ‖(ℓ - V.subspaceMean W hZ hℓ ν) f‖ ≤ B :=
  (W.dataHeisenbergRep s).norm_sub_isotropicMean_apply_le ν _ _ f fun a ↦ by
    simpa only [adelicPointsFrameCoords_apply] using hB a a.property

end TauCeti.FramedHermitianSpace

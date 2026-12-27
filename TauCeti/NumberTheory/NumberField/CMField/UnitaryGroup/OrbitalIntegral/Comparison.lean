/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.FrameClass
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrbitalIntegral.Splitting
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.FrameClass.Centralizer
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Comparison of orbital integrals for spaces with different signs

Let `E` be a CM field. A hermitian space `V` over `E` with an adelic frame of signs `s` has the
adelic unitary group `G(s) = G_∞(s) × G_f`, whose finite part `G_f` does not depend on `s`. This
file shows that the orbital integrals of functions `k ⊗ φ` at matching rational points of spaces
with different signs have the same finite factor: the orbital integral at `γ` is the integral of
`k (h⁻¹ t h)` over `G_∞(s)`, for any `t ∈ G_∞(s)` conjugate to the archimedean component of `γ`,
times a number `c` that depends only on `φ`, the measure on `G_f` and the point that `γ` matches.

The number `c` is a finite orbital integral. It is computed in a space `V'` for which `G_∞(s')` is
compact, for instance one of signs `(1, …, 1)`, whose rational points are discrete in the finite
adelic group. Matching points have conjugate finite components and centralisers. For points with
given signs, `TauCeti.FramedHermitianSpace.exists_infiniteRationalEmbedding_eq_conj` gives such a
`t`, the diagonal matrix of the roots of the characteristic polynomial.

## Main results

* `TauCeti.FramedHermitianSpace.exists_orbitalIntegral_eq_integral_mul`: the orbital integrals at
  matching points have the same finite factor.

## Attribution

Adapted from `New.Space.exists_classIntegral_eq` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). There the kernels are those of the discrete
series; here `k` is any measurable function.
-/

public section

open MeasureTheory Matrix NumberField Subgroup
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **The finite factor of an orbital integral does not depend on the signs.** Let `V'` be a space
such that `G_∞(s')` is compact, `y` a rational point of `V'`, `νf` an s-finite measure on `G_f`, and
`φ` a measurable function on `G_f`. There is a number `c`, depending only on these data, with the
following property. Let `V` be a space of any signs `s`, and `γ` a rational point of `V` with the
class of `(u x'_f, y)`, for the finite frame `x'_f` of `V'` and some `u ∈ GL_n(𝔸_f)` commuting with
the centraliser of `y`, and let `t ∈ G_∞(s)` be conjugate to the archimedean component of `γ`.
Then, for a Haar measure `μ` on `G(s)` that `prodEquiv` carries to `ν × νf` and every measurable
`k`, the orbital integral of `k ⊗ φ` at `γ` is the integral of `k (h⁻¹ t h)` over `G_∞(s)`,
times `c`. -/
theorem exists_orbitalIntegral_eq_integral_mul [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)] {s' : ι → ℤˣ}
    [CompactSpace (infiniteAdelicUnitaryGroup E s')] (V' : FramedHermitianSpace E s')
    (y : unitaryGroupOf V'.gram) (νf : Measure (finiteAdelicUnitaryGroup E ι)) [SFinite νf]
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Measurable φ) :
    ∃ c : ℂ, ∀ {s : ι → ℤˣ} [MeasurableSpace (adelicUnitaryGroup E s)]
      [BorelSpace (adelicUnitaryGroup E s)] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
      [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (adelicUnitaryGroup E s)}
      [μ.IsHaarMeasure] {ν : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite ν],
      MeasurePreserving (adelicUnitaryGroup.prodEquiv E s) μ (ν.prod νf) →
      ∀ (V : FramedHermitianSpace E s) {γ : unitaryGroupOf V.gram} {u : GL ι 𝔸ᶠ[E]},
      (∀ a : GL ι E, Commute (y : GL ι E) a →
        Commute (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a) u) →
      V.frameClass γ = .mk (u * V'.frame.2) y →
      ∀ {t : infiniteAdelicUnitaryGroup E s}, IsConj t (V.infiniteRationalEmbedding γ) →
      ∀ {k : infiniteAdelicUnitaryGroup E s → ℂ}, Measurable k →
        V.orbitalIntegral μ k φ γ = (∫ h, k (h⁻¹ * t * h) ∂ν) * c := by
  let Δ := (centralizer {y}).map V'.finiteRationalEmbedding
  have : DiscreteTopology Δ := V'.discreteTopology_map_finiteRationalEmbedding _
  have : IsClosed (Δ : Set (finiteAdelicUnitaryGroup E ι)) := Δ.isClosed_of_discreteTopology
  have : Countable Δ := Δ.countable_of_discreteTopology
  have : HasOrbitCutoff (Measure.count : Measure Δ) (finiteAdelicUnitaryGroup E ι) :=
    Subgroup.hasOrbitCutoff_of_isClosed _
  let β : finiteAdelicUnitaryGroup E ι → ℝ≥0∞ := (Measure.count : Measure Δ).orbitCutoff
  have hβ : IsOrbitCutoff (Measure.count : Measure Δ) β := Measure.isOrbitCutoff_orbitCutoff _
  refine ⟨∫ v, (β v).toReal • φ (v⁻¹ * V'.finiteRationalEmbedding y * v) ∂νf, ?_⟩
  intro s _ _ _ _ μ _ ν _ hμ V γ u hu h_class t ht k hk
  obtain ⟨g, hg⟩ := isConj_iff.1 ht
  obtain ⟨h, hh, h_cent⟩ := V.exists_map_finiteRationalEmbedding_centralizer_eq V' hu h_class
  have hβ' := hβ.comp_inv_mul_left h
  rw [← h_cent] at hβ'
  refine V.orbitalIntegral_eq_mul hμ hk hφ
    (g := (adelicUnitaryGroup.prodEquiv E s).symm (g, h)) ?_ ?_
  · refine (adelicUnitaryGroup.prodEquiv E s).injective (Prod.ext ?_ ?_)
    · simp [← hg]
    · simp [hh]
  · simpa [Function.comp_def] using V.isOrbitCutoff_comp_finitePart hβ'

end TauCeti.FramedHermitianSpace

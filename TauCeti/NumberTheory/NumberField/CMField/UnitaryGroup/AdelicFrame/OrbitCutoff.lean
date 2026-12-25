/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Transport
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Orbit cutoffs for rational points of framed spaces

For a group of rational points of a hermitian space with an adelic frame of signs `s`, an orbit
cutoff on the adelic unitary group `G(s)` can be taken from the finite adelic unitary group `G_f`,
as the finite component is injective on rational points
(`TauCeti.FramedHermitianSpace.isOrbitCutoff_comp_finitePart`). The other result compares the
quotients by the rational points of two spaces.

Let `T`, `T₁` be hermitian spaces over a CM field `E` with adelic frames of signs `t`
(`TauCeti.FramedHermitianSpace`), and `k ∈ G(t)` carry the rational vectors of `T` into those of
`T₁`. Then `Γ_{T₁} = k Γ_T k⁻¹`, so left translation by `k⁻¹` identifies `[T₁]` with `[T]`. For a
left invariant measure on `G(t)` and a measurable `Γ_T`-invariant function `F`, the function
`h ↦ F (k⁻¹ h)` over `[T₁]` has the distribution of `F` over `[T]`
(`TauCeti.FramedHermitianSpace.identDistrib_cutoffMeasure_mul_left_of_mapsTo`). The rational
points are discrete, so their actions have orbit cutoffs
(`TauCeti.FramedHermitianSpace.hasOrbitCutoff_rationalPoints`) and no cutoff needs to be supplied.
The same holds for the image in `G(s)` of any subgroup of `U(J)(E⁺)`
(`TauCeti.FramedHermitianSpace.hasOrbitCutoff_count_map_rationalEmbedding`).
-/

public section

open MeasureTheory MulOpposite NumberField ProbabilityTheory
open scoped ENNReal NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

/-- The rational points `Γ_T`, a discrete subgroup, act on `G(t)` with an orbit cutoff. -/
instance hasOrbitCutoff_rationalPoints {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] {t : ι → ℤˣ} (T : FramedHermitianSpace E t)
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)] :
    HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t) := by
  have : IsClosed (T.rationalPoints : Set (adelicUnitaryGroup E t)) :=
    T.rationalPoints.isClosed_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed _

/-- The counting measure on the image in `G(s)` of any subgroup of `U(J)(E⁺)` has an orbit cutoff
on `G(s)`: this image is discrete, hence closed. -/
instance hasOrbitCutoff_count_map_rationalEmbedding {E ι : Type*} [Field E] [NumberField E]
    [IsCMField E] [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    (Z : Subgroup (Matrix.unitaryGroupOf V.gram)) :
    HasOrbitCutoff (Measure.count : Measure (Z.map V.rationalEmbedding))
      (adelicUnitaryGroup E s) :=
  have := (Z.map V.rationalEmbedding).isClosed_of_discreteTopology
  Subgroup.hasOrbitCutoff_of_isClosed _

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {t : ι → ℤˣ} (T : FramedHermitianSpace E t)
  [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]

/-- **Integration over `[T₁]` and `[T]`.** Let `k ∈ G(t)` carry the rational vectors of `T` into
those of `T₁`, so that `Γ_{T₁} = k Γ_T k⁻¹`. For a left invariant s-finite measure `μ` on `G(t)`
and a measurable `F` on `G(t)` invariant under left multiplication by `Γ_T`, the function
`h ↦ F(k⁻¹ h)` for the quotient measure of `μ` by `Γ_{T₁}` has the same distribution as `F` for
the quotient measure of `μ` by `Γ_T`. -/
theorem identDistrib_cutoffMeasure_mul_left_of_mapsTo {T₁ : FramedHermitianSpace E t}
    {k : adelicUnitaryGroup E t}
    (hk : Set.MapsTo (k • ·)
      (T.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      T₁.rationalVectors.range)
    {μ : Measure (adelicUnitaryGroup E t)} [SFinite μ] [μ.IsMulLeftInvariant]
    {Z : Type*} [MeasurableSpace Z] {F : adelicUnitaryGroup E t → Z} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ T.rationalPoints, ∀ g, F (γ * g) = F g) :
    IdentDistrib (fun g ↦ F (k⁻¹ * g)) F (T₁.rationalPoints.cutoffMeasure μ)
      (T.rationalPoints.cutoffMeasure μ) := by
  rw [rationalPoints_eq_map_conj_of_mapsTo (mapsTo_rationalVectors_inv hk)]
  exact T.rationalPoints.identDistrib_cutoffMeasure_map_conj k⁻¹ hF hF_inv

/-- **Orbit cutoffs from the finite part.** Let `H` be a subgroup of `U(J)`. An orbit cutoff `β` on
`G_f` for the counting measure of the finite rational embedding of `H` gives the orbit cutoff
`x ↦ β (x_f)` on `G(s)` for the counting measure of the rational embedding of `H`.

Adapted from `New.Space.isCutoff_centralizer_of_ratEmbed_conj` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). -/
theorem isOrbitCutoff_comp_finitePart {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableSpace (finiteAdelicUnitaryGroup E ι)] [BorelSpace (finiteAdelicUnitaryGroup E ι)]
    {H : Subgroup (Matrix.unitaryGroupOf V.gram)} {β : finiteAdelicUnitaryGroup E ι → ℝ≥0∞}
    (hβ : IsOrbitCutoff (Measure.count : Measure (H.map V.finiteRationalEmbedding)) β) :
    IsOrbitCutoff (Measure.count : Measure (H.map V.rationalEmbedding))
      (β ∘ adelicUnitaryGroup.finitePart E s) := by
  have h_comp : (adelicUnitaryGroup.finitePart E s).comp V.rationalEmbedding =
      V.finiteRationalEmbedding := MonoidHom.ext V.finitePart_rationalEmbedding
  rw [← h_comp, ← Subgroup.map_map] at hβ
  refine hβ.comp_monoidHom (by fun_prop) ?_
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
  simp only [finitePart_rationalEmbedding] at hab
  rw [V.finiteRationalEmbedding_injective hab]

end TauCeti.FramedHermitianSpace

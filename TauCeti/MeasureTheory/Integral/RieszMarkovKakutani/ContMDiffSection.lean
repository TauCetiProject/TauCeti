/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Section
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Continuous
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Extension
import TauCeti.MeasureTheory.Integral.InnerSection
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# The Riesz representation theorem for functionals on `C^n` sections

Let `E` be a `C^n` Riemannian vector bundle of finite rank, `n ≤ ∞`, over a Hausdorff,
second-countable manifold `M` of finite dimension without boundary, with fibre inner products that
vary continuously. Let `T` be a linear functional on the compactly supported `C^n` sections of `E`
that is bounded on each compact set, `sup {T X | ‖X‖ ≤ 1, supp X ⊆ K} < ∞`. Then
`T X = ∫ ⟪η x, X x⟫ dμ(x)` for a measure `μ` finite on compact sets and a measurable section `η`
with `‖η‖ = 1` `μ`-almost everywhere (`TauCeti.exists_apply_eq_integral_inner_contMDiffSection`).
The measure `μ` is unique, and `η` is unique up to equality `μ`-almost everywhere
(`TauCeti.measure_eq_and_ae_eq_of_apply_eq_integral_inner_contMDiffSection`).

Both statements follow from those for continuous sections
(`TauCeti.exists_apply_eq_integral_inner_section`,
`TauCeti.measure_eq_and_ae_eq_of_apply_eq_integral_inner_section`), because `T` has exactly one
extension to the compactly supported continuous sections that is bounded on compact sets
(`TauCeti.exists_extend_contMDiffSection`, `TauCeti.eq_of_forall_apply_contMDiffSection_eq`). First
order operators that are integrated against `C¹` fields, such as the first variation of a varifold,
give functionals that are defined on `C¹` sections only.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Theorems 4.1 and 4.2 (the Riesz representation
  theorem for vector-valued functionals) and §39 (its application to the first variation of a
  varifold, a functional on `C¹` fields).
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ F] {n : ℕ∞} [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [IsContinuousRiemannianBundle F E]
  {T : ContMDiffSection.compactlySupported I F n E →ₗ[ℝ] ℝ}

/-- **The Riesz representation theorem for functionals on `C^n` sections.** Let `E` be a `C^n`
vector bundle of finite rank, with inner products on the fibres that vary continuously, over a
finite-dimensional Hausdorff, second-countable manifold without boundary. A linear functional `T`
on the compactly supported `C^n` sections that is bounded above on the sections of norm at most one
supported in each compact set is integration against a measure `μ`, finite on compact sets, with an
a.e.-strongly measurable section `η` of norm one `μ`-almost everywhere: `T X = ∫ ⟪η x, X x⟫ dμ(x)`.
On each open set `W`, `μ W` is the supremum of `T X` over the `C^n` sections `X` of norm at most one
supported in `W`. -/
theorem exists_apply_eq_integral_inner_contMDiffSection
    (hT : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : ContMDiffSection.compactlySupported I F n E,
      (X : Cₛ^n⟮I; F, E⟯).tsupport ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → T X ≤ C) :
    ∃ (μ : Measure M) (η : ∀ x, E x), IsFiniteMeasureOnCompacts μ ∧
      AEStronglyMeasurableSection ℝ F μ η ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
      (∀ X : ContMDiffSection.compactlySupported I F n E,
        T X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) ∧
      ∀ W : Set M, IsOpen W → μ W =
        ⨆ (X : ContMDiffSection.compactlySupported I F n E)
          (_ : (X : Cₛ^n⟮I; F, E⟯).tsupport ⊆ W)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (T X) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let := I.toHomeomorph.chartedSpaceComp M
  obtain ⟨L, hLT, hL, hsup⟩ := exists_extend_contMDiffSection hT
  obtain ⟨μ, η, hμ, hηm, hη, hrep, hμW⟩ := exists_apply_eq_integral_inner_section (H := EM) hL
  exact ⟨μ, η, hμ, hηm, hη, fun X ↦ by
    rw [← hLT X, hrep, ContMDiffSection.coe_toCompactlySupportedSectionsₗ],
    fun W hW ↦ (hμW W hW).trans (hsup W)⟩

/-- **Uniqueness of the Riesz representation on `C^n` sections.** Two measures finite on compact
sets, with a.e.-strongly measurable sections of norm one almost everywhere, that represent the same
functional on the compactly supported `C^n` sections are equal, and the sections agree almost
everywhere. -/
theorem measure_eq_and_ae_eq_of_apply_eq_integral_inner_contMDiffSection {μ₁ μ₂ : Measure M}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂] {η₁ η₂ : ∀ x, E x}
    (hη₁m : AEStronglyMeasurableSection ℝ F μ₁ η₁) (hη₂m : AEStronglyMeasurableSection ℝ F μ₂ η₂)
    (hη₁ : ∀ᵐ x ∂μ₁, ‖η₁ x‖ = 1) (hη₂ : ∀ᵐ x ∂μ₂, ‖η₂ x‖ = 1)
    (h₁ : ∀ X : ContMDiffSection.compactlySupported I F n E,
      T X = ∫ x, ⟪η₁ x, (X : ∀ x, E x) x⟫ ∂μ₁)
    (h₂ : ∀ X : ContMDiffSection.compactlySupported I F n E,
      T X = ∫ x, ⟪η₂ x, (X : ∀ x, E x) x⟫ ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ x ∂μ₁, η₁ x = η₂ x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let := I.toHomeomorph.chartedSpaceComp M
  have hη₁' := hη₁.mono fun _ h ↦ h.le
  have hη₂' := hη₂.mono fun _ h ↦ h.le
  have hL₁ := integralInnerSectionₗ_apply hη₁m hη₁'
  have hL₂ := integralInnerSectionₗ_apply hη₂m hη₂'
  -- Both functionals extend `T`, so they are equal.
  have hL : integralInnerSectionₗ hη₁m hη₁' = integralInnerSectionₗ hη₂m hη₂' :=
    eq_of_forall_apply_contMDiffSection_eq (I := I) (n := n)
      (exists_le_of_apply_eq_integral_inner_section hη₁' hL₁)
      (exists_le_of_apply_eq_integral_inner_section hη₂' hL₂) fun Y ↦ by
        rw [hL₁, hL₂, ContMDiffSection.coe_toCompactlySupportedSectionsₗ, ← h₁ Y, ← h₂ Y]
  exact measure_eq_and_ae_eq_of_apply_eq_integral_inner_section (H := EM)
    hη₁m hη₂m hη₁ hη₂ hL₁ (hL ▸ hL₂)

end TauCeti

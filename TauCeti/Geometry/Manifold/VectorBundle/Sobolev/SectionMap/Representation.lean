/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionMap

/-!
# Group actions on Sobolev sections

Let a group `Γ` act on a closed manifold `M` by smooth maps, and on the sections of a vector bundle
`V → M` by smooth maps of sections covering that action: the operator `ρ g` satisfies
`ρ g (f • s) = (f ∘ g⁻¹) • ρ g s` and sends smooth sections to smooth sections. The examples are the
action `s ↦ s ∘ g⁻¹` on the sections of a bundle pulled back along an invariant map, and the action
on one-forms with values in it. Then `Γ` acts on every Sobolev space `W^{k,p}(M, V)` by continuous
linear maps (`TauCeti.SobolevSection.representation`), and the class of `s` is sent to the class of
`ρ g s` (`TauCeti.SobolevSection.Represents.representation`).

## Main definitions

* `TauCeti.SobolevSection.representation`: the action on `W^{k,p}(M, V)`.

## Main results

* `TauCeti.SobolevSection.representation_apply_eq_iff`: the action is determined by its values on
  representatives.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul 𝓘(ℝ, E) ∞ Γ M]
  (A : FiniteBundleAtlas E M F V) {ρ : Representation ℝ Γ (∀ x, V x)}
  (hρ : ∀ g, IsSmoothSectionMap E F F (fun x : M ↦ g⁻¹ • x) (ρ g))
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Group actions on Sobolev sections.** Let `Γ` act on the closed manifold `M` by smooth maps,
and on the sections of the vector bundle `V` by smooth maps of sections `ρ g` covering
`x ↦ g⁻¹ • x`. This is the induced action on `W^{k,p}(M, V)` by continuous linear maps, sending the
class of `s` to the class of `ρ g s` (`TauCeti.SobolevSection.Represents.representation`). -/
def representation : ContRepresentation ℝ Γ (SobolevSection A μ p k) :=
  .ofMonoidHom
    { toFun g := sectionMapL A A (Diffeomorph.constSmul 𝓘(ℝ, E) ∞ g⁻¹).isLocalDiffeomorph
        (Diffeomorph.constSmul 𝓘(ℝ, E) ∞ g⁻¹).surjective (hρ g) μ p k
      map_one' := ContinuousLinearMap.ext fun w ↦ by
        obtain ⟨s, hs⟩ := exists_ae_eq_coord w
        refine (sectionMapL_apply_eq_iff hs).2 ?_
        rw [map_one]
        exact hs
      map_mul' g h := ContinuousLinearMap.ext fun w ↦ by
        obtain ⟨s, hs⟩ := exists_ae_eq_coord w
        refine (sectionMapL_apply_eq_iff hs).2 ?_
        rw [map_mul]
        exact Represents.sectionMapL (Represents.sectionMapL hs) }

/-- The action of `g` on Sobolev sections is the map induced by the action of `g` on sections. -/
theorem representation_apply (g : Γ) :
    representation A hρ μ p k g =
      sectionMapL A A (Diffeomorph.constSmul 𝓘(ℝ, E) ∞ g⁻¹).isLocalDiffeomorph
        (Diffeomorph.constSmul 𝓘(ℝ, E) ∞ g⁻¹).surjective (hρ g) μ p k :=
  (rfl)

variable {A hρ μ p k}

/-- If `s` represents `w`, then `ρ g s` represents the image of `w` under the action of `g`. -/
theorem Represents.representation {w : SobolevSection A μ p k} {s : ∀ x, V x}
    (hs : w.Represents s) (g : Γ) : (representation A hρ μ p k g w).Represents (ρ g s) :=
  Represents.sectionMapL hs

/-- **Uniqueness of the action.** If `s` represents `w`, then the image of `w` under the action of
`g` is the only element represented by `ρ g s`. -/
theorem representation_apply_eq_iff {w w' : SobolevSection A μ p k} {s : ∀ x, V x}
    (hs : w.Represents s) (g : Γ) :
    representation A hρ μ p k g w = w' ↔ w'.Represents (ρ g s) :=
  sectionMapL_apply_eq_iff hs

/-- **Compatibility with continuous representatives.** When the elements of `W^{k,p}(M, V)` have
continuous representatives, `ρ g` carries the continuous representative of `w` to that of its
image. -/
@[simp]
theorem toSection_representation (hc : HasContinuousRepresentatives A μ p k) (g : Γ)
    (w : SobolevSection A μ p k) :
    toSection (representation A hρ μ p k g w) = ρ g (toSection w) :=
  toSection_sectionMapL hc w

end TauCeti.SobolevSection

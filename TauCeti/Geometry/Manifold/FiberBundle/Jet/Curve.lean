/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Geometry.Manifold.Curve.Jet
public import TauCeti.Geometry.Manifold.FiberBundle.Jet.Trivial
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Curve jets as jets of coordinate sections

In a chart `φ` through `x`, `TauCeti.Manifold.CurveJetAt.sectionJet` reads a manifold
curve jet as a section jet of the trivial bundle over time. For a curve `γ` smooth
at `t` with `γ t = x`, this is the jet of the section given by `φ ∘ γ`.

The identification is fibrewise and commutes with truncation.
`TauCeti.Manifold.CurveJetAt.sectionJet_map` transforms the entire symmetric
derivative tuple under simultaneous changes of time and chart.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} {r : ℕ}

namespace Manifold.CurveJetAt

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {γ : ℝ → Q} {x : Q}

/-- Read the curve jet as a jet in the trivial bundle of a configuration chart. -/
def sectionJet (j : CurveJetAt I r t x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    FiberJetBundle 𝓘(ℝ, ℝ) Y (Bundle.Trivial ℝ Y) r t :=
  (FiberJetBundle.trivialEquiv ℝ Y r t).symm (j.inChart φ)

/-- Reading the coordinate section as a curve recovers the given chart jet. -/
@[simp] theorem trivialEquiv_sectionJet (j : CurveJetAt I r t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    FiberJetBundle.trivialEquiv ℝ Y r t (j.sectionJet φ) = j.inChart φ :=
  Equiv.apply_symm_apply _ _

/-- The local representation of a prolonged curve is the prolonged coordinate section. -/
theorem sectionJet_ofCurve (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) (hx : γ t = x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) (hφ : γ t ∈ φ.source) :
    (ofCurve r hγ hx).sectionJet φ =
      FiberJetBundle.jet 𝓘(ℝ, ℝ) Y r (V := Bundle.Trivial ℝ Y) (φ ∘ γ) t := by
  have hq := ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
  apply (FiberJetBundle.trivialEquiv ℝ Y r t).injective
  rw [trivialEquiv_sectionJet, inChart_ofCurve hγ hx φ hφ, FiberJetBundle.trivialEquiv_jet hq]

/-- The symmetric jet in a coordinate section reads off all the chart derivatives. -/
@[simp] theorem toJets_sectionJet (j : CurveJetAt I r t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    SymmetricJet.toJets ℝ ℝ Y r (j.sectionJet φ) = (j.inChart φ).coordinates := by
  rw [sectionJet, FiberJetBundle.toJets_trivialEquiv_symm]

/-- The value of the section jet is the coordinate of its base point. -/
@[simp] theorem valueL_sectionJet (j : CurveJetAt I r t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    SymmetricJet.valueL ℝ ℝ Y r (j.sectionJet φ) = φ x := by
  rw [SymmetricJet.valueL_apply (j.sectionJet φ), toJets_sectionJet]
  exact (JetAt.coordinates_zero_apply (j.inChart φ) 0).trans (value_inChart j φ)

/-- The chart jet agrees with the smooth jet bundle of the coordinate section. -/
theorem coordinates_inChart_ofCurve {γ : ℝ → Q} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hx : γ t = x) (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) (hφ : γ t ∈ φ.source) :
    ((ofCurve r hγ hx).inChart φ).coordinates =
      SymmetricJet.toJets ℝ ℝ Y r (FiberJetBundle.jet 𝓘(ℝ, ℝ) Y r
        (V := Bundle.Trivial ℝ Y) (φ ∘ γ) t) := by
  rw [← toJets_sectionJet, sectionJet_ofCurve hγ hx φ hφ]

/-- The coordinate section and curve descriptions commute with truncation. -/
theorem sectionJet_truncate {m : ℕ} (hm : m ≤ r) (j : CurveJetAt I r t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞) :
    (j.truncate hm).sectionJet φ = FiberJetBundle.truncate hm t (j.sectionJet φ) := by
  apply (FiberJetBundle.trivialEquiv ℝ Y m t).injective
  rw [FiberJetBundle.trivialEquiv_truncate, trivialEquiv_sectionJet, trivialEquiv_sectionJet,
    inChart_truncate]

/-- The higher chain rule for section jets on a configuration overlap and time change. -/
theorem sectionJet_map {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ t) (j : CurveJetAt I r (ρ t) x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Y) Q Y ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Z) Q Z ∞) (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) :
    (reparam (s := t) ρ j).sectionJet ψ =
      SymmetricJet.map ρ (fun z : ℝ × Y ↦ ψ (φ.symm z.2)) t (j.sectionJet φ) := by
  have hg := (φ.contDiffAt_comp_symm le_rfl hφ
    (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ))).snd' (x := t)
  simp only [Function.comp_apply] at hg
  rw [← valueL_sectionJet j φ] at hg
  apply SymmetricJet.ext
  rw [toJets_sectionJet, SymmetricJet.toJets_map hρ hg (by simp), toJets_sectionJet]
  exact coordinates_map_inChart hρ j φ ψ hφ hψ

end Manifold.CurveJetAt

end TauCeti

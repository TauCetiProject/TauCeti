/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Invariance
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Cone

/-!
# Integrals over unit fundamental domains on the norm-one surface

The units modulo torsion act on the norm-one surface by measure-preserving translations.
A unit fundamental domain on that surface can therefore be used to integrate an invariant
function without depending on the choice of domain.
-/

public section

open MeasureTheory NumberField NumberField.mixedEmbedding NumberField.Units Set
open scoped NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- The action of units modulo torsion on the norm-one surface. -/
noncomputable scoped instance : MulAction ((𝓞 K)ˣ ⧸ torsion K) (normOneSurface K) where
  smul g x := ⟨g • (x : realSpace K), QuotientGroup.induction_on g fun u ↦ by
    rw [mk_smul_realSpace]
    exact (unitScale_mem_normOneSurface u).2 x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : realSpace K))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : realSpace K))

/-- A representative unit acts on the surface by scaling its coordinates. -/
@[simp] theorem coe_mk_smul_normOneSurface (u : (𝓞 K)ˣ) (x : normOneSurface K) :
    ↑((QuotientGroup.mk u : (𝓞 K)ˣ ⧸ torsion K) • x) = unitScale u (x : realSpace K) :=
  (rfl)

private theorem mk_smul_eq_surfaceMul (u : (𝓞 K)ˣ) :
    (fun x : normOneSurface K ↦ (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ torsion K) • x) =
      surfaceMul ⟨unitScale u 1,
        (unitScale_mem_normOneSurface u).2 (by simp [mem_normOneSurface])⟩ := by
  funext x
  apply Subtype.ext
  simp only [coe_mk_smul_normOneSurface, surfaceMul_apply]
  ext w
  simp [unitScale_apply]

/-- Each unit acts continuously on the norm-one surface. -/
scoped instance : ContinuousConstSMul ((𝓞 K)ˣ ⧸ torsion K) (normOneSurface K) :=
  ⟨fun g ↦ QuotientGroup.induction_on g fun u ↦ by
    rw [mk_smul_eq_surfaceMul]
    exact (surfaceMul _).continuous⟩

/-- Translation by units preserves the surface Haar measure. -/
scoped instance : SMulInvariantMeasure ((𝓞 K)ˣ ⧸ torsion K) (normOneSurface K) (surfaceHaar K) :=
  ⟨fun g s hs ↦ QuotientGroup.induction_on g fun u ↦ by
    rw [mk_smul_eq_surfaceMul]
    exact (measurePreserving_surfaceMul _).measure_preimage hs.nullMeasurableSet⟩

/-- A unit fundamental domain on the norm-one surface is a measure-theoretic fundamental
domain for the action of units modulo torsion. -/
theorem IsUnitFundamentalDomain.isFundamentalDomain_surface {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    IsFundamentalDomain ((𝓞 K)ˣ ⧸ torsion K) (Subtype.val ⁻¹' D) (surfaceHaar K) := by
  have hmeas := (measurable_subtypeVal hD.measurableSet).nullMeasurableSet (μ := surfaceHaar K)
  refine IsFundamentalDomain.mk' hmeas fun x ↦ ?_
  obtain ⟨u, hu⟩ := hD.exists_unitScale_mem x x.property
  refine ⟨QuotientGroup.mk u, by simpa only [mem_preimage, coe_mk_smul_normOneSurface] using hu, ?_⟩
  intro g hg
  induction g using QuotientGroup.induction_on with
  | H v =>
    simp only [mem_preimage, coe_mk_smul_normOneSurface] at hg
    have huv : v * u⁻¹ ∈ torsion K := by
      apply (hD.unitScale_mem_iff _ hu _).mp
      simpa only [unitScale_unitScale, inv_mul_cancel_right] using hg
    exact QuotientGroup.eq_iff_div_mem.mpr (by simpa only [div_eq_mul_inv] using huv)

end TauCeti.LFunctions

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Dual-density tests from a pairing and a density

Let `V` and `V'` be smooth real vector bundles over a manifold `M`, let `b` be a smooth field of
bilinear forms pairing their fibres, `b x : V' x → V x → ℝ`, and let `ρ` be a smooth density without
zeros. Then `v ↦ (w ↦ b(v, w) ρ)` maps `V'` into the dual-density bundle `Hom(V, |Λ|)` of `V`
(`TauCeti.pairingDensityMap b ρ hρ x`), smoothly on total spaces
(`TauCeti.contMDiff_pairingDensityMap`), so it sends the tests of `V'` to dual-density tests of `V`
(`TauCeti.BundleTest.pairingDensityCLM`). The distributional sections of `V` are the functionals on
the dual-density tests, so this is how a measure-dependent pairing of the sections of `V` with
those of `V'` is read in the measure-free language of densities: if `μ` is the measure of the
density `ρ`, in the sense that `∫ f dμ` is the integral of the density `f ρ` for every continuous
compactly supported function `f`, then the pairing of the dual-density test of `v` with a smooth
section `u` of `V` integrates to `∫ b(v, u) dμ`
(`TauCeti.BundleTest.integralDensity_pairingDensityCLM_apply`).

For a fibre metric `g` this map is the identification `TauCeti.dualDensityEquiv g` of a bundle with
its dual-density bundle.

## Main declarations

* `TauCeti.pairingDensityMap b ρ hρ x`: the fibre map `v ↦ (w ↦ b(v, w) ρ_x)`, smooth on total
  spaces (`TauCeti.contMDiff_pairingDensityMap`).
* `TauCeti.BundleTest.pairingDensityCLM b hb ρ hρ`: the induced continuous linear map from the tests
  of `V'` to the dual-density tests of `V`.
* `TauCeti.BundleTest.integralDensity_pairingDensityCLM_apply`: its pairings with smooth sections
  are integrals of `b` against the measure of `ρ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities on manifolds, and the identification of densities
  with functions through a positive density).
-/

public noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ρ : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V']

variable (ρ) in
/-- A field `b` of bilinear forms pairing `V'` with `V` and a density `ρ` without zeros send a
vector `v ∈ V' x` to the dual density `w ↦ b(v, w) ρ_x` of `V`. -/
def pairingDensityMap (b : ∀ x, V' x →L[ℝ] V x →L[ℝ] ℝ) (hρ : ∀ x, ρ x ≠ 0) (x : M) :
    V' x →ₗ[ℝ] (V x →L[ℝ] DensityBundle I M x) where
  toFun v := (scalarDualDensityEquiv ρ hρ x 1).comp (b x v)
  map_add' v w := by rw [map_add, ContinuousLinearMap.comp_add]
  map_smul' c v := by rw [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply]

omit [FiniteDimensional ℝ F'] in
@[simp]
theorem pairingDensityMap_apply_apply (b : ∀ x, V' x →L[ℝ] V x →L[ℝ] ℝ) (hρ : ∀ x, ρ x ≠ 0)
    (x : M) (v : V' x) (w : V x) : pairingDensityMap ρ b hρ x v w = b x v w • ρ x := by
  simp [pairingDensityMap, scalarDualDensityEquiv_apply_apply]

/-- The map `v ↦ (w ↦ b(v, w) ρ)` from `V'` to the dual-density bundle of `V` is smooth on total
spaces when the field of bilinear forms `b` is smooth. -/
theorem contMDiff_pairingDensityMap {b : ∀ x, V' x →L[ℝ] V x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F →L[ℝ] ℝ)) ∞ fun x ↦
      TotalSpace.mk' (F' →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V' y →L[ℝ] V y →L[ℝ] ℝ) x (b x))
    (hρ : ∀ x, ρ x ≠ 0) :
    ContMDiff (I.prod 𝓘(ℝ, F')) (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ fun p : TotalSpace F' V' ↦
      TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] DensityBundle I M x) p.proj
        (pairingDensityMap ρ b hρ p.proj p.snd) := by
  -- `v ↦ b(v, ·)` is a smooth bundle map into the dual bundle, and post-composing with the
  -- smooth family of maps `t ↦ t ρ` from the trivial line to the density line is smooth.
  have hb' := (contMDiff_hom_bundle_iff (fun x ↦ b x)).1 hb
  have hψ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ fun p : TotalSpace ℝ (Trivial M ℝ) ↦
      TotalSpace.mk' ℝ (E := DensityBundle I M) p.proj
        (scalarDualDensityEquiv ρ hρ p.proj 1 p.snd) :=
    (contMDiff_hom_bundle_iff (fun x ↦ scalarDualDensityEquiv ρ hρ x 1)).1
      ((contMDiff_scalarDualDensityEquiv hρ).comp
        (Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_const⟩))
  exact (contMDiff_clm_bundle_postcomp (fun x ↦ scalarDualDensityEquiv ρ hρ x 1) hψ).comp hb'

/-! ### Bundle tests -/

namespace BundleTest

variable [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' V' I]
  {b : ∀ x, V' x →L[ℝ] V x →L[ℝ] ℝ}

variable (ρ b) in
/-- **Dual-density tests from a pairing.** A smooth field `b` of bilinear forms pairing `V'` with
`V` and a density `ρ` without zeros send a test `v` of `V'` to the dual-density test
`x ↦ (w ↦ b(v x, w) ρ x)` of `V`, continuously for the test topologies. -/
def pairingDensityCLM
    (hb : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F →L[ℝ] ℝ)) ∞ fun x ↦
      TotalSpace.mk' (F' →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V' y →L[ℝ] V y →L[ℝ] ℝ) x (b x))
    (hρ : ∀ x, ρ x ≠ 0) : BundleTest I F' V' →L[ℝ] DualDensityTest I M F V :=
  mapCLM (pairingDensityMap ρ b hρ) (contMDiff_pairingDensityMap hb hρ)

variable {hb : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F →L[ℝ] ℝ)) ∞ fun x ↦
    TotalSpace.mk' (F' →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V' y →L[ℝ] V y →L[ℝ] ℝ) x (b x)}
  {hρ : ∀ x, ρ x ≠ 0}

/-- The dual-density test of a test `v` is `w ↦ b(v x, w) ρ x` at `x`. -/
@[simp]
theorem pairingDensityCLM_apply_apply (v : BundleTest I F' V') (x : M) (w : V x) :
    pairingDensityCLM ρ b hb hρ v x w = b x (v x) w • ρ x := by
  rw [pairingDensityCLM, mapCLM_apply, pairingDensityMap_apply_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F']
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' V' I] in
include hb in
/-- The pairing `x ↦ b(v x, u x)` of a test `v` of `V'` with a smooth section `u` of `V` is a
continuous function with compact support. -/
private theorem continuous_apply_apply_and_hasCompactSupport (v : BundleTest I F' V')
    (u : Cₛ^∞⟮I; F, V⟯) :
    Continuous (fun x ↦ b x (v x) (u x)) ∧ HasCompactSupport fun x ↦ b x (v x) (u x) := by
  refine ⟨continuousOn_univ.1 (ContMDiffOn.clm_bundle_apply₂_trivial (b := id) hb.contMDiffOn
    v.contMDiff.contMDiffOn u.contMDiff.contMDiffOn).continuousOn, ?_⟩
  refine .intro' v.isCompact_tsupport isClosed_closure fun x hx ↦ ?_
  simp [show v x = 0 by simpa using fun h ↦ hx (subset_closure h)]

/-- **Pairings of dual-density tests from a pairing are integrals.** Let `μ` be the measure of the
density `ρ`: `∫ f dμ` is the integral of the density `f ρ` for every continuous compactly
supported function `f`. Then the pairing of the dual-density test of a test `v` of `V'` with a
smooth section `u` of `V` integrates to `∫ b(v, u) dμ`. -/
theorem integralDensity_pairingDensityCLM_apply [MeasurableSpace M] {μ : Measure M}
    (hμ : ∀ f : M → ℝ, Continuous f → HasCompactSupport f →
      ∫ x, f x ∂μ = integralDensity fun x ↦ f x • ρ x)
    (v : BundleTest I F' V') (u : Cₛ^∞⟮I; F, V⟯) :
    integralDensity (fun x ↦ pairingDensityCLM ρ b hb hρ v x (u x)) =
      ∫ x, b x (v x) (u x) ∂μ := by
  obtain ⟨hc, hs⟩ := continuous_apply_apply_and_hasCompactSupport (hb := hb) v u
  simp only [pairingDensityCLM_apply_apply]
  exact (hμ _ hc hs).symm

end BundleTest

/-! ### Complex pairings -/

section Complex

variable [T2Space M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {Y : M → Type*} [TopologicalSpace (TotalSpace G Y)] [∀ x, AddCommGroup (Y x)]
  [∀ x, Module ℝ (Y x)] [∀ x, Module ℂ (Y x)] [∀ x, IsScalarTower ℝ ℂ (Y x)]
  [∀ x, TopologicalSpace (Y x)] [∀ x, IsTopologicalAddGroup (Y x)] [∀ x, ContinuousSMul ℝ (Y x)]
  [FiberBundle G Y] [VectorBundle ℝ G Y] [ContMDiffVectorBundle ∞ G Y I]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {Y' : M → Type*} [TopologicalSpace (TotalSpace G' Y')] [∀ x, AddCommGroup (Y' x)]
  [∀ x, Module ℝ (Y' x)] [∀ x, Module ℂ (Y' x)] [∀ x, IsScalarTower ℝ ℂ (Y' x)]
  [∀ x, TopologicalSpace (Y' x)] [∀ x, IsTopologicalAddGroup (Y' x)]
  [∀ x, ContinuousSMul ℝ (Y' x)] [FiberBundle G' Y'] [VectorBundle ℝ G' Y']
  [ContMDiffVectorBundle ∞ G' Y' I]
  {β : ∀ x, Y x →ₗ[ℂ] Y' x →ₗ[ℂ] ℂ}
  (hβ : ∀ (s : Cₛ^∞⟮I; G, Y⟯) (s' : Cₛ^∞⟮I; G', Y'⟯),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))

include hβ in
/-- **Dual-density tests from a complex pairing.** Let `β` be a complex-bilinear pairing of `Y` with
`Y'`, smooth on smooth sections, and let `μ` be the measure of the density `ρ`, finite on compact
sets. The pairing of the dual-density test `w ↦ Re β(w, v) ρ` of a test `v` of `Y'`
(`TauCeti.BundleTest.pairingDensityCLM` of `TauCeti.rePairingCLM β`) with a smooth section `u` of
`Y` integrates to the real part of `∫ β(u, v) dμ`. -/
theorem BundleTest.integralDensity_pairingDensityCLM_rePairingCLM_apply [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ f : M → ℝ, Continuous f → HasCompactSupport f →
      ∫ x, f x ∂μ = integralDensity fun x ↦ f x • ρ x)
    (hρ : ∀ x, ρ x ≠ 0) (v : BundleTest I G' Y') (u : Cₛ^∞⟮I; G, Y⟯) :
    integralDensity (fun x ↦ pairingDensityCLM ρ (rePairingCLM (V := G) (V' := G') β)
        (contMDiff_rePairingCLM hβ) hρ v x (u x)) = (∫ x, β x (u x) (v x) ∂μ).re := by
  let v' := (BundleTest.ofCompactlySupported I G' Y').symm v
  rw [integralDensity_pairingDensityCLM_apply hμ]
  simpa using integral_re ((hβ u v'.val).continuous.integrable_of_hasCompactSupport (μ := μ)
    (hasCompactSupport_pairing (.inr (ContMDiffSection.mem_compactlySupported.1 v'.property))))

end Complex

end TauCeti

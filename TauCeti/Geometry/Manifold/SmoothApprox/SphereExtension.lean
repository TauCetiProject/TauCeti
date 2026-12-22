/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.SmoothApprox.Basic
public import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Topology.Homotopy.Affine

/-!
# Smooth extensions of nullhomotopic maps of spheres

A nullhomotopic `C^m` map from a unit sphere into a manifold without boundary points has a
`C^m` extension to the ambient space. The extension may be chosen to agree with the radially
constant continuation beyond any prescribed positive radius. In particular, taking the radius
strictly less than one preserves the original parametrization on a collar of the unit sphere.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace ContinuousMap

variable {E F H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ F H} [IsManifold J ∞ M] [BoundarylessManifold J M] [T2Space M]
  {m : ℕ∞} {f : C(sphere (0 : E) 1, M)}

/-- Apply a radial retraction after dilating the entire ambient space. -/
private noncomputable def dilatedRadialRetraction (a : ℝ) : C(E, closedBall (0 : E) 1) :=
  ⟨fun x ↦ TauCeti.radialRetractionToClosedBall zero_le_one (a • x),
    (TauCeti.continuous_radialRetractionToClosedBall zero_le_one).comp
      (continuous_const.smul continuous_id)⟩

/-- Beyond the radius at which the dilated point reaches the unit sphere, the retraction
is its radial projection to the unit sphere. -/
private theorem coe_dilatedRadialRetraction_eq_normalize {a : ℝ} (ha : 0 < a) {x : E}
    (hx : 1 ≤ a * ‖x‖) : (dilatedRadialRetraction a x : E) = NormedSpace.normalize x := by
  have hlarge : 1 ≤ ‖a • x‖ := by rwa [norm_smul, Real.norm_of_nonneg ha.le]
  simp only [dilatedRadialRetraction, ContinuousMap.coe_mk,
    TauCeti.coe_radialRetractionToClosedBall]
  rw [TauCeti.radialRetraction_of_le_norm hlarge, ← NormedSpace.normalize_smul_of_pos ha]
  simp [NormedSpace.normalize, one_div]

/-- A continuous filling of a regular unit sphere can be compressed and smoothed while
keeping the radial continuation fixed on the exterior of a smaller ball. -/
private theorem exists_contMDiff_homotopicRel_radial
    (F : C(closedBall (0 : E) 1, M))
    (hF : ∀ x : sphere (0 : E) 1, F ⟨x, sphere_subset_closedBall x.property⟩ = f x)
    (hf : ContMDiff (𝓡 n) J m f) {r : ℝ} (hr : 0 < r) :
    ∃ g : C(E, M), ContMDiff 𝓘(ℝ, E) J m g ∧
      (F.comp (dilatedRadialRetraction (2 / r))).HomotopicRel g {x | r ≤ ‖x‖} ∧
      ∀ x : TauCeti.puncturedSpace E, r ≤ ‖(x : E)‖ →
        g x = f (TauCeti.normalizeSphereMap (n := n) (m := (m : ℕ∞ω)) x) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let P : C(E, closedBall (0 : E) 1) := dilatedRadialRetraction (2 / r)
  let G := F.comp P
  let U : Opens E := ⟨{x | r / 2 < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
  let V := TauCeti.puncturedSpace E
  have hUV : (U : Set E) ⊆ V := by
    intro x hx
    exact TauCeti.mem_puncturedSpace.mpr (norm_pos_iff.1 ((half_pos hr).trans hx))
  have hrad (x : V) (hx : r / 2 ≤ ‖(x : E)‖) :
      G x = f (TauCeti.normalizeSphereMap (n := n) (m := (m : ℕ∞ω)) x) := by
    have hlarge : 1 ≤ (2 / r) * ‖(x : E)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      nlinarith
    simp only [G, ContinuousMap.comp_apply]
    rw [← hF (TauCeti.normalizeSphereMap (n := n) (m := (m : ℕ∞ω)) x)]
    congr 1
    apply Subtype.ext
    rw [TauCeti.coe_normalizeSphereMap_apply]
    exact coe_dilatedRadialRetraction_eq_normalize (div_pos (by norm_num) hr) hlarge
  have hU : ContMDiffOn 𝓘(ℝ, E) J m G U := by
    have hcomp : ContMDiff 𝓘(ℝ, E) J m (fun x : V ↦
        f (TauCeti.normalizeSphereMap (n := n) (m := (m : ℕ∞ω)) x)) :=
      hf.comp (TauCeti.normalizeSphereMap (n := n) (m := (m : ℕ∞ω))).contMDiff
    intro x hx
    let xV : V := ⟨x, hUV hx⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := xV)).1
    apply (hcomp xV).congr_of_eventuallyEq
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (U.is_open'.mem_nhds hx)] with y hy
    exact hrad y (le_of_lt hy)
  let S : Set E := {x | r ≤ ‖x‖}
  have hS : IsClosed S := isClosed_le continuous_const continuous_norm
  have hSU : (U : Set E) ∈ 𝓝ˢ S :=
    U.is_open'.mem_nhdsSet.2 (fun _ hx ↦ (half_lt_self hr).trans_le hx)
  have hG : IsCompact (closure (range G)) := by
    have : CompactSpace (closedBall (0 : E) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : E) 1)
    exact (isCompact_range F.continuous).closure_of_subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨P x, rfl⟩)
  obtain ⟨g, hg, H⟩ := G.exists_contMDiff_homotopicRel_of_isCompact_closure_range m hG hS hSU hU
  exact ⟨g, hg, H, fun x hx ↦ (H.fst_eq_snd hx).symm.trans (hrad x ((half_lt_self hr).le.trans hx))⟩

/-- A `C^m` map on the unit sphere with a continuous filling has an ambient `C^m` extension
in the same relative homotopy class on the closed unit ball. Outside any specified positive
radius `r`, the extension is the given sphere map composed with radial projection. -/
theorem exists_contMDiff_extension_homotopicRel
    (F : C(closedBall (0 : E) 1, M))
    (hF : ∀ x : sphere (0 : E) 1, F ⟨x, sphere_subset_closedBall x.property⟩ = f x)
    (hf : ContMDiff (𝓡 n) J m f) {r : ℝ} (hr : 0 < r) :
    ∃ g : C(E, M), ContMDiff 𝓘(ℝ, E) J m g ∧
      F.HomotopicRel (g.comp (ContinuousMap.subtypeVal _))
        (Subtype.val ⁻¹' sphere (0 : E) 1) ∧
      ∀ x : TauCeti.puncturedSpace E, r ≤ ‖(x : E)‖ →
        g x = f (TauCeti.normalizeSphereMap (n := n) (m := (m : ℕ∞ω)) x) := by
  let ρ := min r 1
  have hρ : 0 < ρ := lt_min hr zero_lt_one
  have hρ₁ : ρ ≤ 1 := min_le_right _ _
  obtain ⟨g, hg, ⟨K⟩, hEq⟩ := exists_contMDiff_homotopicRel_radial F hF hf hρ
  let i : C(closedBall (0 : E) 1, E) := ContinuousMap.subtypeVal _
  let P := dilatedRadialRetraction (E := E) (2 / ρ)
  let S : Set (closedBall (0 : E) 1) := Subtype.val ⁻¹' sphere (0 : E) 1
  let K' : ((F.comp P).comp i).HomotopyRel (g.comp i) S :=
    ⟨K.toHomotopy.compContinuousMap i, fun t x hx ↦
      K.eq_fst t (hρ₁.trans_eq (mem_sphere_zero_iff_norm.1 hx).symm)⟩
  have hfix (x : closedBall (0 : E) 1) (hx : x ∈ S) : x = P (i x) := by
    have hnorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hlarge : 1 ≤ (2 / ρ) * ‖(x : E)‖ := by
      rw [hnorm, mul_one, le_div_iff₀ hρ, one_mul]
      linarith
    have hP := coe_dilatedRadialRetraction_eq_normalize (div_pos (by norm_num) hρ) hlarge
    exact Subtype.ext ((hP.trans (NormedSpace.normalize_eq_self_of_norm_eq_one hnorm)).symm)
  let L : (ContinuousMap.id _).HomotopyRel (P.comp i) S :=
    ⟨Homotopy.affineOfConvex (convex_closedBall (0 : E) 1) _ _,
      fun t x hx ↦ Homotopy.affineOfConvex_eq_of_eq _ t (hfix x hx)⟩
  exact ⟨g, hg, ⟨(L.compContinuousMap F).trans K'⟩,
    fun x hx ↦ hEq x ((min_le_left r 1).trans hx)⟩

/-- A `C^m` map from the unit sphere is nullhomotopic precisely when it has a global `C^m`
extension to the ambient space. -/
theorem nullhomotopic_iff_exists_contMDiff_extension (f : C(sphere (0 : E) 1, M))
    (hf : ContMDiff (𝓡 n) J m f) :
    f.Nullhomotopic ↔ ∃ g : E → M, ContMDiff 𝓘(ℝ, E) J m g ∧
      ∀ x : sphere (0 : E) 1, g x = f x := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := f.nullhomotopic_iff_exists_extension_closedBall.1 h
    obtain ⟨g, hg, K, -⟩ := exists_contMDiff_extension_homotopicRel F hF hf zero_lt_one
    exact ⟨g, hg, fun x ↦ (K.fst_eq_snd (x := ⟨x, sphere_subset_closedBall x.property⟩)
      x.property).symm.trans (hF x)⟩
  · rintro ⟨g, hg, hEq⟩
    exact f.nullhomotopic_iff_exists_extension_closedBall.2
      ⟨⟨fun x ↦ g x, hg.continuous.comp continuous_subtypeVal⟩, hEq⟩

end ContinuousMap

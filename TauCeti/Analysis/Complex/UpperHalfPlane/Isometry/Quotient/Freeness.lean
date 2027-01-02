/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction.Discrete
import TauCeti.GroupTheory.GroupAction.FixedBy
import TauCeti.Topology.Algebra.GroupAction.FreeLocus

/-!
# Freeness and orbit coverings of the upper half-plane

Every nonidentity projective isometry of `ℍ` has a fixed set with empty interior. The
fixed-point formulas give a singleton for elliptic isometries and a vertical line or
semicircle for reflections. Local injectivity of the orbit projection at a point forces
its stabilizer to be trivial. For a discrete subgroup of `PGL(2, ℝ)`, the orbit projection
is a covering map exactly when the action is free.

The complementary free-action covering construction appears in shuxuezhuyi's
[`discontinuous_free_orbit_quotient_covering`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Quotient/Mobius.lean#L119-L125).
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open Set UpperHalfPlane
open scoped MatrixGroups Topology

namespace TauCeti.UpperHalfPlane

/-- The set of fixed points of a nonidentity projective isometry of `ℍ` has empty interior. -/
theorem interior_fixedBy_eq_empty {γ : PGL(2, ℝ)} (hγ : γ ≠ 1) :
    interior (MulAction.fixedBy ℍ γ) = ∅ := by
  obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  have hfixed : MulAction.fixedBy ℍ (Matrix.ProjGenLinGroup.mk g) =
      MulAction.fixedBy ℍ g := by
    ext z
    simp only [MulAction.mem_fixedBy, pglMk_smul]
  rw [hfixed]
  rcases (MulAction.fixedBy ℍ g).eq_empty_or_nonempty with hempty | ⟨z, hz⟩
  · rw [hempty, interior_empty]
  have hfix : g • z = z := MulAction.mem_fixedBy.1 hz
  rcases g.det_ne_zero.lt_or_gt with hneg | hpos
  · have htrace := (exists_gl_smul_eq_self_iff_trace_eq_zero hneg).1 ⟨z, hfix⟩
    by_cases hc : g 1 0 = 0
    · have hline : MulAction.fixedBy ℍ g = re ⁻¹' {g 0 1 / (2 * g 1 1)} := by
        ext w
        simp only [MulAction.mem_fixedBy, gl_smul_eq_self_iff_re_eq htrace hc,
          Set.mem_preimage, Set.mem_singleton_iff]
      rw [hline, ← isOpenMap_re.preimage_interior_eq_interior_preimage continuous_re,
        interior_singleton, Set.preimage_empty]
    · have hcircle : MulAction.fixedBy ℍ g =
          ((↑) : ℍ → ℂ) ⁻¹' Metric.sphere (-g 1 1 / g 1 0) (√(-g.val.det) / |g 1 0|) := by
        ext w
        simp only [MulAction.mem_fixedBy, gl_smul_eq_self_iff_dist_eq hneg htrace hc,
          Set.mem_preimage, Metric.mem_sphere]
      rw [hcircle, ← isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
        continuous_coe, interior_sphere', Set.preimage_empty]
  · have hcenter : g ∉ Subgroup.center _ := Matrix.ProjGenLinGroup.mk_eq_one.not.1 hγ
    have hell := isElliptic_of_exists_smul_eq_self hpos hcenter ⟨z, hfix⟩
    have hsingleton : MulAction.fixedBy ℍ g = {fixedPt g hell} := by
      ext w
      simp only [MulAction.mem_fixedBy, gl_smul_eq_self_iff_eq_fixedPt hpos hell,
        Set.mem_singleton_iff]
    rw [hsingleton, interior_singleton]

variable {Γ : Subgroup PGL(2, ℝ)}

private theorem interior_fixedBy_subgroup_eq_empty (γ : Γ) (hγ : γ ≠ 1) :
    interior (MulAction.fixedBy ℍ γ) = ∅ := by
  rw [Subgroup.fixedBy_eq_fixedBy_coe]
  exact interior_fixedBy_eq_empty (OneMemClass.coe_eq_one.not.2 hγ)

/-- A point fixed by a nonidentity subgroup element has no neighborhood on which the orbit
projection is injective. -/
theorem not_injOn_quotientMk_of_smul_eq_self {γ : Γ} (hγ : γ ≠ 1) {z : ℍ}
    (hfix : γ • z = z) {U : Set ℍ} (hU : U ∈ 𝓝 z) :
    ¬ Set.InjOn (Quotient.mk (MulAction.orbitRel Γ ℍ)) U := by
  intro hinj
  have hz := TauCeti.mem_interior_fixedBy_of_injOn_quotientMk hU hinj hfix
  rwa [interior_fixedBy_subgroup_eq_empty γ hγ] at hz

/-- If the upper half-plane orbit projection is locally injective, the subgroup acts freely. -/
theorem isCancelSMul_of_isLocallyInjective_quotientMk
    (hq : IsLocallyInjective (Quotient.mk (MulAction.orbitRel Γ ℍ))) :
    IsCancelSMul Γ ℍ :=
  TauCeti.isCancelSMul_of_isLocallyInjective_quotientMk interior_fixedBy_subgroup_eq_empty hq

/-- The orbit projection of a discrete subgroup of `PGL(2, ℝ)` on `ℍ` is a covering map
exactly when the subgroup acts freely. -/
theorem isCoveringMap_quotientMk_iff_isCancelSMul [DiscreteTopology Γ] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ ℍ)) ↔ IsCancelSMul Γ ℍ :=
  TauCeti.isCoveringMap_quotientMk_iff_isCancelSMul interior_fixedBy_subgroup_eq_empty

variable {g : GL (Fin 2) ℝ}

private theorem exists_ne_one_smul_eq_fixedPt_of_isElliptic
    (hg : Matrix.ProjGenLinGroup.mk g ∈ Γ) (hell : g.IsElliptic) :
    ∃ γ : Γ, γ ≠ 1 ∧ γ • fixedPt g hell = fixedPt g hell := by
  have hdet : 0 < g.val.det := by
    have hdiscr : g.val.discr < 0 := hell
    rw [Matrix.discr_fin_two] at hdiscr
    linarith [sq_nonneg g.val.trace]
  have hmk : Matrix.ProjGenLinGroup.mk g ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1
      (Matrix.ProjGenLinGroup.mk_eq_one.1 h)
    apply hell.c_ne_zero
    change g.val 1 0 = 0
    rw [← ha]
    simp [Matrix.scalar_apply]
  refine ⟨⟨_, hg⟩, OneMemClass.coe_eq_one.not.1 hmk, ?_⟩
  rw [Subgroup.mk_smul, pglMk_smul]
  exact (gl_smul_eq_self_iff_eq_fixedPt hdet hell).2 rfl

/-- The orbit projection is noninjective on each neighborhood of the fixed point of an
elliptic matrix whose projective class belongs to `Γ`. -/
theorem not_injOn_quotientMk_of_isElliptic (hg : Matrix.ProjGenLinGroup.mk g ∈ Γ)
    (hell : g.IsElliptic) {U : Set ℍ} (hU : U ∈ 𝓝 (fixedPt g hell)) :
    ¬ Set.InjOn (Quotient.mk (MulAction.orbitRel Γ ℍ)) U := by
  obtain ⟨γ, hγ, hfix⟩ := exists_ne_one_smul_eq_fixedPt_of_isElliptic hg hell
  exact not_injOn_quotientMk_of_smul_eq_self hγ hfix hU

/-- The upper half-plane orbit projection of a projective subgroup containing the class of an
elliptic matrix is not a covering map. -/
theorem not_isCoveringMap_quotientMk_of_isElliptic (hg : Matrix.ProjGenLinGroup.mk g ∈ Γ)
    (hell : g.IsElliptic) : ¬ IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ ℍ)) := by
  intro hq
  obtain ⟨γ, hγ, hfix⟩ := exists_ne_one_smul_eq_fixedPt_of_isElliptic hg hell
  have hfree := isCancelSMul_of_isLocallyInjective_quotientMk
    hq.isLocalHomeomorph.isLocallyInjective
  exact hγ (isCancelSMul_iff_eq_one_of_smul_eq.1 hfree γ _ hfix)

end TauCeti.UpperHalfPlane

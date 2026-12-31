/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Covering.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Topology.Algebra.GroupAction.FreeLocus

/-!
# Elliptic fixed points obstruct orbit coverings

If the orbit projection of a subgroup of `PGL(2, ℝ)` were injective on a neighborhood of
an elliptic element's fixed point, the element would fix an open neighborhood of that point.
Its fixed set is a singleton with empty interior in `ℍ`. The orbit projection therefore
fails local injectivity at the fixed point and cannot be a covering map.

The complementary free-action covering construction appears in shuxuezhuyi's
[`discontinuous_free_orbit_quotient_covering`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Quotient/Mobius.lean#L119-L125).
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open UpperHalfPlane
open scoped MatrixGroups Topology

namespace TauCeti.UpperHalfPlane

variable {Γ : Subgroup PGL(2, ℝ)} {g : GL (Fin 2) ℝ}

/-- The orbit projection is noninjective on each neighborhood of the fixed point of an
elliptic matrix whose projective class belongs to `Γ`. -/
theorem not_injOn_quotientMk_of_isElliptic (hg : Matrix.ProjGenLinGroup.mk g ∈ Γ)
    (hell : g.IsElliptic) {U : Set ℍ} (hU : U ∈ 𝓝 (fixedPt g hell)) :
    ¬ Set.InjOn (Quotient.mk (MulAction.orbitRel Γ ℍ)) U := by
  intro hinj
  have hdet : 0 < g.val.det := by
    have hdiscr : g.val.discr < 0 := hell
    rw [Matrix.discr_fin_two] at hdiscr
    linarith [sq_nonneg g.val.trace]
  let γ : Γ := ⟨Matrix.ProjGenLinGroup.mk g, hg⟩
  have hfix (z : ℍ) : γ • z = z ↔ z = fixedPt g hell := by
    rw [Subgroup.smul_def, pglMk_smul]
    exact gl_smul_eq_self_iff_eq_fixedPt hdet hell
  have hsingleton : MulAction.fixedBy ℍ γ = {fixedPt g hell} := by
    ext z
    simp only [MulAction.mem_fixedBy, hfix, Set.mem_singleton_iff]
  have hmem := mem_interior_fixedBy_of_injOn_quotientMk hU hinj ((hfix _).2 rfl)
  rwa [hsingleton, interior_singleton] at hmem

/-- The upper half-plane orbit projection of a projective subgroup containing the class of an
elliptic matrix is not a covering map. -/
theorem not_isCoveringMap_quotientMk_of_isElliptic (hg : Matrix.ProjGenLinGroup.mk g ∈ Γ)
    (hell : g.IsElliptic) : ¬ IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ ℍ)) := by
  intro h
  obtain ⟨U, hU, hinj⟩ := isLocallyInjective_iff_nhds.mp
    h.isLocalHomeomorph.isLocallyInjective (fixedPt g hell)
  exact not_injOn_quotientMk_of_isElliptic hg hell hU hinj

end TauCeti.UpperHalfPlane

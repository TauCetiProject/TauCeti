/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Orientation.Atlas
public import TauCeti.Geometry.Manifold.Orientation.Preserving

/-!
# Orientations of quotients by discrete groups of translations

Let `L` be a discrete subgroup of a finite-dimensional real normed space `E`, such as a lattice.
The charts of the quotient `E ⧸ L` (`AddAction.orbitRel.Quotient L E`) are local inverses of the
orbit projection `π : E → E ⧸ L`, and two of them differ near each point by a translation by an
element of `L`. The coordinate changes of the atlas are therefore translations of `E`, with
derivative the identity, so the atlas of `E ⧸ L` is an oriented atlas
(`Submodule.instHasGroupoidOrbitRelQuotientOrientationPreservingGroupoid`).

Consequently every orientation `o` of `E` descends to an orientation of `E ⧸ L`
(`Submodule.orbitRelQuotientOrientation L o`), the orientation of this oriented atlas with model
orientation `o`. Since the tangent spaces of `E ⧸ L` are `E`, it is the orientation which is `o` at
every point (`Submodule.orientationAt_orbitRelQuotientOrientation`), and the orbit projection
preserves orientation from the constant orientation `o` of `E` to it
(`Submodule.isOrientationPreservingAt_orbitRelQuotient_mk`). For the integer lattice of `ℝⁿ` this
orients the flat torus `ℝⁿ / ℤⁿ`.

## Main declarations

* `Submodule.instHasGroupoidOrbitRelQuotientOrientationPreservingGroupoid`: the coordinate changes
  of `E ⧸ L` preserve orientation.
* `Submodule.orbitRelQuotientOrientation L o`: the orientation of `E ⧸ L` descended from an
  orientation `o` of `E`.
* `Submodule.orientationAt_orbitRelQuotientOrientation`: it is `o` at every point.
* `Submodule.isOrientationPreservingAt_orbitRelQuotient_mk`: the orbit projection preserves
  orientation.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 15 (oriented atlases) and Chapter 21 (quotients by
  discrete group actions).
-/

public section

noncomputable section

open Filter Set TauCeti TauCeti.Manifold.Orientation
open scoped Manifold Topology

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

local notation "Q" => AddAction.orbitRel.Quotient L E
local notation "q" => _root_.Quotient.mk (AddAction.orbitRel L E)

variable {L} in
/-- A coordinate change of `E ⧸ L` preserves orientation: near each point of its domain it is a
translation of `E`. -/
private theorem orientationPreservingOn_symm_trans {c c' : OpenPartialHomeomorph Q E}
    (hc : c ∈ atlas E Q) (hc' : c' ∈ atlas E Q) :
    OrientationPreservingOn 𝓘(ℝ, E) (c.symm ≫ₕ c') (c.symm ≫ₕ c').source := by
  rw [orientationPreservingOn_iff]
  intro u hu
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.symm_source] at hu
  -- On the target of `c`, the inverse of `c` is the orbit projection.
  have hsymm : ∀ w ∈ c.target, c.symm w = q w :=
    fun _ hw ↦ symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc hw
  rw [hsymm u hu.1] at hu
  obtain ⟨l, -, hl⟩ := L.exists_eventuallyEq_sub_of_mem_atlas_orbitRelQuotient hc' hu.2
  have heq : ⇑(c.symm ≫ₕ c') =ᶠ[𝓝 u] fun w ↦ w - l := by
    filter_upwards [hl, c.open_target.mem_nhds hu.1] with w hw hw'
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm w hw']
    exact hw
  have hd : HasFDerivAt (c.symm ≫ₕ c') (ContinuousLinearMap.id ℝ E) u :=
    ((hasFDerivAt_id u).sub_const l).congr_of_eventuallyEq heq
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, id_eq, fderivWithin_univ, differentiableWithinAt_univ, hd.fderiv,
    ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact ⟨hd.differentiableAt, one_pos⟩

/-- The coordinate changes of the quotient `E ⧸ L` of a finite-dimensional real normed space by a
discrete subgroup preserve orientation: its charts are local inverses of the orbit projection,
which differ from each other near each point by a translation. -/
instance instHasGroupoidOrbitRelQuotientOrientationPreservingGroupoid :
    HasGroupoid Q (orientationPreservingGroupoid 𝓘(ℝ, E)) where
  compatible {c c'} hc hc' := by
    refine mem_orientationPreservingGroupoid_iff.mpr
      ⟨orientationPreservingOn_symm_trans hc hc', ?_⟩
    -- The inverse coordinate change is the coordinate change in the other direction.
    rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact orientationPreservingOn_symm_trans hc' hc

variable {ι : Type*} [Fintype ι]

/-- The orientation of the quotient `E ⧸ L` by a discrete subgroup descended from an orientation
`o` of `E`: the orientation of the oriented atlas of `E ⧸ L` with model orientation `o`. It is `o`
at every point (`Submodule.orientationAt_orbitRelQuotientOrientation`). -/
def orbitRelQuotientOrientation (o : Orientation ℝ E ι) (hι : Fintype.card ι = Module.finrank ℝ E) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, E) Q ι :=
  (isOrientedAtlas_atlas 𝓘(ℝ, E) 1 Q).orientation o hι

/-- The descended orientation of `E ⧸ L` is `o` at every point, the tangent spaces of `E ⧸ L` being
`E`. -/
@[simp]
theorem orientationAt_orbitRelQuotientOrientation (o : Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E) (x : Q) :
    (L.orbitRelQuotientOrientation o hι).orientationAt x = o :=
  (isOrientedAtlas_atlas 𝓘(ℝ, E) 1 Q).orientationAt_orientation o hι (chart_mem_atlas E x)

/-- The orbit projection `E → E ⧸ L` preserves orientation, from the constant orientation `o` of
`E` to the descended orientation of `E ⧸ L`. -/
theorem isOrientationPreservingAt_orbitRelQuotient_mk (o : Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E) (x : E) :
    IsOrientationPreservingAt (model (I := 𝓘(ℝ, E)) o hι)
      (L.orbitRelQuotientOrientation o hι) q x := by
  -- The derivative of the orbit projection is the identity of `E`.
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ q x (ContinuousLinearEquiv.refl ℝ E)
    (L.mfderiv_orbitRelQuotient_mk x).symm).mpr ?_
  rw [orientationAt_model,
    orientationAt_orbitRelQuotientOrientation]
  exact DFunLike.congr_fun (_root_.Orientation.map_refl ι) o

end Submodule

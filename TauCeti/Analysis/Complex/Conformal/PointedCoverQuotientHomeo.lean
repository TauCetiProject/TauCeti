/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCoverFuchsian
public import TauCeti.Geometry.Manifold.Quotient.Covering
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The quotient by the deck `PSL(2, ℝ)` group is the base of the cover

The covering map `F.coverMap : 𝔻 → Ω` identifies `Ω` with the quotient of `𝔻` by the deck group.
Transporting this quotient along the Cayley transform gives a homeomorphism between
`deckPSLSubgroup F \ ℍ` and `Ω`, compatible with the deck actions. It is obtained from
`Topology.IsQuotientMap.orbitRelQuotientHomeomorph` once the fibres of the composed quotient map
are identified with the orbits of `deckPSLSubgroup F`.
-/

public noncomputable section

open Set Topology
open MulAction
open _root_.UpperHalfPlane

open scoped ContDiff Manifold MatrixGroups Pointwise

namespace TauCeti

namespace PointedCover

variable {Ω : Set ℂ} {a : ℂ} (F : PointedCover Ω a)

/-- The composed map `w ↦ F (cayley w)` is an open quotient map. -/
private lemma isOpenQuotientMap_coverMap_comp_cayley :
    IsOpenQuotientMap (F.coverMap ∘ UnitDiscHyperbolic.cayleyHomeomorph) :=
  (IsQuotientCoveringMap.isOpenQuotientMap F.coverMap (deckSubgroup F)
    F.isQuotientCoveringMap_coverMap).comp
      UnitDiscHyperbolic.cayleyHomeomorph.isOpenQuotientMap

/-- If the composed map `w ↦ F (cayley w)` takes the same value at two points, the first point
lies in the `deckPSLSubgroup F`-orbit of the second. -/
private lemma mem_orbit_of_coverMap_cayleyHomeomorph_eq {w₁ w₂ : ℍ}
    (h : F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph w₁) =
      F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph w₂)) :
    w₁ ∈ MulAction.orbit (deckPSLSubgroup F) w₂ := by
  rw [F.isQuotientCoveringMap_coverMap.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff] at h
  obtain ⟨ht, hh⟩ := h
  let g : deckPSLSubgroup F :=
    ⟨UnitDiscHyperbolic.unitDiscAutToPSL (ht : unitDiscAut), by
      rw [mem_deckPSLSubgroup_iff]
      exact ⟨ht, rfl⟩⟩
  refine ⟨g, ?_⟩
  change (UnitDiscHyperbolic.unitDiscAutToPSL (ht : unitDiscAut)) • w₂ = w₁
  have hh' : (((ht : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
      (UnitDiscHyperbolic.cayleyHomeomorph w₂)) =
        UnitDiscHyperbolic.cayleyHomeomorph w₁ := by
    simpa [Subgroup.smul_def] using hh
  have hw : UnitDiscHyperbolic.cayleyHomeomorphInv
      (((ht : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
        (UnitDiscHyperbolic.cayleyHomeomorph w₂)) = w₁ := by
    rw [hh']
    exact Homeomorph.symm_apply_apply _ _
  calc
    (UnitDiscHyperbolic.unitDiscAutToPSL (ht : unitDiscAut)) • w₂ =
        (UnitDiscHyperbolic.unitDiscAutToPSL (ht : unitDiscAut)) •
          UnitDiscHyperbolic.cayleyHomeomorphInv
            (UnitDiscHyperbolic.cayleyHomeomorph w₂) := by
      rw [Homeomorph.symm_apply_apply]
    _ = UnitDiscHyperbolic.cayleyHomeomorphInv
          (((ht : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
            (UnitDiscHyperbolic.cayleyHomeomorph w₂)) :=
      UnitDiscHyperbolic.unitDiscAutToPSL_smul_cayley (ht : unitDiscAut) _
    _ = w₁ := hw

/-- Points of `ℍ` in the same `deckPSLSubgroup F`-orbit have the same image under
`w ↦ F (cayley w)`. -/
private lemma coverMap_cayleyHomeomorph_eq_of_mem_orbit {w₁ w₂ : ℍ}
    (h : w₁ ∈ MulAction.orbit (deckPSLSubgroup F) w₂) :
    F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph w₁) =
      F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph w₂) := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  obtain ⟨ht, hh⟩ := (mem_deckPSLSubgroup_iff F (g : PSL(2, ℝ))).mp g.property
  rw [F.isQuotientCoveringMap_coverMap.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
  refine ⟨ht, ?_⟩
  have hsmul : g • w₂ =
      UnitDiscHyperbolic.cayleyHomeomorphInv
        (((ht : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
          (UnitDiscHyperbolic.cayleyHomeomorph w₂)) := by
    calc
      g • w₂ = (UnitDiscHyperbolic.unitDiscAutToPSL (ht : unitDiscAut)) • w₂ := by
        rw [Subgroup.smul_def, ← hh]
      _ = (UnitDiscHyperbolic.unitDiscAutToPSL (ht : unitDiscAut)) •
            UnitDiscHyperbolic.cayleyHomeomorphInv
              (UnitDiscHyperbolic.cayleyHomeomorph w₂) := by
        rw [Homeomorph.symm_apply_apply]
      _ = UnitDiscHyperbolic.cayleyHomeomorphInv
            (((ht : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
              (UnitDiscHyperbolic.cayleyHomeomorph w₂)) :=
        UnitDiscHyperbolic.unitDiscAutToPSL_smul_cayley (ht : unitDiscAut) _
  rw [hsmul] at hg
  simpa [Subgroup.smul_def] using congrArg UnitDiscHyperbolic.cayleyHomeomorph hg

/-- Two points of `ℍ` have the same image under `w ↦ F (cayley w)` exactly when they lie in the
same orbit of `deckPSLSubgroup F`. -/
lemma coverMap_cayleyHomeomorph_eq_iff (w₁ w₂ : ℍ) :
    F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph w₁) =
        F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph w₂) ↔
      w₁ ∈ MulAction.orbit (deckPSLSubgroup F) w₂ :=
  ⟨mem_orbit_of_coverMap_cayleyHomeomorph_eq F, coverMap_cayleyHomeomorph_eq_of_mem_orbit F⟩

/-- **The quotient of `ℍ` by the deck `PSL(2, ℝ)` group is the base `Ω`.** The homeomorphism is
`Topology.IsQuotientMap.orbitRelQuotientHomeomorph` for the quotient map `w ↦ F (cayley w)`. -/
noncomputable def deckPSLQuotientHomeomorph :
    orbitRel.Quotient (deckPSLSubgroup F) ℍ ≃ₜ Ω :=
  (isOpenQuotientMap_coverMap_comp_cayley F).isQuotientMap.orbitRelQuotientHomeomorph
    (coverMap_cayleyHomeomorph_eq_iff F)

@[simp]
lemma deckPSLQuotientHomeomorph_mk (w : ℍ) :
    deckPSLQuotientHomeomorph F
      (Quotient.mk (MulAction.orbitRel (deckPSLSubgroup F) ℍ) w) =
      F.coverMap (UnitDiscHyperbolic.cayleyHomeomorph w) :=
  (isOpenQuotientMap_coverMap_comp_cayley F).isQuotientMap.orbitRelQuotientHomeomorph_mk
    (coverMap_cayleyHomeomorph_eq_iff F) w

end PointedCover

end TauCeti

end

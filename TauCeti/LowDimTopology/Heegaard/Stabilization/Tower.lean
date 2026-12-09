/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Summand
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Summand

/-!
# Stabilization does not change the graded flavor homologies or the bottoms of their towers

Stabilizing a Heegaard diagram `D` in a region `r₀` (`TauCeti.HeegaardRegionSystem.stabilize`)
gives a diagram `D'` whose generators are the `x ∪ {x₀}`, and identifies the flavored homologies
`HF⁻(D) ≅ HF⁻(D')`, `HF^∞(D) ≅ HF^∞(D')` and `HF⁺(D) ≅ HF⁺(D')`
(`TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor`). Let `gr'` be a Maslov grading of the
generators of `D'`, and grade the generators of `D` by `x ↦ gr'(x ∪ {x₀})`, which is a Maslov
grading of `D` (`TauCeti.HeegaardRegionSystem.isMaslovGrading_stabilize_iff`). This file shows
that the identifications respect everything that enters the correction term `d(Y, s)`.

* **Gradings.** The three identifications have degree zero
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusHomologyStabilizeEquiv` and
  its two siblings): they are induced by identifications of chain groups of degree zero. So are
  their inverses (`LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff`), so a class has degree `q`
  exactly when its image does.
* **The map `HF^∞ → HF⁺`.** The identifications of `HF^∞` and `HF⁺` commute with the maps
  `HF^∞ → HF⁺` of the two diagrams
  (`TauCeti.HeegaardRegionSystem.infinityToPlus_infinityHomologyStabilizeEquiv`), so the
  identification of `HF⁺` carries the image of `HF^∞(D)` onto that of `HF^∞(D')`.
* **The `ε`-classes.** The identification of `HF⁺` intertwines the projections onto the summands
  of corresponding `ε`-classes
  (`TauCeti.HeegaardRegionSystem.plusHomologyProjection_plusHomologyStabilizeEquiv`), so it
  carries the summand `HF⁺(D, c)` onto `HF⁺(D', c')` for the class `c'` of `D'` corresponding to
  `c` (`TauCeti.HeegaardRegionSystem.stabilizeEpsilonClassEquiv`).
* **The towers.** Hence the tower degrees of `D'` for `gr'` are those of `D`
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees_stabilize`), and so are the tower
  degrees of each `ε`-class
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_stabilize`). The bottoms of
  the towers are therefore unchanged
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_stabilize`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_stabilize`).

For a rational homology sphere the correction term `d(Y, s)` is `epsilonTowerBottom - 2` for the
absolute grading on the generators of the spin^c structure `s`. The grading `gr'` here is any
Maslov grading, and the bottom of a tower shifts with the grading
(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_add_const`), so the statements
say that stabilization does not change the bottom of the tower once the gradings of the two
diagrams are matched through `x ↦ x ∪ {x₀}`. The absolute normalization of the gradings is not
part of this file.

## Main results

* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusHomologyStabilizeEquiv`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_infinityHomologyStabilizeEquiv`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_plusHomologyStabilizeEquiv`: the
  identifications of `HF⁻`, `HF^∞` and `HF⁺` have degree zero.
* `TauCeti.HeegaardRegionSystem.infinityToPlus_infinityHomologyStabilizeEquiv`: they commute with
  `HF^∞ → HF⁺`.
* `TauCeti.HeegaardRegionSystem.plusHomologyProjection_plusHomologyStabilizeEquiv`: the
  identification of `HF⁺` intertwines the projections onto the `ε`-class summands.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees_stabilize`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_stabilize`: the tower degrees and the
  bottom of the tower are unchanged by stabilization.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_stabilize`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_stabilize`: so are those of
  each `ε`-class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §10, Theorems 10.1 and 10.2
  (stabilization invariance of `HF⁻`, `HF^∞` and `HF⁺`).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term as the least grading of the image of `HF^∞` in `HF⁺`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

/-! ### The map `HF^∞ → HF⁺` and the projections onto the summands -/

section Homology

variable (hd)

/-- **The identifications of `HF^∞` and `HF⁺` by stabilization commute with `HF^∞ → HF⁺`.** -/
@[simp]
theorem infinityToPlus_infinityHomologyStabilizeEquiv (b : H.infinityHomology χ hd) :
    (H.stabilize r₀).infinityToPlus (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.infinityHomologyStabilizeEquiv r₀ hd b) =
      H.plusHomologyStabilizeEquiv r₀ hd (H.infinityToPlus hd b) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [infinityHomologyStabilizeEquiv_mk, infinityToPlus_mk, infinityToPlus_mk,
    plusHomologyStabilizeEquiv_mk]
  congr 2
  exact (stabilizePlusChainEquiv_mk _ _ _).symm

variable {hd} in
/-- A class of `HF⁺` lies in the image of `HF^∞` exactly when its image under the identification
by stabilization lies in the image of `HF^∞` of the stabilized diagram. -/
theorem plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff {y : H.plusHomology χ hd} :
    H.plusHomologyStabilizeEquiv r₀ hd y ∈ LinearMap.range
        ((H.stabilize r₀).infinityToPlus (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)) ↔
      y ∈ LinearMap.range (H.infinityToPlus hd) := by
  refine ⟨fun ⟨b', hb'⟩ => ⟨(H.infinityHomologyStabilizeEquiv r₀ hd).symm b', ?_⟩,
    fun ⟨b, hb⟩ => ⟨H.infinityHomologyStabilizeEquiv r₀ hd b, by
      rw [infinityToPlus_infinityHomologyStabilizeEquiv, hb]⟩⟩
  apply (H.plusHomologyStabilizeEquiv r₀ hd).injective
  rw [← infinityToPlus_infinityHomologyStabilizeEquiv, LinearEquiv.apply_symm_apply, hb']

variable [DecidableEq H.EpsilonClass] [DecidableEq (H.stabilize r₀).EpsilonClass]

/-- **The identification of `HF⁺` by stabilization intertwines the projections onto the
summands** of corresponding `ε`-classes. -/
@[simp]
theorem plusHomologyProjection_plusHomologyStabilizeEquiv (c : H.EpsilonClass)
    (y : H.plusHomology χ hd) :
    (H.stabilize r₀).plusHomologyProjection (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) (H.plusHomologyStabilizeEquiv r₀ hd y) =
      H.plusHomologyStabilizeEquiv r₀ hd (H.plusHomologyProjection hd c y) := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [plusHomologyStabilizeEquiv_mk, plusHomologyProjection_mk, plusHomologyProjection_mk,
    plusHomologyStabilizeEquiv_mk]
  congr 2
  simp only [stabilizePlusChainEquiv_mk, plusEpsilonProjection_mk,
    stabilizeChainEquiv_epsilonProjection]

variable {hd} in
/-- The identification of `HF⁺` by stabilization carries the summand of each `ε`-class onto the
summand of the corresponding class of the stabilized diagram. -/
@[simp]
theorem plusHomologyStabilizeEquiv_mem_plusHomologySummand_iff {c : H.EpsilonClass}
    {y : H.plusHomology χ hd} :
    H.plusHomologyStabilizeEquiv r₀ hd y ∈ (H.stabilize r₀).plusHomologySummand
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) ↔
      y ∈ H.plusHomologySummand hd c := by
  rw [mem_plusHomologySummand_iff, mem_plusHomologySummand_iff,
    plusHomologyProjection_plusHomologyStabilizeEquiv,
    (H.plusHomologyStabilizeEquiv r₀ hd).injective.eq_iff]

end Homology

/-! ### Gradings and towers -/

namespace IsMaslovGrading

variable {gr' : (H.stabilize r₀).Generator → ℚ}
  (h' : (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀) gr')

include h'

/-- **The identification of `HF⁻` by stabilization has degree zero**, when the original generators
are graded by `x ↦ gr'(x ∪ {x₀})`. -/
theorem isHomogeneous_minusHomologyStabilizeEquiv :
    LinearMap.IsHomogeneous (H.minusHomologyStabilizeEquiv r₀ hd).toLinearMap
      (((isMaslovGrading_stabilize_iff r₀).mp h').minusHomologyGrading hd).piece
      (h'.minusHomologyGrading (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy => by
    obtain ⟨z, hz, rfl⟩ :=
      ((isMaslovGrading_stabilize_iff r₀).mp h').mem_minusHomologyGrading_piece_iff.mp hy
    rw [add_zero]
    refine h'.mem_minusHomologyGrading_piece_iff.mpr ⟨⟨H.stabilizeChainEquiv (ZMod 2)[X] r₀ z,
      LinearMap.map_mem_ker_of_comp_eq (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap
        (H.minusDifferential_comp_stabilizeChainEquiv r₀).symm z.property⟩, ?_, ?_⟩
    · simpa using (H.isHomogeneous_stabilizeChainEquiv_minusGradedPiece r₀ gr').map_mem hz
    · rw [LinearEquiv.coe_toLinearMap, LinearMap.homologyπ_apply, LinearMap.homologyπ_apply,
        minusHomologyStabilizeEquiv_mk]

/-- **The identification of `HF^∞` by stabilization has degree zero**, when the original
generators are graded by `x ↦ gr'(x ∪ {x₀})`. -/
theorem isHomogeneous_infinityHomologyStabilizeEquiv :
    LinearMap.IsHomogeneous (H.infinityHomologyStabilizeEquiv r₀ hd).toLinearMap
      (((isMaslovGrading_stabilize_iff r₀).mp h').infinityHomologyGrading hd).piece
      (h'.infinityHomologyGrading (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece
      0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy => by
    obtain ⟨z, hz, rfl⟩ :=
      ((isMaslovGrading_stabilize_iff r₀).mp h').mem_infinityHomologyGrading_piece_iff.mp hy
    rw [add_zero]
    refine h'.mem_infinityHomologyGrading_piece_iff.mpr
      ⟨⟨H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀ z, LinearMap.map_mem_ker_of_comp_eq
        ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X]).toLinearMap
        (H.restrictScalars_infinityDifferential_comp_stabilizeChainEquiv r₀).symm z.property⟩,
        ?_, ?_⟩
    · simpa using (H.isHomogeneous_stabilizeChainEquiv_infinityGradedPiece r₀ gr').map_mem hz
    · rw [LinearEquiv.coe_toLinearMap, LinearMap.homologyπ_apply, LinearMap.homologyπ_apply,
        infinityHomologyStabilizeEquiv_mk]

/-- **The identification of `HF⁺` by stabilization has degree zero**, when the original generators
are graded by `x ↦ gr'(x ∪ {x₀})`. -/
theorem isHomogeneous_plusHomologyStabilizeEquiv :
    LinearMap.IsHomogeneous (H.plusHomologyStabilizeEquiv r₀ hd).toLinearMap
      (((isMaslovGrading_stabilize_iff r₀).mp h').plusHomologyGrading hd).piece
      (h'.plusHomologyGrading (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy => by
    obtain ⟨z, hz, rfl⟩ :=
      ((isMaslovGrading_stabilize_iff r₀).mp h').mem_plusHomologyGrading_piece_iff.mp hy
    rw [add_zero]
    refine h'.mem_plusHomologyGrading_piece_iff.mpr ⟨⟨H.stabilizePlusChainEquiv r₀ z,
      LinearMap.map_mem_ker_of_comp_eq (H.stabilizePlusChainEquiv r₀).toLinearMap
        (H.plusDifferential_comp_stabilizePlusChainEquiv r₀).symm z.property⟩, ?_, ?_⟩
    · simpa using (H.isHomogeneous_stabilizePlusChainEquiv r₀ gr').map_mem hz
    · rw [LinearEquiv.coe_toLinearMap, LinearMap.homologyπ_apply, LinearMap.homologyπ_apply,
        plusHomologyStabilizeEquiv_mk]

/-- **Stabilization does not change the tower degrees**: the tower degrees of the stabilized
diagram for a Maslov grading `gr'` are those of the original diagram for `x ↦ gr'(x ∪ {x₀})`. -/
theorem towerDegrees_stabilize :
    h'.towerDegrees (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').towerDegrees hd := by
  ext q
  simp only [mem_towerDegrees_iff]
  rw [(H.plusHomologyStabilizeEquiv r₀ hd).surjective.exists]
  simp only [(h'.isHomogeneous_plusHomologyStabilizeEquiv r₀).linearEquiv_mem_piece_iff,
    plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff, ne_eq,
    LinearEquiv.map_eq_zero_iff]

/-- **Stabilization does not change the bottom of the tower**: the bottom of the tower of the
stabilized diagram for a Maslov grading `gr'` is that of the original diagram for
`x ↦ gr'(x ∪ {x₀})`. -/
theorem towerBottom_stabilize :
    h'.towerBottom (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').towerBottom hd := by
  have h := (isMaslovGrading_stabilize_iff r₀).mp h'
  by_cases hne : (h.towerDegrees hd).Nonempty
  · exact h'.towerBottom_eq_of_isLeast
      (h'.towerDegrees_stabilize r₀ ▸ h.isLeast_towerBottom hne)
  · -- Neither image of `HF^∞` meets a nonzero class, and both bottoms are `0` by convention.
    have hne' := h'.towerDegrees_stabilize (hd := hd) r₀ ▸ hne
    rw [h.towerBottom_eq_zero_of_range_eq_bot (not_not.mp (mt h.towerDegrees_nonempty_iff.mpr hne)),
      h'.towerBottom_eq_zero_of_range_eq_bot
        (not_not.mp (mt h'.towerDegrees_nonempty_iff.mpr hne'))]

variable [DecidableEq H.EpsilonClass] [DecidableEq (H.stabilize r₀).EpsilonClass]

/-- **Stabilization does not change the tower degrees of an `ε`-class**: the tower degrees of the
class of the stabilized diagram corresponding to `c`, for a Maslov grading `gr'`, are those of `c`
for `x ↦ gr'(x ∪ {x₀})`. -/
theorem epsilonTowerDegrees_stabilize (c : H.EpsilonClass) :
    h'.epsilonTowerDegrees (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').epsilonTowerDegrees hd c := by
  ext q
  simp only [mem_epsilonTowerDegrees_iff]
  rw [(H.plusHomologyStabilizeEquiv r₀ hd).surjective.exists]
  simp only [(h'.isHomogeneous_plusHomologyStabilizeEquiv r₀).linearEquiv_mem_piece_iff,
    plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff,
    plusHomologyStabilizeEquiv_mem_plusHomologySummand_iff, ne_eq, LinearEquiv.map_eq_zero_iff]

/-- **Stabilization does not change the bottom of the tower of an `ε`-class**: the bottom of the
tower of the class of the stabilized diagram corresponding to `c`, for a Maslov grading `gr'`, is
that of `c` for `x ↦ gr'(x ∪ {x₀})`. -/
theorem epsilonTowerBottom_stabilize (c : H.EpsilonClass) :
    h'.epsilonTowerBottom (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').epsilonTowerBottom hd c := by
  have h := (isMaslovGrading_stabilize_iff r₀).mp h'
  by_cases hne : (h.epsilonTowerDegrees hd c).Nonempty
  · exact h'.epsilonTowerBottom_eq_of_isLeast
      (h'.epsilonTowerDegrees_stabilize r₀ c ▸ h.isLeast_epsilonTowerBottom hne)
  · -- Neither image of `HF^∞` meets the summand, and both bottoms are `0` by convention.
    have hne' := h'.epsilonTowerDegrees_stabilize (hd := hd) r₀ c ▸ hne
    rw [h.epsilonTowerBottom_eq_zero_of_inf_eq_bot
        (not_not.mp (mt (h.epsilonTowerDegrees_nonempty_iff c).mpr hne)),
      h'.epsilonTowerBottom_eq_zero_of_inf_eq_bot
        (not_not.mp (mt (h'.epsilonTowerDegrees_nonempty_iff _).mpr hne'))]

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Homology
public import TauCeti.LowDimTopology.Heegaard.Grading
public import TauCeti.LowDimTopology.Heegaard.Stabilization

/-!
# Stabilization of the flavored complexes and of the Maslov gradings

Stabilizing a Heegaard diagram in a region `r₀` (`TauCeti.HeegaardRegionSystem.stabilize`)
replaces each generator `x` by `x ∪ {x₀}`, where `x₀` is the single intersection point of the new
curves, and changes neither the domains between generators nor their Maslov indices nor their
multiplicities at the basepoints. The file `TauCeti.LowDimTopology.Heegaard.Stabilization` draws the
consequence for the hat complex. This file draws it for the other flavors and for the gradings.

* **The flavored complexes.** The domains counted by the minus differential are those of the
  original diagram (`TauCeti.HeegaardRegionSystem.minusDomains_stabilize`), and so are its
  coefficients (`TauCeti.HeegaardRegionSystem.minusCoefficient_stabilize`). So the identifications
  `x ↦ x ∪ {x₀}` of the chain groups of `CF⁻` and of `CF^∞`
  (`TauCeti.HeegaardRegionSystem.stabilizeMinusChainEquiv`,
  `TauCeti.HeegaardRegionSystem.stabilizeInfinityChainEquiv`) intertwine the minus and the infinity
  differentials. The second carries `CF⁻ ⊆ CF^∞` onto its counterpart
  (`TauCeti.HeegaardRegionSystem.map_minusLattice_stabilizeInfinityChainEquiv`), so it descends to
  an identification of `CF⁺ = CF^∞ ⧸ CF⁻`
  (`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv`) intertwining the plus differentials.
  When the minus differential squares to zero, these identifications induce isomorphisms
  `HF⁻(D) ≅ HF⁻(D')`, `HF^∞(D) ≅ HF^∞(D')` and `HF⁺(D) ≅ HF⁺(D')` of `(ZMod 2)[X]`-modules, with
  `X` acting as `U`, for the stabilized diagram `D'`
  (`TauCeti.HeegaardRegionSystem.minusHomologyStabilizeEquiv`,
  `TauCeti.HeegaardRegionSystem.infinityHomologyStabilizeEquiv`,
  `TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv`).
* **The Maslov gradings.** A grading `gr'` of the generators of the stabilized diagram is a Maslov
  grading, or a Maslov grading modulo a subgroup `Λ` of `ℚ`, exactly when `x ↦ gr'(x ∪ {x₀})` is
  one for the original diagram (`TauCeti.HeegaardRegionSystem.isMaslovGradingMod_stabilize_iff`,
  `TauCeti.HeegaardRegionSystem.isMaslovGrading_stabilize_iff`). So the Maslov gradings of the two
  diagrams correspond under `x ↦ x ∪ {x₀}`, and the stabilized diagram carries one exactly when the
  original diagram does.
* **The identifications have degree zero.** For any grading `gr'` of the generators of the
  stabilized diagram, the four identifications of chain groups have degree zero when the original
  chain groups are graded by `x ↦ gr'(x ∪ {x₀})`
  (`TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeChainEquiv` and its three siblings).

This is the combinatorial content of the stabilization invariance of all four flavors of Heegaard
Floer homology, together with the transported gradings.

## Main definitions

* `TauCeti.HeegaardRegionSystem.stabilizeMinusChainEquiv`,
  `TauCeti.HeegaardRegionSystem.stabilizeInfinityChainEquiv`,
  `TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv`: the identifications of the chain groups
  of `CF⁻`, `CF^∞` and `CF⁺` with those of the stabilized diagram.
* `TauCeti.HeegaardRegionSystem.minusHomologyStabilizeEquiv`,
  `TauCeti.HeegaardRegionSystem.infinityHomologyStabilizeEquiv`,
  `TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv`: the induced isomorphisms of
  homology.

## Main results

* `TauCeti.HeegaardRegionSystem.minusDifferential_comp_stabilizeMinusChainEquiv`,
  `TauCeti.HeegaardRegionSystem.infinityDifferential_comp_stabilizeInfinityChainEquiv`,
  `TauCeti.HeegaardRegionSystem.plusDifferential_comp_stabilizePlusChainEquiv`: the
  identifications intertwine the differentials.
* `TauCeti.HeegaardRegionSystem.isMaslovGradingMod_stabilize_iff`,
  `TauCeti.HeegaardRegionSystem.isMaslovGrading_stabilize_iff`: the Maslov gradings of the
  stabilized diagram.
* `TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeChainEquiv`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeMinusChainEquiv`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeInfinityChainEquiv`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizePlusChainEquiv`: the identifications have
  degree zero.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §10, Theorems 10.1 and 10.2
  (stabilization invariance of `HF⁻`, `HF^∞` and `HF⁺`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### The minus coefficients -/

section Coefficient

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (r₀ : Region) {χ : Region → ℤ}

/-- The domains counted by the minus differential of the stabilized diagram from `x ∪ {x₀}` to
`y ∪ {x₀}` are those of the original diagram from `x` to `y`. -/
@[simp]
theorem minusDomains_stabilize (x y : H.Generator) :
    (H.stabilize r₀).minusDomains (stabilizeEuler χ r₀) (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.minusDomains χ x y := by
  ext D
  simp only [mem_minusDomains_iff, isDomainBetween_stabilize_iff, maslovIndex_stabilize]

/-- The coefficients of the minus differential of the stabilized diagram are those of the original
diagram. -/
@[simp]
theorem minusCoefficient_stabilize [Fintype Basepoint] (x y : H.Generator) :
    (H.stabilize r₀).minusCoefficient (stabilizeEuler χ r₀) (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.minusCoefficient χ x y := by
  rw [minusCoefficient_def, minusCoefficient_def, minusDomains_stabilize, stabilize_basepoint]

end Coefficient

/-! ### The chain groups -/

section Chain

variable (r₀ : Region)

/-- The identification of the chain group of `CF⁻` of the original diagram with that of the
stabilized diagram, sending a generator `x` to `x ∪ {x₀}`. -/
noncomputable def stabilizeMinusChainEquiv :
    (H.Generator →₀ (ZMod 2)[X]) ≃ₗ[(ZMod 2)[X]] ((H.stabilize r₀).Generator →₀ (ZMod 2)[X]) :=
  Finsupp.domLCongr (H.stabilizeGeneratorEquiv r₀)

/-- The identification of `CF⁻` sends `a x` to `a (x ∪ {x₀})`. -/
@[simp]
theorem stabilizeMinusChainEquiv_single (x : H.Generator) (a : (ZMod 2)[X]) :
    H.stabilizeMinusChainEquiv r₀ (Finsupp.single x a) =
      Finsupp.single (H.stabilizeGenerator r₀ x) a := by
  simp [stabilizeMinusChainEquiv]

/-- The coefficient of `x ∪ {x₀}` in the image of a chain of `CF⁻` is that of `x`. -/
@[simp]
theorem stabilizeMinusChainEquiv_apply_stabilizeGenerator (c : H.Generator →₀ (ZMod 2)[X])
    (x : H.Generator) :
    H.stabilizeMinusChainEquiv r₀ c (H.stabilizeGenerator r₀ x) = c x := by
  simp [stabilizeMinusChainEquiv, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply,
    ← stabilizeGeneratorEquiv_apply]

/-- The identification of the chain group of `CF^∞` of the original diagram with that of the
stabilized diagram, sending a generator `x` to `x ∪ {x₀}`. -/
noncomputable def stabilizeInfinityChainEquiv :
    (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ≃ₗ[(ZMod 2)[T;T⁻¹]]
      ((H.stabilize r₀).Generator →₀ (ZMod 2)[T;T⁻¹]) :=
  Finsupp.domLCongr (H.stabilizeGeneratorEquiv r₀)

/-- The identification of `CF^∞` sends `a x` to `a (x ∪ {x₀})`. -/
@[simp]
theorem stabilizeInfinityChainEquiv_single (x : H.Generator) (a : (ZMod 2)[T;T⁻¹]) :
    H.stabilizeInfinityChainEquiv r₀ (Finsupp.single x a) =
      Finsupp.single (H.stabilizeGenerator r₀ x) a := by
  simp [stabilizeInfinityChainEquiv]

/-- The coefficient of `x ∪ {x₀}` in the image of a chain of `CF^∞` is that of `x`. -/
@[simp]
theorem stabilizeInfinityChainEquiv_apply_stabilizeGenerator
    (c : H.Generator →₀ (ZMod 2)[T;T⁻¹]) (x : H.Generator) :
    H.stabilizeInfinityChainEquiv r₀ c (H.stabilizeGenerator r₀ x) = c x := by
  simp [stabilizeInfinityChainEquiv, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply,
    ← stabilizeGeneratorEquiv_apply]

/-- The identification of `CF^∞` carries the chains with polynomial coefficients, `CF⁻`, onto
those of the stabilized diagram. -/
theorem map_minusLattice_stabilizeInfinityChainEquiv :
    H.minusLattice.map
        ((H.stabilizeInfinityChainEquiv r₀).restrictScalars (ZMod 2)[X]).toLinearMap =
      (H.stabilize r₀).minusLattice := by
  ext c
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_minusLattice_iff,
    mem_minusLattice_iff, ((H.stabilizeGeneratorEquiv r₀).forall_congr_right).symm]
  refine forall_congr' fun x => ?_
  rw [stabilizeGeneratorEquiv_apply, ← stabilizeInfinityChainEquiv_apply_stabilizeGenerator,
    LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The identification of the chain group of `CF⁺ = CF^∞ ⧸ CF⁻` of the original diagram with that
of the stabilized diagram, induced by that of `CF^∞`. -/
noncomputable def stabilizePlusChainEquiv :
    ((H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) ≃ₗ[(ZMod 2)[X]]
      ((H.stabilize r₀).Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ (H.stabilize r₀).minusLattice :=
  Submodule.Quotient.equiv _ _ ((H.stabilizeInfinityChainEquiv r₀).restrictScalars (ZMod 2)[X])
    (H.map_minusLattice_stabilizeInfinityChainEquiv r₀)

/-- The identification of `CF⁺` sends the class of a chain of `CF^∞` to the class of its image. -/
@[simp]
theorem stabilizePlusChainEquiv_mk (c : H.Generator →₀ (ZMod 2)[T;T⁻¹]) :
    H.stabilizePlusChainEquiv r₀ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (H.stabilizeInfinityChainEquiv r₀ c) :=
  (rfl)

end Chain

/-! ### The differentials and the homology -/

section Differential

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ}

/-- Stabilization does not change the minus complex: under
`TauCeti.HeegaardRegionSystem.stabilizeMinusChainEquiv` the minus differential of the stabilized
diagram is that of the original diagram. -/
theorem minusDifferential_comp_stabilizeMinusChainEquiv :
    (H.stabilize r₀).minusDifferential (stabilizeEuler χ r₀) ∘ₗ
        (H.stabilizeMinusChainEquiv r₀).toLinearMap =
      (H.stabilizeMinusChainEquiv r₀).toLinearMap ∘ₗ H.minusDifferential χ := by
  ext x g
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
  simp

/-- Stabilization does not change the infinity complex: under
`TauCeti.HeegaardRegionSystem.stabilizeInfinityChainEquiv` the infinity differential of the
stabilized diagram is that of the original diagram. -/
theorem infinityDifferential_comp_stabilizeInfinityChainEquiv :
    (H.stabilize r₀).infinityDifferential (stabilizeEuler χ r₀) ∘ₗ
        (H.stabilizeInfinityChainEquiv r₀).toLinearMap =
      (H.stabilizeInfinityChainEquiv r₀).toLinearMap ∘ₗ H.infinityDifferential χ := by
  ext x g
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
  simp

/-- Stabilization does not change the plus complex: under
`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv` the plus differential of the stabilized
diagram is that of the original diagram. -/
theorem plusDifferential_comp_stabilizePlusChainEquiv :
    (H.stabilize r₀).plusDifferential (stabilizeEuler χ r₀) ∘ₗ
        (H.stabilizePlusChainEquiv r₀).toLinearMap =
      (H.stabilizePlusChainEquiv r₀).toLinearMap ∘ₗ H.plusDifferential χ := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  have h := congr($(H.infinityDifferential_comp_stabilizeInfinityChainEquiv (χ := χ) r₀) c)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap] at h
  simp [h]

/-- The minus differential of a stabilized diagram squares to zero when that of the original one
does. -/
theorem minusDifferential_stabilize_comp_self_eq_zero
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    (H.stabilize r₀).minusDifferential (stabilizeEuler χ r₀) ∘ₗ
      (H.stabilize r₀).minusDifferential (stabilizeEuler χ r₀) = 0 := by
  rw [((H.stabilizeMinusChainEquiv r₀).eq_conjRingEquiv_apply_iff (H.minusDifferential χ)).mpr
    (H.minusDifferential_comp_stabilizeMinusChainEquiv r₀)]
  exact (H.stabilizeMinusChainEquiv r₀).conjRingEquiv_apply_comp_self hd

/-- **Stabilization does not change `HF⁻`**: the identification of chain groups
`TauCeti.HeegaardRegionSystem.stabilizeMinusChainEquiv` induces an isomorphism of
`(ZMod 2)[X]`-modules `HF⁻(D) ≅ HF⁻(D')` for the stabilized diagram `D'`. -/
noncomputable def minusHomologyStabilizeEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.minusHomology χ hd ≃ₗ[(ZMod 2)[X]]
      (H.stabilize r₀).minusHomology (stabilizeEuler χ r₀)
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) :=
  (H.stabilizeMinusChainEquiv r₀).homologyEquiv hd _
    (H.minusDifferential_comp_stabilizeMinusChainEquiv r₀).symm

/-- `TauCeti.HeegaardRegionSystem.minusHomologyStabilizeEquiv` sends the class of a cycle `z` to
the class of its image `TauCeti.HeegaardRegionSystem.stabilizeMinusChainEquiv r₀ z`. -/
@[simp]
theorem minusHomologyStabilizeEquiv_mk (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker (H.minusDifferential χ)) :
    H.minusHomologyStabilizeEquiv r₀ hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.stabilizeMinusChainEquiv r₀ z,
        LinearMap.map_mem_ker_of_comp_eq (H.stabilizeMinusChainEquiv r₀).toLinearMap
          (H.minusDifferential_comp_stabilizeMinusChainEquiv r₀).symm z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

/-- The identification of `CF^∞`, as a `(ZMod 2)[X]`-linear map, intertwines the infinity
differentials. -/
theorem restrictScalars_infinityDifferential_comp_stabilizeInfinityChainEquiv :
    ((H.stabilizeInfinityChainEquiv r₀).restrictScalars (ZMod 2)[X]).toLinearMap ∘ₗ
        (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] =
      ((H.stabilize r₀).infinityDifferential (stabilizeEuler χ r₀)).restrictScalars (ZMod 2)[X] ∘ₗ
        ((H.stabilizeInfinityChainEquiv r₀).restrictScalars (ZMod 2)[X]).toLinearMap :=
  LinearMap.ext fun c =>
    congr($(H.infinityDifferential_comp_stabilizeInfinityChainEquiv r₀) c).symm

/-- **Stabilization does not change `HF^∞`**: the identification of chain groups
`TauCeti.HeegaardRegionSystem.stabilizeInfinityChainEquiv` induces an isomorphism of
`(ZMod 2)[X]`-modules `HF^∞(D) ≅ HF^∞(D')` for the stabilized diagram `D'`. -/
noncomputable def infinityHomologyStabilizeEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.infinityHomology χ hd ≃ₗ[(ZMod 2)[X]]
      (H.stabilize r₀).infinityHomology (stabilizeEuler χ r₀)
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) :=
  ((H.stabilizeInfinityChainEquiv r₀).restrictScalars (ZMod 2)[X]).homologyEquiv _ _
    (H.restrictScalars_infinityDifferential_comp_stabilizeInfinityChainEquiv r₀)

/-- `TauCeti.HeegaardRegionSystem.infinityHomologyStabilizeEquiv` sends the class of a cycle `z`
to the class of its image `TauCeti.HeegaardRegionSystem.stabilizeInfinityChainEquiv r₀ z`. -/
@[simp]
theorem infinityHomologyStabilizeEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    H.infinityHomologyStabilizeEquiv r₀ hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.stabilizeInfinityChainEquiv r₀ z,
        LinearMap.map_mem_ker_of_comp_eq
          ((H.stabilizeInfinityChainEquiv r₀).restrictScalars (ZMod 2)[X]).toLinearMap
          (H.restrictScalars_infinityDifferential_comp_stabilizeInfinityChainEquiv r₀)
          z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

/-- **Stabilization does not change `HF⁺`**: the identification of chain groups
`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv` induces an isomorphism of
`(ZMod 2)[X]`-modules `HF⁺(D) ≅ HF⁺(D')` for the stabilized diagram `D'`. -/
noncomputable def plusHomologyStabilizeEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.plusHomology χ hd ≃ₗ[(ZMod 2)[X]]
      (H.stabilize r₀).plusHomology (stabilizeEuler χ r₀)
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) :=
  (H.stabilizePlusChainEquiv r₀).homologyEquiv _ _
    (H.plusDifferential_comp_stabilizePlusChainEquiv r₀).symm

/-- `TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv` sends the class of a cycle `z` to
the class of its image `TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv r₀ z`. -/
@[simp]
theorem plusHomologyStabilizeEquiv_mk (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker (H.plusDifferential χ)) :
    H.plusHomologyStabilizeEquiv r₀ hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.stabilizePlusChainEquiv r₀ z,
        LinearMap.map_mem_ker_of_comp_eq (H.stabilizePlusChainEquiv r₀).toLinearMap
          (H.plusDifferential_comp_stabilizePlusChainEquiv r₀).symm z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

end Differential

/-! ### Maslov gradings -/

section MaslovGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ} {Λ : AddSubgroup ℚ}

variable {H}

/-- **The Maslov gradings modulo `Λ` of the stabilized diagram.** A grading `gr'` of the generators
of the stabilized diagram is a Maslov grading modulo `Λ` exactly when `x ↦ gr'(x ∪ {x₀})` is a
Maslov grading modulo `Λ` of the original diagram. -/
theorem isMaslovGradingMod_stabilize_iff {gr' : (H.stabilize r₀).Generator → ℚ} :
    (H.stabilize r₀).IsMaslovGradingMod Λ (stabilizeEuler χ r₀) gr' ↔
      H.IsMaslovGradingMod Λ χ fun x => gr' (H.stabilizeGenerator r₀ x) := by
  refine ⟨fun h => ⟨fun {x y D} hD => ?_⟩, fun h => ⟨fun {x' y' D} hD => ?_⟩⟩
  · have h' := h.coe_sub_eq (H.isDomainBetween_stabilize_iff.mpr hD)
    rwa [maslovIndex_stabilize, stabilize_basepoint] at h'
  · obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ x'
    obtain ⟨y, rfl⟩ := H.stabilizeGenerator_surjective r₀ y'
    rw [maslovIndex_stabilize, stabilize_basepoint]
    exact h.coe_sub_eq (H.isDomainBetween_stabilize_iff.mp hD)

/-- **The Maslov gradings of the stabilized diagram.** A grading `gr'` of the generators of the
stabilized diagram is a Maslov grading exactly when `x ↦ gr'(x ∪ {x₀})` is a Maslov grading of the
original diagram. -/
theorem isMaslovGrading_stabilize_iff {gr' : (H.stabilize r₀).Generator → ℚ} :
    (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀) gr' ↔
      H.IsMaslovGrading χ fun x => gr' (H.stabilizeGenerator r₀ x) := by
  simp only [← isMaslovGradingMod_bot_iff, isMaslovGradingMod_stabilize_iff]

/-- **Maslov gradings modulo `Λ` after stabilization.** If `gr` is a Maslov grading modulo `Λ` of a
diagram, then `x ∪ {x₀} ↦ gr(x)` is a Maslov grading modulo `Λ` of the stabilized diagram. -/
theorem IsMaslovGradingMod.stabilize {gr : H.Generator → ℚ} (h : H.IsMaslovGradingMod Λ χ gr) :
    (H.stabilize r₀).IsMaslovGradingMod Λ (stabilizeEuler χ r₀)
      (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm) :=
  (isMaslovGradingMod_stabilize_iff r₀).mpr (by simpa [← stabilizeGeneratorEquiv_apply] using h)

/-- **Maslov gradings after stabilization.** If `gr` is a Maslov grading of a diagram, then
`x ∪ {x₀} ↦ gr(x)` is a Maslov grading of the stabilized diagram. -/
theorem IsMaslovGrading.stabilize {gr : H.Generator → ℚ} (h : H.IsMaslovGrading χ gr) :
    (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀)
      (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm) :=
  isMaslovGradingMod_bot_iff.mp ((h.isMaslovGradingMod ⊥).stabilize r₀)

/-- The stabilized diagram carries a Maslov grading modulo `Λ` exactly when the original diagram
does. -/
theorem exists_isMaslovGradingMod_stabilize_iff :
    (∃ gr', (H.stabilize r₀).IsMaslovGradingMod Λ (stabilizeEuler χ r₀) gr') ↔
      ∃ gr, H.IsMaslovGradingMod Λ χ gr :=
  ⟨fun ⟨_, h⟩ => ⟨_, (isMaslovGradingMod_stabilize_iff r₀).mp h⟩,
    fun ⟨_, h⟩ => ⟨_, h.stabilize r₀⟩⟩

/-- The stabilized diagram carries a Maslov grading exactly when the original diagram does. -/
theorem exists_isMaslovGrading_stabilize_iff :
    (∃ gr', (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀) gr') ↔
      ∃ gr, H.IsMaslovGrading χ gr := by
  simp only [← isMaslovGradingMod_bot_iff, exists_isMaslovGradingMod_stabilize_iff]

end MaslovGrading

/-! ### The identifications have degree zero -/

section ChainGrading

variable (r₀ : Region) (gr' : (H.stabilize r₀).Generator → ℚ)

/-- **The identification of the hat chain groups has degree zero**, when the original generators
are graded by `x ↦ gr'(x ∪ {x₀})`. -/
theorem isHomogeneous_stabilizeChainEquiv :
    LinearMap.IsHomogeneous (H.stabilizeChainEquiv r₀).toLinearMap
      (H.hatGrading fun x => gr' (H.stabilizeGenerator r₀ x)).piece
      ((H.stabilize r₀).hatGrading gr').piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [add_zero, InternalGrading.mem_finsupp_piece_iff]
  rw [InternalGrading.mem_finsupp_piece_iff] at hc
  intro g hg
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  rw [LinearEquiv.coe_toLinearMap, stabilizeChainEquiv_apply_stabilizeGenerator] at hg
  exact hc x hg

/-- **The identification of the chain groups of `CF⁻` has degree zero**, when the original
generators are graded by `x ↦ gr'(x ∪ {x₀})`. -/
theorem isHomogeneous_stabilizeMinusChainEquiv :
    LinearMap.IsHomogeneous (H.stabilizeMinusChainEquiv r₀).toLinearMap
      (H.minusGradedPiece fun x => gr' (H.stabilizeGenerator r₀ x))
      ((H.stabilize r₀).minusGradedPiece gr') 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [add_zero, mem_minusGradedPiece_iff]
  rw [mem_minusGradedPiece_iff] at hc
  intro g k hk
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  rw [LinearEquiv.coe_toLinearMap, stabilizeMinusChainEquiv_apply_stabilizeGenerator] at hk
  exact hc x k hk

/-- **The identification of the chain groups of `CF^∞` has degree zero**, when the original
generators are graded by `x ↦ gr'(x ∪ {x₀})`. -/
theorem isHomogeneous_stabilizeInfinityChainEquiv :
    LinearMap.IsHomogeneous (H.stabilizeInfinityChainEquiv r₀).toLinearMap
      (H.infinityGradedPiece fun x => gr' (H.stabilizeGenerator r₀ x))
      ((H.stabilize r₀).infinityGradedPiece gr') 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [add_zero, mem_infinityGradedPiece_iff]
  rw [mem_infinityGradedPiece_iff] at hc
  intro g k hk
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  rw [LinearEquiv.coe_toLinearMap, stabilizeInfinityChainEquiv_apply_stabilizeGenerator] at hk
  exact hc x k hk

/-- **The identification of the chain groups of `CF⁺` has degree zero**, when the original
generators are graded by `x ↦ gr'(x ∪ {x₀})`. -/
theorem isHomogeneous_stabilizePlusChainEquiv :
    LinearMap.IsHomogeneous (H.stabilizePlusChainEquiv r₀).toLinearMap
      (H.plusGrading fun x => gr' (H.stabilizeGenerator r₀ x)).piece
      ((H.stabilize r₀).plusGrading gr').piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨c, hc, rfl⟩ := mem_plusGrading_piece_iff.mp hy
  rw [LinearEquiv.coe_toLinearMap, stabilizePlusChainEquiv_mk]
  exact mk_mem_plusGrading_piece ((H.isHomogeneous_stabilizeInfinityChainEquiv r₀ gr').map_mem hc)

end ChainGrading

end HeegaardRegionSystem

end TauCeti

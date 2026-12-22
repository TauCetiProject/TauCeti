/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.Infinity
public import TauCeti.LowDimTopology.Heegaard.Knot.Tau
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor

/-!
# Stabilization of the knot Floer complexes

Stabilizing a Heegaard diagram in a region `r₀` (`TauCeti.HeegaardRegionSystem.stabilize`) adds a
pair of curves meeting in a single point `x₀`, replaces each generator `x` by `x ∪ {x₀}`, and
changes neither the domains between generators nor their Maslov indices nor their multiplicities
at the basepoints (`TauCeti.LowDimTopology.Heegaard.Stabilization`). For a doubly or multiply
pointed diagram of a knot or link the basepoints are kept, so stabilization is one of the based
Heegaard moves relating two diagrams of the same knot. This file shows that the knot Floer
complexes do not see it.

* **The differentials.** Under the identification `x ↦ x ∪ {x₀}` of chain groups
  (`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`), the full multi-pointed differential
  (`TauCeti.HeegaardRegionSystem.fullDifferential_comp_stabilizeChainEquiv`), each of its
  specializations (`TauCeti.HeegaardRegionSystem.aevalFullDifferential_comp_stabilizeChainEquiv`),
  the knot differential over `𝔽₂[U, V]`
  (`TauCeti.HeegaardRegionSystem.knotDifferential_comp_stabilizeChainEquiv`) and the minus knot
  differential of `CFK⁻`
  (`TauCeti.HeegaardRegionSystem.knotMinusDifferential_comp_stabilizeChainEquiv`) of the
  stabilized diagram are those of the original diagram. So is the differential of the full
  infinity knot complex, under the identification `[x, i, j] ↦ [x ∪ {x₀}, i, j]` of cells
  (`TauCeti.HeegaardRegionSystem.stabilizeKnotInfinityChainEquiv`,
  `TauCeti.HeegaardRegionSystem.knotInfinityDifferential_comp_stabilizeKnotInfinityChainEquiv`).
  When the minus knot differential squares to zero, the identification of `CFK⁻` induces an
  isomorphism `HFK⁻(D) ≅ HFK⁻(D')` of `𝔽₂[U]`-modules for the stabilized diagram `D'`
  (`TauCeti.HeegaardRegionSystem.knotMinusHomologyStabilizeEquiv`).
* **The gradings.** The periodic Alexander values and, modulo them, the relative Alexander
  gradings are unchanged (`TauCeti.HeegaardRegionSystem.periodicAlexanderValues_stabilize`,
  `TauCeti.HeegaardRegionSystem.coe_relativeAlexanderGrading_stabilize`). Gradings `M'` and `A'`
  of the generators of the stabilized diagram form a knot grading exactly when
  `x ↦ M'(x ∪ {x₀})` and `x ↦ A'(x ∪ {x₀})` form one of the original diagram
  (`TauCeti.HeegaardRegionSystem.isKnotGrading_stabilize_iff`), and then the graded Euler
  characteristics agree (`TauCeti.HeegaardRegionSystem.gradedEulerChar_stabilize`).
* **`HFK⁻` and `τ`.** For such matched gradings the identification of `CFK⁻` has Alexander degree
  zero, and so has the induced isomorphism of `HFK⁻`
  (`TauCeti.HeegaardRegionSystem.IsKnotGrading.isHomogeneous_knotMinusHomologyStabilizeEquiv`).
  Hence the non-torsion Alexander degrees of `HFK⁻` and the invariant `τ` are unchanged
  (`TauCeti.HeegaardRegionSystem.IsKnotGrading.tau_stabilize`).

As elsewhere in this directory, the differentials count domains rather than holomorphic disks;
this is the combinatorial content of the invariance of knot Floer homology under stabilization.

## Main definitions

* `TauCeti.HeegaardRegionSystem.knotMinusHomologyStabilizeEquiv`: the isomorphism
  `HFK⁻(D) ≅ HFK⁻(D')` induced by stabilization.
* `TauCeti.HeegaardRegionSystem.stabilizeKnotInfinityChainEquiv`: the identification of the chain
  groups of the full infinity knot complex.

## Main results

* `TauCeti.HeegaardRegionSystem.fullDifferential_comp_stabilizeChainEquiv`,
  `TauCeti.HeegaardRegionSystem.knotDifferential_comp_stabilizeChainEquiv`,
  `TauCeti.HeegaardRegionSystem.knotMinusDifferential_comp_stabilizeChainEquiv`,
  `TauCeti.HeegaardRegionSystem.knotInfinityDifferential_comp_stabilizeKnotInfinityChainEquiv`:
  stabilization does not change the knot Floer differentials.
* `TauCeti.HeegaardRegionSystem.isKnotGrading_stabilize_iff`: the knot gradings of the stabilized
  diagram.
* `TauCeti.HeegaardRegionSystem.IsKnotGrading.isHomogeneous_knotMinusHomologyStabilizeEquiv` and
  `TauCeti.HeegaardRegionSystem.IsKnotGrading.tau_stabilize`: the isomorphism of `HFK⁻` preserves
  the Alexander grading, and `τ` is unchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §3 (the invariance of the knot
  filtered complexes under the Heegaard moves supported away from the basepoints).
* P. Ozsváth and Z. Szabó, *Knot Floer homology and the four-ball genus*, Geom. Topol. **7**
  (2003), [arXiv:math/0301149](https://arxiv.org/abs/math/0301149) (the invariant `τ`).
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### The full multi-pointed differential -/

section Full

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ}

/-- The coefficients of the full multi-pointed differential of the stabilized diagram are those of
the original diagram. -/
@[simp]
theorem fullCoefficient_stabilize (x y : H.Generator) :
    (H.stabilize r₀).fullCoefficient (stabilizeEuler χ r₀) (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.fullCoefficient χ x y := by
  rw [fullCoefficient_def, fullCoefficient_def, minusDomains_stabilize, stabilize_basepoint]

/-- Stabilization does not change the full multi-pointed complex: under
`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with coefficients the polynomials in one
variable for each basepoint, the full differential of the stabilized diagram is that of the
original diagram. -/
theorem fullDifferential_comp_stabilizeChainEquiv :
    (H.stabilize r₀).fullDifferential (stabilizeEuler χ r₀) ∘ₗ
        (H.stabilizeChainEquiv (MvPolynomial Basepoint (ZMod 2)) r₀).toLinearMap =
      (H.stabilizeChainEquiv (MvPolynomial Basepoint (ZMod 2)) r₀).toLinearMap ∘ₗ
        H.fullDifferential χ := by
  ext x g
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
  simp

/-- Stabilization does not change any specialization of the full multi-pointed complex: under
`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`, the full differential of the stabilized diagram
with its variables specialized to `g` is that of the original diagram. This covers the filtered
and associated graded differentials of a knot or link. -/
theorem aevalFullDifferential_comp_stabilizeChainEquiv {S : Type*} [CommSemiring S]
    [Algebra (ZMod 2) S] (g : Basepoint → S) :
    (H.stabilize r₀).aevalFullDifferential (stabilizeEuler χ r₀) g ∘ₗ
        (H.stabilizeChainEquiv S r₀).toLinearMap =
      (H.stabilizeChainEquiv S r₀).toLinearMap ∘ₗ H.aevalFullDifferential χ g := by
  ext x y
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective y
  simp [aevalFullDifferential_single_apply]

end Full

/-! ### The knot differentials -/

section Knot

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (r₀ : Region) {χ : Region → ℤ}
  {w z : Basepoint}

/-- The coefficients of the knot differential over `𝔽₂[U, V]` of the stabilized diagram are those
of the original diagram. -/
@[simp]
theorem knotCoefficient_stabilize (x y : H.Generator) :
    (H.stabilize r₀).knotCoefficient (stabilizeEuler χ r₀) w z (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.knotCoefficient χ w z x y := by
  rw [knotCoefficient_def, knotCoefficient_def, minusDomains_stabilize, stabilize_basepoint]

/-- Stabilization does not change the knot complex over `𝔽₂[U, V]`: under
`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` the knot differential of the stabilized diagram
is that of the original diagram. -/
theorem knotDifferential_comp_stabilizeChainEquiv :
    (H.stabilize r₀).knotDifferential (stabilizeEuler χ r₀) w z ∘ₗ
        (H.stabilizeChainEquiv (MvPolynomial (Fin 2) (ZMod 2)) r₀).toLinearMap =
      (H.stabilizeChainEquiv (MvPolynomial (Fin 2) (ZMod 2)) r₀).toLinearMap ∘ₗ
        H.knotDifferential χ w z := by
  ext x g
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
  simp [knotDifferential_single_apply]

/-- The coefficients of the minus knot differential of the stabilized diagram are those of the
original diagram. -/
@[simp]
theorem knotMinusCoefficient_stabilize (x y : H.Generator) :
    (H.stabilize r₀).knotMinusCoefficient (stabilizeEuler χ r₀) w z (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.knotMinusCoefficient χ w z x y := by
  rw [knotMinusCoefficient_def, knotMinusCoefficient_def, knotCoefficient_stabilize]

/-- Stabilization does not change `CFK⁻`: under `TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`
with coefficients `(ZMod 2)[X]` the minus knot differential of the stabilized diagram is that of
the original diagram. -/
theorem knotMinusDifferential_comp_stabilizeChainEquiv :
    (H.stabilize r₀).knotMinusDifferential (stabilizeEuler χ r₀) w z ∘ₗ
        (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap =
      (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap ∘ₗ H.knotMinusDifferential χ w z := by
  ext x g
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
  simp

/-- The minus knot differential of a stabilized diagram squares to zero when that of the original
one does. -/
theorem knotMinusDifferential_stabilize_comp_self_eq_zero
    (hd : H.knotMinusDifferential χ w z ∘ₗ H.knotMinusDifferential χ w z = 0) :
    (H.stabilize r₀).knotMinusDifferential (stabilizeEuler χ r₀) w z ∘ₗ
      (H.stabilize r₀).knotMinusDifferential (stabilizeEuler χ r₀) w z = 0 := by
  rw [((H.stabilizeChainEquiv (ZMod 2)[X] r₀).eq_conjRingEquiv_apply_iff
    (H.knotMinusDifferential χ w z)).mpr (H.knotMinusDifferential_comp_stabilizeChainEquiv r₀)]
  exact (H.stabilizeChainEquiv (ZMod 2)[X] r₀).conjRingEquiv_apply_comp_self hd

/-- **Stabilization does not change `HFK⁻`**: the identification of chain groups
`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with coefficients `(ZMod 2)[X]` induces an
isomorphism of `(ZMod 2)[X]`-modules `HFK⁻(D) ≅ HFK⁻(D')` for the stabilized diagram `D'`. -/
noncomputable def knotMinusHomologyStabilizeEquiv
    (hd : H.knotMinusDifferential χ w z ∘ₗ H.knotMinusDifferential χ w z = 0) :
    H.knotMinusHomology χ w z hd ≃ₗ[(ZMod 2)[X]]
      (H.stabilize r₀).knotMinusHomology (stabilizeEuler χ r₀) w z
        (H.knotMinusDifferential_stabilize_comp_self_eq_zero r₀ hd) :=
  (H.stabilizeChainEquiv (ZMod 2)[X] r₀).homologyEquiv hd _
    (H.knotMinusDifferential_comp_stabilizeChainEquiv r₀).symm

/-- `TauCeti.HeegaardRegionSystem.knotMinusHomologyStabilizeEquiv` is the map induced on homology
by `TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`. -/
theorem knotMinusHomologyStabilizeEquiv_def
    (hd : H.knotMinusDifferential χ w z ∘ₗ H.knotMinusDifferential χ w z = 0) :
    H.knotMinusHomologyStabilizeEquiv r₀ hd =
      (H.stabilizeChainEquiv (ZMod 2)[X] r₀).homologyEquiv hd
        (H.knotMinusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.knotMinusDifferential_comp_stabilizeChainEquiv r₀).symm :=
  (rfl)

/-- `TauCeti.HeegaardRegionSystem.knotMinusHomologyStabilizeEquiv` sends the class of a cycle `c`
to the class of its image `TauCeti.HeegaardRegionSystem.stabilizeChainEquiv (ZMod 2)[X] r₀ c`. -/
@[simp]
theorem knotMinusHomologyStabilizeEquiv_mk
    (hd : H.knotMinusDifferential χ w z ∘ₗ H.knotMinusDifferential χ w z = 0)
    (c : LinearMap.ker (H.knotMinusDifferential χ w z)) :
    H.knotMinusHomologyStabilizeEquiv r₀ hd (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨H.stabilizeChainEquiv (ZMod 2)[X] r₀ c,
        LinearMap.map_mem_ker_of_comp_eq (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap
          (H.knotMinusDifferential_comp_stabilizeChainEquiv r₀).symm c.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ c

end Knot

/-! ### The infinity knot complex -/

section Infinity

variable (r₀ : Region)

/-- The identification of the chain groups of the full infinity knot complex of the original
diagram with those of the stabilized diagram, sending the cell `[x, i, j]` to the cell
`[x ∪ {x₀}, i, j]`. -/
noncomputable def stabilizeKnotInfinityChainEquiv :
    (H.Generator × ℤ × ℤ →₀ ZMod 2) ≃ₗ[ZMod 2] ((H.stabilize r₀).Generator × ℤ × ℤ →₀ ZMod 2) :=
  Finsupp.domLCongr ((H.stabilizeGeneratorEquiv r₀).prodCongr (Equiv.refl _))

/-- The identification sends the cell `[x, i, j]` to the cell `[x ∪ {x₀}, i, j]`. -/
@[simp]
theorem stabilizeKnotInfinityChainEquiv_single (x : H.Generator) (i j : ℤ) (a : ZMod 2) :
    H.stabilizeKnotInfinityChainEquiv r₀ (Finsupp.single (x, i, j) a) =
      Finsupp.single (H.stabilizeGenerator r₀ x, i, j) a := by
  simp [stabilizeKnotInfinityChainEquiv]

/-- The coefficient of the cell `[x ∪ {x₀}, i, j]` in the image of a chain is that of the cell
`[x, i, j]`. -/
@[simp]
theorem stabilizeKnotInfinityChainEquiv_apply_stabilizeGenerator
    (c : H.Generator × ℤ × ℤ →₀ ZMod 2) (x : H.Generator) (i j : ℤ) :
    H.stabilizeKnotInfinityChainEquiv r₀ c (H.stabilizeGenerator r₀ x, i, j) = c (x, i, j) := by
  simp [stabilizeKnotInfinityChainEquiv, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply,
    ← stabilizeGeneratorEquiv_apply]

/-- The coefficient of the cell `[x, i, j]` in the preimage of a chain is that of the cell
`[x ∪ {x₀}, i, j]`. -/
@[simp]
theorem stabilizeKnotInfinityChainEquiv_symm_apply
    (c : (H.stabilize r₀).Generator × ℤ × ℤ →₀ ZMod 2) (x : H.Generator) (i j : ℤ) :
    (H.stabilizeKnotInfinityChainEquiv r₀).symm c (x, i, j) =
      c (H.stabilizeGenerator r₀ x, i, j) := by
  rw [← stabilizeKnotInfinityChainEquiv_apply_stabilizeGenerator, LinearEquiv.apply_symm_apply]

/-- Placing the chains of the knot complex over `𝔽₂[U, V]` at a level `(i, j)` commutes with the
identifications by stabilization of the knot complex and of the full infinity knot complex. -/
theorem knotInfinityLift_stabilizeChainEquiv (i j : ℤ)
    (c : H.Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    (H.stabilize r₀).knotInfinityLift i j
        (H.stabilizeChainEquiv (MvPolynomial (Fin 2) (ZMod 2)) r₀ c) =
      H.stabilizeKnotInfinityChainEquiv r₀ (H.knotInfinityLift i j c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single x p =>
    induction p using MvPolynomial.induction_on' with
    | monomial m a =>
      rw [stabilizeChainEquiv_single, knotInfinityLift_single_monomial,
        knotInfinityLift_single_monomial, stabilizeKnotInfinityChainEquiv_single]
    | add p q hp hq => simp only [Finsupp.single_add, map_add, hp, hq]

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {w z : Basepoint}

/-- Stabilization does not change the full infinity knot complex: under
`TauCeti.HeegaardRegionSystem.stabilizeKnotInfinityChainEquiv` the infinity knot differential of
the stabilized diagram is that of the original diagram. -/
theorem knotInfinityDifferential_comp_stabilizeKnotInfinityChainEquiv :
    (H.stabilize r₀).knotInfinityDifferential (stabilizeEuler χ r₀) w z ∘ₗ
        (H.stabilizeKnotInfinityChainEquiv r₀).toLinearMap =
      (H.stabilizeKnotInfinityChainEquiv r₀).toLinearMap ∘ₗ H.knotInfinityDifferential χ w z := by
  refine Finsupp.lhom_ext fun g a => ?_
  obtain ⟨x, i, j⟩ := g
  have h := congr($(H.knotDifferential_comp_stabilizeChainEquiv (χ := χ) (w := w) (z := z) r₀)
    (Finsupp.single x 1))
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    stabilizeChainEquiv_single] at h
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    stabilizeKnotInfinityChainEquiv_single, knotInfinityDifferential_single, map_smul, h,
    knotInfinityLift_stabilizeChainEquiv]

end Infinity

/-! ### Alexander and knot gradings -/

section Grading

variable (r₀ : Region) {χ : Region → ℤ} {w z : Basepoint}

/-- The stabilized diagram has the same periodic Alexander values as the original diagram. -/
@[simp]
theorem periodicAlexanderValues_stabilize :
    (H.stabilize r₀).periodicAlexanderValues w z = H.periodicAlexanderValues w z := by
  ext k
  simp only [mem_periodicAlexanderValues_iff, stabilize_basepoint, alphaBoundary_stabilize,
    betaBoundary_stabilize, alphaArcBoundary_stabilize_sumElim, betaArcBoundary_stabilize_sumElim,
    funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, forall_const, and_true]

/-- Modulo the periodic Alexander values, the relative Alexander grading of `x ∪ {x₀}` and
`y ∪ {x₀}` in the stabilized diagram is that of `x` and `y` in the original diagram. -/
theorem coe_relativeAlexanderGrading_stabilize (x y : H.Generator) :
    ((H.stabilize r₀).relativeAlexanderGrading w z (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) : ℤ ⧸ H.periodicAlexanderValues w z) =
      H.relativeAlexanderGrading w z x y := by
  by_cases h : ∃ D, H.IsDomainBetween x y D
  · obtain ⟨D, hD⟩ := h
    have h' := (H.isDomainBetween_stabilize_iff (r₀ := r₀)).mpr hD
      |>.coe_relativeAlexanderGrading_eq (w := w) (z := z)
    rw [periodicAlexanderValues_stabilize, stabilize_basepoint] at h'
    rw [h', hD.coe_relativeAlexanderGrading_eq]
  · simp only [not_exists] at h
    rw [relativeAlexanderGrading_of_forall_not_isDomainBetween h,
      relativeAlexanderGrading_of_forall_not_isDomainBetween fun D hD =>
        h D (H.isDomainBetween_stabilize_iff.mp hD)]

/-- When the periodic Alexander values vanish, the relative Alexander grading of `x ∪ {x₀}` and
`y ∪ {x₀}` in the stabilized diagram is that of `x` and `y` in the original diagram. -/
theorem relativeAlexanderGrading_stabilize (hA : H.periodicAlexanderValues w z = ⊥)
    (x y : H.Generator) :
    (H.stabilize r₀).relativeAlexanderGrading w z (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.relativeAlexanderGrading w z x y := by
  have h := QuotientAddGroup.eq_iff_sub_mem.mp
    (H.coe_relativeAlexanderGrading_stabilize r₀ (w := w) (z := z) x y)
  rwa [hA, AddSubgroup.mem_bot, sub_eq_zero] at h

variable {H} [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- **The knot gradings of the stabilized diagram.** Gradings `M'` and `A'` of the generators of
the stabilized diagram form a knot grading exactly when `x ↦ M'(x ∪ {x₀})` and
`x ↦ A'(x ∪ {x₀})` form a knot grading of the original diagram. -/
theorem isKnotGrading_stabilize_iff {M' A' : (H.stabilize r₀).Generator → ℤ} :
    (H.stabilize r₀).IsKnotGrading (stabilizeEuler χ r₀) w z M' A' ↔
      H.IsKnotGrading χ w z (fun x => M' (H.stabilizeGenerator r₀ x))
        (fun x => A' (H.stabilizeGenerator r₀ x)) := by
  refine ⟨fun h => ⟨fun {x y D} hD => ?_, fun {x y D} hD => ?_⟩,
    fun h => ⟨fun {x' y' D} hD => ?_, fun {x' y' D} hD => ?_⟩⟩
  · have h' := h.maslov_sub_maslov (H.isDomainBetween_stabilize_iff.mpr hD)
    rwa [maslovIndex_stabilize, stabilize_basepoint] at h'
  · have h' := h.alexander_sub_alexander (H.isDomainBetween_stabilize_iff.mpr hD)
    rwa [stabilize_basepoint] at h'
  · obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ x'
    obtain ⟨y, rfl⟩ := H.stabilizeGenerator_surjective r₀ y'
    rw [maslovIndex_stabilize, stabilize_basepoint]
    exact h.maslov_sub_maslov (H.isDomainBetween_stabilize_iff.mp hD)
  · obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ x'
    obtain ⟨y, rfl⟩ := H.stabilizeGenerator_surjective r₀ y'
    rw [stabilize_basepoint]
    exact h.alexander_sub_alexander (H.isDomainBetween_stabilize_iff.mp hD)

/-- **Knot gradings after stabilization.** If `M` and `A` form a knot grading of a diagram, then
`x ∪ {x₀} ↦ M(x)` and `x ∪ {x₀} ↦ A(x)` form a knot grading of the stabilized diagram. -/
theorem IsKnotGrading.stabilize {M A : H.Generator → ℤ} (h : H.IsKnotGrading χ w z M A) :
    (H.stabilize r₀).IsKnotGrading (stabilizeEuler χ r₀) w z
      (M ∘ (H.stabilizeGeneratorEquiv r₀).symm) (A ∘ (H.stabilizeGeneratorEquiv r₀).symm) :=
  (isKnotGrading_stabilize_iff r₀).mpr (by simpa [← stabilizeGeneratorEquiv_apply] using h)

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
variable (H) in
/-- **Stabilization does not change the graded Euler characteristic**: that of the stabilized
diagram for gradings `M'` and `A'` is that of the original diagram for `x ↦ M'(x ∪ {x₀})` and
`x ↦ A'(x ∪ {x₀})`. -/
theorem gradedEulerChar_stabilize (M' A' : (H.stabilize r₀).Generator → ℤ) :
    (H.stabilize r₀).gradedEulerChar M' A' =
      H.gradedEulerChar (fun x => M' (H.stabilizeGenerator r₀ x))
        (fun x => A' (H.stabilizeGenerator r₀ x)) := by
  rw [gradedEulerChar_def, gradedEulerChar_def]
  exact (Fintype.sum_equiv (H.stabilizeGeneratorEquiv r₀) _ _ fun x => by simp).symm

end Grading

/-! ### The Alexander grading of `HFK⁻` and `τ` -/

section Tau

variable (r₀ : Region) {χ : Region → ℤ} {w z : Basepoint}

/-- **The identification of the chain groups of `CFK⁻` has Alexander degree zero**, when the
original generators are graded by `x ↦ A'(x ∪ {x₀})`. -/
theorem isHomogeneous_stabilizeChainEquiv_knotMinusAlexanderPiece
    (A' : (H.stabilize r₀).Generator → ℤ) :
    LinearMap.IsHomogeneous (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap
      (H.knotMinusAlexanderPiece fun x => A' (H.stabilizeGenerator r₀ x))
      ((H.stabilize r₀).knotMinusAlexanderPiece A') 0 := by
  refine LinearMap.isHomogeneous_def.2 fun a c hc => ?_
  rw [add_zero, mem_knotMinusAlexanderPiece_iff]
  rw [mem_knotMinusAlexanderPiece_iff] at hc
  intro g k hk
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  rw [LinearEquiv.coe_toLinearMap, stabilizeChainEquiv_apply_stabilizeGenerator] at hk
  exact hc x k hk

namespace IsKnotGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {H}
  {M' A' : (H.stabilize r₀).Generator → ℤ}
  (h' : (H.stabilize r₀).IsKnotGrading (stabilizeEuler χ r₀) w z M' A')
  (hd : H.knotMinusDifferential χ w z ∘ₗ H.knotMinusDifferential χ w z = 0)

include h'

/-- **The identification of `HFK⁻` by stabilization has Alexander degree zero**, when the original
generators are graded by `x ↦ M'(x ∪ {x₀})` and `x ↦ A'(x ∪ {x₀})`. -/
theorem isHomogeneous_knotMinusHomologyStabilizeEquiv :
    LinearMap.IsHomogeneous (H.knotMinusHomologyStabilizeEquiv r₀ hd).toLinearMap
      (((isKnotGrading_stabilize_iff r₀).mp h').knotMinusHomologyAlexanderGrading hd).piece
      (h'.knotMinusHomologyAlexanderGrading
        (H.knotMinusDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece 0 := by
  rw [knotMinusHomologyStabilizeEquiv_def, knotMinusHomologyAlexanderGrading_def,
    knotMinusHomologyAlexanderGrading_def]
  exact InternalGrading.isHomogeneous_homologyEquiv (H.knotMinusAlexanderGrading _)
    ((H.stabilize r₀).knotMinusAlexanderGrading A') _ _ _ _ _
    (by simpa only [knotMinusAlexanderGrading_piece] using
      H.isHomogeneous_stabilizeChainEquiv_knotMinusAlexanderPiece r₀ A')

/-- **Stabilization does not change `τ`**: the invariant `τ` of the stabilized diagram for a knot
grading `(M', A')` is that of the original diagram for the knot grading `x ↦ M'(x ∪ {x₀})`,
`x ↦ A'(x ∪ {x₀})`. -/
theorem tau_stabilize :
    h'.tau (H.knotMinusDifferential_stabilize_comp_self_eq_zero r₀ hd) =
      ((isKnotGrading_stabilize_iff r₀).mp h').tau hd := by
  rw [tau_def, tau_def, InternalGrading.supNonTorsionDegree_eq_of_linearEquiv _
    (h'.isHomogeneous_knotMinusHomologyStabilizeEquiv r₀ hd)]

end IsKnotGrading

end Tau

end HeegaardRegionSystem

end TauCeti

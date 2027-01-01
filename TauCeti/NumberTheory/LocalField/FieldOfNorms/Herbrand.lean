/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.FieldOfNorms.ArithmeticallyProfinite
public import TauCeti.RingTheory.LocalRing.Herbrand.Filtration
public import TauCeti.Topology.Algebra.Group.Filtration.PiecewiseAffine
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Herbrand functions of arithmetically profinite extensions

For an arithmetically profinite extension `L/K`, the joins `G_K^t ⊔ G_L` have finite index.
When the valuation on the algebraic closure is invariant under `G_K`, the associated Herbrand
function `ψ_{L/K}` is a piecewise-linear order automorphism of `ℝ` and is the identity on
`(-∞, 0]`. For separable `L/K` and `u ≥ 0`, it is `(1/[L^0 : K]) ∫_0^u [L^t : K] dt`, where
`L^t` is the finite subextension fixed by `G_K^t`.

Up to any index `u`, the Herbrand function is already determined by `L^u`: replacing `L` by
any subextension containing `L^u` leaves the function unchanged on `(-∞, u]`.

## References

* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) **16** (1983), 59–89, §1.2.1.
-/

public section

open Set TauCeti ValuationSubring
open scoped Interval

namespace IntermediateField.IsArithmeticallyProfinite

variable {K : Type*} [Field K] {L : IntermediateField K (AlgebraicClosure K)}
  {O : ValuationSubring (AlgebraicClosure K)}

/-- For an APF extension, every join `G_K^u ⊔ G_L` has finite index in the absolute Galois group. -/
theorem finiteIndex_sup_fixingSubgroup (h : L.IsArithmeticallyProfinite O) (u : ℝ) :
    (absoluteUpperRamificationGroup K O u ⊔ L.fixingSubgroup).FiniteIndex := by
  have := Subgroup.quotient_finite_of_isOpen _ (isArithmeticallyProfinite_iff.mp h u)
  exact Subgroup.finiteIndex_of_finite_quotient

private theorem finiteIndex_filtration_sup_fixingSubgroup (h : L.IsArithmeticallyProfinite O)
    (hO : O.decompositionSubgroup K = ⊤) :
    ∀ t, (O.absoluteUpperRamificationFiltration hO t ⊔ L.fixingSubgroup).FiniteIndex := by
  simpa only [absoluteUpperRamificationFiltration_apply] using h.finiteIndex_sup_fixingSubgroup

/-- The Herbrand order automorphism `ψ_{L/K}` of an APF extension. Its inverse is `φ_{L/K}`. -/
noncomputable def herbrandPsiOrderIso (h : L.IsArithmeticallyProfinite O)
    (hO : O.decompositionSubgroup K = ⊤) : ℝ ≃o ℝ := by
  letI := h.finiteIndex_filtration_sup_fixingSubgroup hO
  exact (O.absoluteUpperRamificationFiltration hO).herbrandPsiOrderIso L.fixingSubgroup

variable (h : L.IsArithmeticallyProfinite O) (hO : O.decompositionSubgroup K = ⊤)

/-- The APF Herbrand order automorphism agrees with the subgroup construction, with finite
index supplied by the APF hypothesis. -/
theorem herbrandPsiOrderIso_eq :
    letI : ∀ t, (O.absoluteUpperRamificationFiltration hO t ⊔ L.fixingSubgroup).FiniteIndex :=
      fun t ↦ (O.absoluteUpperRamificationFiltration_apply hO t).symm ▸
        h.finiteIndex_sup_fixingSubgroup t
    h.herbrandPsiOrderIso hO =
      (O.absoluteUpperRamificationFiltration hO).herbrandPsiOrderIso L.fixingSubgroup :=
  (rfl)

/-- The APF Herbrand order automorphism has the subgroup Herbrand function as its forward map. -/
@[simp]
theorem coe_herbrandPsiOrderIso :
    ⇑(h.herbrandPsiOrderIso hO) =
      (O.absoluteUpperRamificationFiltration hO).herbrandPsi L.fixingSubgroup := by
  have := h.finiteIndex_filtration_sup_fixingSubgroup hO
  rw [h.herbrandPsiOrderIso_eq hO]
  exact GroupFiltration.coe_herbrandPsiOrderIso

/-- Applying the subgroup Herbrand function after `φ_{L/K}` recovers the original index. -/
@[simp]
theorem herbrandPsi_herbrandPsiOrderIso_symm (w : ℝ) :
    (O.absoluteUpperRamificationFiltration hO).herbrandPsi L.fixingSubgroup
      ((h.herbrandPsiOrderIso hO).symm w) = w := by
  rw [← h.coe_herbrandPsiOrderIso hO, OrderIso.apply_symm_apply]

/-- Applying `φ_{L/K}` after the subgroup Herbrand function recovers the original index. -/
@[simp]
theorem herbrandPsiOrderIso_symm_herbrandPsi (u : ℝ) :
    (h.herbrandPsiOrderIso hO).symm
      ((O.absoluteUpperRamificationFiltration hO).herbrandPsi L.fixingSubgroup u) = u := by
  rw [← h.coe_herbrandPsiOrderIso hO, OrderIso.symm_apply_apply]

/-- The inverse Herbrand function `φ_{L/K}` is the identity on `(-∞, 0]`. -/
@[simp]
theorem herbrandPsiOrderIso_symm_apply_of_nonpos {w : ℝ} (hw : w ≤ 0) :
    (h.herbrandPsiOrderIso hO).symm w = w := by
  rw [OrderIso.symm_apply_eq, coe_herbrandPsiOrderIso]
  exact (GroupFiltration.herbrandPsi_of_nonpos (F := O.absoluteUpperRamificationFiltration hO)
    (H := L.fixingSubgroup) hw).symm

/-- The Herbrand function of an APF extension is piecewise linear on the real line. -/
theorem isPLOn_herbrandPsiOrderIso : IsPLOn (⇑(h.herbrandPsiOrderIso hO)) univ := by
  have := h.finiteIndex_filtration_sup_fixingSubgroup hO
  rw [coe_herbrandPsiOrderIso]
  exact (O.absoluteUpperRamificationFiltration hO).isPLOn_herbrandPsi L.fixingSubgroup

/-- For a separable APF extension and `u ≥ 0`, the Herbrand function integrates the degree of
`L^t` from `0` to `u`, normalized by the degree of `L^0`. -/
theorem herbrandPsiOrderIso_apply_of_nonneg [Algebra.IsSeparable K L] {u : ℝ} (hu : 0 ≤ u) :
    h.herbrandPsiOrderIso hO u =
      (∫ t in (0 : ℝ)..u, (Module.finrank K (L.upperRamificationSubextension O t) : ℝ)) /
        Module.finrank K (L.upperRamificationSubextension O 0) := by
  rw [coe_herbrandPsiOrderIso, GroupFiltration.herbrandPsi_of_nonneg
    (F := O.absoluteUpperRamificationFiltration hO) (H := L.fixingSubgroup) hu]
  simp only [absoluteUpperRamificationFiltration_apply, h.finrank_upperRamificationSubextension]

/-- For `L^u ≤ E ≤ L`, the Herbrand functions of `E/K` and `L/K` agree on `(-∞, u]`. When
`L/K` is separable, `E = L^u` gives a finite subextension with the same Herbrand function up to
`u`. -/
theorem eqOn_herbrandPsiOrderIso_of_le {E : IntermediateField K (AlgebraicClosure K)} {u : ℝ}
    (hu : L.upperRamificationSubextension O u ≤ E) (hEL : E ≤ L) :
    EqOn (⇑((h.mono hEL).herbrandPsiOrderIso hO)) (⇑(h.herbrandPsiOrderIso hO)) (Iic u) := by
  simp only [coe_herbrandPsiOrderIso]
  apply GroupFiltration.eqOn_herbrandPsi_of_le_of_le_sup
    (F := O.absoluteUpperRamificationFiltration hO) (fixingSubgroup_antitone hEL)
  rw [absoluteUpperRamificationFiltration_apply, ← h.fixingSubgroup_upperRamificationSubextension]
  exact fixingSubgroup_antitone hu

/-- For `L^u ≤ E ≤ L`, the inverse Herbrand functions of `E/K` and `L/K` agree on
`(-∞, ψ_{L/K}(u)]`. -/
theorem eqOn_herbrandPsiOrderIso_symm_of_le {E : IntermediateField K (AlgebraicClosure K)} {u : ℝ}
    (hu : L.upperRamificationSubextension O u ≤ E) (hEL : E ≤ L) :
    EqOn (⇑(((h.mono hEL).herbrandPsiOrderIso hO).symm)) (⇑((h.herbrandPsiOrderIso hO).symm))
      (Iic (h.herbrandPsiOrderIso hO u)) := by
  have := h.finiteIndex_filtration_sup_fixingSubgroup hO
  rw [h.coe_herbrandPsiOrderIso hO, h.herbrandPsiOrderIso_eq hO,
    (h.mono hEL).herbrandPsiOrderIso_eq hO]
  apply GroupFiltration.eqOn_herbrandPsiOrderIso_symm_of_le_of_le_sup
    (F := O.absoluteUpperRamificationFiltration hO) (u := u) (fixingSubgroup_antitone hEL)
  rw [absoluteUpperRamificationFiltration_apply, ← h.fixingSubgroup_upperRamificationSubextension]
  exact fixingSubgroup_antitone hu

end IntermediateField.IsArithmeticallyProfinite

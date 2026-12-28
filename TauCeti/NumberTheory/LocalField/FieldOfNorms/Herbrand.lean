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
function `ψ_{L/K}` is a piecewise-linear order automorphism of `ℝ`. For a separable `L/K`, its
integrand is the degree of the finite subextension `L^t` fixed by `G_K^t`.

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
theorem finiteIndex_sup_fixingSubgroup (h : L.IsArithmeticallyProfinite O)
    (hO : O.decompositionSubgroup K = ⊤) (u : ℝ) :
    (O.absoluteUpperRamificationFiltration hO u ⊔ L.fixingSubgroup).FiniteIndex := by
  rw [absoluteUpperRamificationFiltration_apply]
  have := Subgroup.quotient_finite_of_isOpen _ (isArithmeticallyProfinite_iff.mp h u)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The Herbrand order automorphism `ψ_{L/K}` of an APF extension. Its inverse is `φ_{L/K}`. -/
noncomputable def herbrandPsiOrderIso (h : L.IsArithmeticallyProfinite O)
    (hO : O.decompositionSubgroup K = ⊤) : ℝ ≃o ℝ := by
  letI := h.finiteIndex_sup_fixingSubgroup hO
  exact (O.absoluteUpperRamificationFiltration hO).herbrandPsiOrderIso L.fixingSubgroup

variable (h : L.IsArithmeticallyProfinite O) (hO : O.decompositionSubgroup K = ⊤)

/-- The APF Herbrand order automorphism has the subgroup Herbrand function as its forward map. -/
@[simp]
theorem coe_herbrandPsiOrderIso :
    ⇑(h.herbrandPsiOrderIso hO) =
      (O.absoluteUpperRamificationFiltration hO).herbrandPsi L.fixingSubgroup := by
  have := h.finiteIndex_sup_fixingSubgroup hO
  exact GroupFiltration.coe_herbrandPsiOrderIso

/-- The Herbrand function of an APF extension is piecewise linear on the real line. -/
theorem isPLOn_herbrandPsiOrderIso : IsPLOn (⇑(h.herbrandPsiOrderIso hO)) univ := by
  have := h.finiteIndex_sup_fixingSubgroup hO
  rw [coe_herbrandPsiOrderIso]
  exact (O.absoluteUpperRamificationFiltration hO).isPLOn_herbrandPsi L.fixingSubgroup

/-- In a separable APF extension the Herbrand function integrates the degree of `L^t`,
normalized by the degree of `L^0`. -/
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
  intro v hv
  rw [OrderIso.symm_apply_eq]
  have hle : (h.herbrandPsiOrderIso hO).symm v ≤ u := (OrderIso.symm_apply_le _).2 hv
  rw [h.eqOn_herbrandPsiOrderIso_of_le hO hu hEL hle, OrderIso.apply_symm_apply]

end IntermediateField.IsArithmeticallyProfinite

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Units.InnerLimit
import TauCeti.Algebra.Algebra.Unipotent
import TauCeti.Analysis.Polynomial.Matrix.Flow
import TauCeti.Analysis.Polynomial.Selection

/-!
# Lie dimension of a limit of conjugates under a unipotent flow

A continuous real unipotent flow conjugates a matrix subgroup. The identity
component of the inner limit of these conjugates has at least the Lie dimension
of the original subgroup. This estimate lets one pass a subgroup of maximum
unipotent dimension to a limit that the flow normalizes.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open Filter Module Matrix
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

/-- Under a continuous real unipotent flow, the identity component of the inner limit
of the conjugates of `U` has Lie dimension at least that of `U`. -/
theorem finrank_linearLieSubalgebra_le_connectedConjugateLimit
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Subgroup (GeneralLinearGroup ι ℝ)) {u : ℝ → GeneralLinearGroup ι ℝ}
    (hu : Continuous u)
    (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ t, IsNilpotent ((u t).val - 1)) :
    finrank ℝ U.linearLieSubalgebra.toSubmodule ≤
      finrank ℝ (connectedConjugateLimit U u).linearLieSubalgebra.toSubmodule := by
  let W := U.linearLieSubalgebra.toSubmodule
  let b := finBasis ℝ W
  let f := fun t k ↦ Units.conjLinear ℝ (u t) (b k).val
  refine le_trans ?_ (Submodule.finrank_mono
    (atTop.innerLimitOfSelections_linearLieSubalgebra_le
      (fun t ↦ U.map (MulAut.conj (u t)).toMonoidHom)))
  apply TauCeti.le_finrank_innerLimitOfSelections_of_polynomial (f := f)
  · intro k i j
    have hpoly := TauCeti.Polynomial.isPolynomialPath_uncurry_conj_of_unipotent_flow
      (ρ := MonoidHom.id _) (u := u) hu hm hn (b k).val
    obtain ⟨p, -, hp⟩ := hpoly.exists_polynomial (i, j)
    let φ : Multiplicative ℝ →* GeneralLinearGroup ι ℝ :=
      MonoidHom.mk' (fun s ↦ u s.toAdd) fun _ _ ↦ hm _ _
    refine ⟨p, fun t ↦ ?_⟩
    have hinv : (u t)⁻¹ = u (-t) := (map_inv φ (Multiplicative.ofAdd t)).symm
    simpa only [f, Units.conjLinear_apply, Units.inv_eq_val_inv, hinv,
      Function.uncurry, MonoidHom.id_apply] using hp t
  · apply Frequently.of_forall
    intro t
    apply (b.linearIndependent.map' W.subtype W.ker_subtype).map' (Units.conjLinear ℝ (u t))
    exact LinearMap.ker_eq_bot.mpr
      ((Module.End.isUnit_iff _).mp ((Group.isUnit (u t)).map (Units.conjLinear ℝ))).injective
  · refine Eventually.of_forall fun t k ↦ ?_
    rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem]
    intro r
    have hr := mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mp (b k).property r
    refine ⟨_, hr, ?_⟩
    simp only [f, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← map_smul, Units.conjLinear_apply, Units.inv_eq_val_inv, TauCeti.expUnit_units_conj]

end Subgroup

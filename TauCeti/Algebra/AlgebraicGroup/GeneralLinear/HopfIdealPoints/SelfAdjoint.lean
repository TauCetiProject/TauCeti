/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.InverseTranspose
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Geometry.Lie.Subgroup.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Self-adjointness of a real closed subgroup of `GLₙ`, on complex points

Let `G ⊆ GLₙ` be a closed subgroup over `ℝ`, cut out by a Hopf ideal `I`. It is stable under
transpose exactly when its group of complex points is stable under conjugate transpose. Indeed the
complex points of `G` are stable under entrywise complex conjugation, because `G` is defined over
`ℝ`, and `G` is determined by its complex points, because it is reduced (Cartier). When this holds,
the real points of `G` form a self-adjoint linear group, that is, a closed subgroup of `GLₙ(ℝ)`
stable under transpose with finitely many connected components.

## Main results

* `TauCeti.GeneralLinear.comapOfSurjective_inverseTransposeCoordinateIso_eq_iff_star_mem`: stability
  under transpose, on complex points.
* `TauCeti.GeneralLinear.isSelfAdjointLinearGroup_hopfIdealPointsSubgroup`: the real points of a
  transpose-stable closed subgroup form a self-adjoint linear group.
-/

public section

open CategoryTheory WithConv Matrix

namespace TauCeti.GeneralLinear

variable {n : ℕ} {I : HopfIdeal ℝ (coordinateHopfAlgebra ℝ n)}

/-- **Stability under transpose is seen on complex points.** The inverse-transpose coordinate
automorphism of `GLₙ` maps the Hopf ideal `I` over `ℝ` onto itself exactly when the complex points
of the subgroup cut out by `I` are stable under conjugate transpose. -/
theorem comapOfSurjective_inverseTransposeCoordinateIso_eq_iff_star_mem :
    I.comapOfSurjective (inverseTransposeCoordinateIso ℝ n).hom.hom
        (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso ℝ n).hom).2 = I ↔
      ∀ g ∈ hopfIdealPointsSubgroup n I ℂ, star g ∈ hopfIdealPointsSubgroup n I ℂ := by
  have hconj {g : GL (Fin n) ℂ} (hg : g ∈ hopfIdealPointsSubgroup n I ℂ) :
      GeneralLinearGroup.map (starRingEnd ℂ) g ∈ hopfIdealPointsSubgroup n I ℂ :=
    map_mem_hopfIdealPointsSubgroup n I Complex.conjAe.toAlgHom hg
  constructor
  · intro hI g hg
    have hstar : star g = GeneralLinearGroup.map (starRingEnd ℂ)
        (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop := by
      ext i j
      simp [Units.coe_star]
    rw [hstar]
    exact hconj (unop_transposeMulEquiv_mem_hopfIdealPointsSubgroup hI hg)
  · intro h
    have hinv {g : GL (Fin n) ℂ} (hg : g ∈ hopfIdealPointsSubgroup n I ℂ) :
        GeneralLinearGroup.inverseTranspose g ∈ hopfIdealPointsSubgroup n I ℂ := by
      have hg' : GeneralLinearGroup.inverseTranspose g =
          GeneralLinearGroup.map (starRingEnd ℂ) (star g⁻¹) := by
        obtain ⟨k, rfl⟩ := inv_surjective g
        rw [← GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, inv_inv]
        ext i j
        simp [Units.coe_star]
      rw [hg']
      exact hconj (h _ (inv_mem hg))
    set θ := (inverseTransposeCoordinateIso ℝ n).hom.hom
    have hle : I.comapOfSurjective θ
        (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso ℝ n).hom).2 ≤ I := by
      have : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℝ n) I) :=
        HopfAlgebra.isReduced_of_charZero ℝ _
      refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := ℂ) fun q hq ↦ ?_
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      rw [← pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff] at hq
      have hθ := hinv hq
      rw [← pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso,
        pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
        CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hθ
      have := hθ _ (HopfIdeal.mem_comapOfSurjective.mp hx)
      rw [← inverseTransposeCoordinateIso_hom_hom_apply_apply x]
      exact this
    exact HopfIdeal.comapOfSurjective_eq_of_hom_le_of_inv_le _ I hle
      (by simpa only [← Iso.symm_hom, inverseTransposeCoordinateIso_symm] using hle)

/-- The real points of a transpose-stable closed subgroup of `GLₙ` form a self-adjoint linear
group. -/
theorem isSelfAdjointLinearGroup_hopfIdealPointsSubgroup
    (hI : I.comapOfSurjective (inverseTransposeCoordinateIso ℝ n).hom.hom
      (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso ℝ n).hom).2 = I) :
    (hopfIdealPointsSubgroup n I ℝ).IsSelfAdjointLinearGroup where
  isClosed := isClosed_hopfIdealPointsSubgroup n I
  star_mem _ hg := star_mem_hopfIdealPointsSubgroup hI hg
  finite_connectedComponents := inferInstance

end TauCeti.GeneralLinear

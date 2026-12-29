/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Determinant
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Smooth
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.LinearAlgebra.Matrix.Alternating.Lift
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.QuadraticForm.PolarRepresentation

/-!
# Smoothness of the special orthogonal group scheme in odd rank

Let `q` be a nondegenerate quadratic form of odd rank `n` on `Rⁿ`: its half-discriminant is a unit
of the commutative ring `R` (`QuadraticForm.IsDiscrNondegenerate`). **The special orthogonal group
scheme `SO(q) = ker(det) ⊆ O(q)` is smooth over `R`.** Nothing is assumed of `2`.

The proof is by infinitesimal lifting. A point of `SO(q)` over `B ⧸ I`, where `I ^ 2 = 0`, is an
invertible matrix of determinant one which preserves `q`. When `2` is not invertible the polar form
is degenerate, and the linear equation for the correction of an arbitrary lift can be solved only up
to a multiple of `q` (`QuadraticForm.IsDiscrNondegenerate.exists_isAltMod_sub_mul_add_smul`). If `c`
is this multiple and `1 + δ` is the determinant of the lift, comparing half-discriminants gives
`2 δ + n c = 0`. As `n` is odd, this shows that both can be removed by one scalar
(`Matrix.GeneralLinearGroup.exists_map_eq_and_isAltMod_and_det_eq_one`).

Since multiplication `μ₂ × SO(q) → O(q)` is an isomorphism, `O(q)` is flat over `R` in odd rank too,
although it is not smooth in general.

## Main results

* `TauCeti.QuadraticOrthogonal.algebraSmooth_detKernelCoordinateHopfAlgebra`: the coordinate algebra
  of `SO(q)` is smooth, for `q` nondegenerate of odd rank.
* `TauCeti.QuadraticOrthogonal.smooth_detKernelGroupScheme`: the structure morphism of `SO(q)` is
  smooth.
* `TauCeti.QuadraticOrthogonal.faithfullyFlat_detKernelCoordinateHopfAlgebra`: `SO(q)` is
  faithfully flat over `R`, for `q` nondegenerate of odd rank.
* `TauCeti.QuadraticOrthogonal.faithfullyFlat_coordinateHopfAlgebra`: `O(q)` is faithfully flat over
  `R`, for `q` nondegenerate of any rank.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Theorem C.1.5, for the smoothness of `SO(q)`.
  The proof there uses the orbit map to the space of forms.
* The Stacks Project, Tags 00TH, 00TI and 00TN, for formal smoothness and smooth algebras.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsDiscrNondegenerate baseChangeForm coefficientMatrix)

namespace TauCeti.QuadraticOrthogonal

universe u

variable (R : Type u) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))

/-- **`ker(det) ⊆ O(q)` is of finite presentation over `R`**, for every quadratic form `q`. -/
instance finitePresentation_detKernelCoordinateHopfAlgebra :
    Algebra.FinitePresentation R (detKernelCoordinateHopfAlgebra R n q) := by
  refine Algebra.FinitePresentation.quotient ?_
  rw [detKernelHopfIdeal_def, HopfIdeal.sup_toIdeal, SpecialLinear.definingHopfIdeal_toIdeal]
  have h := Algebra.FinitePresentation.ker_fG_of_surjective
    (Ideal.Quotient.mkₐ R (definingHopfIdeal R n q).toIdeal) (Ideal.Quotient.mkₐ_surjective _ _)
  rw [AlgHom.toRingHom_eq_coe, Ideal.Quotient.mkₐ_ker] at h
  exact Submodule.FG.sup h (Submodule.fg_span_singleton _)

variable {R n q}

/-- Points of `SO(q)` lift through square-zero ideals, for `q` nondegenerate of odd rank. -/
private theorem formallySmooth_detKernelCoordinateHopfAlgebra (hn : Odd n)
    (hq : IsDiscrNondegenerate q) :
    Algebra.FormallySmooth R (detKernelCoordinateHopfAlgebra R n q) := by
  refine .of_comp_surjective fun B _ _ I hI f ↦ ?_
  set M := (coefficientMatrix q (Pi.basisFun R (Fin n))).map (algebraMap R B)
  have hqB := hq.baseChangeForm B
  have hMB : coefficientMatrix (baseChangeForm q B) (Pi.basisFun B (Fin n)) = M :=
    QuadraticForm.coefficientMatrix_baseChangeForm q B
  have hcard : Odd (Fintype.card (Fin n)) := by simpa using hn
  have hd : IsUnit M.halfDet := by
    have h := (QuadraticForm.isDiscrNondegenerate_iff (Pi.basisFun B (Fin n))).mp hqB
    rwa [QuadraticForm.normalizedDiscr_eq_coefficientMatrix,
      ite_eq_right (Nat.not_even_iff_odd.mpr hcard), hMB] at h
  have hMI : (coefficientMatrix q (Pi.basisFun R (Fin n))).map (algebraMap R (B ⧸ I)) =
      M.map (Ideal.Quotient.mk I) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk R I, Matrix.map_map_algebraMap]
  let g := detKernelPointsMulEquiv R n q (B ⧸ I) (toConv f)
  obtain ⟨hg, hg1⟩ := (mem_detKernelPointsSubgroup_iff _).mp g.property
  obtain ⟨G, hG, h, h1⟩ := Matrix.GeneralLinearGroup.exists_map_eq_and_isAltMod_and_det_eq_one hI hd
    (fun C hC ↦ hMB ▸ hqB.exists_isAltMod_sub_mul_add_smul hC)
    (g : GL (Fin n) (B ⧸ I)) (hMI ▸ (mem_pointsSubgroup_iff_isAltMod _).mp hg) hg1
  refine ⟨((detKernelPointsMulEquiv R n q B).symm ⟨G, (mem_detKernelPointsSubgroup_iff G).mpr
    ⟨(mem_pointsSubgroup_iff_isAltMod G).mpr h, h1⟩⟩).ofConv, toConv_injective ?_⟩
  apply (detKernelPointsMulEquiv R n q (B ⧸ I)).injective
  refine Subtype.ext ?_
  rw [← AlgHom.mapValue_apply, coe_detKernelPointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
    ← AlgHom.toRingHom_eq_coe, Ideal.Quotient.mkₐ_toRingHom]
  exact hG

/-- **`SO(q)` is smooth for a nondegenerate form `q` of odd rank** over any commutative ring, with
no assumption on `2`. -/
theorem algebraSmooth_detKernelCoordinateHopfAlgebra (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Algebra.Smooth R (detKernelCoordinateHopfAlgebra R n q) :=
  ⟨formallySmooth_detKernelCoordinateHopfAlgebra hn hq, inferInstance⟩

/-- `SO(q)` lies in the class of smooth commutative Hopf algebras, for `q` nondegenerate of odd
rank. -/
theorem smoothCommHopfAlgProperty_detKernelCoordinateHopfAlgebra (hn : Odd n)
    (hq : IsDiscrNondegenerate q) :
    smoothCommHopfAlgProperty R (detKernelCoordinateHopfAlgebra R n q) :=
  (smoothCommHopfAlgProperty_iff _).mpr (algebraSmooth_detKernelCoordinateHopfAlgebra hn hq)

/-- **The structure morphism `SO(q) → Spec R` is smooth**, for `q` nondegenerate of odd rank. -/
theorem smooth_detKernelGroupScheme (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    AlgebraicGeometry.Smooth (detKernelGroupScheme R n q).X.hom :=
  (smoothAffineGroupSchemeProperty_iff _ _).mp <|
    (algebraSmooth_iff_smooth_hopfSpec R (detKernelCoordinateHopfAlgebra R n q)).mp
      (smoothCommHopfAlgProperty_detKernelCoordinateHopfAlgebra hn hq)

/-- **`SO(q)` is faithfully flat over `R`**, for `q` nondegenerate of odd rank. -/
theorem faithfullyFlat_detKernelCoordinateHopfAlgebra (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Module.FaithfullyFlat R (detKernelCoordinateHopfAlgebra R n q) :=
  have := algebraSmooth_detKernelCoordinateHopfAlgebra hn hq
  Bialgebra.faithfullyFlat_of_flat

/-- **`O(q)` is faithfully flat over `R`** for a nondegenerate form `q` of any rank. In even rank it
is smooth, and in odd rank it is the product of `μ₂`, whose coordinate algebra is free, and the
smooth group scheme `SO(q)`. -/
theorem faithfullyFlat_coordinateHopfAlgebra (hq : IsDiscrNondegenerate q) :
    Module.FaithfullyFlat R (coordinateHopfAlgebra R n q) := by
  rcases Nat.even_or_odd n with hn | hn
  · have := algebraSmooth_coordinateHopfAlgebra hn hq
    exact Bialgebra.faithfullyFlat_of_flat
  have := algebraSmooth_detKernelCoordinateHopfAlgebra hn hq
  have : Module.Flat R (muTwoProductHopfAlgebra R n q) :=
    inferInstanceAs (Module.Flat R
      (TensorProduct R (MonoidAlgebra R (Multiplicative (ZMod 2)))
        (detKernelCoordinateHopfAlgebra R n q)))
  have : Module.Flat R (coordinateHopfAlgebra R n q) :=
    .of_linearEquiv (CommHopfAlgCat.ofIso (scalarMulIso hn hq)).toAlgEquiv.toLinearEquiv
  exact Bialgebra.faithfullyFlat_of_flat

end TauCeti.QuadraticOrthogonal

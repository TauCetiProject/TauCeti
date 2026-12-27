/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# A Cartan involution of `PGL₂`

Conjugation by the image of `J = (0, 1; -1, 0)` is a Cartan involution of `PGL₂` over `ℝ`. It is
the descent along `SL₂ → PGL₂` of conjugation by `J` on `SL₂`, which is inverse transpose and has
twisted real form `SU(2)`. A complex matrix `s` of determinant one whose image in `PGL₂(ℂ)` is
twisted-real satisfies `sᴴ s = c` for a scalar `c`, so `s` is unitary: thus `SU(2)` surjects onto
the twisted real form of `PGL₂`, which is therefore compact.

## Main results

* `TauCeti.ProjectiveGeneralLinear.isCartanInvolution_innerConjugationIso_S_inv`: conjugation by
  `J` is a Cartan involution of `PGL₂` over `ℝ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §1.
-/

public section

open CategoryTheory WithConv
open scoped MatrixGroups

namespace TauCeti.ProjectiveGeneralLinear

/-- If the image in `PGL₂(ℂ)` of a complex point of `SL₂` is a twisted real point for conjugation by
`J`, then the matrix of the point is special unitary. -/
private theorem mem_specialUnitaryGroup_of_comp_mem_twistedRealPoints
    (q : WithConv (SpecialLinear.coordinateHopfAlgebra ℝ 2 →ₐ[ℝ] ℂ))
    (hq : q.ofConv.comp (SpecialLinear.conjugationMap 2 ℝ).hom.toAlgHom ∈
      twistedRealPoints ((coordinateHopfAlgebra 2 ℝ).innerConjugationIso
        ((SpecialLinear.conjugationMap 2 ℝ).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ)
          ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm
            ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹)))) :
    (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2 q : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let κ := SpecialLinear.conjugationMap 2 ℝ
  have hcomm := κ.innerConjugationIso_hom_comp
    ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm
      ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹)
  rw [SpecialLinear.innerConjugationIso_S_inv] at hcomm
  -- The inverse transpose of `q` and `conj q` have the same image in `PGL₂`.
  have hpt : κ.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ) (toConv (q.ofConv.comp
        (SpecialLinear.inverseTransposeCoordinateIso ℝ 2).hom.hom.toAlgHom)) =
      κ.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ)
        (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) q) := by
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply κ.hom,
      ← BialgHom.mapDomain_apply κ.hom]
    exact mapDomain_comp_eq_mapDomain_conj_of_comp_mem_twistedRealPoints hcomm hq
  rw [SpecialLinear.mapPointsFunctor_conjugationMap_app_eq_iff,
    SpecialLinear.pointsMulEquiv_comp_inverseTransposeCoordinateIso, toConv_ofConv,
    SpecialLinear.pointsMulEquiv_mapValue, Matrix.SpecialLinearGroup.mem_center_iff] at hpt
  obtain ⟨c, -, hc⟩ := hpt
  -- The matrix `s` of `q` satisfies `sᵀ (conj s) = c`, that is `sᴴ s = c`.
  generalize SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2 q = s at hc ⊢
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_of_star_mul_self_eq_scalar
    (u := c) (by rw [s.det_coe, norm_one]) ?_, s.det_coe⟩
  have hinv : ((s⁻¹).transpose)⁻¹ = s.transpose :=
    inv_eq_of_mul_eq_one_left <| Subtype.ext <| by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_transpose,
        Matrix.SpecialLinearGroup.coe_transpose, ← Matrix.transpose_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.transpose_one]
  rw [hinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_transpose] at hc
  have hconj : (Matrix.SpecialLinearGroup.map (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).toRingHom s).val =
      s.val.map star := by
    ext i j
    simp
  have h := (Matrix.transpose_mul_mul_map_star_eq_iff s.val 1 (Matrix.scalar _ c)).1 (by
    rw [Matrix.mul_one, ← hconj, hc])
  simpa [Matrix.star_eq_conjTranspose] using h

/-- **Conjugation by `J = (0, 1; -1, 0)` is a Cartan involution of `PGL₂` over `ℝ`**: its twisted
real form is the image of `SU(2)`. The point `J` of `PGL₂` is the image of the real point `J` of
`SL₂`. -/
theorem isCartanInvolution_innerConjugationIso_S_inv :
    IsCartanInvolution ((coordinateHopfAlgebra 2 ℝ).innerConjugationIso
      ((SpecialLinear.conjugationMap 2 ℝ).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ)
        ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm
          ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹))) := by
  have hψ := SpecialLinear.isCartanInvolution_innerConjugationIso_S_inv
  have hcomm := (SpecialLinear.conjugationMap 2 ℝ).innerConjugationIso_hom_comp
    ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm
      ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹)
  have := ConcreteCategory.mono_of_injective _ (SpecialLinear.injective_conjugationMap 2 ℝ)
  refine hψ.of_forall_exists_comp_eq (SpecialLinear.conjugationMap 2 ℝ) hcomm ?_ fun p hp ↦ ?_
  · rw [← cancel_mono (SpecialLinear.conjugationMap 2 ℝ), Category.assoc, hcomm,
      reassoc_of% hcomm, hψ.hom_comp_self, Category.comp_id, Category.id_comp]
  · obtain ⟨q, hq⟩ :=
      SpecialLinear.mapPointsFunctor_conjugationMap_app_surjective (R := ℝ) 2 ℂ (toConv p)
    obtain rfl := toConv_injective
      ((CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ _ q).symm.trans hq)
    exact ⟨q.ofConv, (SpecialLinear.mem_twistedRealPoints_innerConjugationIso_S_inv_iff _).2
      (mem_specialUnitaryGroup_of_comp_mem_twistedRealPoints (toConv q.ofConv) hp), rfl⟩

end TauCeti.ProjectiveGeneralLinear

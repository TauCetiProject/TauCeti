/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Basic
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.StandardHom
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation

/-!
# The standard cocharacter of `PGL₂` does not lift to `SL₂`

Let `h` be the composite of the standard homomorphism `S → GL₂` over `ℝ` with `GL₂ → PGL₂`. Its
cocharacter `μ(z) = h(z, 1)` over `ℂ` is conjugate to the class of `diag(z, 1)`. It does not lift to
a cocharacter of `SL₂`. Indeed `-1` has order two, so its image in `SL₂(ℂ)` under a lift would have
square `1`. Such an image is `1` or `-1`, and becomes trivial in `PGL₂(ℂ)`. But the class of
`diag(-1, 1)` is not trivial.

## Main declarations

* `TauCeti.DeligneTorus.ofHom_comp_ne_ofHom_cocharacter_conjugationMap_comp_standardHom`: the
  standard cocharacter of `PGL₂` over `ℂ` and its conjugates do not lift to `SL₂`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §4.
-/

public section

open CategoryTheory
open scoped MatrixGroups

namespace TauCeti.DeligneTorus

open TauCeti.CommHopfAlgCat (baseChange baseChangeMap)

/-- The image of the complex point `(-1, 1)` under the standard homomorphism is conjugate to
`diag(-1, 1)`, so it is not central. -/
private theorem standardMatrix_mu_neg_one_notMem_center :
    standardMatrix ℂ (mu ℂ (-1)) ∉ Subgroup.center (GL (Fin 2) ℂ) := by
  intro h
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h
  have hM := mul_standardMatrix (mu ℂ (-1))
  rw [← hc, complexSplitting_mu] at hM
  have h₀ := congrFun (congrFun hM 0) 1
  have h₁ := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply] at h₀ h₁
  norm_num [h₁] at h₀

/-- A cocharacter of `SL₂` over `ℂ`, composed with `SL₂ → PGL₂`, is trivial at `-1`. -/
private theorem pointsHom_baseChangeMap_conjugationMap_comp_neg_one
    (ν : baseChange (K := ℂ) (SpecialLinear.coordinateHopfAlgebra ℝ 2) ⟶
      _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)) :
    Cocharacter.pointsHom ℂ
      (baseChangeMap (K := ℂ) (SpecialLinear.conjugationMap 2 ℝ) ≫ ν).hom (-1) = 1 := by
  apply (AlgHom.baseChangePointsMulEquiv (k := ℝ)).symm.injective
  rw [Cocharacter.pointsHom_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, CommHopfAlgCat.hom_baseChangeMap,
    BialgHom.baseChangePointsMulEquiv_symm_mapDomain, map_one, ← Cocharacter.pointsHom_apply]
  apply SpecialLinear.mapDomain_conjugationMap_two_eq_one_of_mul_self_eq_one two_ne_zero
  rw [← map_mul, ← map_mul, neg_mul_neg, one_mul, map_one, map_one]

/-- **The standard cocharacter of `PGL₂` does not lift to `SL₂`**, nor does any of its conjugates
under `PGL₂(ℂ)`. The standard cocharacter is the cocharacter `μ(z) = h(z, 1)` of the composite `h`
of the standard homomorphism `S → GL₂` with `GL₂ → PGL₂`. It is conjugate to the class of
`diag(z, 1)`, which is not trivial at `z = -1`, whereas a cocharacter which lifts to `SL₂` is. -/
theorem ofHom_comp_ne_ofHom_cocharacter_conjugationMap_comp_standardHom
    (ν : baseChange (K := ℂ) (SpecialLinear.coordinateHopfAlgebra ℝ 2) ⟶
      _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)) :
    CocharacterClass.ofHom (baseChangeMap (K := ℂ) (SpecialLinear.conjugationMap 2 ℝ) ≫ ν) ≠
      CocharacterClass.ofHom
        (cocharacter (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ standardHom)) := by
  intro heq
  obtain ⟨g, hg⟩ := CocharacterClass.ofHom_eq_ofHom_iff.mp heq
  have hμ : BialgHom.mapDomain (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ standardHom).hom
      (mu ℂ (-1)) = 1 := by
    rw [← baseChangePointsMulEquiv_symm_pointsHom_cocharacter,
      map_eq_one_iff _ (MulEquiv.injective _), ← hg, Cocharacter.pointsHom_apply,
      CommHopfAlgCat.Hom.mapDomain_smul_apply _ g (CommAlgCat.of ℂ ℂ), conj_eq_one_iff,
      ← Cocharacter.pointsHom_apply, pointsHom_baseChangeMap_conjugationMap_comp_neg_one]
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← ProjectiveGeneralLinear.pointOfMatrix_pointsMulEquiv, ← standardMatrix_apply,
    ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff] at hμ
  exact standardMatrix_mu_neg_one_notMem_center hμ

end TauCeti.DeligneTorus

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
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SpecialLinear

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
  -- Over `ℂ` the lift becomes a cocharacter of `SL₂`, so its image in `PGL₂` is trivial at `-1`.
  have hν : Cocharacter.pointsHom ℂ
      (baseChangeMap (K := ℂ) (SpecialLinear.conjugationMap 2 ℝ) ≫ ν).hom (-1) = 1 := by
    have h := SpecialLinear.baseChangeMap_conjugationMap_comp 2 ℝ ℂ
    rw [← Iso.eq_comp_inv] at h
    rw [h, Category.assoc, Category.assoc, Cocharacter.pointsHom_apply,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      ← Cocharacter.pointsHom_apply, SpecialLinear.pointsHom_conjugationMap_two_comp_neg_one,
      map_one]
  have hμ : BialgHom.mapDomain (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ standardHom).hom
      (mu ℂ (-1)) = 1 := by
    rw [← baseChangePointsMulEquiv_symm_pointsHom_cocharacter,
      map_eq_one_iff _ (MulEquiv.injective _), ← hg, Cocharacter.pointsHom_apply,
      CommHopfAlgCat.Hom.mapDomain_smul_apply _ g (CommAlgCat.of ℂ ℂ), conj_eq_one_iff,
      ← Cocharacter.pointsHom_apply, hν]
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← ProjectiveGeneralLinear.pointOfMatrix_pointsMulEquiv, ← standardMatrix_apply,
    ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff, standardMatrix_mem_center_iff,
    complexSplitting_mu] at hμ
  exact neg_ne_self.mpr one_ne_zero (congrArg Units.val hμ)

end TauCeti.DeligneTorus

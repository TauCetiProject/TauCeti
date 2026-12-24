/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Logarithm
public import TauCeti.Algebra.AlgebraicGroup.QuasiUnipotentPoint.Monodromy
public import TauCeti.RingTheory.Nilpotent.QuasiUnipotent
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Module.Rat
import TauCeti.LinearAlgebra.Matrix.Charpoly.ConjugatePow

/-!
# Quasi-unipotent points of linear groups

Over a base ring `R` that is a `ℚ`-algebra, a point of `GLₙ` is quasi-unipotent exactly when its
matrix is quasi-unipotent, and its monodromy operator and part of finite order are those of the
matrix. A point of a closed subgroup of `GLₙ` is quasi-unipotent exactly when its matrix is.

This gives a criterion for quasi-unipotence. Let `θ` be an endomorphism of an affine group `G`, and
let `u` and `F` be points of `G` with `F * θ u = u ^ q * F` and `q ≠ 1`. If `θ^[k] u = u` for some
`k ≠ 0`, then `u` is quasi-unipotent. This holds for the closed subgroups of `GLₙ` over every
commutative `ℚ`-algebra, reduced or not, and hence for the points of an affine group of finite type
over a field `k` in every commutative `k`-algebra that is a `ℚ`-algebra.

For a Langlands parameter that is trivial on wild inertia, `u` is the value of the cocycle at a
generator of tame inertia, `F` is its value at a Frobenius element that raises the generator to
the power `q`, and `θ` is the action of Frobenius on the dual group, which has finite order. So the
image of tame inertia is quasi-unipotent.

## Main declarations

* `TauCeti.GeneralLinear.isQuasiUnipotentPoint_iff`: points of `GLₙ` and matrices.
* `TauCeti.GeneralLinear.tangentMatrix_monodromy` and
  `TauCeti.GeneralLinear.pointsMulEquiv_finOrderPart`: the two parts of a point of `GLₙ`.
* `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_iff_of_surjective`: points of a closed subgroup.
* `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_of_mul_mapDomain_eq_pow_mul`: the criterion for a
  closed subgroup of `GLₙ`.
* `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_of_finiteType`: the criterion for an affine group of
  finite type over a field.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem VIII.1.3 and Proposition VIII.2.5.
-/

public section

open TensorProduct WithConv TauCeti.HopfAlgebra

universe u v w

namespace TauCeti.GeneralLinear

variable {R : Type u} [CommRing R] [Algebra ℚ R] (n : ℕ)
  (p : WithConv (coordinateHopfAlgebra R n →ₐ[R] R))

/-- **A point of `GLₙ` is quasi-unipotent exactly when its matrix is.** -/
theorem isQuasiUnipotentPoint_iff :
    IsQuasiUnipotentPoint p ↔ (pointsMulEquiv n p).IsQuasiUnipotent := by
  let _ : Algebra ℚ (coordinateHopfAlgebra R n) := Algebra.compHom _ (algebraMap ℚ R)
  simp only [HopfAlgebra.isQuasiUnipotentPoint_iff, Units.isQuasiUnipotent_iff,
    exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_iff, ← map_pow]

variable [Algebra ℚ (coordinateHopfAlgebra R n)]

/-- **The monodromy operator of a point of `GLₙ` is that of its matrix.** -/
theorem tangentMatrix_monodromy :
    tangentMatrix n (monodromy p) = Units.monodromy (pointsMulEquiv n p) := by
  by_cases hp : IsQuasiUnipotentPoint p
  · obtain ⟨m, hm, h⟩ := HopfAlgebra.isQuasiUnipotentPoint_iff.mp hp
    have h' := (exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_iff n _).mp h
    have hlog := tangentMatrix_logPoint n _ h
    rw [map_pow] at h' hlog
    rw [← nsmul_monodromy h, ← Units.nsmul_monodromy h', ← tangentLinearEquivMatrix_apply,
      map_nsmul, tangentLinearEquivMatrix_apply] at hlog
    rw [← inv_natCast_smul_nsmul hm (tangentMatrix n _), hlog, inv_natCast_smul_nsmul hm]
  · rw [monodromy_of_not_isQuasiUnipotentPoint hp, Units.monodromy_of_not_isQuasiUnipotent
      (mt (isQuasiUnipotentPoint_iff n p).mpr hp), ← tangentLinearEquivMatrix_apply, map_zero]

/-- **The part of finite order of a point of `GLₙ` is that of its matrix.** -/
theorem pointsMulEquiv_finOrderPart :
    pointsMulEquiv n (finOrderPart p) = Units.finOrderPart (pointsMulEquiv n p) := by
  have hN := exists_iterate_leftInvariantDerivation_monodromy_eq_zero p
  have h := congrArg (pointsMulEquiv n) (finOrderPart_mul_toConv_expPoint_monodromy p hN)
  rw [map_mul, pointsMulEquiv_expPoint n _ hN (isNilpotent_tangentMatrix n _ hN),
    ← eq_mul_inv_iff_mul_eq] at h
  rw [h, Units.finOrderPart_def]
  simp only [tangentMatrix_monodromy]

end TauCeti.GeneralLinear

namespace TauCeti.HopfAlgebra

open GeneralLinear

section ClosedSubgroup

variable {R : Type u} [CommRing R] [Algebra ℚ R] {H : Type v} [CommRing H]
  [_root_.HopfAlgebra R H] {n : ℕ} {f : coordinateHopfAlgebra R n →ₐc[R] H}

/-- **A point of a closed subgroup of `GLₙ` is quasi-unipotent exactly when its matrix is.** The
closed subgroup is given by a surjective homomorphism `f` from the coordinate ring of `GLₙ`. -/
theorem isQuasiUnipotentPoint_iff_of_surjective (hf : Function.Surjective f)
    (g : WithConv (H →ₐ[R] R)) :
    IsQuasiUnipotentPoint g ↔ (pointsMulEquiv n (BialgHom.mapDomain f g)).IsQuasiUnipotent := by
  rw [← isQuasiUnipotentPoint_mapDomain_iff hf, GeneralLinear.isQuasiUnipotentPoint_iff]

/-- A point of a closed subgroup of `GLₙ` that is conjugate to its `q`-th power, with `q ≠ 1`, is
quasi-unipotent. -/
private theorem isQuasiUnipotentPoint_of_semiconjBy_pow (hf : Function.Surjective f)
    {u F : WithConv (H →ₐ[R] R)} {q : ℕ} (hq : q ≠ 1) (h : SemiconjBy F u (u ^ q)) :
    IsQuasiUnipotentPoint u := by
  rcases Nat.eq_zero_or_pos q with rfl | hq₀
  · rw [pow_zero, SemiconjBy, one_mul, mul_eq_left] at h
    simp [h]
  let π : WithConv (H →ₐ[R] R) →* Matrix.GeneralLinearGroup (Fin n) R :=
    (pointsMulEquiv n).toMonoidHom.comp (BialgHom.mapDomain f)
  have hmat : ((π F : Matrix (Fin n) (Fin n) R)) * π u = π u ^ q * π F := by
    exact_mod_cast (h.map π).eq.trans (by rw [map_pow])
  have hm : q ^ (Fintype.card (Fin n)).factorial - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (Nat.factorial_ne_zero _) (by omega))
  refine (isQuasiUnipotentPoint_iff_of_surjective hf u).mpr
    (Units.isQuasiUnipotent_iff.mpr ⟨_, hm, ?_⟩)
  rw [Units.val_pow_eq_pow_val]
  exact Matrix.isNilpotent_pow_sub_one_of_mul_eq_pow_mul (π F).isUnit (π u).isUnit hmat

/-- **The tame relation forces quasi-unipotence in a closed subgroup of `GLₙ`.** Let `θ` be an
endomorphism of the group and `F * θ u = u ^ q * F` with `q ≠ 1`. If an iterate of `θ` fixes `u`,
for instance if `θ` has finite order, then `u` is quasi-unipotent. The base ring is an arbitrary
commutative `ℚ`-algebra. -/
theorem isQuasiUnipotentPoint_of_mul_mapDomain_eq_pow_mul (hf : Function.Surjective f)
    {θ : H →ₐc[R] H} {u F : WithConv (H →ₐ[R] R)} {q k : ℕ} (hq : q ≠ 1) (hk : k ≠ 0)
    (hθ : (BialgHom.mapDomain θ)^[k] u = u) (h : F * BialgHom.mapDomain θ u = u ^ q * F) :
    IsQuasiUnipotentPoint u := by
  obtain ⟨F', hF'⟩ := SemiconjBy.exists_iterate_pow_pow (θ := BialgHom.mapDomain θ) h k
  rw [hθ] at hF'
  exact isQuasiUnipotentPoint_of_semiconjBy_pow hf (by simpa [hk] using hq) hF'

end ClosedSubgroup

section FiniteType

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : Type w} [CommRing A] [Algebra k A] [Algebra ℚ A]

/-- **The tame relation forces quasi-unipotence in an affine group of finite type.** Let `G` be an
affine group of finite type over a field `k` with coordinate ring `H`, and let `A` be a commutative
`k`-algebra that is a `ℚ`-algebra, reduced or not. Let `θ` be an endomorphism of `G` over `A` and
let `u` and `F` be points of `G` over `A` with `F * θ u = u ^ q * F` and `q ≠ 1`. If an iterate of
`θ` fixes `u`, then `u` is quasi-unipotent. -/
theorem isQuasiUnipotentPoint_of_finiteType {θ : A ⊗[k] H →ₐc[A] A ⊗[k] H}
    {u F : WithConv (A ⊗[k] H →ₐ[A] A)} {q m : ℕ} (hq : q ≠ 1) (hm : m ≠ 0)
    (hθ : (BialgHom.mapDomain θ)^[m] u = u) (h : F * BialgHom.mapDomain θ u = u ^ q * F) :
    IsQuasiUnipotentPoint u := by
  obtain ⟨M, n, b, hb⟩ := Comodule.exists_coordinateBialgHom_surjective (k := k) (H := H)
  let e := coordinateHopfAlgebraBaseChangeBialgEquiv k A n
  let f : A ⊗[k] coordinateHopfAlgebra k n →ₐc[A] A ⊗[k] H :=
    _root_.Bialgebra.TensorProduct.map (BialgHom.id A A) (Comodule.coordinateBialgHom b)
  have hf : Function.Surjective f :=
    Algebra.TensorProduct.map_surjective (AlgHom.id k A) (Comodule.coordinateBialgHom b).toAlgHom
      Function.surjective_id hb
  exact isQuasiUnipotentPoint_of_mul_mapDomain_eq_pow_mul (f := f.comp e.symm.toBialgHom)
    (hf.comp e.symm.surjective) hq hm hθ h

end FiniteType

end TauCeti.HopfAlgebra

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation

/-!
# Quasi-unipotent points of an affine group

Let `H` be a commutative Hopf algebra over a commutative ring `R`, the coordinate ring of an affine
group `G`. A point `g : H →ₐ[R] R` of `G` is *locally unipotent* when every function on `G` is
killed by a power of `ρ_g - 1`, where `ρ_g` is right translation by `g`. We call `g`
*quasi-unipotent* when some power `g ^ m` with `m ≠ 0` is locally unipotent.

The definition uses the group alone and no faithful representation. For a closed subgroup of `GLₙ`
over a `ℚ`-algebra it says that the matrix of `g` has a unipotent power
(`TauCeti.HopfAlgebra.isQuasiUnipotentPoint_iff_of_surjective`).

## Main declarations

* `TauCeti.HopfAlgebra.IsQuasiUnipotentPoint`: a nonzero power is locally unipotent.
* `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_pow_iff`,
  `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_inv_iff` and
  `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_conj_iff`: powers, inverses and conjugates.
* `TauCeti.HopfAlgebra.IsQuasiUnipotentPoint.mapDomain`: homomorphisms of affine groups preserve
  quasi-unipotent points.
* `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_mapDomain_iff`: a point of a closed subgroup is
  quasi-unipotent exactly when it is so in the ambient group.
* `TauCeti.HopfAlgebra.IsQuasiUnipotentPoint.pointsBaseChange`: base change preserves
  quasi-unipotent points.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.5.
-/

public section

open TensorProduct WithConv

namespace TauCeti.HopfAlgebra

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K] [_root_.HopfAlgebra R H]
  [_root_.HopfAlgebra R K]

/-- A point `g` of an affine group is **quasi-unipotent** if a nonzero power `g ^ m` is locally
unipotent: every function is killed by a power of `ρ - 1`, for `ρ` the right translation by
`g ^ m`. -/
def IsQuasiUnipotentPoint (g : WithConv (H →ₐ[R] R)) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧
    ∀ x : H, ∃ n : ℕ, (((rightTranslationAlgHom (g ^ m)).toLinearMap - 1) ^ n) x = 0

variable {g : WithConv (H →ₐ[R] R)}

/-- The characterization of the quasi-unipotent points. -/
theorem isQuasiUnipotentPoint_iff :
    IsQuasiUnipotentPoint g ↔ ∃ m : ℕ, m ≠ 0 ∧
      ∀ x : H, ∃ n : ℕ, (((rightTranslationAlgHom (g ^ m)).toLinearMap - 1) ^ n) x = 0 := by
  rw [IsQuasiUnipotentPoint]

/-- A locally unipotent point is quasi-unipotent. -/
theorem isQuasiUnipotentPoint_of_exists_pow_sub_one_apply_eq_zero
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0) :
    IsQuasiUnipotentPoint g :=
  ⟨1, one_ne_zero, by rwa [pow_one]⟩

/-- A point of finite order is quasi-unipotent. -/
theorem _root_.IsOfFinOrder.isQuasiUnipotentPoint (hg : IsOfFinOrder g) :
    IsQuasiUnipotentPoint g :=
  ⟨orderOf g, hg.orderOf_pos.ne', fun _ ↦ ⟨1, by simp [pow_orderOf_eq_one]⟩⟩

/-- The identity point is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotentPoint_one : IsQuasiUnipotentPoint (1 : WithConv (H →ₐ[R] R)) :=
  IsOfFinOrder.one.isQuasiUnipotentPoint

/-- A nonzero power of a point is quasi-unipotent if and only if the point is. -/
@[simp]
theorem isQuasiUnipotentPoint_pow_iff {q : ℕ} (hq : q ≠ 0) :
    IsQuasiUnipotentPoint (g ^ q) ↔ IsQuasiUnipotentPoint g := by
  refine ⟨fun ⟨m, hm, h⟩ ↦ ⟨q * m, mul_ne_zero hq hm, by rwa [pow_mul]⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, hm, ?_⟩⟩
  rw [pow_right_comm g q m]
  exact exists_pow_rightTranslationAlgHom_pow_sub_one_apply_eq_zero h q

/-- **Homomorphisms preserve quasi-unipotent points.** -/
theorem IsQuasiUnipotentPoint.mapDomain {g : WithConv (K →ₐ[R] R)} (hg : IsQuasiUnipotentPoint g)
    (f : H →ₐc[R] K) : IsQuasiUnipotentPoint (BialgHom.mapDomain f g) := by
  obtain ⟨m, hm, h⟩ := hg
  refine ⟨m, hm, ?_⟩
  rw [← map_pow]
  exact f.exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero _ h

/-- **A point of a closed subgroup is quasi-unipotent exactly when it is quasi-unipotent in the
ambient group.** The closed subgroup is given by a surjective homomorphism `f` of coordinate
rings. -/
theorem isQuasiUnipotentPoint_mapDomain_iff {g : WithConv (K →ₐ[R] R)} {f : H →ₐc[R] K}
    (hf : Function.Surjective f) :
    IsQuasiUnipotentPoint (BialgHom.mapDomain f g) ↔ IsQuasiUnipotentPoint g := by
  refine ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, ?_⟩, fun h ↦ h.mapDomain f⟩
  rw [← map_pow] at h
  exact f.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_surjective _ hf h

/-- The inverse of a point is quasi-unipotent if and only if the point is. -/
@[simp]
theorem isQuasiUnipotentPoint_inv_iff : IsQuasiUnipotentPoint g⁻¹ ↔ IsQuasiUnipotentPoint g := by
  have key {g : WithConv (H →ₐ[R] R)} (h : IsQuasiUnipotentPoint g) :
      IsQuasiUnipotentPoint g⁻¹ := by
    obtain ⟨m, hm, h⟩ := h
    refine ⟨m, hm, ?_⟩
    rw [inv_pow]
    exact exists_pow_rightTranslationAlgHom_inv_sub_one_apply_eq_zero h
  exact ⟨fun h ↦ by simpa using key h, key⟩

/-- A nonzero integer power of a point is quasi-unipotent if and only if the point is. -/
@[simp]
theorem isQuasiUnipotentPoint_zpow_iff {n : ℤ} (hn : n ≠ 0) :
    IsQuasiUnipotentPoint (g ^ n) ↔ IsQuasiUnipotentPoint g := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using isQuasiUnipotentPoint_pow_iff (g := g) (by simpa using hn)
  · simpa using isQuasiUnipotentPoint_pow_iff (g := g) (by simpa using hn)

/-- A conjugate of a point is quasi-unipotent if and only if the point is. -/
@[simp]
theorem isQuasiUnipotentPoint_conj_iff (h : WithConv (H →ₐ[R] R)) :
    IsQuasiUnipotentPoint (h * g * h⁻¹) ↔ IsQuasiUnipotentPoint g := by
  rw [← mapDomain_pointConjugationBialgEquiv_self]
  exact isQuasiUnipotentPoint_mapDomain_iff (pointConjugationBialgEquiv_surjective h)

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

/-- **Base change preserves quasi-unipotent points.** -/
theorem IsQuasiUnipotentPoint.pointsBaseChange (hg : IsQuasiUnipotentPoint g) :
    IsQuasiUnipotentPoint (AlgHom.pointsBaseChange S g) := by
  obtain ⟨m, hm, h⟩ := hg
  refine ⟨m, hm, ?_⟩
  rw [← map_pow]
  exact (g ^ m).exists_pow_rightTranslationAlgHom_pointsBaseChange_sub_one_apply_eq_zero h

/-- If the coordinate ring embeds in its base change, for instance along an extension of fields,
then a point is quasi-unipotent exactly when its base change is. -/
theorem isQuasiUnipotentPoint_pointsBaseChange_iff
    (hinj : Function.Injective (TensorProduct.mk R S H 1)) :
    IsQuasiUnipotentPoint (AlgHom.pointsBaseChange S g) ↔ IsQuasiUnipotentPoint g := by
  simp only [isQuasiUnipotentPoint_iff, ← map_pow,
    WithConv.exists_pow_rightTranslationAlgHom_pointsBaseChange_sub_one_apply_eq_zero_iff _ hinj]

end BaseChange

end TauCeti.HopfAlgebra

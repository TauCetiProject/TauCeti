/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.NumberTheory.Quaternion.Fuchsian.Arithmetic
public import TauCeti.NumberTheory.Quaternion.Fuchsian.Density
import TauCeti.Algebra.Quaternion.AlgEquiv
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Density of the commensurator of an arithmetic Fuchsian group

The positive units of a quaternion algebra have dense projective image at a real splitting.
Conjugation by such a unit carries the projective norm-one group of an order to that of the
conjugate order. Over a base ring with finite quotients the two groups are commensurable by
`RealSplitting.normOneImage_commensurable`.

Thus the commensurator contains a dense subgroup. This gives the arithmetic direction of
Margulis' commensurator criterion for Fuchsian groups, without requiring a covolume hypothesis.

## References

* G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Chapter IX.
* J. Voight, *Quaternion Algebras*, §§38.2–38.3.
-/

public section

open Matrix ConjAct Subgroup.Commensurable
open scoped MatrixGroups Pointwise Quaternion

namespace TauCeti.RealSplitting

variable {k : Type*} [Field k] {a b : k} (S : RealSplitting k a b)

variable {R : Type*} [CommRing R] [Algebra R k] [IsFractionRing R k] [IsIntegrallyClosed R]
  [alg : Algebra R ℍ[k,a,b]] [@IsScalarTower R k ℍ[k,a,b] _ _ alg.toSMul]
  {Λ : Subalgebra R ℍ[k,a,b]}

/-- Conjugating the projective norm-one group by a positive unit gives the projective
norm-one group of the conjugate order. -/
theorem conj_smul_normOneImage (hΛ : IntegralOrder.IsOrder k Λ) (g : S.posUnits) :
    MulAut.conj (S.toPSL g) • S.normOneImage hΛ =
      S.normOneImage ((IntegralOrder.isOrder_map_iff
        (MulSemiringAction.toAlgAut (ConjAct ℍ[k,a,b]ˣ) k ℍ[k,a,b]
          (toConjAct (g : ℍ[k,a,b]ˣ)))).mpr hΛ) := by
  let e := MulSemiringAction.toAlgAut (ConjAct ℍ[k,a,b]ˣ) k ℍ[k,a,b]
    (toConjAct (g : ℍ[k,a,b]ˣ))
  have hunit (x : ℍ[k,a,b]) : e x ∈ unitary ℍ[k,a,b] ↔ x ∈ unitary ℍ[k,a,b] := by
    have h2 : (2 : k) ≠ 0 := (map_ne_zero S.place).mp (by rw [map_ofNat]; exact two_ne_zero)
    simp only [QuaternionAlgebra.mem_unitary_iff_normForm_eq_one,
      QuaternionAlgebra.normForm_eq_of_algEquiv (IsRegular.of_ne_zero h2)]
  have hconj (x y : unitary ℍ[k,a,b]) (hy : e x = y) :
      MulAut.conj (S.toPSL g) • S.toPSL (S.unitaryToPosUnits x) =
        S.toPSL (S.unitaryToPosUnits y) := by
    rw [MulAut.smul_def, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
    apply congrArg S.toPSL
    apply Subtype.ext
    apply Units.ext
    simpa [e, ConjAct.units_smul_def] using hy
  ext γ
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  simp only [mem_normOneImage, ← toPSL_unitaryToPosUnits]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨e x, (hunit x).mpr x.property⟩, Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩,
      (hconj x _ rfl).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.mp hy
    have hu := (hunit x).mp (hxy.symm ▸ y.property)
    exact ⟨_, ⟨⟨x, hu⟩, hx, rfl⟩, hconj _ y hxy⟩

/-- The positive units commensurate the projective norm-one group of every order over
a base ring with finite quotients. -/
theorem range_toPSL_le_commensurator_normOneImage [Ring.HasFiniteQuotients R]
    (hΛ : IntegralOrder.IsOrder k Λ) :
    S.toPSL.range ≤ commensurator (S.normOneImage hΛ) := by
  rintro _ ⟨g, rfl⟩
  rw [commensurator_mem_iff, S.conj_smul_normOneImage]
  exact S.normOneImage_commensurable _ hΛ

/-- The commensurator of the projective norm-one group of an order over a base ring with
finite quotients is dense in `PSL(2, ℝ)`. -/
theorem dense_commensurator_normOneImage [Ring.HasFiniteQuotients R]
    (hΛ : IntegralOrder.IsOrder k Λ) :
    Dense (commensurator (S.normOneImage hΛ) : Set PSL(2, ℝ)) :=
  S.denseRange_toPSL.mono (S.range_toPSL_le_commensurator_normOneImage hΛ)

end TauCeti.RealSplitting

/-- **Arithmetic Fuchsian groups have dense commensurator** in `PSL(2, ℝ)`. -/
theorem Subgroup.IsArithmeticFuchsian.dense_commensurator {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : Γ.IsArithmeticFuchsian) : Dense (commensurator Γ : Set PSL(2, ℝ)) := by
  obtain ⟨k, _, _, _, a, b, S, alg, ht, Λ, hΛ, g, h⟩ := Subgroup.isArithmeticFuchsian_iff.mp hΓ
  have hd := S.dense_commensurator_normOneImage hΛ
  rw [← h.eq, Subgroup.conjAct_smul_eq_map] at hd
  rw [← comap_commensurator_map (f := (MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective Γ, Subgroup.coe_comap, MulEquiv.coe_toMonoidHom,
    ← funext (toConjAct_smul_eq_mulAut_conj g)]
  exact hd.preimage (isOpenMap_smul (toConjAct g))

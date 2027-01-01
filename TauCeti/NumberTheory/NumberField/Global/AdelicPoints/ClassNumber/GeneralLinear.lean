/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.DoubleCosetGL

/-!
# The class number of `GLₙ`

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a number
field. This file reads the double cosets of `GLₙ(K)` in `GLₙ(𝔸_{K,f})` in terms of the points of the
group scheme `GLₙ` over `K`.

* If the class group of `R` is finite and the local integer rings are compact, then the class set
  `GLₙ(K)\GLₙ(𝔸_{K,f})/U` is finite for every open subgroup `U`.
* For `U = GLₙ(Ô)` and `n ≥ 1`, the determinant identifies the class set with the ideal class
  group of `R`.

Both follow from strong approximation for `SLₙ`, through the statements for invertible matrices in
`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.DoubleCosetGL`.

## Main declarations

* `TauCeti.AdelicPoints.finite_classSet_generalLinear`: finiteness of the class set of `GLₙ`.
* `TauCeti.AdelicPoints.integralLevel`: the level `GLₙ(Ô)`, which is open
  (`TauCeti.AdelicPoints.isOpen_integralLevel`).
* `TauCeti.AdelicPoints.classSetGeneralLinearEquiv`: the class set of `GLₙ` at the level `GLₙ(Ô)` is
  the class group of `R`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§2.1–2.2 and Theorem 5.1.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix

namespace TauCeti.AdelicPoints

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ}

/-- **Finiteness of the class number of `GLₙ`.** If the class group of `R` is finite and every local
integer ring is compact, for instance if `R` is the ring of integers of a number field `K`, then
`GLₙ(K)\GLₙ(𝔸_{K,f})/U` is finite for every open subgroup `U` of the group of finite adelic points
of `GLₙ`. -/
theorem finite_classSet_generalLinear [Finite (ClassGroup R)]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    {U : Subgroup (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)))) :
    Finite (ClassSet U) := by
  let e : FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n) →*
      GL (Fin n) (FiniteAdeleRing R K) :=
    GeneralLinear.pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n
  have hU' : IsOpen (U.map e : Set (GL (Fin n) (FiniteAdeleRing R K))) := by
    have he : (e : _ → _) = GeneralLinear.pointsContinuousMulEquiv n :=
      funext fun x ↦ (GeneralLinear.pointsContinuousMulEquiv_apply n x).symm
    rw [Subgroup.coe_map, he]
    exact (GeneralLinear.pointsContinuousMulEquiv n).toHomeomorph.isOpenMap _ hU
  have := finite_doubleCosetQuotient_range_map hU'
  exact .of_equiv _ (DoubleCoset.quotientCongr _ U (GeneralLinear.pointsMulEquiv n)
    (map_pointsMulEquiv_range_finiteDiagonal R K n) rfl).symm

variable (R K n)

/-- The level `GLₙ(Ô)`: the finite adelic points of `GLₙ` whose matrix is invertible over the
everywhere-integral finite adeles. -/
noncomputable abbrev integralLevel :
    Subgroup (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :=
  (integralGL K (Fin n) (R := R)).range.comap
    (GeneralLinear.pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n :
      FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n) →* _)

/-- The level `GLₙ(Ô)` is open. -/
theorem isOpen_integralLevel :
    IsOpen (integralLevel R K n :
      Set (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))) := by
  have h := (isOpenEmbedding_integralGL (R := R) K (Fin n)).isOpen_range.preimage
    (GeneralLinear.pointsContinuousMulEquiv (k := K) (R := FiniteAdeleRing R K) n).continuous
  convert h using 1
  ext x
  simp

/-- **The class set of `GLₙ` at the level `GLₙ(Ô)` is the ideal class group**, for `n ≥ 1`: the
class of a finite adelic point is sent to the ideal class of the determinant of its matrix. -/
noncomputable def classSetGeneralLinearEquiv [NeZero n] :
    ClassSet (integralLevel R K n) ≃ ClassGroup R :=
  (DoubleCoset.quotientCongr _ _ (GeneralLinear.pointsMulEquiv n)
    (map_pointsMulEquiv_range_finiteDiagonal R K n)
    (Subgroup.map_comap_eq_self_of_surjective (GeneralLinear.pointsMulEquiv n).surjective _)).trans
      (doubleCosetEquivClassGroup R K (Fin n))

variable {R K n}

/-- The bijection `classSetGeneralLinearEquiv` sends the class of a finite adelic point to the ideal
class of the determinant of its matrix. Unlike `doubleCosetEquivClassGroup_mk` this is a `simp`
lemma: `simp` leaves the two subgroups in the type of the class set as they are. -/
@[simp]
theorem classSetGeneralLinearEquiv_mk [NeZero n]
    (g : FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :
    classSetGeneralLinearEquiv R K n (DoubleCoset.mk _ _ g) =
      toClassGroup R K (Matrix.GeneralLinearGroup.det (GeneralLinear.pointsMulEquiv n g)) := by
  rw [classSetGeneralLinearEquiv, Equiv.trans_apply, DoubleCoset.quotientCongr_apply_mk,
    doubleCosetEquivClassGroup_mk]

end TauCeti.AdelicPoints

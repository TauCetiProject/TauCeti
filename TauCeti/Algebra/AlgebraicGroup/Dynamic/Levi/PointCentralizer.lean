/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# The centralizer of a value of a cocharacter

Let `l` be a cocharacter of an affine group `G` over a commutative ring `R`, and let `u` be a unit
of `R`. This file computes the scheme-theoretic centralizer of the single point `l(u) ∈ G(R)`, under
the assumption that every power `uⁿ` is either `1` or such that `1 - uⁿ` is a unit. Over a field
there is no assumption.

The powers of `u` give a homomorphism `ℤ → Rˣ`, and so a homomorphism from the diagonalizable group
`D(Rˣ)` to `𝔾ₘ`. The centralizer of `l(u)` is the centralizer of the composite `D(Rˣ) → 𝔾ₘ → G` with
`l`. Hence it is smooth if `G` is. If moreover `uⁿ ≠ 1` for all `n ≠ 0`, then the centralizer of
`l(u)` is the centralizer of `l`, that is, the dynamic Levi subgroup of `l`.

The assumption on `u` cannot be omitted: the closed subgroups have to agree on points with values in
every `R`-algebra, including those in which `1 - uⁿ` becomes `0`.

## Main results

* `TauCeti.Cocharacter.commute_pointsHom_of_commute_pointsHom`: a point that commutes with `l(u)`
  commutes with `l(v)` for certain other units `v`.
* `TauCeti.Cocharacter.pointCentralizer_singleton_pointsHom_eq_centralizerHopfIdeal`: the
  centralizer of `l(u)` is the centralizer of a homomorphism from a diagonalizable group.
* `TauCeti.Cocharacter.pointCentralizer_singleton_pointsHom`: the case of the dynamic Levi subgroup.
* `TauCeti.Cocharacter.smooth_quotient_pointCentralizer_singleton_pointsHom_of_isUnit`: the
  centralizer of `l(u)` in a smooth group is smooth. Over a field this is the instance
  `TauCeti.Cocharacter.smooth_quotient_pointCentralizer_singleton_pointsHom`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open BialgHom WithConv

namespace TauCeti.Cocharacter

/-- Let `u` and `v` be units such that for every `n` either `vⁿ = 1`, or `uⁿ c = c` implies `c = 0`.
Then a point that commutes with the value `l(u)` of a cocharacter also commutes with `l(v)`. -/
theorem commute_pointsHom_of_commute_pointsHom {R H A : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [CommSemiring A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R) {u v : Aˣ}
    (h : ∀ n : ℤ, v ^ n = 1 ∨ ∀ c : A, ((u ^ n : Aˣ) : A) * c = c → c = 0)
    {g : WithConv (H →ₐ[R] A)} (hg : Commute g (pointsHom A l u)) :
    Commute g (pointsHom A l v) := by
  -- The point `P = l(T) g l(T)⁻¹` does not change if `T` is replaced by `u T`.
  have hP : AlgHom.mapValue ((LaurentPolynomial.rescale A u).restrictScalars R) (conjugate A l g) =
      conjugate A l g := by
    have hg' := hg.map (constPoint A)
    rw [conjugate_apply, map_mul, map_mul, map_inv, l.mapValue_rescale_genericPoint,
      mapValue_rescale_constPoint, (l.constPoint_pointsHom_commute_genericPoint u).eq, mul_inv_rev,
      mul_assoc (genericPoint A l), ← hg'.eq]
    group
  -- So the coefficient of `Tⁿ` in `P` vanishes unless `vⁿ = 1`, and `P` has the same value at `v`
  -- and at `1`.
  have hv : AlgHom.mapValue ((laurentEval (R := A) v).restrictScalars R) (conjugate A l g) =
      AlgHom.mapValue ((laurentEval (R := A) 1).restrictScalars R) (conjugate A l g) := by
    ext x
    have hx (n : ℤ) : v ^ n = 1 ∨ ((conjugate A l g).ofConv x).coeff n = 0 :=
      (h n).imp_right fun hn ↦ hn _ <| by
        simpa [LaurentPolynomial.coeff_rescale] using
          congrArg (fun Q ↦ (WithConv.ofConv Q x).coeff n) hP
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, laurentEval_eq_eval₂,
      LaurentPolynomial.eval₂_eq_smeval, LaurentPolynomial.smeval_eq_sum]
    refine Finsupp.sum_congr fun n _ ↦ ?_
    rcases hx n with hn | hn <;> simp [hn, -conjugate_apply]
  rw [l.mapValue_laurentEval_conjugate, l.mapValue_laurentEval_conjugate, map_one, one_mul, inv_one,
    mul_one, mul_inv_eq_iff_eq_mul] at hv
  exact hv.symm

section CommRing

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The homomorphism `D(Rˣ) → 𝔾ₘ → G` of
`pointCentralizer_singleton_pointsHom_eq_centralizerHopfIdeal` sends a point `t` to the value of `l`
at the unit `t(u)`. -/
private theorem mapDomain_zpowersHom_comp (u : Rˣ) {B : Type*} [CommRing B] [Algebra R B]
    (t : WithConv (MonoidAlgebra R Rˣ →ₐ[R] B)) (v : Bˣ) (hv : t.ofConv (.single u 1) = v) :
    mapDomain ((MonoidAlgebra.mapDomainBialgHom R (zpowersHom Rˣ u)).comp
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)) t =
        pointsHom B l v := by
  have h : (t.ofConv.comp (MonoidAlgebra.mapDomainBialgHom R (zpowersHom Rˣ u)).toAlgHom).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.toAlgHom = laurentEval v :=
    laurentEval_unique _ _ <| by
      rw [LaurentPolynomial.T, ← hv]
      simp [-LaurentPolynomial.single_eq_C_mul_T]
  rw [pointsHom_apply, ← h]
  ext x
  simp [mapDomain_apply]

/-- **The centralizer of a value of a cocharacter.** Suppose that `1 - uⁿ` is a unit whenever
`uⁿ ≠ 1`. Then the centralizer of the point `l(u)` is the centralizer of the composite
`D(Rˣ) → 𝔾ₘ → G` of `l` with the homomorphism given by `ℤ → Rˣ`, `n ↦ uⁿ`. -/
theorem pointCentralizer_singleton_pointsHom_eq_centralizerHopfIdeal {u : Rˣ}
    (hu : ∀ n : ℤ, u ^ n ≠ 1 → IsUnit (1 - ((u ^ n : Rˣ) : R))) :
    HopfIdeal.pointCentralizer {pointsHom R l u} =
      centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R (zpowersHom Rˣ u)).comp
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)) := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := .of R H) fun A ↦ ?_
  ext g
  rw [HopfIdeal.mem_quotientPointsSubgroup_pointCentralizer_iff, Set.forall_mem_singleton,
    mapValue_pointsHom, CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    AlgHom.toRingHom_eq_coe]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · refine (centralizerHopfIdeal_le_ker_iff _ g).2 fun B _ _ φ t ↦ ?_
    let v : Bˣ := Units.map (t.ofConv : MonoidAlgebra R Rˣ →* B)
      ((MonoidAlgebra.of R Rˣ).toHomUnits u)
    rw [mapDomain_zpowersHom_comp l u t v (by simp [v])]
    refine commute_pointsHom_of_commute_pointsHom l (u := Units.map (algebraMap R B) u)
      (fun n ↦ (eq_or_ne (u ^ n) 1).imp (fun hn ↦ ?_) fun hn c hc ↦ ?_) ?_
    · rw [← map_zpow, ← map_zpow, hn, map_one, map_one]
    · refine ((hu n hn).map (algebraMap R B)).mul_right_eq_zero.1 ?_
      rw [← map_zpow, Units.coe_map] at hc
      rw [map_sub, map_one, sub_mul, one_mul, sub_eq_zero]
      exact hc.symm
    · have := hg.symm.map (AlgHom.mapValue (H := H) φ)
      rw [mapValue_pointsHom] at this
      convert this using 2
      ext
      simp
  · let t : WithConv (MonoidAlgebra R Rˣ →ₐ[R] A) :=
      toConv (MonoidAlgebra.lift R A Rˣ
        (((algebraMap R A : R →+* A) : R →* A).comp (Units.coeHom R)))
    have := commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker _ hg (.id R A) t
    rw [mapDomain_zpowersHom_comp l u t (Units.map (algebraMap R A) u) (by simp [t])] at this
    simpa using this.symm

/-- Suppose that `1 - uⁿ` is a unit for every `n ≠ 0`. Then the centralizer of the point `l(u)` is
the dynamic Levi subgroup of `l`, as closed subgroups. -/
theorem pointCentralizer_singleton_pointsHom {u : Rˣ}
    (hu : ∀ n : ℤ, n ≠ 0 → IsUnit (1 - ((u ^ n : Rˣ) : R))) :
    HopfIdeal.pointCentralizer {pointsHom R l u} = leviDefiningHopfIdeal l := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Algebra.subsingleton R H
    exact HopfIdeal.ext fun x ↦ by simp [Subsingleton.elim x 0]
  have hinj : Function.Injective (zpowersHom Rˣ u) := by
    refine (injective_iff_map_eq_one _).2 fun n hn ↦ ?_
    rw [zpowersHom_apply] at hn
    by_contra h
    exact not_isUnit_zero (M₀ := R) (by simpa [hn] using hu n.toAdd (toAdd_eq_zero.not.2 h))
  rw [pointCentralizer_singleton_pointsHom_eq_centralizerHopfIdeal l fun n hn ↦
      hu n (by rintro rfl; exact hn (zpow_zero u)),
    centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_injective _ _ hinj,
    leviDefiningHopfIdeal_eq_centralizerHopfIdeal]

/-- **The centralizer of a value of a cocharacter of a smooth group is smooth**, if `1 - uⁿ` is a
unit whenever `uⁿ ≠ 1`. -/
theorem smooth_quotient_pointCentralizer_singleton_pointsHom_of_isUnit [Algebra.Smooth R H] {u : Rˣ}
    (hu : ∀ n : ℤ, u ^ n ≠ 1 → IsUnit (1 - ((u ^ n : Rˣ) : R))) :
    Algebra.Smooth R (H ⧸ (HopfIdeal.pointCentralizer {pointsHom R l u}).toIdeal) := by
  rw [pointCentralizer_singleton_pointsHom_eq_centralizerHopfIdeal l hu]
  exact (smoothCommHopfAlgProperty_iff _).mp <|
    smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal (H := FiniteTypeCommHopfAlgCat.of R H) _

end CommRing

/-- **The centralizer of a value of a cocharacter of a smooth group over a field is smooth.** Here
`l(u)` may have finite order. -/
instance smooth_quotient_pointCentralizer_singleton_pointsHom {K H : Type*} [Field K] [CommRing H]
    [HopfAlgebra K H] [Algebra.Smooth K H] (l : H →ₐc[K] LaurentPolynomial K) (u : Kˣ) :
    Algebra.Smooth K (H ⧸ (HopfIdeal.pointCentralizer {pointsHom K l u}).toIdeal) :=
  smooth_quotient_pointCentralizer_singleton_pointsHom_of_isUnit l fun _ hn ↦
    (sub_ne_zero.2 (Ne.symm (Units.val_eq_one.not.2 hn))).isUnit

end TauCeti.Cocharacter

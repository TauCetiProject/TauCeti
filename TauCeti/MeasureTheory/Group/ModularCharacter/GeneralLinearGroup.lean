/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# The general linear group and its upper-unitriangular subgroup are unimodular

Let `K` be a locally compact Hausdorff field. The modular characters of `GLₙ(K)` and of its subgroup
`N` of upper-unitriangular matrices are trivial. Consequently, if `K` is moreover
second countable, as every local field is, and `GLₙ(K)` carries its Borel measurable structure,
there is a nonzero measure on `N \ GLₙ(K)` that is finite on compact sets and invariant under right
translation by `GLₙ(K)`. It is unique up to scaling by `Subgroup.exists_eq_smul_quotientMeasure`.

The modular character of `GLₙ(K)` is trivial on commutators, hence on matrices of determinant one if
`K` has more than two elements, and on the centre; and `gⁿ` is the product of a scalar matrix and a
matrix of determinant one. The same argument applies to the quotient of `GLₙ(K)` by its centre. That
of `N` is invariant under conjugation by diagonal matrices, which rescales the transvections
generating `N`. The proofs use this for infinite `K`: for a finite field both groups are finite.

## Main results

* `Matrix.GeneralLinearGroup.modularCharacter_eq_one`: `GLₙ(K)` is unimodular.
* `Matrix.GeneralLinearGroup.modularCharacter_quotient_center_eq_one`: so is its quotient by the
  centre.
* `TauCeti.UpperUnitriangularGroup.modularCharacter_eq_one`: so is `N`.
* `TauCeti.UpperUnitriangularGroup.exists_smulInvariantMeasure`: the invariant measure on
  `N \ GLₙ(K)`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §§2.4 and 2.6.
-/

public section

open Matrix MeasureTheory Measure

open scoped NNReal

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
  [T2Space K]

/-- A homomorphism from `GLₙ(K)` to the nonnegative reals that is trivial on the scalar matrices is
trivial: `gⁿ` is the product of a scalar matrix and a matrix of determinant one, and for infinite
`K` the latter is a product of commutators. -/
theorem Matrix.GeneralLinearGroup.eq_one_of_forall_scalar {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] {f : GL ι F →* ℝ≥0} (hf : ∀ a, f (GeneralLinearGroup.scalar ι a) = 1) :
    f = 1 := by
  ext g : 1
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim g 1, map_one, map_one]
  rcases finite_or_infinite F with hF | hF
  · exact (pow_eq_one_iff_of_nonneg zero_le (orderOf_pos g).ne').1
      (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  · classical
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F)
    obtain ⟨ha₀, ha₁⟩ : a ≠ 0 ∧ a ≠ 1 := by simpa using ha
    have hpow : f g ^ Fintype.card ι = 1 := by
      let z : GL ι F := GeneralLinearGroup.scalar ι (GeneralLinearGroup.det g)
      have hmem : g ^ Fintype.card ι * z⁻¹ ∈ commutator (GL ι F) := by
        rw [commutator_eq_ker_det ha₀ ha₁, MonoidHom.mem_ker]
        simp [z]
      have h := Group.Abelianization.commutator_le_ker f.toHomUnits hmem
      simpa [z, hf] using congrArg Units.val (MonoidHom.mem_ker.1 h)
    exact (pow_eq_one_iff_of_nonneg zero_le Fintype.card_ne_zero).1 hpow

/-- **The general linear group over a locally compact field is unimodular.** -/
theorem Matrix.GeneralLinearGroup.modularCharacter_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (modularCharacter : GL ι K →* ℝ≥0) = 1 :=
  eq_one_of_forall_scalar fun a ↦
    TauCeti.modularCharacter_eq_one_of_mem_center (TauCeti.scalar_mem_center a)

/-- **The quotient of the general linear group over a locally compact field by its centre is
unimodular.** -/
theorem Matrix.GeneralLinearGroup.modularCharacter_quotient_center_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (modularCharacter : GL ι K ⧸ Subgroup.center (GL ι K) →* ℝ≥0) = 1 :=
  QuotientGroup.monoidHom_ext _ <| eq_one_of_forall_scalar fun a ↦ by
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).2 (TauCeti.scalar_mem_center a), map_one]

namespace TauCeti.UpperUnitriangularGroup

/-- If `K` has an element other than `0` and `1`, then the modular character of the group of
upper-unitriangular matrices is `1` at every transvection. -/
private theorem modularCharacter_transvection {n : ℕ} {a : K} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {i j : Fin n} (hij : i < j) (c : K) : modularCharacter (transvection hij c) = 1 := by
  -- Conjugation by a diagonal matrix multiplies the parameter of a transvection by `a` and
  -- preserves the modular character. So `e(a d) = e((a - 1) d) e(d)` and `e(d)` have the same
  -- modular character.
  let t : Fin n → Kˣ := Function.update 1 i (Units.mk0 a ha₀)
  let d : K := (a - 1)⁻¹ * c
  have hc : c + d = a * d := by
    have : a - 1 ≠ 0 := sub_ne_zero.2 ha₁
    simp only [d]; field_simp; ring
  have hconj : (upperUnitriangularGroup (Fin n) K).normalizerConj
      ⟨GeneralLinearGroup.diagonal t, diagGL_mem_normalizer t⟩ (transvection hij d) =
      transvection hij c * transvection hij d := by
    refine Subtype.ext ?_
    rw [← transvection_add, hc, Subgroup.coe_normalizerConj_apply, coe_transvection,
      coe_transvection, InvMemClass.coe_inv, diagGL_mul_transvectionUnit_mul_inv]
    simp [t, hij.ne']
  have h := (ContinuousMulEquiv.modularCharacter_apply _ _).symm.trans
    (congrArg modularCharacter hconj)
  rw [map_mul] at h
  exact mul_right_cancel₀ ((Group.isUnit _).map modularCharacter).ne_zero
    (h.symm.trans (one_mul _).symm)

private theorem modularCharacter_eq_one_fin {n : ℕ} :
    (modularCharacter : upperUnitriangularGroup (Fin n) K →* ℝ≥0) = 1 := by
  rcases finite_or_infinite K with hK | hK
  · ext g : 1
    exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := ⊤) (Set.toFinite _).isCompact
      (Subgroup.mem_top g)
  · classical
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    obtain ⟨ha₀, ha₁⟩ : a ≠ 0 ∧ a ≠ 1 := by simpa using ha
    refine MonoidHom.eq_of_eqOn_dense (s := superdiagonalTransvections 1) ?_ fun g hg ↦ ?_
    · rw [← superdiagonalSubgroup_eq_closure, superdiagonalSubgroup_one]
    · obtain ⟨i, j, hij, -, c, rfl⟩ := mem_superdiagonalTransvections_iff.1 hg
      exact modularCharacter_transvection ha₀ ha₁ hij c

/-- **The group of upper-unitriangular matrices over a locally compact field is unimodular.** -/
theorem modularCharacter_eq_one {ι : Type*} [Fintype ι] [LinearOrder ι] :
    (modularCharacter : upperUnitriangularGroup ι K →* ℝ≥0) = 1 := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  let E : upperUnitriangularGroup (Fin (Fintype.card ι)) K ≃ₜ* upperUnitriangularGroup ι K :=
    { e.reindexUpperUnitriangularGroup K with
      continuous_toFun := e.continuous_reindexUpperUnitriangularGroup
      continuous_invFun := by
        have h := e.symm.continuous_reindexUpperUnitriangularGroup (R := K)
        rw [OrderIso.reindexUpperUnitriangularGroup_symm] at h
        exact h }
  ext g : 1
  rw [← E.apply_symm_apply g, ContinuousMulEquiv.modularCharacter_apply,
    modularCharacter_eq_one_fin, one_apply, one_apply]

/-- **The invariant measure on `N \ GLₙ(K)`**: for a second countable locally compact Hausdorff
field `K`, such as a local field, there is a nonzero measure on the space of cosets `N x` that is
finite on compact sets and invariant under the right translations `N x ↦ N (x g)`. -/
theorem exists_smulInvariantMeasure [SecondCountableTopology K] (ι : Type*)
    [Fintype ι] [LinearOrder ι]
    [MeasurableSpace (GL ι K)] [BorelSpace (GL ι K)] :
    ∃ ρ : Measure (UpperUnitriangularQuotient ι K), ρ ≠ 0 ∧ IsFiniteMeasureOnCompacts ρ ∧
      SMulInvariantMeasure (GL ι K)ᵐᵒᵖ (UpperUnitriangularQuotient ι K) ρ := by
  let μ : Measure (GL ι K) := (haar : Measure (GL ι K)).inv
  let ν : Measure (upperUnitriangularGroup ι K) := haar.inv
  obtain ⟨ρ, ⟨hfin, hinv, hρ⟩, -⟩ := Subgroup.exists_unique_quotientMeasure _ μ ν fun u ↦ by
    rw [modularCharacter_eq_one, GeneralLinearGroup.modularCharacter_eq_one, one_apply,
      one_apply]
  refine ⟨ρ, ?_, hfin, hinv⟩
  rintro rfl
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : GL ι K)
  refine (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ) hfc hfn hf1).ne' ?_
  rw [hρ f f.continuous hfc, integral_zero_measure]

end TauCeti.UpperUnitriangularGroup

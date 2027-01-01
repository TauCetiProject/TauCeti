/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Rational
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.TorsionFree
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# The general linear group, its quotients and its upper-unitriangular subgroup are unimodular

Let `K` be a locally compact Hausdorff field. The modular characters of `GLₙ(K)`, of its quotient by
any normal subgroup, such as the centre, and of its subgroup `N` of upper-unitriangular matrices are
trivial. Consequently, if `K` is moreover second countable, as every local field is, and `GLₙ(K)`
carries its Borel measurable structure, there is a nonzero measure on `N \ GLₙ(K)` that is finite on
compact sets and invariant under right translation by `GLₙ(K)`. It is unique up to scaling by
`Subgroup.exists_eq_smul_quotientMeasure`.

The modular character of `GLₙ(K)` is trivial on the centre, hence trivial
(`TauCeti.monoidHom_generalLinearGroup_eq_one_of_scalar`). The same argument applies to the
quotients of `GLₙ(K)`, in which the images of the scalar matrices are central. The modular character
of `N` is invariant under conjugation by diagonal matrices, which rescales the transvections
generating `N`. The proof uses this for infinite `K`: for a finite field `N` is finite. The argument
for `GLₙ` and its quotients applies to every commutative ring over which the transvections generate
the matrices of determinant one, for instance a semilocal ring, whenever the group in question is a
locally compact group. For a semilocal ring `R` it also applies to the group `Z(A) GLₙ(R)` of
products of a scalar matrix over a topological `R`-algebra `A` and an invertible matrix over `R`.

## Main results

* `Matrix.GeneralLinearGroup.modularCharacter_eq_one_of_elementarySubgroup_eq_ker_det`: for a
  commutative ring `R` over which the transvections generate the matrices of determinant one,
  `GLₙ(R)` is unimodular if it is a locally compact group.
* `Matrix.GeneralLinearGroup.modularCharacter_eq_one`: this holds if `R` has finitely many maximal
  ideals. In particular `GLₙ(K)` is unimodular.
* `Matrix.GeneralLinearGroup.modularCharacter_quotient_eq_one_of_elementarySubgroup_eq_ker_det`,
  `Matrix.GeneralLinearGroup.modularCharacter_quotient_eq_one`: for the same rings, so is the
  quotient of `GLₙ(R)` by any normal subgroup, if it is a locally compact group.
* `Matrix.GeneralLinearGroup.modularCharacter_centerMulRange_eq_one`: for a topological algebra
  `A` over a semilocal ring `R`, the group `Z(A) GLₙ(R)` is unimodular if it is locally compact.
* `Matrix.GeneralLinearGroup.modularCharacter_eq_one_of_mem_centerMulRange`: the modular character
  of `GLₙ(A)` is trivial on this group.
* `TauCeti.UpperUnitriangularGroup.modularCharacter_eq_one`: the subgroup `N` of `GLₙ(K)` is
  unimodular.
* `TauCeti.UpperUnitriangularGroup.exists_smulInvariantMeasure`: the invariant measure on
  `N \ GLₙ(K)`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §§2.4 and 2.6.
-/

public section

open Matrix MeasureTheory Measure

open scoped NNReal

section GeneralLinearGroup

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]

/-- **The general linear group is unimodular** over a commutative ring over which the transvections
generate the matrices of determinant one, if it is a locally compact group. -/
theorem Matrix.GeneralLinearGroup.modularCharacter_eq_one_of_elementarySubgroup_eq_ker_det
    [IsTopologicalGroup (GL ι R)] [LocallyCompactSpace (GL ι R)]
    (h : TauCeti.elementarySubgroup ι R = GeneralLinearGroup.det.ker) :
    (modularCharacter : GL ι R →* ℝ≥0) = 1 :=
  TauCeti.monoidHom_generalLinearGroup_eq_one_of_scalar h fun _ ↦
    TauCeti.modularCharacter_eq_one_of_mem_center (TauCeti.scalar_mem_center _)

/-- **The general linear group is unimodular** over a commutative ring with finitely many maximal
ideals, if it is a locally compact group, for instance over a locally compact Hausdorff field. -/
@[simp]
theorem Matrix.GeneralLinearGroup.modularCharacter_eq_one [Finite (MaximalSpectrum R)]
    [IsTopologicalGroup (GL ι R)] [LocallyCompactSpace (GL ι R)] :
    (modularCharacter : GL ι R →* ℝ≥0) = 1 :=
  modularCharacter_eq_one_of_elementarySubgroup_eq_ker_det
    (TauCeti.elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum ι)

/-- **The quotient of the general linear group by any normal subgroup is unimodular** over a
commutative ring over which the transvections generate the matrices of determinant one, if the
quotient is a locally compact group. -/
theorem Matrix.GeneralLinearGroup.modularCharacter_quotient_eq_one_of_elementarySubgroup_eq_ker_det
    (h : TauCeti.elementarySubgroup ι R = GeneralLinearGroup.det.ker) (N : Subgroup (GL ι R))
    [N.Normal] [IsTopologicalGroup (GL ι R ⧸ N)] [LocallyCompactSpace (GL ι R ⧸ N)] :
    (modularCharacter : GL ι R ⧸ N →* ℝ≥0) = 1 :=
  QuotientGroup.monoidHom_ext _ <| TauCeti.monoidHom_generalLinearGroup_eq_one_of_scalar h fun c ↦
    TauCeti.modularCharacter_eq_one_of_mem_center <|
      Subgroup.map_center_le_center (QuotientGroup.mk'_surjective N)
        (Subgroup.mem_map_of_mem _ (TauCeti.scalar_mem_center c))

/-- **The quotient of the general linear group by any normal subgroup is unimodular** over a
commutative ring with finitely many maximal ideals, if the quotient is a locally compact group, for
instance over a locally compact Hausdorff field. -/
@[simp]
theorem Matrix.GeneralLinearGroup.modularCharacter_quotient_eq_one [Finite (MaximalSpectrum R)]
    (N : Subgroup (GL ι R)) [N.Normal] [IsTopologicalGroup (GL ι R ⧸ N)]
    [LocallyCompactSpace (GL ι R ⧸ N)] : (modularCharacter : GL ι R ⧸ N →* ℝ≥0) = 1 :=
  modularCharacter_quotient_eq_one_of_elementarySubgroup_eq_ker_det
    (TauCeti.elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum ι) N

end GeneralLinearGroup

section Rational

variable {R A ι : Type*} [CommRing R] [Finite (MaximalSpectrum R)] [CommRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- Let `A` be a topological algebra over a semilocal ring `R`. The modular character of `GLₙ(A)` is
trivial on the products of a scalar matrix over `A` and an invertible matrix over `R`. -/
theorem Matrix.GeneralLinearGroup.modularCharacter_eq_one_of_mem_centerMulRange
    [LocallyCompactSpace (GL ι A)] {g : GL ι A} (hg : g ∈ GeneralLinearGroup.centerMulRange ι R A) :
    modularCharacter g = 1 := by
  have h : ((modularCharacter : GL ι A →* ℝ≥0).comp
      (GeneralLinearGroup.centerMulRange ι R A).subtype).toHomUnits = 1 :=
    centerMulRange_hom_eq_one_of_forall_mem_center fun z hz ↦ Units.ext <|
      TauCeti.modularCharacter_eq_one_of_mem_center hz
  exact congrArg Units.val (DFunLike.congr_fun h ⟨g, hg⟩)

variable [LocallyCompactSpace (GeneralLinearGroup.centerMulRange ι R A)]

/-- Let `A` be a topological algebra over a semilocal ring `R`. If the group of products of a scalar
matrix over `A` and an invertible matrix over `R` is locally compact, then it is unimodular. -/
theorem Matrix.GeneralLinearGroup.modularCharacter_centerMulRange_eq_one :
    (modularCharacter : GeneralLinearGroup.centerMulRange ι R A →* ℝ≥0) = 1 := by
  have h : (modularCharacter : GeneralLinearGroup.centerMulRange ι R A →* ℝ≥0).toHomUnits = 1 :=
    centerMulRange_hom_eq_one_of_forall_mem_center fun z hz ↦ Units.ext <|
      TauCeti.modularCharacter_eq_one_of_mem_center <|
        Subgroup.comap_center_le_center (Subgroup.subtype_injective _) (Subgroup.mem_comap.2 hz)
  exact MonoidHom.ext fun g ↦ congrArg Units.val (DFunLike.congr_fun h g)

/-- The modular character of the group of products of a scalar matrix over `A` and an invertible
matrix over `R` is the restriction of that of `GLₙ(A)`. -/
theorem Matrix.GeneralLinearGroup.modularCharacter_coe_centerMulRange
    [LocallyCompactSpace (GL ι A)] (h : GeneralLinearGroup.centerMulRange ι R A) :
    modularCharacter (h : GL ι A) = modularCharacter h := by
  rw [modularCharacter_eq_one_of_mem_centerMulRange h.property,
    modularCharacter_centerMulRange_eq_one, one_apply]

end Rational

namespace TauCeti.UpperUnitriangularGroup

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
  [T2Space K]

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
      SMulInvariantMeasure (GL ι K)ᵐᵒᵖ (UpperUnitriangularQuotient ι K) ρ :=
  Subgroup.exists_smulInvariantMeasure _ fun u ↦ by
    rw [modularCharacter_eq_one, GeneralLinearGroup.modularCharacter_eq_one, one_apply, one_apply]

end TauCeti.UpperUnitriangularGroup

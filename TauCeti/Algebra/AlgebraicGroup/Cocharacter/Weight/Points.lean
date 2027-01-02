/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Detecting cocharacter weights on points

The weight-m space of a cocharacter is a simultaneous eigenspace for
the action of all units, over a domain with infinitely many units and
on a torsion-free module. No single unit of infinite order is needed.
For example the result applies over an algebraic closure of a finite field.

For uniqueness, containment at each weight already implies equality of the actions
over any coefficient algebra. Faithfulness over one extension domain with infinitely
many units then gives equality of cocharacters, even over a finite base field.

A base point `l(s)` acts on a vector with weight components `vₙ` as the sum of the `s ^ n • vₙ`
(`BialgHom.basePointsRepresentation_pointsHom_eq_sum`). For a point `m` of the group, this implies
that `m l(s)` has a nonzero fixed vector in the sum of the weight spaces of positive weight for
finitely many `s` only
(`BialgHom.finite_setOf_exists_basePointsRepresentation_mul_pointsHom_eq_self`).
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

open TauCeti.Comodule

variable {R H : Type*} [CommRing R] [Semiring H] [HopfAlgebra R H]
  (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]

/-- Joint eigenvectors with eigenvalues t^m on all base points are exactly the
algebraic weight-m vectors. The converse to the pointwise action formula
needs enough units to separate integer exponents. -/
theorem cocharacterWeightSpace_eq_iInf_eigenspace [IsDomain R] [Infinite Rˣ]
    [Module.IsTorsionFree R V] (l : H →ₐc[R] LaurentPolynomial R) (m : ℤ) :
    l.cocharacterWeightSpace V m = ⨅ t : Rˣ,
      (basePointsRepresentation (H := H) V (pointsHom R l t)).eigenspace ((t ^ m : Rˣ) : R) := by
  symm
  refine iInf_eigenspace_eq_of_iSup_eq_top
    (fun t ↦ basePointsRepresentation (H := H) V (pointsHom R l t)) ?_
    (l.iSup_cocharacterWeightSpace_eq_top V) (Units.val_zpow_injective_of_infinite R) m
  exact fun _ ↦ le_iInf fun t x hx ↦ Module.End.mem_eigenspace_iff.mpr
    (l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hx)

/-- A base point `l(s)` acts on the sum `v` of its weight components `vₙ`, for `n` in a finite set,
as the sum of the `s ^ n • vₙ`. -/
theorem basePointsRepresentation_pointsHom_eq_sum {R H V : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [AddCommMonoid V] [Module R V] [Comodule R H V]
    (l : H →ₐc[R] LaurentPolynomial R) {S : Finset ℤ} {v : V}
    (hS : ∑ n ∈ S, l.cocharacterWeightProj V n v = v) (s : Rˣ) :
    basePointsRepresentation (H := H) V (pointsHom R l s) v =
      ∑ n ∈ S, ((s ^ n : Rˣ) : R) • l.cocharacterWeightProj V n v := by
  conv_lhs => rw [← hS]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦
    l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s
      (l.cocharacterWeightProj_mem n v)

/-- Let `m` be a rational point of `G`. Then `m l(s)` has a nonzero fixed vector in the sum of the
weight spaces of positive weight for only finitely many `s`. -/
theorem finite_setOf_exists_basePointsRepresentation_mul_pointsHom_eq_self {k H V : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    [FiniteDimensional k V] (l : H →ₐc[k] LaurentPolynomial k) (m : WithConv (H →ₐ[k] k)) :
    {s : kˣ | ∃ v ∈ l.weightFiltration V 1, v ≠ 0 ∧
      basePointsRepresentation V (m * pointsHom k l s) v = v}.Finite := by
  classical
  let b := Module.finBasis k V
  let S := {n ∈ (l.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset | 0 < n}
  have hS {v : V} (hv : v ∈ l.weightFiltration V 1) :
      ∑ n ∈ S, l.cocharacterWeightProj V n v = v := by
    obtain ⟨T, hT, hST⟩ := ((l.eventually_sum_cocharacterWeightProj v).and
      (Filter.eventually_ge_atTop S)).exists
    refine (Finset.sum_subset hST fun n _ hn ↦ ?_).trans hT
    rcases lt_or_ge n 1 with h | h
    · exact l.mem_weightFiltration_iff.mp hv n h
    · have hbot : l.cocharacterWeightSpace V n = ⊥ := by
        by_contra hn'
        exact hn (by simp [S, hn', show 0 < n by lia])
      exact (Submodule.mem_bot k).mp (hbot ▸ l.cocharacterWeightProj_mem n v)
  -- the values `s` are zeros of the polynomial `det (1 - ∑ₙ Xⁿ • m pₙ)`, for `pₙ` the projection to
  -- the weight space of a weight `n > 0`, whose value at `0` is `1`
  let A (n : ℤ) : Module.End k V := basePointsRepresentation V m * l.cocharacterWeightProj V n
  let P : Matrix _ _ (Polynomial k) :=
    1 - ∑ n ∈ S, (Polynomial.X ^ n.toNat : Polynomial k) • (LinearMap.toMatrix b b (A n)).map
      Polynomial.C
  have hP (c : k) : P.det.eval c = LinearMap.det (1 - ∑ n ∈ S, c ^ n.toNat • A n) := by
    rw [← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    refine congrArg _ (Matrix.ext fun i j ↦ ?_)
    simpa [P, Matrix.sum_apply, Matrix.one_apply, apply_ite (Polynomial.eval c),
      Polynomial.eval_finsetSum, LinearMap.toMatrix_one] using
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hP₀ : P.det ≠ 0 := fun h ↦ by
    have h₁ := hP 0
    rw [h, Finset.sum_eq_zero fun n hn ↦ by
      rw [zero_pow (by have := (Finset.mem_filter.mp hn).right; lia), zero_smul]] at h₁
    simp at h₁
  refine ((Polynomial.finite_setOfPred_isRoot hP₀).preimage Units.val_injective.injOn).subset ?_
  rintro s ⟨v, hv, hv₀, hfix⟩
  refine (hP s).trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv₀⟩))
  rw [map_mul, mul_apply_eq_comp, l.basePointsRepresentation_pointsHom_eq_sum (hS hv) s,
    Finset.sum_congr rfl fun n hn ↦ by
      rw [show ((s ^ n : kˣ) : k) = (s : k) ^ n.toNat by
        lift n to ℕ using (Finset.mem_filter.mp hn).right.le
        simp]] at hfix
  simpa [A, sub_eq_zero, LinearMap.sum_apply, map_sum] using hfix.symm

section ScalarExtension

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
  {l l' : H →ₐc[R] LaurentPolynomial R}

/-- Containment at every weight implies equality on algebra-valued points
when their action on the scalar extension of the comodule is faithful. -/
theorem pointsHom_eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le
    {A : Type*} [CommSemiring A] [Algebra R A]
    (hV : Function.Injective (pointsRepresentation (R := R) (H := H) (A := A) V))
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) :
    pointsHom A l = pointsHom A l' := by
  refine MonoidHom.ext fun u ↦ hV ?_
  rw [pointsRepresentation_apply, pointsRepresentation_apply]
  exact endOfPoint_pointsHom_eq_of_cocharacterWeightSpace_le h u

/-- A cocharacter is determined by its weight spaces if points over an extension
domain with infinitely many units act faithfully. The base field can be finite. -/
theorem eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le
    {A : Type*} [CommRing A] [IsDomain A] [Infinite Aˣ]
    [Algebra R A] (hA : Function.Injective (algebraMap R A))
    (hV : Function.Injective (pointsRepresentation (R := R) (H := H) (A := A) V))
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) : l = l' :=
  Cocharacter.pointsHom_injective hA
    (pointsHom_eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le V hV h)

end ScalarExtension

/-- Over a domain with infinitely many units it suffices that the base-valued points
act faithfully on the original comodule. -/
theorem eq_of_injective_basePointsRepresentation_of_cocharacterWeightSpace_le
    [IsDomain R] [Infinite Rˣ]
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
    (hV : Function.Injective (basePointsRepresentation (R := R) (H := H) V))
    {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) : l = l' := by
  refine eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le
    (A := R) V Function.injective_id ?_ h
  intro x y e
  apply hV
  refine LinearMap.ext fun v ↦ ?_
  rw [basePointsRepresentation_apply, basePointsRepresentation_apply,
    ← pointsRepresentation_apply, ← pointsRepresentation_apply, e]

end BialgHom

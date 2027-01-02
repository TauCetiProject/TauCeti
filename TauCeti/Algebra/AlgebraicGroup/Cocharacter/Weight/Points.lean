/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.LinearAlgebra.Determinant.IdSub
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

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
(`BialgHom.basePointsRepresentation_pointsHom_eq_sum`). Let the ring be a domain and the
representation a finite torsion-free module, and let `m` be a rational point of the group. Then
`m l(s)` has a nonzero fixed vector in the sum of the weight spaces of positive weight for finitely
many `s` only
(`BialgHom.finite_setOf_exists_basePointsRepresentation_mul_pointsHom_eq_self`).
-/

public section

open TauCeti TauCeti.Cocharacter
open scoped TensorProduct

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

/-- Over a domain, let `V` be a representation of `G` whose module is finite and torsion-free, and
let `m` be a rational point of `G`. Then `m l(s)` has a nonzero fixed vector in the sum of the
weight spaces of positive weight for only finitely many `s`. -/
theorem finite_setOf_exists_basePointsRepresentation_mul_pointsHom_eq_self {R H V : Type*}
    [CommRing R] [IsDomain R] [CommRing H] [HopfAlgebra R H] [AddCommGroup V] [Module R V]
    [Comodule R H V] [Module.IsTorsionFree R V] [Module.Finite R V]
    (l : H →ₐc[R] LaurentPolynomial R) (m : WithConv (H →ₐ[R] R)) :
    {s : Rˣ | ∃ v ∈ l.weightFiltration V 1, v ≠ 0 ∧
      basePointsRepresentation V (m * pointsHom R l s) v = v}.Finite := by
  let S := {n ∈ (l.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset | 1 ≤ n}
  have hS {n : ℤ} (hn : n ∈ S) : 1 ≤ n := (Finset.mem_filter.mp hn).right
  -- over the fraction field, such an `s` is a zero of `det (1 - ∑ₙ sⁿ • m pₙ)`, for `pₙ` the
  -- projection to the weight space of a weight `n > 0`
  let K := FractionRing R
  refine ((LinearMap.finite_setOf_det_one_sub_sum_pow_smul_eq_zero (S := S) (e := Int.toNat)
    (fun n ↦ (basePointsRepresentation V m * l.cocharacterWeightProj V n).baseChange K)
    fun n hn ↦ by have := hS hn; lia).preimage
      ((IsFractionRing.injective R K).comp Units.val_injective).injOn).subset ?_
  rintro s ⟨v, hv, hv₀, hfix⟩
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨(1 : K) ⊗ₜ[R] v, ?_, fun h ↦ hv₀ <|
      Module.IsTorsionFree.mk_one_injective_of_isFractionRing (R := R) (N := V) K <| by
        simpa using h⟩)
  have hpow : ∀ n ∈ S, ((s ^ n : Rˣ) : R) = (s : R) ^ n.toNat := fun n hn ↦ by
    lift n to ℕ using by have := hS hn; lia
    simp
  rw [map_mul, mul_apply_eq_comp, l.basePointsRepresentation_pointsHom_eq_sum
    (l.sum_cocharacterWeightProj_of_mem_weightFiltration V hv) s,
    Finset.sum_congr rfl fun n hn ↦ by rw [hpow n hn]] at hfix
  have h := congr((1 : K) ⊗ₜ[R] $hfix)
  simp only [map_sum, map_smul, TensorProduct.tmul_sum, TensorProduct.tmul_smul] at h
  simpa [sub_eq_zero, LinearMap.sum_apply, ← map_pow, algebraMap_smul] using h.symm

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

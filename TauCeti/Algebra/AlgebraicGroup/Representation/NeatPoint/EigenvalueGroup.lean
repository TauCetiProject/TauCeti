/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# The eigenvalue group of a point

Let `G = Spec H` be an affine group over a field `k` and `γ ∈ G(k)` a rational point. The
**eigenvalue group** `Λ_γ = TauCeti.HopfAlgebra.eigenvalueSubgroup γ ≤ kˣ` consists of the units
`z` for which some function `f ∈ H` satisfies `f(γⁿ) = zⁿ` for every `n ∈ ℤ`. Such an `f` restricts
to a character of the Zariski closure of the powers of `γ` whose value at `γ` is `z`, so `Λ_γ` is
the group of values at `γ` of the characters of that closure.

It is the set of eigenvalues in `k` of `γ` on the finite-dimensional representations of `G`
(`TauCeti.HopfAlgebra.mem_eigenvalueSubgroup_of_hasEigenvalue` and
`TauCeti.HopfAlgebra.exists_hasEigenvalue_of_mem_eigenvalueSubgroup`), with no semisimplicity
hypothesis: an eigenvector gives a matrix coefficient realizing its eigenvalue, and conversely `z`
is a root of the minimal polynomial of `γ` on a finite-dimensional subcomodule of the regular
comodule containing `f`. Hence `γ` is neat in the sense of `TauCeti.HopfAlgebra.IsNeatPoint`
exactly when `Λ_γ` is torsion free
(`TauCeti.HopfAlgebra.isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup`).

## Main declarations

* `TauCeti.HopfAlgebra.eigenvalueSubgroup`: the group `Λ_γ` of values `z` with `f(γⁿ) = zⁿ`.
* `TauCeti.HopfAlgebra.exists_finite_subcomodule_ofConv_eq`: a function is the counit coefficient
  of itself in a finitely generated subcomodule of the regular comodule.
* `TauCeti.HopfAlgebra.mem_eigenvalueSubgroup_of_hasEigenvalue`,
  `TauCeti.HopfAlgebra.exists_hasEigenvalue_of_mem_eigenvalueSubgroup`: `Λ_γ` is the set of
  eigenvalues of `γ` on finite-dimensional comodules.
* `TauCeti.HopfAlgebra.isNeatPoint_of_isMulTorsionFree_eigenvalueSubgroup`,
  `TauCeti.HopfAlgebra.isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup`: `γ` is neat exactly
  when `Λ_γ` is torsion free.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.1.8.
* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open WithConv Module

namespace TauCeti

namespace HopfAlgebra

universe u v

section EigenvalueSubgroup

variable {k : Type u} {H : Type v} [Field k] [Semiring H] [_root_.HopfAlgebra k H]

/-- The **eigenvalue group** of a rational point `γ` of an affine group: the units `z ∈ kˣ` such
that some function `f` satisfies `f(γⁿ) = zⁿ` for every `n ∈ ℤ`. These are the values at `γ` of the
characters of the Zariski closure of the powers of `γ`, and they are exactly the eigenvalues in `k`
of `γ` on the finite-dimensional representations
(`TauCeti.HopfAlgebra.mem_eigenvalueSubgroup_of_hasEigenvalue`,
`TauCeti.HopfAlgebra.exists_hasEigenvalue_of_mem_eigenvalueSubgroup`). -/
def eigenvalueSubgroup (γ : WithConv (H →ₐ[k] k)) : Subgroup kˣ where
  carrier := {z | ∃ f : H, ∀ n : ℤ, (γ ^ n).ofConv f = ((z ^ n : kˣ) : k)}
  one_mem' := ⟨1, fun n ↦ by simp⟩
  mul_mem' := by
    rintro z w ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f * g, fun n ↦ by rw [map_mul, hf, hg, mul_zpow, Units.val_mul]⟩
  inv_mem' := by
    rintro z ⟨f, hf⟩
    refine ⟨HopfAlgebraStruct.antipode k f, fun n ↦ ?_⟩
    have h : (γ ^ n).ofConv (HopfAlgebraStruct.antipode k f) = (γ ^ (-n)).ofConv f := by
      rw [zpow_neg, WithConv.algHom_inv_apply]
    rw [h, hf, inv_zpow', zpow_neg]

/-- Membership in the eigenvalue group: some function takes the value `zⁿ` at `γⁿ` for every
`n ∈ ℤ`. -/
theorem mem_eigenvalueSubgroup_iff {γ : WithConv (H →ₐ[k] k)} {z : kˣ} :
    z ∈ eigenvalueSubgroup γ ↔ ∃ f : H, ∀ n : ℤ, (γ ^ n).ofConv f = ((z ^ n : kˣ) : k) :=
  Iff.rfl

/-- **Eigenvalues lie in the eigenvalue group.** An eigenvalue of `γ` on any comodule is the value
at `γ` of a character of the closure of its powers, realized by a matrix coefficient. -/
theorem mem_eigenvalueSubgroup_of_hasEigenvalue {M : Type*} [AddCommGroup M] [Module k M]
    [Comodule k H M] {γ : WithConv (H →ₐ[k] k)} {z : kˣ}
    (hz : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue (z : k)) :
    z ∈ eigenvalueSubgroup γ := by
  obtain ⟨m, hm⟩ := hz.exists_hasEigenvector
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k M, φ m ≠ 0 := by
    by_contra! h
    exact hm.2 ((Module.forall_dual_apply_eq_zero_iff k m).mp h)
  refine ⟨(φ m)⁻¹ • Comodule.matrixCoefficient (C := H) φ m, fun n ↦ ?_⟩
  rw [map_smul, Comodule.ofConv_zpow_matrixCoefficient_of_mem_eigenspace hm.1, smul_eq_mul,
    inv_mul_cancel_left₀ hφ]

/-- **Neatness from a torsion-free eigenvalue group.** If the eigenvalue group of `γ` is torsion
free, then `γ` is neat: the eigenvalue subgroups of `γ` on the finite-dimensional representations
are contained in the eigenvalue group. -/
theorem isNeatPoint_of_isMulTorsionFree_eigenvalueSubgroup {γ : WithConv (H →ₐ[k] k)}
    (h : IsMulTorsionFree (eigenvalueSubgroup γ)) : IsNeatPoint γ := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder] at h
  rw [isNeatPoint_def]
  intro M
  rw [LinearMap.GeneralLinearGroup.isNeat_iff]
  intro z hz hfin
  rw [eigenvalueSubgroup_ofLinearEquiv_pointsAction, ← SetLike.mem_coe] at hz
  have hle : Subgroup.closure
      {z : kˣ | Module.End.HasEigenvalue (Comodule.endOfPoint M γ.ofConv) (z : k)} ≤
        eigenvalueSubgroup γ := by
    rw [Subgroup.closure_le]
    intro w hw
    exact mem_eigenvalueSubgroup_of_hasEigenvalue
      ((Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation γ _).mp hw)
  by_contra hz1
  exact h (a := ⟨z, hle hz⟩) (fun h1 ↦ hz1 (congrArg Subtype.val h1))
    ((Subgroup.subtype_injective _).isOfFinOrder_iff.mp hfin)

end EigenvalueSubgroup

section FiniteSubcomodule

variable {R : Type u} {H : Type v} [CommRing R] [Semiring H] [_root_.HopfAlgebra R H]
  [Module.Projective R H]

/-- Every function `f` lies in a finitely generated subcomodule `N` of the regular comodule, on
which its value at each base-valued point `g` is the counit applied to `g` acting on `f`. -/
theorem exists_finite_subcomodule_ofConv_eq (f : H) :
    ∃ (N : Subcomodule R H H) (hfN : f ∈ N), Module.Finite R N ∧
      ∀ g : WithConv (H →ₐ[R] R), g.ofConv f = (Coalgebra.counit ∘ₗ SMulMemClass.subtype N)
        (Comodule.basePointsRepresentation (R := R) (H := H) N g ⟨f, hfN⟩) := by
  obtain ⟨N, hN, hfN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := R) (C := H) f
  refine ⟨N, hfN, Module.Finite.equiv N.toSubmoduleEquiv.symm, fun g ↦ ?_⟩
  rw [← Comodule.apply_matrixCoefficient, Comodule.matrixCoefficient_counit_comp_subtype]

end FiniteSubcomodule

section Ring

variable {k : Type u} {H : Type v} [Field k] [Ring H] [_root_.HopfAlgebra k H]

/-- **Elements of the eigenvalue group are eigenvalues.** If `f(γⁿ) = zⁿ` for every `n`, then `z`
is an eigenvalue of `γ` on a finite-dimensional subcomodule of the regular comodule containing `f`:
it is a root of the minimal polynomial of the action of `γ` there. -/
theorem exists_hasEigenvalue_of_mem_eigenvalueSubgroup {γ : WithConv (H →ₐ[k] k)} {z : kˣ}
    (hz : z ∈ eigenvalueSubgroup γ) :
    ∃ N : Subcomodule k H H, Module.Finite k N ∧
      (Comodule.basePointsRepresentation (R := k) (H := H) N γ).HasEigenvalue (z : k) := by
  obtain ⟨f, hf⟩ := hz
  obtain ⟨N, hfN, hN, hNf⟩ := exists_finite_subcomodule_ofConv_eq (R := k) f
  refine ⟨N, hN, ?_⟩
  set T := Comodule.basePointsRepresentation (R := k) (H := H) N γ
  set φ : Module.Dual k N := Coalgebra.counit ∘ₗ SMulMemClass.subtype N
  have hpow (i : ℕ) : φ ((T ^ i) ⟨f, hfN⟩) = (z : k) ^ i := by
    rw [← map_pow, ← hNf, ← zpow_natCast, hf, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [Module.End.hasEigenvalue_iff_isRoot]
  have h0 := congrArg (fun A : Module.End k N ↦ φ (A ⟨f, hfN⟩)) (minpoly.aeval k T)
  simp only [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, hpow, smul_eq_mul, LinearMap.zero_apply, map_zero] at h0
  rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range]
  exact h0

end Ring

section Neat

variable {k H : Type u} [Field k] [Ring H] [_root_.HopfAlgebra k H]

/-- **Neatness via the eigenvalue group.** A rational point is neat exactly when its eigenvalue
group is torsion free: the eigenvalue subgroups of `γ` on the finite-dimensional representations
are contained in the eigenvalue group, and every element of the eigenvalue group is an eigenvalue
on some finite-dimensional representation. -/
theorem isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup (γ : WithConv (H →ₐ[k] k)) :
    IsNeatPoint γ ↔ IsMulTorsionFree (eigenvalueSubgroup γ) := by
  refine ⟨fun hγ ↦ ?_, isNeatPoint_of_isMulTorsionFree_eigenvalueSubgroup⟩
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  rintro ⟨z, hz⟩ hz1 hfin
  obtain ⟨N, hN, hzN⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
  have h := LinearMap.GeneralLinearGroup.isNeat_iff.mp
    ((isNeatPoint_def γ).mp hγ (FGComoduleCat.of (R := k) (C := H) N)) z
  refine hz1 (Subtype.ext (h ?_ ((eigenvalueSubgroup γ).subtype.isOfFinOrder hfin)))
  rw [eigenvalueSubgroup_ofLinearEquiv_pointsAction]
  refine Subgroup.subset_closure ?_
  exact (Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation γ _).mpr hzN

end Neat

end HopfAlgebra

end TauCeti

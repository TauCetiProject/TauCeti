/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.MonoidAlgebra.Torsion
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# The Zariski closure of the powers of a point

Let `G = Spec H` be an affine group over a field `k` and `γ ∈ G(k)` a rational point. The Zariski
closure `S` of the cyclic subgroup `{γⁿ : n ∈ ℤ}` is the closed subgroup cut out by
`TauCeti.HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)`: its coordinate ring is `O(S) = H ⧸ I`,
where `I` consists of the functions vanishing at every power of `γ`
(`TauCeti.HopfIdeal.mem_vanishingIdeal_zpowers_iff`).

The **eigenvalue group** `Λ_γ = TauCeti.HopfAlgebra.eigenvalueGroup γ ≤ kˣ` consists of the units
`z` for which some function `f ∈ H` satisfies `f(γⁿ) = zⁿ` for every `n ∈ ℤ`. Such an `f` restricts
to a character of `S` whose value at `γ` is `z`, so `Λ_γ` is the group of values at `γ` of the
characters of `S`. It is the set of eigenvalues in `k` of `γ` on the finite-dimensional
representations of `G` (`TauCeti.HopfAlgebra.mem_eigenvalueGroup_of_hasEigenvalue` and
`TauCeti.HopfAlgebra.exists_hasEigenvalue_of_mem_eigenvalueGroup`), with no semisimplicity
hypothesis. Hence `γ` is neat in the sense of `TauCeti.HopfAlgebra.IsNeatPoint` exactly when `Λ_γ`
is torsion free (`TauCeti.HopfAlgebra.isNeatPoint_iff_isMulTorsionFree_eigenvalueGroup`).

Sending `z ∈ Λ_γ` to the class of a function realizing it defines an injective algebra map
`k[Λ_γ] → O(S)` (`TauCeti.HopfAlgebra.eigenvalueGroupAlgHom`): distinct characters `n ↦ zⁿ` of `ℤ`
are linearly independent. When `k` is algebraically closed and `γ` is semisimple, `γ` acts
diagonalizably on every finite-dimensional representation, so every function on `S` is a linear
combination of such characters and the map is an isomorphism
`k[Λ_γ] ≃ O(S)` (`TauCeti.HopfAlgebra.eigenvalueGroupAlgEquiv`). This file only proves that this
is an isomorphism of algebras; its compatibility with the Hopf structures, which would identify `S`
with the diagonalizable group with character group `Λ_γ`, is not formalized here.

The consequence is the characterization of neat semisimple points by their cyclic closures
(`TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint`):
over an
algebraically closed field, the Zariski closure of the powers of a semisimple point is
(geometrically) connected exactly when the point is neat. A connected closure always forces
neatness (`TauCeti.HopfAlgebra.isNeatPoint_of_connectedSpace`), since a torsion element of `Λ_γ`
gives a nontrivial idempotent of `k[Λ_γ] ⊆ O(S)`. For the converse, `k[Λ_γ]` is a domain after any
extension of scalars when `Λ_γ` is torsion free.

Both hypotheses of the converse are needed. Over `k` of characteristic `p > 0`, the unipotent
point `γ = !![1, 1; 0, 1]` of `GL₂` is neat (its only eigenvalue is `1`), but `γᵖ = 1`, so its
closure is a finite group of order `p` and is disconnected. Over `ℝ`, a rotation of order `3` in
`SO₂` is semisimple and vacuously neat (it has no real eigenvalues), but its closure is the finite
group `μ₃`. In the other direction, the closure of `-1 ∈ 𝔾ₘ` is `μ₂`, which is disconnected, and
indeed `-1` is not neat. In characteristic zero, a nontrivial unipotent point has trivial
eigenvalue group but closure `𝔾ₐ`, so `k[Λ_γ] → O(S)` is not surjective without semisimplicity.

## Main declarations

* `TauCeti.HopfAlgebra.eigenvalueGroup`: the group `Λ_γ` of values `z` with `f(γⁿ) = zⁿ`.
* `TauCeti.HopfAlgebra.isNeatPoint_iff_isMulTorsionFree_eigenvalueGroup`: `γ` is neat exactly
  when `Λ_γ` is torsion free.
* `TauCeti.HopfAlgebra.eigenvalueGroupAlgHom`: the injective algebra map `k[Λ_γ] → O(S)`.
* `TauCeti.HopfAlgebra.eigenvalueGroupAlgEquiv`: for semisimple `γ` over an algebraically closed
  field, `k[Λ_γ] ≃ O(S)`.
* `TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers_iff`: for
  semisimple `γ` over an algebraically closed field, `S` is geometrically connected exactly when
  `γ` is neat.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.1.8.
* A. Borel, *Linear Algebraic Groups*, second edition, Springer (1991), §8.4 and §8.7.
* J. S. Milne, *Algebraic Groups* (2017), §§12.a and 12.c.
-/

public section

open WithConv Module
open scoped TensorProduct

namespace TauCeti

namespace HopfIdeal

variable {k H : Type*} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- A function lies in the ideal of the Zariski closure of the powers of `γ` exactly when it
vanishes at every power `γⁿ`, `n ∈ ℤ`. -/
theorem mem_vanishingIdeal_zpowers_iff (γ : WithConv (H →ₐ[k] k)) (f : H) :
    f ∈ vanishingIdeal (Subgroup.zpowers γ) ↔ ∀ n : ℤ, (γ ^ n).ofConv f = 0 := by
  rw [mem_vanishingIdeal]
  exact ⟨fun h n ↦ h ⟨γ ^ n, Subgroup.zpow_mem_zpowers γ n⟩, by
    rintro h ⟨g, n, rfl⟩
    exact h n⟩

end HopfIdeal

namespace HopfAlgebra

universe u v

section EigenvalueGroup

variable {k : Type u} {H : Type v} [Field k] [Semiring H] [_root_.HopfAlgebra k H]

/-- The **eigenvalue group** of a rational point `γ` of an affine group: the units `z ∈ kˣ` such
that some function `f` satisfies `f(γⁿ) = zⁿ` for every `n ∈ ℤ`. These are the values at `γ` of the
characters of the Zariski closure of the powers of `γ`, and they are exactly the eigenvalues in `k`
of `γ` on the finite-dimensional representations
(`TauCeti.HopfAlgebra.mem_eigenvalueGroup_of_hasEigenvalue`,
`TauCeti.HopfAlgebra.exists_hasEigenvalue_of_mem_eigenvalueGroup`). -/
def eigenvalueGroup (γ : WithConv (H →ₐ[k] k)) : Subgroup kˣ where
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
theorem mem_eigenvalueGroup_iff {γ : WithConv (H →ₐ[k] k)} {z : kˣ} :
    z ∈ eigenvalueGroup γ ↔ ∃ f : H, ∀ n : ℤ, (γ ^ n).ofConv f = ((z ^ n : kˣ) : k) :=
  Iff.rfl

section Comodule

variable {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- The integer powers of a rational point act on an eigenvector of the point by the powers of its
eigenvalue. -/
theorem basePointsRepresentation_zpow_apply_of_mem_eigenspace {γ : WithConv (H →ₐ[k] k)} {z : kˣ}
    {m : M} (hm : m ∈ (Comodule.basePointsRepresentation (R := k) (H := H) M γ).eigenspace (z : k))
    (n : ℤ) :
    Comodule.basePointsRepresentation (R := k) (H := H) M (γ ^ n) m = ((z ^ n : kˣ) : k) • m := by
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  have hγ : ρ γ m = (z : k) • m := Module.End.mem_eigenspace_iff.mp hm
  have hinv : ρ γ⁻¹ m = ((z⁻¹ : kˣ) : k) • m := by
    have h : ρ γ⁻¹ (ρ γ m) = m := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [hγ, map_smul] at h
    calc ρ γ⁻¹ m = ((z⁻¹ : kˣ) : k) • ((z : k) • ρ γ⁻¹ m) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((z⁻¹ : kˣ) : k) • m := by rw [h]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, map_mul, mul_apply_eq_comp, hγ, map_smul, ih, smul_smul, zpow_add_one,
      Units.val_mul, mul_comm]
  | pred n ih =>
    rw [zpow_sub_one, map_mul, mul_apply_eq_comp, hinv, map_smul, ih, smul_smul, zpow_sub_one,
      Units.val_mul, mul_comm]

/-- A matrix coefficient through an eigenvector of `γ` takes the value `φ(m) zⁿ` at `γⁿ`. -/
theorem ofConv_zpow_matrixCoefficient_of_mem_eigenspace {γ : WithConv (H →ₐ[k] k)} {z : kˣ}
    {m : M} (hm : m ∈ (Comodule.basePointsRepresentation (R := k) (H := H) M γ).eigenspace (z : k))
    (φ : Module.Dual k M) (n : ℤ) :
    (γ ^ n).ofConv (Comodule.matrixCoefficient (C := H) φ m) = φ m * ((z ^ n : kˣ) : k) := by
  rw [Comodule.apply_matrixCoefficient, basePointsRepresentation_zpow_apply_of_mem_eigenspace hm,
    map_smul, smul_eq_mul, mul_comm]

/-- **Eigenvalues lie in the eigenvalue group.** An eigenvalue of `γ` on any comodule is the value
at `γ` of a character of the closure of its powers, realized by a matrix coefficient. -/
theorem mem_eigenvalueGroup_of_hasEigenvalue {γ : WithConv (H →ₐ[k] k)} {z : kˣ}
    (hz : (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue (z : k)) :
    z ∈ eigenvalueGroup γ := by
  obtain ⟨m, hm⟩ := hz.exists_hasEigenvector
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k M, φ m ≠ 0 := by
    by_contra! h
    exact hm.2 ((Module.forall_dual_apply_eq_zero_iff k m).mp h)
  refine ⟨(φ m)⁻¹ • Comodule.matrixCoefficient (C := H) φ m, fun n ↦ ?_⟩
  rw [map_smul, ofConv_zpow_matrixCoefficient_of_mem_eigenspace hm.1, smul_eq_mul,
    inv_mul_cancel_left₀ hφ]

/-- The action of a rational point on the scalar extension `k ⊗[k] M` has the same eigenvalues as
its action on `M`. -/
theorem hasEigenvalue_endOfPoint_iff_basePointsRepresentation (γ : WithConv (H →ₐ[k] k)) (z : k) :
    Module.End.HasEigenvalue (Comodule.endOfPoint M γ.ofConv) z ↔
      (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue z := by
  refine hasEigenvalue_iff_of_intertwine (e := TensorProduct.lid k M) (fun x ↦ ?_) z
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [Comodule.endOfPoint_tmul, Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Comodule

section Ring

variable {k : Type u} {H : Type v} [Field k] [Ring H] [_root_.HopfAlgebra k H]

/-- **Elements of the eigenvalue group are eigenvalues.** If `f(γⁿ) = zⁿ` for every `n`, then `z`
is an eigenvalue of `γ` on a finite-dimensional subcomodule of the regular comodule containing `f`:
it is a root of the minimal polynomial of the action of `γ` there. -/
theorem exists_hasEigenvalue_of_mem_eigenvalueGroup {γ : WithConv (H →ₐ[k] k)} {z : kˣ}
    (hz : z ∈ eigenvalueGroup γ) :
    ∃ N : Subcomodule k H H, Module.Finite k N ∧
      (Comodule.basePointsRepresentation (R := k) (H := H) N γ).HasEigenvalue (z : k) := by
  obtain ⟨f, hf⟩ := hz
  obtain ⟨N, hN, hfN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) f
  have : Module.Finite k N := Module.Finite.equiv N.toSubmoduleEquiv.symm
  refine ⟨N, this, ?_⟩
  set T := Comodule.basePointsRepresentation (R := k) (H := H) N γ
  set φ : Module.Dual k N := Coalgebra.counit ∘ₗ SMulMemClass.subtype N
  have hpow (i : ℕ) : φ ((T ^ i) ⟨f, hfN⟩) = (z : k) ^ i := by
    rw [← map_pow, ← Comodule.apply_matrixCoefficient,
      Comodule.matrixCoefficient_counit_comp_subtype, ← zpow_natCast, hf, zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [Module.End.hasEigenvalue_iff_isRoot]
  have h0 := congrArg (fun A : Module.End k N ↦ φ (A ⟨f, hfN⟩)) (minpoly.aeval k T)
  simp only [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, hpow, smul_eq_mul, LinearMap.zero_apply, map_zero] at h0
  rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range]
  exact h0

end Ring

end EigenvalueGroup

section Neat

variable {k H : Type u} [Field k] [Ring H] [_root_.HopfAlgebra k H]

/-- **Neatness via the eigenvalue group.** A rational point is neat exactly when its eigenvalue
group is torsion free: the eigenvalue subgroups of `γ` on the finite-dimensional representations
are contained in the eigenvalue group, and every element of the eigenvalue group is an eigenvalue
on some finite-dimensional representation. -/
theorem isNeatPoint_iff_isMulTorsionFree_eigenvalueGroup (γ : WithConv (H →ₐ[k] k)) :
    IsNeatPoint γ ↔ IsMulTorsionFree (eigenvalueGroup γ) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  constructor
  · rintro hγ ⟨z, hz⟩ hz1 hfin
    obtain ⟨N, hN, hzN⟩ := exists_hasEigenvalue_of_mem_eigenvalueGroup hz
    have h := LinearMap.GeneralLinearGroup.isNeat_iff.mp
      ((isNeatPoint_def γ).mp hγ (FGComoduleCat.of (R := k) (C := H) N)) z
    refine hz1 (Subtype.ext (h ?_ ((eigenvalueGroup γ).subtype.isOfFinOrder hfin)))
    rw [eigenvalueSubgroup_ofLinearEquiv_pointsAction]
    refine Subgroup.subset_closure ?_
    exact (hasEigenvalue_endOfPoint_iff_basePointsRepresentation γ _).mpr hzN
  · intro h
    rw [isNeatPoint_def]
    intro M
    rw [LinearMap.GeneralLinearGroup.isNeat_iff]
    intro z hz hfin
    rw [eigenvalueSubgroup_ofLinearEquiv_pointsAction, ← SetLike.mem_coe] at hz
    have hle : Subgroup.closure
        {z : kˣ | Module.End.HasEigenvalue (Comodule.endOfPoint M γ.ofConv) (z : k)} ≤
          eigenvalueGroup γ := by
      rw [Subgroup.closure_le]
      intro w hw
      exact mem_eigenvalueGroup_of_hasEigenvalue
        ((hasEigenvalue_endOfPoint_iff_basePointsRepresentation γ _).mp hw)
    by_contra hz1
    exact h (a := ⟨z, hle hz⟩) (fun h1 ↦ hz1 (congrArg Subtype.val h1))
      ((Subgroup.subtype_injective _).isOfFinOrder_iff.mp hfin)

end Neat

section Closure

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- Evaluation at `γⁿ` on the coordinate ring of the Zariski closure of the powers of `γ`. -/
private noncomputable def closureEval (γ : WithConv (H →ₐ[k] k)) (n : ℤ) :
    (H ⧸ (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal) →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (γ ^ n).ofConv fun f hf ↦
    (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n

private theorem closureEval_mk (γ : WithConv (H →ₐ[k] k)) (n : ℤ) (f : H) :
    closureEval γ n (Ideal.Quotient.mk _ f) = (γ ^ n).ofConv f :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- Functions on the Zariski closure of the powers of `γ` are determined by their values at the
powers of `γ`. -/
private theorem closure_ext {γ : WithConv (H →ₐ[k] k)}
    {x y : H ⧸ (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal}
    (h : ∀ n, closureEval γ n x = closureEval γ n y) : x = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, HopfIdeal.mem_toIdeal, HopfIdeal.mem_vanishingIdeal_zpowers_iff]
  intro n
  rw [map_sub, ← closureEval_mk, ← closureEval_mk, h, sub_self]

/-- The class in `O(S)` of a function realizing an element of the eigenvalue group, as a monoid
homomorphism: it is the character of the closure with the given value at `γ`. -/
private noncomputable def eigenvalueGroupMonoidHom (γ : WithConv (H →ₐ[k] k)) :
    eigenvalueGroup γ →* H ⧸ (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal where
  toFun z := Ideal.Quotient.mk _ z.property.choose
  map_one' := closure_ext fun n ↦ by
    rw [closureEval_mk, (eigenvalueGroup γ).one_mem.choose_spec, map_one]
    simp
  map_mul' z w := closure_ext fun n ↦ by
    rw [map_mul, closureEval_mk, closureEval_mk, closureEval_mk,
      (z * w).property.choose_spec, z.property.choose_spec, w.property.choose_spec,
      Subgroup.coe_mul, mul_zpow, Units.val_mul]

private theorem closureEval_eigenvalueGroupMonoidHom (γ : WithConv (H →ₐ[k] k))
    (z : eigenvalueGroup γ) (n : ℤ) :
    closureEval γ n (eigenvalueGroupMonoidHom γ z) = (((z : kˣ) ^ n : kˣ) : k) := by
  rw [← z.property.choose_spec n]
  exact closureEval_mk γ n _

/-- The algebra map `k[Λ_γ] → O(S)` from the group algebra of the eigenvalue group of `γ` to the
coordinate ring of the Zariski closure `S` of the powers of `γ`, sending `z` to the class of any
function `f` with `f(γⁿ) = zⁿ` (`TauCeti.HopfAlgebra.eigenvalueGroupAlgHom_single_one`). It is
injective (`TauCeti.HopfAlgebra.eigenvalueGroupAlgHom_injective`), and bijective for semisimple
`γ` over an algebraically closed field
(`TauCeti.HopfAlgebra.eigenvalueGroupAlgHom_surjective`). -/
noncomputable def eigenvalueGroupAlgHom (γ : WithConv (H →ₐ[k] k)) :
    MonoidAlgebra k (eigenvalueGroup γ) →ₐ[k]
      H ⧸ (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal :=
  MonoidAlgebra.lift k _ (eigenvalueGroup γ) (eigenvalueGroupMonoidHom γ)

/-- The algebra map `k[Λ_γ] → O(S)` sends `z ∈ Λ_γ` to the class of any function `f` with
`f(γⁿ) = zⁿ` for every `n`. -/
theorem eigenvalueGroupAlgHom_single_one {γ : WithConv (H →ₐ[k] k)} (z : eigenvalueGroup γ)
    {f : H} (hf : ∀ n : ℤ, (γ ^ n).ofConv f = (((z : kˣ) ^ n : kˣ) : k)) :
    eigenvalueGroupAlgHom γ (MonoidAlgebra.single z 1) = Ideal.Quotient.mk _ f := by
  rw [eigenvalueGroupAlgHom, MonoidAlgebra.lift_single, one_smul]
  refine closure_ext fun n ↦ ?_
  rw [closureEval_eigenvalueGroupMonoidHom, closureEval_mk, hf]

private theorem closureEval_eigenvalueGroupAlgHom (γ : WithConv (H →ₐ[k] k))
    (p : MonoidAlgebra k (eigenvalueGroup γ)) (n : ℤ) :
    closureEval γ n (eigenvalueGroupAlgHom γ p) =
      p.coeff.sum fun z c ↦ c * (((z : kˣ) ^ n : kˣ) : k) := by
  rw [eigenvalueGroupAlgHom, MonoidAlgebra.lift_apply, map_finsuppSum]
  simp only [map_smul, closureEval_eigenvalueGroupMonoidHom, smul_eq_mul]

private theorem closureEval_eigenvalueGroupAlgHom_single (γ : WithConv (H →ₐ[k] k))
    (z : eigenvalueGroup γ) (c : k) (n : ℤ) :
    closureEval γ n (eigenvalueGroupAlgHom γ (MonoidAlgebra.single z c)) =
      c * (((z : kˣ) ^ n : kˣ) : k) := by
  rw [eigenvalueGroupAlgHom, MonoidAlgebra.lift_single, map_smul,
    closureEval_eigenvalueGroupMonoidHom, smul_eq_mul]

/-- **The characters of the closure are linearly independent.** The algebra map `k[Λ_γ] → O(S)` is
injective: the characters `n ↦ zⁿ` of `ℤ` attached to distinct `z` are linearly independent. -/
theorem eigenvalueGroupAlgHom_injective (γ : WithConv (H →ₐ[k] k)) :
    Function.Injective (eigenvalueGroupAlgHom γ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  -- The character `ofAdd n ↦ zⁿ` of `Multiplicative ℤ` attached to `z`.
  let χ : eigenvalueGroup γ → Multiplicative ℤ →* k := fun z ↦
    (Units.coeHom k).comp (zpowersHom kˣ (z : kˣ))
  have hχ : Function.Injective χ := by
    intro z w h
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    simp only [χ, MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd,
      zpow_one, Units.coeHom_apply] at h1
    exact Subtype.ext (Units.ext h1)
  have hli := (linearIndependent_monoidHom (Multiplicative ℤ) k).comp χ hχ
  rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_zero]
  refine linearIndependent_iff.mp hli p.coeff (funext fun x ↦ ?_)
  have h := congrArg (closureEval γ (Multiplicative.toAdd x)) hp
  rw [closureEval_eigenvalueGroupAlgHom, map_zero] at h
  simp only [Finsupp.sum] at h
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, χ] using h

end Closure

section Connected

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- For a semisimple point over an algebraically closed field, every function on the closure of
its powers is, on those powers, a linear combination of characters `n ↦ zⁿ` with `z` in the
eigenvalue group. -/
private theorem exists_closureEval_eigenvalueGroupAlgHom_eq [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) (f : H) :
    ∃ p : MonoidAlgebra k (eigenvalueGroup γ),
      ∀ n : ℤ, closureEval γ n (eigenvalueGroupAlgHom γ p) = (γ ^ n).ofConv f := by
  obtain ⟨N, hN, hfN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) f
  have : Module.Finite k N := Module.Finite.equiv N.toSubmoduleEquiv.symm
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) N
  set φ : Module.Dual k N := Coalgebra.counit ∘ₗ SMulMemClass.subtype N
  -- `γ` acts on `N` diagonalizably, and the claim is additive in the vector of `N`.
  have htop := Module.End.IsSemisimple.iSup_eigenspace_eq_top
    (hγ.isSemisimple_basePointsRepresentation (M := N))
  have key : ∀ x : N, ∃ p : MonoidAlgebra k (eigenvalueGroup γ),
      ∀ n : ℤ, closureEval γ n (eigenvalueGroupAlgHom γ p) = φ (ρ (γ ^ n) x) := by
    intro x
    have hx : x ∈ ⨆ μ : k, (ρ γ).eigenspace μ := htop ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, fun n ↦ by simp⟩
      -- The eigenvalue is a unit, since `γ` acts invertibly.
      have hμ : μ ≠ 0 := by
        rintro rfl
        have h : ρ γ⁻¹ (ρ γ x) = x := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rw [Module.End.mem_eigenspace_iff.mp hx, zero_smul, map_zero] at h
        exact hx0 h.symm
      have hxz : x ∈ (ρ γ).eigenspace ((Units.mk0 μ hμ : kˣ) : k) := hx
      refine ⟨MonoidAlgebra.single ⟨Units.mk0 μ hμ, mem_eigenvalueGroup_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hxz, hx0⟩)⟩ (φ x), fun n ↦ ?_⟩
      rw [closureEval_eigenvalueGroupAlgHom_single,
        basePointsRepresentation_zpow_apply_of_mem_eigenspace hxz, map_smul, smul_eq_mul,
        mul_comm]
    | zero => exact ⟨0, fun n ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, fun n ↦ by simp only [map_add, hp, hq]⟩
  obtain ⟨p, hp⟩ := key ⟨f, hfN⟩
  refine ⟨p, fun n ↦ ?_⟩
  rw [hp, ← Comodule.apply_matrixCoefficient, Comodule.matrixCoefficient_counit_comp_subtype]

/-- **Functions on the closure of a semisimple point are spanned by characters.** Over an
algebraically closed field, for semisimple `γ` the algebra map `k[Λ_γ] → O(S)` is surjective. -/
theorem eigenvalueGroupAlgHom_surjective [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) : Function.Surjective (eigenvalueGroupAlgHom γ) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hp⟩ := exists_closureEval_eigenvalueGroupAlgHom_eq hγ f
  exact ⟨p, closure_ext fun n ↦ by rw [hp, closureEval_mk]⟩

/-- **The coordinate ring of the closure of the powers of a semisimple point.** Over an
algebraically closed field, the Zariski closure `S` of the powers of a semisimple point `γ` has
coordinate ring `O(S) ≃ k[Λ_γ]`, the group algebra of the eigenvalue group of `γ`. -/
noncomputable def eigenvalueGroupAlgEquiv [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) :
    MonoidAlgebra k (eigenvalueGroup γ) ≃ₐ[k]
      H ⧸ (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal :=
  AlgEquiv.ofBijective (eigenvalueGroupAlgHom γ)
    ⟨eigenvalueGroupAlgHom_injective γ, eigenvalueGroupAlgHom_surjective hγ⟩

/-- The equivalence `k[Λ_γ] ≃ O(S)` is the algebra map
`TauCeti.HopfAlgebra.eigenvalueGroupAlgHom`. -/
@[simp]
theorem coe_eigenvalueGroupAlgEquiv [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) : ⇑(eigenvalueGroupAlgEquiv hγ) = eigenvalueGroupAlgHom γ :=
  (rfl)

/-- **A connected cyclic closure forces neatness.** If the Zariski closure of the powers of `γ` is
connected, then `γ` is neat. No semisimplicity is needed: a torsion element of the eigenvalue
group would give a nontrivial idempotent of `k[Λ_γ]`, which embeds in the reduced coordinate ring
of the closure. -/
theorem isNeatPoint_of_connectedSpace {γ : WithConv (H →ₐ[k] k)}
    [ConnectedSpace (PrimeSpectrum (H ⧸ (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal))] :
    IsNeatPoint γ := by
  have hinj := eigenvalueGroupAlgHom_injective γ
  have : ConnectedSpace (PrimeSpectrum (MonoidAlgebra k (eigenvalueGroup γ))) :=
    (eigenvalueGroupAlgHom γ).toRingHom.connectedSpace_primeSpectrum_of_injective hinj
  have : IsReduced (H ⧸ (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (HopfIdeal.isRadical_vanishingIdeal _)
  have : IsReduced (MonoidAlgebra k (eigenvalueGroup γ)) :=
    isReduced_of_injective (eigenvalueGroupAlgHom γ) hinj
  exact (isNeatPoint_iff_isMulTorsionFree_eigenvalueGroup γ).mpr
    (isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace k _)

/-- **A neat semisimple point has a geometrically connected cyclic closure.** Over an
algebraically closed field, the coordinate ring `k[Λ_γ]` of the closure of the powers of a neat
semisimple point remains a domain after every extension of scalars, since `Λ_γ` is torsion free. -/
theorem geometricallyConnected_quotient_vanishingIdeal_zpowers [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) (hneat : IsNeatPoint γ) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) := by
  have : IsMulTorsionFree (eigenvalueGroup γ) :=
    (isNeatPoint_iff_isMulTorsionFree_eigenvalueGroup γ).mp hneat
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  let e := ((Algebra.TensorProduct.congr (eigenvalueGroupAlgEquiv hγ).symm AlgEquiv.refl).trans
    (Algebra.TensorProduct.comm k _ K)).toRingEquiv.trans
      (MonoidAlgebra.scalarTensorEquiv k K).toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mpr inferInstance

/-- **Neat semisimple points are those with connected cyclic closure.** Over an algebraically
closed field, the Zariski closure of the powers of a semisimple point `γ` is geometrically
connected exactly when `γ` is neat. -/
theorem geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) :
    geometricallyConnectedCommHopfAlgProperty k
        (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
          (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) ↔
      IsNeatPoint γ := by
  refine ⟨fun h ↦ ?_, geometricallyConnected_quotient_vanishingIdeal_zpowers hγ⟩
  have := h.connectedSpace
  exact isNeatPoint_of_connectedSpace

end Connected

end HopfAlgebra

end TauCeti

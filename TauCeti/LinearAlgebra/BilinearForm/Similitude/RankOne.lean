/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-!
# Similitudes of a rank-one module with a compatible bilinear form

Let `A` be a commutative `R`-algebra with a multiplicative map `c : A →* A`, and let `B` be an
`R`-bilinear form on an `A`-module `W` with `B (a • x) y = B x (c a • y)`. A skew-hermitian space
over `R` for a CM field `F`, with `A = O_F ⊗ R` and complex conjugation `c`, gives such a form; a
compatible form need not be skew-hermitian. Multiplication by a unit `a` of `A` with
`c a * a = algebraMap R A μ` is then a similitude of `B` with multiplier `μ`. On a free module of
rank one with a right-separating form these are all the `A`-linear similitudes. So the `A`-linear
similitude group of a rank-one space is the group of the pairs `(a, μ)` of units with
`c a * a = algebraMap R A μ`.

## Main results

* `LinearMap.BilinForm.toModuleAut_mem_similitudeGroup`: multiplication by `a` is a similitude
  with multiplier `μ`, for `(a, μ)` in `TauCeti.normEqAlgebraMapSubgroup R c`.
* `LinearMap.BilinForm.normEqAlgebraMapSubgroupToSimilitudeGroup`: this multiplication as a group
  homomorphism into the similitude group of `B`; it is injective when `Aˣ` acts faithfully on `W`
  (`LinearMap.BilinForm.normEqAlgebraMapSubgroupToSimilitudeGroup_injective`).
* `LinearMap.BilinForm.mem_range_normEqAlgebraMapSubgroupToSimilitudeGroup_iff`: on a free module
  of rank one with a right-separating form, its image consists of the `A`-linear similitudes.

## Implementation notes

The construction follows the analogous one for isometries on norm-one units:
`TauCeti.normOneSubgroup`, `LinearMap.normOneSubgroupToIsometryGroup` and
`LinearMap.normOneSubgroupEquivIsometryGroup`.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Definition 3.5.1.
-/

public section

namespace LinearMap.BilinForm

section Semiring

variable {R A W : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid W]
  [Module R W] [Module A W] [IsScalarTower R A W] {c : A →* A} (B : LinearMap.BilinForm R W)

/-- If `B (a • x) y = B x (c a • y)` for all `a`, `x` and `y`, then multiplication by a unit `a`
of `A` with `c a * a = algebraMap R A μ` is a similitude of `B` with multiplier `μ`. -/
theorem toModuleAut_mem_similitudeGroup (hB : ∀ (a : A) x y, B (a • x) y = B x (c a • y))
    {p : Aˣ × Rˣ} (hp : p ∈ TauCeti.normEqAlgebraMapSubgroup R c) :
    (DistribMulAction.toModuleAut R W p.1, p.2) ∈ B.similitudeGroup R :=
  mem_similitudeGroup_iff.2 fun x y ↦ by
    rw [TauCeti.mem_normEqAlgebraMapSubgroup] at hp
    simp [Units.smul_def, hB, smul_smul, hp, algebraMap_smul]

/-- Multiplication by the first component, as a homomorphism from the pairs `(a, μ)` with
`c a * a = algebraMap R A μ` to the similitude group of a form `B` with
`B (a • x) y = B x (c a • y)`. -/
def normEqAlgebraMapSubgroupToSimilitudeGroup
    (hB : ∀ (a : A) x y, B (a • x) y = B x (c a • y)) :
    TauCeti.normEqAlgebraMapSubgroup R c →* B.similitudeGroup R :=
  MonoidHom.restrict (f := (DistribMulAction.toModuleAut R W).prodMap (MonoidHom.id Rˣ))
    (M' := (TauCeti.normEqAlgebraMapSubgroup R c).toSubmonoid)
    (N' := (B.similitudeGroup R).toSubmonoid) fun ⦃_⦄ hp ↦ B.toModuleAut_mem_similitudeGroup hB hp

/-- `normEqAlgebraMapSubgroupToSimilitudeGroup` sends `(a, μ)` to multiplication by `a`, with
multiplier `μ`. -/
@[simp]
theorem coe_normEqAlgebraMapSubgroupToSimilitudeGroup_apply
    (hB : ∀ (a : A) x y, B (a • x) y = B x (c a • y))
    (p : TauCeti.normEqAlgebraMapSubgroup R c) :
    (B.normEqAlgebraMapSubgroupToSimilitudeGroup hB p : (W ≃ₗ[R] W) × Rˣ) =
      (DistribMulAction.toModuleAut R W (p : Aˣ × Rˣ).1, (p : Aˣ × Rˣ).2) := (rfl)

/-- If `Aˣ` acts faithfully on `W`, then `normEqAlgebraMapSubgroupToSimilitudeGroup` is
injective. -/
theorem normEqAlgebraMapSubgroupToSimilitudeGroup_injective [FaithfulSMul Aˣ W]
    (hB : ∀ (a : A) x y, B (a • x) y = B x (c a • y)) :
    Function.Injective (B.normEqAlgebraMapSubgroupToSimilitudeGroup hB) :=
  MonoidHom.restrict_injective _ <| by
    rw [MonoidHom.coe_prodMap, MonoidHom.coe_id]
    refine Function.Injective.prodMap (fun a b h ↦ eq_of_smul_eq_smul (α := W) fun x ↦ ?_)
      Function.injective_id
    exact LinearEquiv.congr_fun h x

end Semiring

variable {R A W : Type*} [CommRing R] [CommSemiring A] [Algebra R A] [AddCommGroup W]
  [Module R W] [Module A W] [IsScalarTower R A W] {c : A →* A} (B : LinearMap.BilinForm R W)

/-- **Similitudes of a rank-one space.** Let `W` be a free `A`-module of rank one and `B` a
right-separating `R`-bilinear form on `W` with `B (a • x) y = B x (c a • y)`. A similitude of `B`
is multiplication by a unit `a` of `A` with `c a * a = algebraMap R A μ`, where `μ` is its
multiplier, exactly when it is `A`-linear. -/
theorem mem_range_normEqAlgebraMapSubgroupToSimilitudeGroup_iff [StrongRankCondition A]
    [Module.Free A W] (hW : Module.finrank A W = 1)
    (hB : ∀ (a : A) x y, B (a • x) y = B x (c a • y)) (hsep : B.SeparatingRight)
    {g : B.similitudeGroup R} :
    g ∈ (B.normEqAlgebraMapSubgroupToSimilitudeGroup hB).range ↔
      ∀ (a : A) x, (g : (W ≃ₗ[R] W) × Rˣ).1 (a • x) = a • (g : (W ≃ₗ[R] W) × Rˣ).1 x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨p, rfl⟩ a x
    simp [Units.smul_def, smul_smul, mul_comm]
  let f : W ≃ₗ[A] W := { (g : (W ≃ₗ[R] W) × Rˣ).1 with map_smul' := h }
  obtain ⟨u, hu⟩ := f.exists_eq_smulOfUnit_of_finrank_eq_one hW
  have hf (x : W) : (g : (W ≃ₗ[R] W) × Rˣ).1 x = (u : A) • x := by
    simpa [f] using LinearEquiv.congr_fun hu x
  have hnorm : c u * u = algebraMap R A (g : (W ≃ₗ[R] W) × Rˣ).2 :=
    (LinearEquiv.smul_id_of_finrank_eq_one hW).injective <| LinearMap.ext fun y ↦ by
      refine sub_eq_zero.1 <| hsep _ fun x ↦ ?_
      have := B.similitudeGroup_map_app R g x y
      rw [hf, hf, hB, smul_smul, Units.smul_def] at this
      simp [this]
  refine ⟨⟨(u, (g : (W ≃ₗ[R] W) × Rˣ).2), TauCeti.mem_normEqAlgebraMapSubgroup.2 hnorm⟩,
    Subtype.ext (Prod.ext (LinearEquiv.ext fun x ↦ ?_) rfl)⟩
  simp [hf, Units.smul_def]

end LinearMap.BilinForm

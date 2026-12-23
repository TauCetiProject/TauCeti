/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Similitudes of a rank-one module with a compatible bilinear form

Let `A` be a commutative `R`-algebra with a multiplicative map `c : A →* A`, and let `B` be an
`R`-bilinear form on an `A`-module `W` with `B (a • x) y = B x (c a • y)`. A skew-hermitian space
over `R` for a CM field `F`, with `A = O_F ⊗ R` and complex conjugation `c`, gives such a form; a
compatible form need not be skew-hermitian. Multiplication by a unit `a` of `A` with `c a * a = algebraMap R A μ` is then a similitude of `B`
with multiplier `μ`. On a free module of rank one with a right-separating form these are all the
`A`-linear similitudes. So the `A`-linear similitude group of a rank-one space is the group of the
pairs `(a, μ)` of units with `c a * a = algebraMap R A μ`.

## Main results

* `TauCeti.normEqAlgebraMapSubgroup`: the pairs `(a, μ)` of units with `c a * a = algebraMap R A μ`.
* `LinearMap.BilinForm.toModuleAut_mem_similitudeGroup`: multiplication by `a` is a similitude
  with multiplier `μ`.
* `LinearMap.BilinForm.normEqAlgebraMapSubgroupToSimilitudeGroup`: this multiplication as a group
  homomorphism into the similitude group of `B`; it is injective on a free module of rank one
  (`LinearMap.BilinForm.normEqAlgebraMapSubgroupToSimilitudeGroup_injective`).
* `LinearMap.BilinForm.mem_range_normEqAlgebraMapSubgroupToSimilitudeGroup_iff`: on a free module
  of rank one with a right-separating form, its image consists of the `A`-linear similitudes.
* `LinearEquiv.exists_eq_smulOfUnit_of_finrank_eq_one`: every linear automorphism of a free module
  of rank one is multiplication by a unit.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Definition 3.5.1.
-/

public section

namespace LinearEquiv

/-- Every linear automorphism of a free module of rank one over a commutative semiring with the
strong rank condition is multiplication by a unit. -/
theorem exists_eq_smulOfUnit_of_finrank_eq_one {R M : Type*} [CommSemiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M] [Module.Free R M]
    (d1 : Module.finrank R M = 1) (f : M ≃ₗ[R] M) : ∃ u : Rˣ, f = smulOfUnit u := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d1 f.toLinearMap
  obtain ⟨d, hd, -⟩ :=
    LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d1 f.symm.toLinearMap
  have hcd : c * d = 1 := (smul_id_of_finrank_eq_one d1).injective <| LinearMap.ext fun x ↦ by
    have h1 : f.symm x = d • x := by simpa using LinearMap.congr_fun hd x
    simpa [mul_smul, ← h1] using (LinearMap.congr_fun hc (f.symm x)).symm
  refine ⟨⟨c, d, hcd, by rw [mul_comm, hcd]⟩, LinearEquiv.ext fun x ↦ ?_⟩
  simpa using LinearMap.congr_fun hc x

end LinearEquiv

namespace TauCeti

variable (R : Type*) {A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (c : A →* A)

/-- The pairs `(a, μ)` of a unit `a` of `A` and a unit `μ` of `R` with
`c a * a = algebraMap R A μ`. For a CM involution `c` these are the units of `A` whose norm comes
from a unit of `R`, together with that unit. -/
def normEqAlgebraMapSubgroup : Subgroup (Aˣ × Rˣ) :=
  ((Units.map c * MonoidHom.id Aˣ).comp (MonoidHom.fst Aˣ Rˣ) /
    (Units.map (algebraMap R A : R →* A)).comp (MonoidHom.snd Aˣ Rˣ)).ker

variable {R c} in
/-- A pair `(a, μ)` of units lies in `normEqAlgebraMapSubgroup R c` exactly when
`c a * a = algebraMap R A μ`. -/
@[simp]
theorem mem_normEqAlgebraMapSubgroup {p : Aˣ × Rˣ} :
    p ∈ normEqAlgebraMapSubgroup R c ↔ c p.1 * p.1 = algebraMap R A p.2 := by
  simp [normEqAlgebraMapSubgroup, Units.ext_iff, div_eq_one]

end TauCeti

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
  (((DistribMulAction.toModuleAut R W).prodMap (MonoidHom.id Rˣ)).comp
    (Subgroup.subtype _)).codRestrict _ fun p ↦ B.toModuleAut_mem_similitudeGroup hB p.property

/-- `normEqAlgebraMapSubgroupToSimilitudeGroup` sends `(a, μ)` to multiplication by `a`, with
multiplier `μ`. -/
@[simp]
theorem coe_normEqAlgebraMapSubgroupToSimilitudeGroup_apply
    (hB : ∀ (a : A) x y, B (a • x) y = B x (c a • y))
    (p : TauCeti.normEqAlgebraMapSubgroup R c) :
    (B.normEqAlgebraMapSubgroupToSimilitudeGroup hB p : (W ≃ₗ[R] W) × Rˣ) =
      (DistribMulAction.toModuleAut R W (p : Aˣ × Rˣ).1, (p : Aˣ × Rˣ).2) := (rfl)

/-- On a free module of rank one, `normEqAlgebraMapSubgroupToSimilitudeGroup` is injective. -/
theorem normEqAlgebraMapSubgroupToSimilitudeGroup_injective [StrongRankCondition A]
    [Module.Free A W] (hW : Module.finrank A W = 1)
    (hB : ∀ (a : A) x y, B (a • x) y = B x (c a • y)) :
    Function.Injective (B.normEqAlgebraMapSubgroupToSimilitudeGroup hB) := by
  intro p q h
  have h' := congrArg (fun g : B.similitudeGroup R ↦ (g : (W ≃ₗ[R] W) × Rˣ)) h
  simp only [coe_normEqAlgebraMapSubgroupToSimilitudeGroup_apply, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext (Units.ext ((LinearEquiv.smul_id_of_finrank_eq_one hW).injective
    (LinearMap.ext fun x ↦ ?_))) h'.2)
  simpa [Units.smul_def] using LinearEquiv.congr_fun h'.1 x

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

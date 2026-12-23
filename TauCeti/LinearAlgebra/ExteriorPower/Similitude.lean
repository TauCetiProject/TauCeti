/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Volume
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.LinearAlgebra.ExteriorPower.Kernel

/-!
# Similitudes on exterior powers

Let `B : M →ₛₗ[σ] M →ₗ[R] R` be a `σ`-sesquilinear form on a module `M` over a commutative ring
`R`, and let `S` be a commutative monoid of multipliers acting on `R`. A similitude of `B`
with multiplier in `S` (an element of `LinearMap.similitudeGroup`) is a pair `(g, ν)` of a linear
automorphism `g` of `M` and a unit `ν` of `S` with `B (g x) (g y) = ν • B x y`. For a Hermitian
form on a module over a quadratic étale algebra `E/F` with its involution `σ`, taking `S = F`
gives the unitary similitude group `GU_E(M)`.

This file records how similitudes interact with the exterior Gram forms
`LinearMap.sesqExteriorPower` and with the volume `LinearMap.sesqVolume`:

* the induced automorphism `⋀ⁿ g` is a similitude of `B.sesqExteriorPower n` with multiplier
  `ν ^ n`, and `(g, ν) ↦ (⋀ⁿ g, ν ^ n)` is a group homomorphism between the similitude groups;
* in degree two its kernel is central in rank at least three. When the multiplier group acts
  faithfully, the kernel on the even-rank locus `det g = ν ^ 2` consists precisely of scalar
  actions by square roots of unity. These can include more than the two signs over a split
  algebra;
* on a finite free module whose form has a volume that is not a zero divisor (for instance a
  nondegenerate form over a field), every similitude satisfies the determinant norm identity
  `σ (det g) * det g = ν ^ finrank R M`. For `E/F` quadratic this is `N_{E/F} (det g) = ν ^ n`:
  the multiplier determines the norm of the determinant, though not the determinant itself.

In rank four and degree two, the homomorphism is the map `g ↦ ⋀² g`, with multiplier `ν ^ 2`, from
the unitary similitude group of a Hermitian space to the similitude group of the Hermitian form
induced on its second exterior power; this is the map underlying the exceptional isogeny of
Ichino and Prasanna.

## Main definitions

* `LinearMap.similitudeExteriorPowerHom`: the homomorphism `(g, ν) ↦ (⋀ⁿ g, ν ^ n)` from the
  similitude group of `B` to that of `B.sesqExteriorPower n`.

## Main results

* `LinearMap.coe_similitudeExteriorPowerHom`: the action and the multiplier of the image.
* `LinearMap.mem_ker_similitudeExteriorPowerHom_two_iff`,
  `LinearMap.ker_similitudeExteriorPowerHom_two_le_center`,
  `LinearMap.mem_ker_similitudeExteriorPowerHom_two_iff_of_det_eq`: the kernel in degree two.
* `LinearMap.similitudeGroup_apply_det_mul_det`: the determinant norm identity
  `σ (det g) * det g = ν ^ finrank R M` for the similitude group.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, §5.1
  (Proposition 5.1) and §5.2, Proposition 5.6, equations (5.7)–(5.10).
-/

public section

noncomputable section

open Module

namespace LinearMap

variable {R M : Type*} [CommRing R] {σ : R →+* R} [AddCommGroup M] [Module R M]

section Hom

variable (B : M →ₛₗ[σ] M →ₗ[R] R) (S : Type*) [CommMonoid S] [DistribMulAction S R]
  [IsScalarTower S R R]

/-- **Exterior powers of similitudes**: the homomorphism `(g, ν) ↦ (⋀ⁿ g, ν ^ n)` from the
similitude group of `B` to the similitude group of its `n`-th exterior Gram form
`B.sesqExteriorPower n`. That `⋀ⁿ g` scales `B.sesqExteriorPower n` by `ν ^ n` is
`LinearMap.sesqExteriorPower_map_map_of_similitude`. The multiplier may come from a smaller ring
of scalars, as for a Hermitian form over a quadratic extension. -/
def similitudeExteriorPowerHom (n : ℕ) :
    B.similitudeGroup S →* (B.sesqExteriorPower n).similitudeGroup S where
  toFun g := ⟨(g.val.1.exteriorPower n, g.val.2 ^ n), by
    rw [mem_similitudeGroup_iff]
    intro x y
    simp only [← LinearEquiv.coe_toLinearMap, LinearEquiv.exteriorPower_toLinearMap]
    exact sesqExteriorPower_map_map_of_similitude (f := g.val.1.toLinearMap)
      (B.similitudeGroup_map_app S g) n x y⟩
  map_one' := Subtype.ext <| Prod.ext (LinearEquiv.exteriorPower_refl n) (one_pow n)
  map_mul' g h := Subtype.ext <| Prod.ext
    (h.val.1.exteriorPower_trans g.val.1 n) (mul_pow g.val.2 h.val.2 n)

/-- The image of a similitude `(g, ν)` under `LinearMap.similitudeExteriorPowerHom` is
`(⋀ⁿ g, ν ^ n)`. -/
@[simp]
theorem coe_similitudeExteriorPowerHom (n : ℕ) (g : B.similitudeGroup S) :
    (B.similitudeExteriorPowerHom S n g : (⋀[R]^n M ≃ₗ[R] ⋀[R]^n M) × Sˣ) =
      ((g : (M ≃ₗ[R] M) × Sˣ).1.exteriorPower n, (g : (M ≃ₗ[R] M) × Sˣ).2 ^ n) :=
  (rfl)

/-- In rank at least three the kernel on the exterior square consists of scalar actions
squaring to one whose multiplier also squares to one. Both conditions matter for the zero
form, where the multiplier is independent of the action. -/
theorem mem_ker_similitudeExteriorPowerHom_two_iff {ι : Type*} (b : Basis ι R M)
    (hι : 3 ≤ ENat.card ι) (g : B.similitudeGroup S) :
    g ∈ (B.similitudeExteriorPowerHom S 2).ker ↔
      (∃ c : R, c ^ 2 = 1 ∧ g.val.1.toLinearMap = c • LinearMap.id) ∧ g.val.2 ^ 2 = 1 := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_similitudeExteriorPowerHom, OneMemClass.coe_one,
    Prod.mk.injEq, Prod.fst_one, Prod.snd_one]
  rw [← LinearEquiv.toLinearMap_injective.eq_iff, LinearEquiv.exteriorPower_toLinearMap,
    LinearEquiv.one_eq_refl, LinearEquiv.refl_toLinearMap, b.exteriorPower_map_eq_id_iff hι]

/-- The exterior-square homomorphism has central kernel in rank at least three. -/
theorem ker_similitudeExteriorPowerHom_two_le_center {ι : Type*} (b : Basis ι R M)
    (hι : 3 ≤ ENat.card ι) :
    (B.similitudeExteriorPowerHom S 2).ker ≤ Subgroup.center (B.similitudeGroup S) := by
  intro g hg
  obtain ⟨⟨c, _, hc⟩, _⟩ := (B.mem_ker_similitudeExteriorPowerHom_two_iff S b hι g).mp hg
  refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext (Prod.ext ?_ (mul_comm h.val.2 g.val.2))
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [Subgroup.coe_mul, Prod.fst_mul, mul_apply_eq_comp]
  simp only [← LinearEquiv.coe_toLinearMap, hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- On the locus `det g = ν ^ 2` in even rank at least four, the exterior-square kernel
consists exactly of scalar actions by square roots of unity. The determinant condition
makes the square of the multiplier automatic, even over rings with zero divisors. -/
theorem mem_ker_similitudeExteriorPowerHom_two_iff_of_det_eq [Module.Free R M]
    [FaithfulSMul Sˣ R] (hr : 3 ≤ finrank R M) (heven : Even (finrank R M))
    (g : B.similitudeGroup S) (hd : LinearMap.det g.val.1.toLinearMap = g.val.2 ^ 2 • (1 : R)) :
    g ∈ (B.similitudeExteriorPowerHom S 2).ker ↔
      ∃ c : R, c ^ 2 = 1 ∧ g.val.1.toLinearMap = c • LinearMap.id := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp at hr
  have := Module.finite_of_finrank_pos (R := R) (M := M) (by omega)
  have hι : 3 ≤ ENat.card (Fin (finrank R M)) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hr
  rw [B.mem_ker_similitudeExteriorPowerHom_two_iff S (Module.finBasis R M) hι]
  refine and_iff_left_of_imp ?_
  rintro ⟨c, hc, hact⟩
  obtain ⟨n, hn⟩ := heven.two_dvd
  simp only [hact, LinearMap.det_smul, LinearMap.det_id, hn, pow_mul, hc, one_pow, mul_one] at hd
  exact eq_of_smul_eq_smul (α := R) fun x ↦ by rw [← smul_one_mul, ← hd, one_mul, one_smul]

end Hom

section Algebra

variable {B : M →ₛₗ[σ] M →ₗ[R] R} {S : Type*} [CommSemiring S] [Algebra S R]

/-- **The determinant norm identity for similitudes**: on a finite free module whose form `B` has
a volume that is not a zero divisor, every similitude `(g, ν)` of `B` with multiplier in `S`
satisfies `σ (det g) * det g = ν ^ finrank R M`. For a nondegenerate Hermitian form over a
quadratic extension `E/F` with `S = F`, this is `N_{E/F} (det g) = ν ^ finrank E M`. -/
theorem similitudeGroup_apply_det_mul_det [Module.Free R M]
    {d : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R} (hd : B.sesqVolume d ∈ nonZeroDivisors R)
    (g : B.similitudeGroup S) :
    σ (LinearMap.det ((g : (M ≃ₗ[R] M) × Sˣ).1 : M →ₗ[R] M)) *
        LinearMap.det ((g : (M ≃ₗ[R] M) × Sˣ).1 : M →ₗ[R] M) =
      algebraMap S R (g : (M ≃ₗ[R] M) × Sˣ).2 ^ Module.finrank R M := by
  simpa using apply_det_mul_det_of_similitude (S := R)
    (isRegular_iff_mem_nonZeroDivisors.mpr hd).right
    (B.similitudeGroup_map_app_eq_algebraMap_mul g)

end Algebra

end LinearMap

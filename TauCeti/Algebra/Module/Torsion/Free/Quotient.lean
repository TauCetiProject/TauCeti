/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.Finite

/-!
# The free quotient of a module

Let `R` be a principal ideal domain and `M` an `R`-module. Suppose that a free module `R^ι` of
finite rank embeds into `M` with cokernel of finite exponent: some nonzero `r ∈ R` carries all of
`M` into the image. Then `M` modulo its torsion is free of rank `#ι`, that is
`M ⧸ torsion R M ≃ R^ι`. No finiteness of `M` is assumed: multiplication by `r` embeds
`M ⧸ torsion R M` into `R^ι`, which already makes it finitely generated.

This is how the rank of a module is computed from an explicit lattice of finite index, for
instance the rank `[L : ℚ_p] + 1` of the `p`-adic completion of the multiplicative group of a
`p`-adic field from the logarithm on its deep units.

For a finitely generated module `M` over a principal ideal domain, `M ⧸ torsion R M` is free of
finite rank, and two facts let it stand in for `M`. Linear maps into a torsion-free module do not
see the torsion of `M`, so they are the linear maps out of `M ⧸ torsion R M`; and multiplication
by a suitable nonzero divisor `a` on `M` factors through `M ⧸ torsion R M`, so that over a
principal ideal domain `a` annihilates the `Ext` groups of positive degree out of `M`. Together
with Mathlib's `dualTensorHom_bijective` for finite free modules, the first gives
`Hom(M, R) ⊗ N = Hom(M, N)` for a torsion-free `N`, even though `M` may have torsion. Since
`M ⧸ torsion R M` is projective, a linear map out of `M` that kills its torsion lifts along every
surjection.

## Main results

* `TauCeti.nonempty_quotient_torsion_linearEquiv_of_injective_of_smul_mem_range`: if
  `f : R^ι → M` is injective and `r • M ⊆ range f` for some `r ≠ 0`, then `M ⧸ torsion R M ≃ R^ι`.
* `TauCeti.bijective_lcomp_mkQ_torsion`: linear maps into a torsion-free module are the linear
  maps out of `M ⧸ torsion R M`.
* `TauCeti.exists_comp_mkQ_torsion_eq_smul`: for finitely generated `M` over a Noetherian ring,
  multiplication by some nonzero divisor factors through `M ⧸ torsion R M`.
* `TauCeti.exists_comp_eq_of_torsion_le_ker`: for finitely generated `M` over a principal ideal
  domain, a linear map killing the torsion of `M` lifts along every surjection.
* `TauCeti.dualTensorHom_bijective_of_isTorsionFree`: for finitely generated `M` over a principal
  ideal domain and torsion-free `N`, `dualTensorHom : Dual R M ⊗ N → (M →ₗ[R] N)` is bijective.
* `TauCeti.dualTensorHom_injective_of_isFractionRing`: for arbitrary `M` over a commutative ring
  `R` with total fraction ring `K`, `dualTensorHom : Dual R M ⊗ K → (M →ₗ[R] K)` is injective.
-/

public section

namespace TauCeti

open _root_.Submodule

variable {R M ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Finite ι]

/-- Over a principal ideal domain `R`, if an injective linear map `f : R^ι → M` has cokernel
killed by some nonzero `r ∈ R`, then `M` modulo its torsion is free on `ι`. -/
theorem nonempty_quotient_torsion_linearEquiv_of_injective_of_smul_mem_range
    {f : (ι → R) →ₗ[R] M} (hf : Function.Injective f) {r : R} (hr : r ≠ 0)
    (hrf : ∀ x, r • x ∈ LinearMap.range f) :
    Nonempty ((M ⧸ torsion R M) ≃ₗ[R] (ι → R)) := by
  -- `φ x = f⁻¹ (r • x)`; it kills the torsion of `M`, and `φ ∘ f = r • id`.
  let φ : M →ₗ[R] (ι → R) := (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
    (r • LinearMap.id).codRestrict (LinearMap.range f) hrf
  have hφ (x : M) : f (φ x) = r • x := by
    simp [φ]
  have hφf (y : ι → R) : φ (f y) = r • y := hf (by rw [hφ, map_smul])
  have hr0 : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr
  -- `φ` descends to an injection `M ⧸ torsion R M → R^ι`, so that quotient is finite free of
  -- rank at most `#ι`; `f` descends to an injection the other way.
  let h := (torsion R M).liftQ φ φ.torsion_le_ker
  have hh : Function.Injective h := by
    refine (injective_iff_map_eq_zero h).mpr fun q hq ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [liftQ_apply] at hq
      rw [Quotient.mk_eq_zero]
      exact ⟨⟨r, hr0⟩, by rw [Submonoid.smul_def, ← hφ, hq, map_zero]⟩
  have hg : Function.Injective ((torsion R M).mkQ ∘ₗ f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ker_mkQ, eq_bot_iff,
      ← isTorsionFree_iff_torsion_eq_bot.mp inferInstance]
    exact (Submodule.comap_torsion_of_comp_eq_smul hr0 hφf).le
  have : Module.Finite R (M ⧸ torsion R M) := .of_injective h hh
  exact ⟨LinearEquiv.ofFinrankEq _ _ (le_antisymm (LinearMap.finrank_le_finrank_of_injective hh)
    (LinearMap.finrank_le_finrank_of_injective hg))⟩

section TorsionFreeQuotient

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Precomposition with the quotient map `M → M ⧸ torsion R M` identifies the linear maps out of
`M ⧸ torsion R M` with the linear maps out of `M`, when the target `N` is torsion-free: a linear
map into `N` vanishes on the torsion of `M`. -/
theorem bijective_lcomp_mkQ_torsion [Module.IsTorsionFree R N] :
    Function.Bijective ((torsion R M).mkQ.lcomp R N) :=
  ⟨fun _ _ h ↦ linearMap_qext _ h, fun f ↦ ⟨(torsion R M).liftQ f f.torsion_le_ker, by ext; simp⟩⟩

open scoped nonZeroDivisors in
/-- **Multiplication by a nonzero divisor factors through the torsion-free quotient.** For a
finitely generated module `M` over a Noetherian ring `R`, some `a ∈ R⁰` annihilates the torsion of
`M`, so multiplication by `a` on `M` factors through `M ⧸ torsion R M`. Over a principal ideal
domain that quotient is free (`Module.free_of_finite_type_torsion_free'`), so `a • id` factors
through a free module; for a finitely generated abelian group, `a` can be the exponent of its
torsion subgroup. -/
theorem exists_comp_mkQ_torsion_eq_smul [IsNoetherianRing R] [Module.Finite R M] :
    ∃ a ∈ R⁰, ∃ g : (M ⧸ torsion R M) →ₗ[R] M, g ∘ₗ (torsion R M).mkQ = a • LinearMap.id := by
  obtain ⟨a, ha, hT⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite (R := R)
    (M := torsion R M) (S := R⁰) torsion_isTorsion
  exact ⟨a, ha, (torsion R M).liftQ (a • LinearMap.id) fun x hx ↦ by simpa using @hT ⟨x, hx⟩,
    by ext; simp⟩

/-- **Lifting maps that kill torsion.** Let `M` be a finitely generated module over a principal
ideal domain `R`. A linear map `φ : M → Q` that vanishes on the torsion of `M` lifts along every
surjection `g : N → Q`: it factors through `M ⧸ torsion R M`, which is free
(`Module.free_of_finite_type_torsion_free'`), hence projective. For instance a homomorphism from a
finitely generated abelian group to `ℚ ⧸ ℤ` that kills torsion lifts to `ℚ`. -/
theorem exists_comp_eq_of_torsion_le_ker [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R M] {Q : Type*} [AddCommGroup Q] [Module R Q] {g : N →ₗ[R] Q}
    (hg : Function.Surjective g) {φ : M →ₗ[R] Q} (hφ : torsion R M ≤ LinearMap.ker φ) :
    ∃ ψ : M →ₗ[R] N, g ∘ₗ ψ = φ := by
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property g ((torsion R M).liftQ φ hφ) hg
  exact ⟨ψ ∘ₗ (torsion R M).mkQ, by rw [← LinearMap.comp_assoc, hψ, liftQ_mkQ]⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R N]

open Module in
/-- **`dualTensorHom` for a finitely generated module over a principal ideal domain**: if `M` is
finitely generated and `N` is torsion-free, `dualTensorHom : Dual R M ⊗[R] N → (M →ₗ[R] N)` is
bijective, although `M` may have torsion. Neither side sees the torsion of `M`
(`TauCeti.bijective_lcomp_mkQ_torsion`), and `M ⧸ torsion R M` is finite free, where Mathlib's
`dualTensorHom_bijective` applies. For instance `Hom(A, ℤ) ⊗ ℚ = Hom(A, ℚ)` for a finitely
generated abelian group `A`. -/
theorem dualTensorHom_bijective_of_isTorsionFree : Function.Bijective (dualTensorHom R M N) := by
  have he : Function.Bijective ((torsion R M).mkQ.dualMap.rTensor N) :=
    ((LinearEquiv.ofBijective _ (bijective_lcomp_mkQ_torsion (N := R))).rTensor N).bijective
  refine (Function.Bijective.of_comp_iff _ he).mp ?_
  rw [← LinearMap.coe_comp, dualTensorHom_comp_rTensor_dualMap, LinearMap.coe_comp]
  exact bijective_lcomp_mkQ_torsion.comp dualTensorHom_bijective

end TorsionFreeQuotient

/-- **`dualTensorHom` into a total fraction ring is injective**: for an arbitrary module `M` over
`R` and the total fraction ring `K` of `R`, the map `Dual R M ⊗[R] K → (M →ₗ[R] K)` is injective.
For instance `Hom(A, ℤ) ⊗ ℚ` embeds in `Hom(A, ℚ)` for every abelian group `A`. When `R` is a
principal ideal domain and `M` is finitely generated the map is bijective
(`TauCeti.dualTensorHom_bijective_of_isTorsionFree`). -/
theorem dualTensorHom_injective_of_isFractionRing (R M K : Type*) [CommRing R] [AddCommMonoid M]
    [Module R M] [CommRing K] [Algebra R K] [IsFractionRing R K] :
    Function.Injective (dualTensorHom R M K) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  let e := TensorProduct.comm R (Module.Dual R M) K
  -- Clear denominators: `s • x = f ⊗ 1` with `s` a nonzero divisor of `R`.
  obtain ⟨⟨f, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
    (TensorProduct.mk R K (Module.Dual R M) 1) (e x)
  have hs' : s.val • x = f ⊗ₜ[R] (1 : K) := e.injective ((map_smul e s.val x).trans hs)
  have hf : f = 0 := LinearMap.ext fun m ↦ IsFractionRing.injective R K <| by
    have h := LinearMap.congr_fun (congrArg (dualTensorHom R M K) hs') m
    rw [map_smul, hx, dualTensorHom_apply, Algebra.smul_def, mul_one] at h
    simpa using h.symm
  rw [hf, TensorProduct.zero_tmul] at hs'
  exact e.injective (IsLocalizedModule.smul_injective
    (TensorProduct.mk R K (Module.Dual R M) 1) s
      ((map_smul e s.val x).symm.trans (by rw [hs']; simp)))

end TauCeti

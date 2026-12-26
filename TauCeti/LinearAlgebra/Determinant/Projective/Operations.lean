/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.LinearAlgebra.Charpoly.Comp
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.Projection.LeftInverse
import TauCeti.LinearAlgebra.Pi

/-!
# Determinants of products, transposes and composites on finite projective modules

The determinant `LinearMap.projectiveDet` of an endomorphism of a finite projective module is
computed through any splitting `π ∘ σ = id` off a free module of finite rank. Products of
splittings split products, and transposes of a splitting split the dual module, so:

* `LinearMap.projectiveDet_prodMap`: `det (f × g) = det f * det g`;
* `LinearMap.projectiveDet_piMap`: `det (∏ i, f i) = ∏ i, det (f i)`;
* `LinearMap.projectiveDet_dualMap`: `det fᵗ = det f`.

These extend `LinearMap.det_prodMap`, `LinearMap.det_piMap` and `LinearMap.det_dualMap` from free to
projective modules.

On a module of constant rank `d` the multiplication by `c` has determinant `c ^ d`
(`LinearMap.projectiveDet_smul_id`). Without this hypothesis its determinant still divides a power
of `c` (`LinearMap.exists_projectiveDet_smul_one_dvd_pow`).

For linear maps `f : M → N` and `g : N → M` between modules of equal rank at every prime, the
endomorphisms `g ∘ f` of `M` and `f ∘ g` of `N` have the same determinant
(`LinearMap.projectiveDet_comp_comm`). After localizing at a maximal ideal, `M` and `N` are free of
equal rank, and the two endomorphisms have the same characteristic polynomial
(`LinearMap.charpoly_comp_comm`).
Without equal ranks it fails: for `M = 0` and `N = R ≠ 0` the two determinants are `1` and `0`.

A semilinear equivalence `M ≃ M'` over a ring isomorphism `σ : R ≃ R'` carries the determinant over
`R` to the determinant over `R'` (`LinearMap.projectiveDet_eq_of_semilinearEquiv`). For instance,
over a commutative ring the determinant does not depend on whether a module is regarded as a left or
as a right module.
-/

public section

open Module

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Finite R M] [Module.Projective R M]

/-- **The determinant of a product** of endomorphisms of finite projective modules is the product
of the determinants. -/
@[simp]
theorem projectiveDet_prodMap [Module.Finite R N] [Module.Projective R N] (f : Module.End R M)
    (g : Module.End R N) : projectiveDet (f.prodMap g) = projectiveDet f * projectiveDet g := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨n', π', σ', -, -, h'⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  have hp : (π.prodMap π') ∘ₗ (σ.prodMap σ') = id := by
    rw [prodMap_comp, h, h', prodMap_id]
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ hp, projectiveDet_eq_det_of_comp_eq_id π σ h,
    projectiveDet_eq_det_of_comp_eq_id π' σ' h', ← det_prodMap]
  refine congrArg LinearMap.det ?_
  ext <;> simp

/-- **The determinant of a coordinatewise endomorphism** of a finite product of finite projective
modules is the product of the determinants. -/
@[simp]
theorem projectiveDet_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)]
    [∀ i, Module.Projective R (M i)] (f : ∀ i, Module.End R (M i)) :
    projectiveDet (piMap f) = ∏ i, projectiveDet (f i) := by
  choose n π σ _ _ h using fun i ↦ Module.Finite.exists_comp_eq_id_of_projective R (M i)
  have hp : piMap π ∘ₗ piMap σ = id := LinearMap.ext fun x ↦ funext fun i ↦ by
    simpa using LinearMap.congr_fun (h i) (x i)
  simp_rw [projectiveDet_eq_det_of_comp_eq_id _ _ hp,
    fun i ↦ projectiveDet_eq_det_of_comp_eq_id (π i) (σ i) (h i), ← det_piMap]
  exact congrArg LinearMap.det (LinearMap.ext fun x ↦ funext fun i ↦ by simp)

/-- **The determinant of the transpose** of an endomorphism of a finite projective module is its
determinant. -/
@[simp]
theorem projectiveDet_dualMap (f : Module.End R M) : projectiveDet f.dualMap = projectiveDet f := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hd : σ.dualMap ∘ₗ π.dualMap = id := by
    ext φ x
    simpa using congrArg φ (LinearMap.congr_fun h x)
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ hd, projectiveDet_eq_det_of_comp_eq_id π σ h,
    ← det_dualMap (σ ∘ₗ f ∘ₗ π + (1 - σ ∘ₗ π))]
  congr 1
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  simp

variable (R M) in
/-- The determinant of the multiplication by `c` on a finite projective module divides a power of
`c`. The rank of the module need not be constant. -/
theorem exists_projectiveDet_smul_one_dvd_pow (c : R) :
    ∃ k : ℕ, projectiveDet (c • (1 : Module.End R M)) ∣ c ^ k := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  -- The multiplication by `c` on `M`, extended by the identity to the complement of `M` in `R ^ n`,
  -- composes with its analogue for the complement to the multiplication by `c` on `R ^ n`.
  let e : Module.End R (Fin n → R) := σ ∘ₗ π
  have he : IsIdempotentElem e := isIdempotentElem_comp_of_comp_eq_id h
  have hc : σ ∘ₗ (c • (1 : Module.End R M)) ∘ₗ π = c • e := by
    ext
    simp [e]
  have hmul : (c • e + (1 - e)) * (e + c • (1 - e)) = c • 1 := by
    simpa [← smul_add] using he.smul_add_smul_one_sub_mul_smul_add_smul_one_sub c 1 1 c
  refine ⟨Module.finrank R (Fin n → R), LinearMap.det (e + c • (1 - e)), ?_⟩
  rw [projectiveDet_eq_det_of_comp_eq_id π σ h, hc, ← map_mul, hmul, det_smul, map_one, mul_one]

open TensorProduct in
/-- **The determinants of `g ∘ f` and `f ∘ g` agree** for linear maps `f : M → N` and `g : N → M`
between finite projective modules of equal rank at every prime. -/
theorem projectiveDet_comp_comm [Module.Finite R N] [Module.Projective R N]
    (h : rankAtStalk (R := R) M = rankAtStalk N) (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    projectiveDet (g ∘ₗ f) = projectiveDet (f ∘ₗ g) := by
  refine Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have : Module.Free A (A ⊗[R] N) := Module.free_of_flat_of_isLocalRing
  have hr : finrank A (A ⊗[R] M) = finrank A (A ⊗[R] N) := by
    simpa only [rankAtStalk_eq_finrank_tensorProduct] using congrFun h ⟨P, inferInstance⟩
  simp only [Algebra.linearMap_apply, ← projectiveDet_baseChange, baseChange_comp]
  rw [projectiveDet_eq_det, projectiveDet_eq_det, det_eq_of_charpoly_eq (charpoly_comp_comm _ _ hr)]

open TensorProduct in
/-- **The determinant and change of coefficients along a ring isomorphism.** Let `σ : R ≃ R'` and
let `e : M ≃ M'` be a `σ`-semilinear equivalence between a finite projective `R`-module and a finite
projective `R'`-module. If `e` intertwines the endomorphisms `f` and `g`, then `det g = σ (det f)`.
The conjugate `g` of `f` by a linear equivalence is the case `σ = id`
(`LinearMap.projectiveDet_conj`). -/
theorem projectiveDet_eq_of_semilinearEquiv {R R' M M' : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup M'] [Module R' M'] [Module.Finite R' M'] [Module.Projective R' M']
    {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : M ≃ₛₗ[σ] M') (f : Module.End R M) (g : Module.End R' M')
    (h : ∀ x, g (e x) = e (f x)) : projectiveDet g = σ (projectiveDet f) := by
  let := σ.toAlgebra
  let := Module.compHom M' σ
  have : IsScalarTower R R' M' := .of_algebraMap_smul fun _ _ ↦ rfl
  let e₁ : M →ₗ[R] M' := { e with map_smul' := fun r x ↦ e.map_smulₛₗ r x }
  have he₁ (x : M) : e₁.liftBaseChange R' (1 ⊗ₜ x) = e x :=
    (LinearMap.liftBaseChange_tmul ..).trans (one_smul R' _)
  have hs : Function.Surjective (TensorProduct.mk R R' M 1) :=
    TensorProduct.mk_surjective R M R' fun r ↦ ⟨σ' r, RingHomInvPair.comp_apply_eq₂⟩
  have hb : Function.Bijective (e₁.liftBaseChange R') := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦
      ⟨1 ⊗ₜ e.symm y, by rw [he₁, e.apply_symm_apply]⟩⟩
    obtain ⟨x, rfl⟩ := hs z
    rw [TensorProduct.mk_apply, he₁, e.map_eq_zero_iff] at hz
    rw [hz, map_zero]
  let E := LinearEquiv.ofBijective _ hb
  have hE : g = (E : R' ⊗[R] M →ₗ[R'] M') ∘ₗ f.baseChange R' ∘ₗ (E.symm : M' →ₗ[R'] _) := by
    rw [← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm]
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    ext x
    exact (congrArg g (he₁ x)).trans ((h x).trans (he₁ (f x)).symm)
  rw [hE, projectiveDet_conj, projectiveDet_baseChange, RingHom.algebraMap_toAlgebra]

end LinearMap

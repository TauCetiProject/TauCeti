/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.Module.LocalizedModule.Basic
import Mathlib.Tactic.Module

/-!
# Localizations of modules away from an element

Let `φ : N → N_f` be a localization of a module away from `f`. If an element `σ` of `N_f` is
written as `x / fᵏ`, then annihilation of `x` by a power of `f g` transfers to annihilation of
`σ` by the same power of `g`, because the factor `f` is invertible on `N_f`. On `Spec R` this says
that a section of `M^~` over `D(f)` vanishing on `D(f g)` is killed by a power of `g`.

If multiplication by `r : R` is bijective on an `R`-module `M`, then every power of `r` acts
invertibly. Consequently the identity of `M` is a localization map at the powers of `r`, and `M`
inherits a module structure over every localization `E` of `R` away from `r`. This is useful when a
module is described by divisibility rather than by an existing action of the localized ring; in
particular, for `R = ℤ` it turns a uniquely `r`-divisible abelian group into a module over
`ℤ[r⁻¹]`.

## Main statements

* `IsLocalizedModule.Away.pow_smul_eq_zero_of_pow_smul_eq`: if `fᵏ σ = φ x` and `(f g)ⁿ x = 0`,
  then `gⁿ σ = 0`.
* `IsLocalizedModule.Away.eq_zero_iff`: `φ x = 0` exactly when a power of `f` kills `x`.
* `IsLocalizedModule.Away.eventually_pow_smul_eq_zero`,
  `IsLocalizedModule.Away.eventually_exists_pow_smul_eq`: the eventual forms of `eq_zero_iff` and
  of `IsLocalizedModule.Away.surj`: they hold for all large enough powers of `f`, so that a common
  power can be chosen for finitely many elements.
* `IsLocalizedModule.injective_of_isSMulRegular_powers`: `l : M →ₗ[R] Mᵣ` is injective when `r` is
  `M`-regular.
* `TauCeti.isLocalizedModule_id_of_bijective_smul` (in `LocalizedModule/Basic.lean`): if every
  element of a submonoid `S` acts bijectively, the identity is a localization map at `S`.
* `Function.Bijective.isLocalizedModule_id_powers`: if multiplication by `r` is bijective, the
  identity is a localization map at the powers of `r`.
* `Function.Bijective.localizationAwayModule`: the induced module structure over a localization
  `E` of `R` away from `r`, extending the original action by
  `Function.Bijective.isScalarTower_localizationAwayModule`.
* `TauCeti.bijective_smul_of_localizationAwayModule`: conversely, multiplication by `r` is bijective
  on any module over such an `E` extending the `R`-action.
-/

public section

namespace IsLocalizedModule.Away

variable {A N N' : Type*} [CommSemiring A] [AddCommMonoid N] [Module A N] [AddCommMonoid N']
  [Module A N'] {f g : A} (φ : N →ₗ[A] N') [IsLocalizedModule.Away f φ]

/-- Clearing denominators in a localization `φ : N → N_f`: if `fᵏ σ = φ x` and `(f g)ⁿ` kills `x`,
then `gⁿ` kills `σ`. -/
theorem pow_smul_eq_zero_of_pow_smul_eq {x : N} {σ : N'} {k n : ℕ} (hk : f ^ k • σ = φ x)
    (hn : (f * g) ^ n • x = 0) : g ^ n • σ = 0 := by
  refine IsLocalizedModule.smul_injective φ ⟨f ^ (n + k), pow_mem (Submonoid.mem_powers f) _⟩ ?_
  simp only [Submonoid.mk_smul, smul_zero]
  have h : f ^ (n + k) • g ^ n • σ = (f * g) ^ n • f ^ k • σ := by module
  rw [h, hk, ← map_smul, hn, map_zero]

/-- In a localization `φ : N → N_f`, an element maps to zero exactly when a power of `f` kills
it. -/
theorem eq_zero_iff {x : N} : φ x = 0 ↔ ∃ n : ℕ, f ^ n • x = 0 :=
  (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) φ).trans
    ⟨fun ⟨⟨_, n, rfl⟩, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨⟨_, n, rfl⟩, h⟩⟩

/-- In a localization `φ : N → N_f`, an element sent to zero is killed by every large enough power
of `f`. -/
theorem eventually_pow_smul_eq_zero {x : N} (hx : φ x = 0) :
    ∀ᶠ n in Filter.atTop, f ^ n • x = 0 := by
  obtain ⟨n, hn⟩ := (eq_zero_iff (f := f) φ).mp hx
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, mul_comm, mul_smul, hn, smul_zero]

/-- In a localization `φ : N → N_f`, every element times a large enough power of `f` lies in the
image of `φ`. -/
theorem eventually_exists_pow_smul_eq (σ : N') :
    ∀ᶠ n in Filter.atTop, ∃ x : N, f ^ n • σ = φ x := by
  obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj φ f σ
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨f ^ k • x, by rw [pow_add, mul_comm, mul_smul, hx, map_smul]⟩

end IsLocalizedModule.Away

/-- If `r : R` is `M`-regular, then the localization map `l : M →ₗ[R] Mᵣ` at `Submonoid.powers r`
is injective. -/
theorem IsLocalizedModule.injective_of_isSMulRegular_powers {R M Mᵣ : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid Mᵣ] [Module R Mᵣ] {r : R} (l : M →ₗ[R] Mᵣ)
    [IsLocalizedModule (.powers r) l] (hr : IsSMulRegular M r) : Function.Injective l :=
  (IsLocalizedModule.injective_iff_isRegular (.powers r) l).mpr fun s _ _ hxy ↦ by
    obtain ⟨d, hd⟩ := (Submonoid.mem_powers_iff (s : R) r).mp s.property
    simp only [Submonoid.smul_def, ← hd] at hxy
    exact hr.pow d hxy

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

namespace Function.Bijective

variable {r : R}

/-- If scalar multiplication by `r` is bijective on `M`, the identity of `M` is a localization
map at the powers of `r`. -/
theorem isLocalizedModule_id_powers (h : Function.Bijective fun x : M ↦ r • x) :
    IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
  TauCeti.isLocalizedModule_id_of_bijective_smul fun _ ⟨n, hn⟩ ↦ hn ▸ by
    rw [← smul_iterate]
    exact h.iterate n

/-- The module structure over a localization `E = R[r⁻¹]` on an `R`-module on which multiplication
by `r` is bijective. Its restriction to `R` is the original module structure, as recorded by
`Function.Bijective.isScalarTower_localizationAwayModule`. -/
@[instance_reducible]
noncomputable def localizationAwayModule (h : Function.Bijective fun x : M ↦ r • x) (E : Type*)
    [CommSemiring E] [Algebra R E] [IsLocalization.Away r E] : Module E M := by
  let _ : IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
    h.isLocalizedModule_id_powers
  exact IsLocalizedModule.module (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M)

/-- The localized scalar action supplied by `Function.Bijective.localizationAwayModule` extends
the original `R`-module structure. -/
theorem isScalarTower_localizationAwayModule (h : Function.Bijective fun x : M ↦ r • x)
    (E : Type*) [CommSemiring E] [Algebra R E] [IsLocalization.Away r E] :
    letI : Module E M := h.localizationAwayModule E
    IsScalarTower R E M := by
  let _ : IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
    h.isLocalizedModule_id_powers
  exact IsLocalizedModule.isScalarTower_module (Submonoid.powers r)
    (LinearMap.id : M →ₗ[R] M)

end Function.Bijective

namespace TauCeti

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {r : R}

/-- Conversely, an `R[r⁻¹]`-module whose scalar action extends that of `R` has bijective scalar
multiplication by `r`. -/
theorem bijective_smul_of_localizationAwayModule (E : Type*) [CommSemiring E] [Algebra R E]
    [IsLocalization.Away r E] [Module E M] [IsScalarTower R E M] :
    Function.Bijective fun x : M ↦ r • x := by
  have hloc : IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
    isLocalizedModule_id (Submonoid.powers r) M E
  have hr : r ∈ Submonoid.powers r := ⟨1, pow_one r⟩
  exact (Module.End.isUnit_iff _).mp (hloc.map_units ⟨r, hr⟩)

end TauCeti

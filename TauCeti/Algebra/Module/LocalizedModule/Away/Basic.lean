/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.LocalizedModule.Basic
import Mathlib.Tactic.Module
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.FreeModule.Filtration
import TauCeti.RingTheory.QuotSMulTop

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

Let `A` be an algebra over a ring `R`, let `a ∈ A`, and let `M` be an `A`-module on which `a` acts
injectively. If `M` and `M / a M` are free over `R`, then so is the localization `M_a`. For `M_a` is
the increasing union of the submodules `a⁻ᵏ M`, all isomorphic to `M`, with successive quotients
isomorphic to `M / a M`.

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
* `Module.Free.of_isLocalizedModule_powers`, `Module.Free.of_isLocalization_away`: freeness of
  `M_a` and `A_a` over the base ring.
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
  exact TauCeti.pow_smul_eq_zero_of_le hm hn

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

section Free

open scoped Pointwise

/-- **Freeness of a localization away from an element.** Let `a` be an element of an `R`-algebra
`A`, and let `M` be an `A`-module on which `a` acts injectively. If `M` and `M / a M` are free over
`R`, then so is the localization of `M` at the powers of `a`. -/
theorem Module.Free.of_isLocalizedModule_powers {R A M M' : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M'] {a : A}
    (g : M →ₗ[A] M') [IsLocalizedModule (.powers a) g] (ha : IsSMulRegular M a)
    [Module.Free R M] [Module.Free R (QuotSMulTop a M)] : Module.Free R M' := by
  let : AddCommGroup M' := Module.addCommMonoidToAddCommGroup A
  let s (k : ℕ) : Submonoid.powers a := ⟨a ^ k, k, rfl⟩
  -- The map `φ k` sends `m` to `m / a ^ k`. The filtration of `M'` is by the ranges of the `φ k`.
  let φ (k : ℕ) : M →ₗ[R] M' :=
    { toFun m := IsLocalizedModule.mk' g m (s k)
      map_add' m₁ m₂ := IsLocalizedModule.mk'_add g m₁ m₂ (s k)
      map_smul' r m := IsLocalizedModule.mk'_smul g r m (s k) }
  have hφ (k : ℕ) : Function.Injective (φ k) := (injective_iff_map_eq_zero _).mpr fun m hm ↦
    (map_eq_zero_iff g (IsLocalizedModule.injective_of_isSMulRegular_powers g ha)).mp <|
      (IsLocalizedModule.mk'_eq_zero (s k)).mp hm
  have hsucc (k : ℕ) (m : M) : φ (k + 1) (a • m) = φ k m := by
    have h : s (k + 1) = s 1 * s k := Subtype.ext (by simp [s, pow_succ'])
    have h' : a • m = s 1 • m := by simp [s, Submonoid.smul_def]
    exact (congrArg₂ _ h' h).trans (IsLocalizedModule.mk'_cancel_left g m (s 1) (s k))
  have hle (k : ℕ) : (φ k).range ≤ (φ (k + 1)).range := by
    rintro _ ⟨m, rfl⟩
    exact ⟨a • m, hsucc k m⟩
  refine .of_filtration (fun k ↦ (φ k).range) (monotone_nat_of_le_succ hle)
    (.of_equiv (LinearEquiv.ofInjective _ (hφ 0))) ?_ fun k ↦ ?_
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨⟨m, _, k, rfl⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (.powers a) g x
    exact Submodule.mem_iSup_of_mem k ⟨m, rfl⟩
  · -- Division by `a ^ (k + 1)` identifies the subquotient with `M / a M`.
    have h : (((a • ⊤ : Submodule A M).restrictScalars R).map
        (LinearEquiv.ofInjective _ (hφ (k + 1))).toLinearMap) =
          (φ k).range.submoduleOf (φ (k + 1)).range := by
      ext ⟨_, m, rfl⟩
      constructor
      · rintro ⟨_, hx, h⟩
        obtain ⟨x, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
        exact ⟨x, (hsucc k x).symm.trans (congrArg Subtype.val h)⟩
      · rintro ⟨x, hx⟩
        exact ⟨a • x, Submodule.smul_mem_pointwise_smul _ _ _ trivial,
          Subtype.ext ((hsucc k x).trans hx)⟩
    exact .of_equiv ((Submodule.Quotient.restrictScalarsEquiv R (a • ⊤ : Submodule A M)).symm.trans
      (Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective _ (hφ (k + 1))) h))

/-- Let `a` be a non-zero-divisor of a commutative `R`-algebra `A`. If `A` and `A / (a)` are free
over `R`, then so is the localization `B` of `A` away from `a`. -/
theorem Module.Free.of_isLocalization_away {R A : Type*} (B : Type*) [CommRing R] [CommRing A]
    [CommSemiring B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] {a : A}
    [IsLocalization.Away a B] (ha : a ∈ nonZeroDivisors A) [Module.Free R A]
    [Module.Free R (A ⧸ Ideal.span {a})] : Module.Free R B := by
  have : Module.Free R (QuotSMulTop a A) :=
    .of_equiv ((QuotSMulTop.equivQuotSpanSingleton a).restrictScalars R).symm
  exact .of_isLocalizedModule_powers (a := a) (Algebra.linearMap A B)
    (isLeftRegular_iff.mp (isRegular_iff_mem_nonZeroDivisors.mpr ha).left)

end Free

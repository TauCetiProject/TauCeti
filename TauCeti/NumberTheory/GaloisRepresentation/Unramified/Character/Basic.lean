/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

/-!
# Unramified Galois characters

Let `K` be a nonarchimedean local field, and let `TauCeti.unramifiedZHatHom K : G_K → ℤ̂` be the
continuous surjection with kernel the inertia subgroup `I_K` that sends every arithmetic Frobenius
lift to the generator `zHat.gen`.

For an element `α` of a topological monoid `M` such that `n ↦ α ^ n` extends to a continuous
homomorphism `ψ : ℤ̂ → M`, the **unramified character** `λ(α) = ψ ∘ (G_K → ℤ̂)` is trivial on
`I_K` and sends every arithmetic Frobenius lift to `α` (`TauCeti.GaloisRep.unramifiedCharacter`).
When `M` is Hausdorff it is the only continuous character with these two properties
(`TauCeti.GaloisRep.eq_unramifiedCharacter`), so it does not depend on the choice of `ψ`, and
`λ(αβ) = λ(α) λ(β)` in a commutative Hausdorff monoid (`TauCeti.GaloisRep.unramifiedCharacter_mul`).
The geometric variant is `σ ↦ λ(α)(σ⁻¹)`, which sends every arithmetic Frobenius lift to `α⁻¹`
(`TauCeti.GaloisRep.unramifiedCharacter_apply_inv_of_isArithFrobeniusLift`).

## Main definitions

* `TauCeti.GaloisRep.unramifiedCharacter`: the unramified character attached to `α`, given that
  `n ↦ α ^ n` extends continuously to `ℤ̂`.

## Main results

* `TauCeti.GaloisRep.unramifiedCharacter_apply_of_mem_inertiaSubgroup`,
  `TauCeti.GaloisRep.unramifiedCharacter_apply_of_isArithFrobeniusLift`: `λ(α)` is trivial on
  inertia and sends Frobenius lifts to `α`.
* `TauCeti.GaloisRep.unramifiedCharacter_apply_of_unramifiedZHatHom_eq_gen_pow`: `λ(α)` is `α ^ n`
  wherever the unramified projection to `ℤ̂` is `zHat.gen ^ n`.
* `TauCeti.GaloisRep.eq_unramifiedCharacter`: uniqueness given the value at one Frobenius lift.
* `TauCeti.GaloisRep.exists_eq_unramifiedCharacter_iff`: for Hausdorff `M`, a continuous character
  of `G_K` is unramified exactly when it is trivial on inertia.
* `TauCeti.GaloisRep.unramifiedCharacter_eq_comp`, `TauCeti.GaloisRep.unramifiedCharacter_apply`:
  for Hausdorff `M`, `λ(α)` is any continuous extension `ψ : ℤ̂ → M` of `n ↦ α ^ n` composed
  with `G_K → ℤ̂`.
* `TauCeti.GaloisRep.unramifiedCharacter_one`, `TauCeti.GaloisRep.unramifiedCharacter_mul`:
  `λ(1) = 1` and `λ(αβ) = λ(α) λ(β)`; `TauCeti.zHat.exists_hom_gen_mul` supplies the hypothesis
  for `αβ`.
* `TauCeti.GaloisRep.comp_unramifiedCharacter`: coefficient change along a continuous
  homomorphism `f : M → N` sends `λ(α)` to `λ(f α)`; `TauCeti.zHat.exists_hom_gen_map` supplies
  the hypothesis for `f α`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433; arXiv:1207.4224v2, pp. 7–8.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §2, p. 807.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

namespace GaloisRep

universe u v w

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable {M : Type v} [Monoid M] [TopologicalSpace M]

/-- **The unramified character** `λ(α) : G_K → M` attached to `α ∈ M`, given that `n ↦ α ^ n`
extends to a continuous homomorphism `ℤ̂ → M`: such an extension composed with the unramified
projection `G_K → ℤ̂`. It is trivial on inertia and sends arithmetic Frobenius lifts to `α`; for
Hausdorff `M` it does not depend on the chosen extension (`eq_unramifiedCharacter`). -/
def unramifiedCharacter (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) :
    Field.absoluteGaloisGroup K →ₜ* M :=
  hα.choose.comp (unramifiedZHatHom K)

variable {K}

/-- The unramified character is trivial on the inertia subgroup. -/
theorem unramifiedCharacter_apply_of_mem_inertiaSubgroup (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ inertiaSubgroup K) : unramifiedCharacter K α hα σ = 1 := by
  rw [unramifiedCharacter, ContinuousMonoidHom.comp_toFun, unramifiedZHatHom_eq_one_iff.2 hσ,
    map_one]

/-- The unramified character sends every arithmetic Frobenius lift to `α`. -/
theorem unramifiedCharacter_apply_of_isArithFrobeniusLift (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) : unramifiedCharacter K α hα σ = α := by
  rw [unramifiedCharacter, ContinuousMonoidHom.comp_toFun,
    unramifiedZHatHom_apply_of_isArithFrobeniusLift hσ, hα.choose_spec]

/-- The unramified character takes the value `α ^ n` wherever the unramified projection to `ℤ̂` is
`zHat.gen ^ n`. -/
theorem unramifiedCharacter_apply_of_unramifiedZHatHom_eq_gen_pow (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) {σ : Field.absoluteGaloisGroup K} {n : ℕ}
    (hσ : unramifiedZHatHom K σ = zHat.gen ^ n) : unramifiedCharacter K α hα σ = α ^ n := by
  rw [unramifiedCharacter, ContinuousMonoidHom.comp_toFun, hσ, map_pow, hα.choose_spec]

/-- The unramified character at the chosen Frobenius lift `arithFrobLift K` is `α`. -/
@[simp]
theorem unramifiedCharacter_apply_arithFrobLift (α : M)
    (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) :
    unramifiedCharacter K α hα (arithFrobLift K) = α :=
  unramifiedCharacter_apply_of_isArithFrobeniusLift α hα (isArithFrobeniusLift_arithFrobLift K)

/-- **The geometric variant**: an arithmetic Frobenius lift `σ` has `λ(α)(σ⁻¹) = α⁻¹`. -/
theorem unramifiedCharacter_apply_inv_of_isArithFrobeniusLift {G : Type v} [Group G]
    [TopologicalSpace G] (α : G) (hα : ∃ ψ : zHat.{u} →ₜ* G, ψ zHat.gen = α)
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ) :
    unramifiedCharacter K α hα σ⁻¹ = α⁻¹ := by
  rw [map_inv, unramifiedCharacter_apply_of_isArithFrobeniusLift α hα hσ]

/-- **Uniqueness of unramified characters.** For Hausdorff `M`, a continuous character trivial on
inertia that sends one arithmetic Frobenius lift to `α` is the unramified character `λ(α)`. -/
theorem eq_unramifiedCharacter [T2Space M] (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α)
    (χ : Field.absoluteGaloisGroup K →ₜ* M) (hχ : ∀ σ ∈ inertiaSubgroup K, χ σ = 1)
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ) (hχσ : χ σ = α) :
    χ = unramifiedCharacter K α hα := by
  obtain ⟨ψ, rfl⟩ := exists_eq_comp_unramifiedZHatHom χ hχ
  have : ψ = hα.choose := zHat.hom_ext (by
    rw [hα.choose_spec, ← hχσ, ContinuousMonoidHom.comp_toFun,
      unramifiedZHatHom_apply_of_isArithFrobeniusLift hσ])
  rw [unramifiedCharacter, this]

/-- For Hausdorff `M`, a continuous character of `G_K` is unramified, that is of the form `λ(α)`,
exactly when it is trivial on inertia. -/
theorem exists_eq_unramifiedCharacter_iff [T2Space M] {χ : Field.absoluteGaloisGroup K →ₜ* M} :
    (∃ (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α), χ = unramifiedCharacter K α hα) ↔
      ∀ σ ∈ inertiaSubgroup K, χ σ = 1 := by
  refine ⟨?_, fun hχ ↦ ?_⟩
  · rintro ⟨α, hα, rfl⟩ σ hσ
    exact unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα hσ
  · obtain ⟨ψ, hψ⟩ := exists_eq_comp_unramifiedZHatHom χ hχ
    have hα : ψ zHat.gen = χ (arithFrobLift K) := by
      rw [hψ, ContinuousMonoidHom.comp_toFun, unramifiedZHatHom_arithFrobLift]
    exact ⟨_, ⟨ψ, hα⟩, eq_unramifiedCharacter _ _ χ hχ (isArithFrobeniusLift_arithFrobLift K) rfl⟩

/-- For Hausdorff `M`, the unramified character `λ(α)` is any continuous extension `ψ : ℤ̂ → M` of
`n ↦ α ^ n` composed with the unramified projection `G_K → ℤ̂`. -/
theorem unramifiedCharacter_eq_comp [T2Space M] {α : M} (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α)
    (ψ : zHat.{u} →ₜ* M) (hψ : ψ zHat.gen = α) :
    unramifiedCharacter K α hα = ψ.comp (unramifiedZHatHom K) := by
  rw [unramifiedCharacter, zHat.hom_ext (hα.choose_spec.trans hψ.symm)]

/-- For Hausdorff `M`, the value of `λ(α)` at `σ` is `ψ` applied to the unramified projection of
`σ`, for any continuous extension `ψ : ℤ̂ → M` of `n ↦ α ^ n`. -/
theorem unramifiedCharacter_apply [T2Space M] {α : M} (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α)
    (ψ : zHat.{u} →ₜ* M) (hψ : ψ zHat.gen = α) (σ : Field.absoluteGaloisGroup K) :
    unramifiedCharacter K α hα σ = ψ (unramifiedZHatHom K σ) := by
  rw [unramifiedCharacter_eq_comp hα ψ hψ, ContinuousMonoidHom.comp_toFun]

variable (K) in
/-- `λ(1) = 1`. -/
@[simp]
theorem unramifiedCharacter_one [T2Space M] (h : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = 1) :
    unramifiedCharacter K (1 : M) h = 1 :=
  (eq_unramifiedCharacter 1 h 1 (fun _ _ ↦ ContinuousMonoidHom.one_toFun ..)
    (isArithFrobeniusLift_arithFrobLift K) (ContinuousMonoidHom.one_toFun ..)).symm

/-- `λ(αβ) = λ(α) λ(β)` for `α` and `β` in a commutative Hausdorff topological monoid. -/
theorem unramifiedCharacter_mul {N : Type v} [CommMonoid N] [TopologicalSpace N]
    [ContinuousMul N] [T2Space N] (α β : N) (hα : ∃ ψ : zHat.{u} →ₜ* N, ψ zHat.gen = α)
    (hβ : ∃ ψ : zHat.{u} →ₜ* N, ψ zHat.gen = β)
    (hαβ : ∃ ψ : zHat.{u} →ₜ* N, ψ zHat.gen = α * β) :
    unramifiedCharacter K (α * β) hαβ = unramifiedCharacter K α hα * unramifiedCharacter K β hβ :=
  (eq_unramifiedCharacter (α * β) hαβ _
    (fun _ hσ ↦ by
      rw [ContinuousMonoidHom.mul_apply, unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα hσ,
        unramifiedCharacter_apply_of_mem_inertiaSubgroup β hβ hσ, one_mul])
    (isArithFrobeniusLift_arithFrobLift K) (by simp)).symm

/-- **Coefficient change**: a continuous homomorphism `f : M → N` to a Hausdorff monoid sends
`λ(α)` to `λ(f α)`; `zHat.exists_hom_gen_map` supplies the hypothesis for `f α`. -/
@[simp]
theorem comp_unramifiedCharacter {N : Type w} [Monoid N] [TopologicalSpace N] [T2Space N]
    (f : M →ₜ* N) (α : M) (hα : ∃ ψ : zHat.{u} →ₜ* M, ψ zHat.gen = α) :
    f.comp (unramifiedCharacter K α hα) =
      unramifiedCharacter K (f α) (zHat.exists_hom_gen_map f hα) :=
  eq_unramifiedCharacter (f α) _ _
    (fun _ hσ ↦ by
      rw [ContinuousMonoidHom.comp_toFun,
        unramifiedCharacter_apply_of_mem_inertiaSubgroup α hα hσ, map_one])
    (isArithFrobeniusLift_arithFrobLift K) (by simp)

end GaloisRep

end TauCeti

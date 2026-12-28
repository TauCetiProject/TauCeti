/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.PowerKernel
public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.Algebra.Module.Torsion.TateModule

/-!
# The `ϖ`-adic Tate module of a module

Let `R` be a commutative ring, `ϖ ∈ R` and `M` an `R`-module. The `ϖ`-power torsion submodules
form a tower

`M[ϖ⁰] ← M[ϖ¹] ← M[ϖ²] ← ⋯`

whose transitions are multiplication by `ϖ`, not inclusion (`TauCeti.ModuleTower.torsionTower`),
and the `ϖ`-adic Tate module is its limit

`T_ϖ M = lim_n M[ϖ^n]`

(`TauCeti.adicTateModule`). Its points are the sequences `(t_n)` with `ϖ^n t_n = 0` and
`ϖ t_(n+1) = t_n`. It is defined as the limit `TauCeti.ModuleTower.lim` of the tower, so the
exactness, `lim¹` and six-term sequences of towers of modules apply to it directly. It is the
error term between the `ϖ`-adic completion of a module of integral cohomology and the limit of
the cohomology of its reductions modulo `ϖ ^ n`.

The Tate module is functorial in linear maps (`TauCeti.adicTateModule.map`), and multiplication
by `ϖ` on it is injective (`TauCeti.adicTateModule.isSMulRegular`): by compatibility, a family
killed by `ϖ` vanishes. It vanishes when the `ϖ`-power torsion of `M` has bounded exponent
(`TauCeti.adicTateModule_eq_bot_of_pow_smul_eq_zero`), in particular when `ϖ` is regular on `M`
or `M` is Noetherian. For `B = O/ϖ^a` this gives `T_ϖ B = 0`, whereas inclusions as transitions
would give `B`.

When the integer `p` factors as `p = u ϖ^e` in `R`, with `u` a unit and `e > 0`, the `ϖ`-adic
Tate module of `M` is the `p`-adic Tate module `TauCeti.TateModule p M` of its underlying group
(`TauCeti.adicTateModule.addEquivTateModule`): the exponents `e n` are cofinal, and the `p^n`
torsion is the `ϖ^(e n)` torsion. The comparison sends `t` to `(u⁻¹)^n t_(e n)` in level `n`, and
commutes with the action of `R`.

For a short exact sequence `0 → M₁ → M₂ → M₃ → 0` on whose middle term multiplication by `ϖ` is
bijective, the connecting maps `M₃[ϖ^n] ≃ M₁ ⧸ ϖ^n M₁` (`TauCeti.torsionByδEquiv`) assemble to
an isomorphism from `T_ϖ M₃` to the `ϖ`-adic completion of `M₁`
(`TauCeti.adicTateModuleEquivAdicCompletion`). For a nonzerodivisor `ϖ` and the localization
`E = R[1/ϖ]` this identifies the Tate module of the divisible torsion module `E / R` with the
`ϖ`-adic completion of `R` (`TauCeti.adicTateModuleAwayQuotientEquiv`); for a complete discrete
valuation ring `O` with fraction field `E`, `T_ϖ (E / O) ≅ O`.

## Main definitions

* `TauCeti.ModuleTower.torsionTower`: the tower `n ↦ M[ϖ^n]` with transitions multiplication by
  `ϖ`, and `TauCeti.ModuleTower.torsionTowerMap` its functoriality.
* `TauCeti.adicTateModule`: the `ϖ`-adic Tate module `T_ϖ M`.
* `TauCeti.adicTateModule.mk`, `TauCeti.adicTateModule.lift`: points and linear maps into `T_ϖ M`
  from compatible families.
* `TauCeti.adicTateModule.map`: the map of Tate modules induced by a linear map.
* `TauCeti.adicTateModule.addEquivTateModule`: `T_ϖ M ≃ T_p M` when `p = u ϖ^e` with `e > 0`.
* `TauCeti.adicTateModuleEquivAdicCompletion`: `T_ϖ M₃ ≃ M̂₁` for `0 → M₁ → M₂ → M₃ → 0` with `ϖ`
  bijective on `M₂`.
* `TauCeti.adicTateModuleAwayQuotientEquiv`: `T_ϖ (R[1/ϖ] / R) ≃ R̂`.

## Main results

* `TauCeti.adicTateModule.smul_coe_limπ_succ`: the components satisfy `ϖ t_(n+1) = t_n`.
* `TauCeti.adicTateModule.isSMulRegular`: `ϖ` is regular on `T_ϖ M`.
* `TauCeti.adicTateModule_eq_bot_of_pow_smul_eq_zero`: bounded `ϖ`-power torsion has no Tate
  module.

## References

* The Stacks Project, Example 15.95.5 (0BKG), adic Tate modules.
* F. Calegari and M. Emerton, *Completed cohomology — a survey*, §1.1, the definitions before
  (1.1): the completion and the Tate module of the integral cohomology of a tower.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u v w

namespace TauCeti

variable {R : Type u} [CommRing R] (ϖ : R) (M : Type v) [AddCommGroup M] [Module R M]

/-! ### The torsion tower -/

/-- The kernel of the `n`-th power of multiplication by `ϖ` is the `ϖ ^ n`-torsion submodule. -/
theorem ker_toModuleEnd_pow (n : ℕ) :
    LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ n) = Submodule.torsionBy R M (ϖ ^ n) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_torsionBy_iff, ← map_pow,
    DistribMulAction.toModuleEnd_apply, DistribSMul.toLinearMap_apply]

variable {ϖ M} in
/-- An element lies in the kernel of the `n`-th power of multiplication by `ϖ` when it is killed
by `ϖ ^ n`. -/
theorem mem_ker_toModuleEnd_pow_iff {n : ℕ} {x : M} :
    x ∈ LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ n) ↔ ϖ ^ n • x = 0 := by
  rw [ker_toModuleEnd_pow, Submodule.mem_torsionBy_iff]

namespace ModuleTower

/-- The `ϖ`-power torsion tower `M[ϖ⁰] ← M[ϖ¹] ← M[ϖ²] ← ⋯` of an `R`-module `M`, whose
transitions are multiplication by `ϖ`: the power-kernel tower of multiplication by `ϖ`. Its
`n`-th term is the torsion submodule `M[ϖ ^ n]` (`TauCeti.ker_toModuleEnd_pow`). -/
abbrev torsionTower : ModuleTower.{v} R :=
  (DistribMulAction.toModuleEnd R M ϖ).powerKernelTower

variable {ϖ M}

/-- The transitions of the torsion tower are multiplication by `ϖ`. -/
@[simp]
theorem torsionTower_transition_apply (n : ℕ)
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ (n + 1))) :
    ((torsionTower ϖ M).transition n x : M) = ϖ • (x : M) := by
  rw [Module.End.powerKernelTower_transition_apply]
  simp only [DistribMulAction.toModuleEnd_apply, DistribSMul.toLinearMap_apply]

/-- The composite transitions of the torsion tower are multiplication by powers of `ϖ`. -/
@[simp]
theorem torsionTower_transitionOfLE_apply {n k : ℕ} (h : n ≤ k)
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ k)) :
    ((torsionTower ϖ M).transitionOfLE h x : M) = ϖ ^ (k - n) • (x : M) := by
  rw [Module.End.powerKernelTower_transitionOfLE_apply, ← map_pow,
    DistribMulAction.toModuleEnd_apply, DistribSMul.toLinearMap_apply]

variable (ϖ) {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear map `f : M → N` sends `M[ϖ ^ n]` to `N[ϖ ^ n]` and commutes with multiplication by
`ϖ`, so it induces a morphism of torsion towers. -/
def torsionTowerMap (f : M →ₗ[R] N) : torsionTower ϖ M ⟶ torsionTower ϖ N :=
  NatTrans.ofOpSequence
    (fun n ↦ ModuleCat.ofHom (f.restrict fun x hx ↦ by
      rw [mem_ker_toModuleEnd_pow_iff] at hx ⊢
      rw [← map_smul, hx, map_zero]))
    fun n ↦ by
      ext x
      simp only [DistribMulAction.toModuleEnd_apply, add_tsub_cancel_left, pow_one,
        ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_restrict_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        DistribSMul.toLinearMap_apply, map_smul, LinearMap.comp_codRestrict]

/-- The morphism of torsion towers induced by `f` is `f` on each term. -/
@[simp]
theorem coe_torsionTowerMap_app_apply (f : M →ₗ[R] N) (n : ℕ)
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ n)) :
    (((torsionTowerMap ϖ f).app (op n)).hom x : N) = f x :=
  (rfl)

/-- The identity map induces the identity morphism of torsion towers. -/
@[simp]
theorem torsionTowerMap_id :
    torsionTowerMap ϖ (LinearMap.id : M →ₗ[R] M) = 𝟙 (torsionTower ϖ M) := by
  ext n x
  exact coe_torsionTowerMap_app_apply ϖ _ n.unop x

/-- Torsion towers are functorial: a composite induces the composite morphism. -/
theorem torsionTowerMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    torsionTowerMap ϖ (g ∘ₗ f) = torsionTowerMap ϖ f ≫ torsionTowerMap ϖ g := by
  ext n x
  exact coe_torsionTowerMap_app_apply ϖ _ n.unop x

end ModuleTower

/-! ### The Tate module -/

/-- The **`ϖ`-adic Tate module** `T_ϖ M = lim_n M[ϖ ^ n]` of an `R`-module `M`: the limit of the
torsion tower `TauCeti.ModuleTower.torsionTower`, whose transitions are multiplication by `ϖ`. Its
points are the families `(t_n)` with `ϖ ^ n t_n = 0` and `ϖ t_(n+1) = t_n`; the `n`-th component
of `t` is `(ModuleTower.torsionTower ϖ M).limπ n t`. -/
abbrev adicTateModule : Submodule R (ModuleTower.torsionTower ϖ M).Product :=
  (ModuleTower.torsionTower ϖ M).lim

namespace adicTateModule

open ModuleTower

variable {ϖ M}

/-- **The components of a Tate-module point are compatible**: `ϖ t_(n+1) = t_n`. -/
@[simp]
theorem smul_coe_limπ_succ (t : adicTateModule ϖ M) (n : ℕ) :
    ϖ • ((torsionTower ϖ M).limπ (n + 1) t : M) = ((torsionTower ϖ M).limπ n t : M) := by
  rw [← torsionTower_transition_apply, ← LinearMap.comp_apply, transition_comp_limπ]

/-- The `n`-th component of a Tate-module point is killed by `ϖ ^ n`. -/
@[simp]
theorem pow_smul_coe_limπ (t : adicTateModule ϖ M) (n : ℕ) :
    ϖ ^ n • ((torsionTower ϖ M).limπ n t : M) = 0 :=
  mem_ker_toModuleEnd_pow_iff.1 ((torsionTower ϖ M).limπ n t).property

/-- The components of a Tate-module point satisfy `t_m = ϖ ^ k t_(m+k)`. -/
theorem coe_limπ_eq_pow_smul (t : adicTateModule ϖ M) (m k : ℕ) :
    ((torsionTower ϖ M).limπ m t : M) = ϖ ^ k • ((torsionTower ϖ M).limπ (m + k) t : M) := by
  rw [← transitionOfLE_comp_limπ (torsionTower ϖ M) (Nat.le_add_right m k), LinearMap.comp_apply,
    torsionTower_transitionOfLE_apply, Nat.add_sub_cancel_left]

/-- A Tate-module point is determined by its components in `M`. -/
theorem ext {t t' : adicTateModule ϖ M}
    (h : ∀ n, ((torsionTower ϖ M).limπ n t : M) = ((torsionTower ϖ M).limπ n t' : M)) : t = t' :=
  lim_ext _ fun n ↦ Subtype.ext (h n)

/-- The Tate-module point with prescribed components `x n ∈ M`, which must satisfy
`ϖ ^ n x_n = 0` and `ϖ x_(n+1) = x_n`. -/
def mk (x : ℕ → M) (hx : ∀ n, ϖ ^ n • x n = 0) (hc : ∀ n, ϖ • x (n + 1) = x n) :
    adicTateModule ϖ M :=
  ⟨fun n ↦ (⟨x n, mem_ker_toModuleEnd_pow_iff.2 (hx n)⟩ :
      LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ n)),
    (mem_lim _).2 fun n ↦ Subtype.ext ((torsionTower_transition_apply n _).trans (hc n))⟩

/-- The components of `TauCeti.adicTateModule.mk x` are the prescribed `x n`. -/
@[simp]
theorem coe_limπ_mk (x : ℕ → M) (hx : ∀ n, ϖ ^ n • x n = 0) (hc : ∀ n, ϖ • x (n + 1) = x n)
    (n : ℕ) : ((torsionTower ϖ M).limπ n (mk x hx hc) : M) = x n := by
  rw [limπ_apply]
  rfl

section Lift

variable {Q : Type*} [AddCommGroup Q] [Module R Q] (f : ℕ → Q →ₗ[R] M)
  (hf : ∀ n x, ϖ ^ n • f n x = 0) (hc : ∀ n x, ϖ • f (n + 1) x = f n x)

/-- **The universal property of the Tate module**: linear maps `f n : Q → M` with values killed by
`ϖ ^ n` and satisfying `ϖ f_(n+1) = f_n` induce a linear map `Q → T_ϖ M`. -/
def lift : Q →ₗ[R] adicTateModule ϖ M :=
  (torsionTower ϖ M).limLift
    (fun n ↦ (f n).codRestrict _ fun x ↦ mem_ker_toModuleEnd_pow_iff.2 (hf n x))
    fun n ↦ LinearMap.ext fun x ↦ Subtype.ext ((torsionTower_transition_apply n _).trans (hc n x))

/-- The components of the map induced by a compatible family are the maps of the family. -/
@[simp]
theorem coe_limπ_lift (x : Q) (n : ℕ) :
    ((torsionTower ϖ M).limπ n (lift f hf hc x) : M) = f n x := by
  rw [lift, ← LinearMap.comp_apply, limπ_comp_limLift, LinearMap.codRestrict_apply]

end Lift

section Map

variable (ϖ) {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The map of `ϖ`-adic Tate modules induced by a linear map, componentwise. -/
def map (f : M →ₗ[R] N) : adicTateModule ϖ M →ₗ[R] adicTateModule ϖ N :=
  limMap (torsionTowerMap ϖ f)

/-- The map of Tate modules induced by `f` applies `f` to each component. -/
@[simp]
theorem coe_limπ_map (f : M →ₗ[R] N) (t : adicTateModule ϖ M) (n : ℕ) :
    ((torsionTower ϖ N).limπ n (map ϖ f t) : N) = f ((torsionTower ϖ M).limπ n t : M) := by
  rw [map, ← LinearMap.comp_apply, limπ_comp_limMap, LinearMap.comp_apply,
    coe_torsionTowerMap_app_apply]

/-- The identity map induces the identity of Tate modules. -/
@[simp]
theorem map_id : map ϖ (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  rw [map, torsionTowerMap_id, limMap_id]

/-- The Tate module is functorial: a composite induces the composite map. -/
theorem map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map ϖ (g ∘ₗ f) = map ϖ g ∘ₗ map ϖ f := by
  rw [map, torsionTowerMap_comp, limMap_comp, map, map]

end Map

/-- **The Tate module is `ϖ`-torsion-free**: multiplication by `ϖ` on `T_ϖ M` is injective. If
`ϖ t = 0`, then each component `t_n = ϖ t_(n+1)` vanishes. -/
theorem isSMulRegular : IsSMulRegular (adicTateModule ϖ M) ϖ := by
  intro t t' h
  refine ext fun n ↦ ?_
  have h' := congrArg (fun s : adicTateModule ϖ M ↦ ((torsionTower ϖ M).limπ (n + 1) s : M)) h
  simp only [map_smul, Submodule.coe_smul] at h'
  rw [← smul_coe_limπ_succ t, ← smul_coe_limπ_succ t', h']

end adicTateModule

/-- **Bounded torsion has no Tate module.** If every element of `M` killed by a power of `ϖ` is
killed by `ϖ ^ N`, then `T_ϖ M = 0`. -/
theorem adicTateModule_eq_bot_of_pow_smul_eq_zero {N : ℕ}
    (h : ∀ (n : ℕ) (x : M), ϖ ^ n • x = 0 → ϖ ^ N • x = 0) : adicTateModule ϖ M = ⊥ :=
  ModuleTower.lim_eq_bot_of_isProZero <|
    (DistribMulAction.toModuleEnd R M ϖ).isProZero_powerKernelTower_iff.2
      ⟨N, fun n x hx ↦ mem_ker_toModuleEnd_pow_iff.2
        (h n x (mem_ker_toModuleEnd_pow_iff.1 hx))⟩

/-- If `ϖ` is regular on `M`, then `T_ϖ M = 0`. For instance `T_ϖ O = 0` for a domain `O`. -/
theorem adicTateModule_eq_bot_of_isSMulRegular (h : IsSMulRegular M ϖ) :
    adicTateModule ϖ M = ⊥ :=
  adicTateModule_eq_bot_of_pow_smul_eq_zero ϖ M (N := 0) fun n x hx ↦ by
    rw [pow_zero, one_smul]
    exact h.pow n (hx.trans (smul_zero _).symm)

/-- A Noetherian module has no Tate module: its `ϖ`-power torsion has bounded exponent. -/
theorem adicTateModule_eq_bot_of_isNoetherian [IsNoetherian R M] : adicTateModule ϖ M = ⊥ :=
  ModuleTower.lim_eq_bot_of_isProZero
    (DistribMulAction.toModuleEnd R M ϖ).isProZero_powerKernelTower_of_isNoetherian

/-! ### Comparison with the `p`-adic Tate module -/

namespace adicTateModule

open ModuleTower

variable {ϖ M} {p : ℕ} {u : Rˣ} {e : ℕ}

/-- In `R`, `p ^ n = u ^ n ϖ ^ (e n)` when `p = u ϖ ^ e`. -/
private theorem natCast_pow_smul (hp : (p : R) = u * ϖ ^ e) (n : ℕ) (x : M) :
    p ^ n • x = ((u : R) ^ n * ϖ ^ (e * n)) • x := by
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, hp, mul_pow, ← pow_mul, mul_comm e n]

/-- The level-`n` component `(u⁻¹) ^ n t_(e n)` of the comparison with the `p`-adic Tate module. -/
private def toTateModuleLevel (hp : (p : R) = u * ϖ ^ e) (n : ℕ) :
    adicTateModule ϖ M →+ TateModuleLevel p M n :=
  AddMonoidHom.codRestrict
    (((↑u⁻¹ : R) ^ n • ((Submodule.subtype _).comp ((torsionTower ϖ M).limπ (e * n)))) :
      adicTateModule ϖ M →ₗ[R] M).toAddMonoidHom _ fun t ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, natCast_pow_smul hp, smul_smul,
      show (u : R) ^ n * ϖ ^ (e * n) * (↑u⁻¹ : R) ^ n = ϖ ^ (e * n) by
        rw [mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul],
      pow_smul_coe_limπ]

private theorem coe_toTateModuleLevel (hp : (p : R) = u * ϖ ^ e) (n : ℕ)
    (t : adicTateModule ϖ M) :
    (toTateModuleLevel hp n t : M) = (↑u⁻¹ : R) ^ n • ((torsionTower ϖ M).limπ (e * n) t : M) :=
  (rfl)

/-- The comparison map `T_ϖ M → T_p M`, `t ↦ ((u⁻¹) ^ n t_(e n))_n`. -/
private def toTateModule (hp : (p : R) = u * ϖ ^ e) : adicTateModule ϖ M →+ TateModule p M :=
  TateModule.lift (toTateModuleLevel hp) fun n ↦ AddMonoidHom.ext fun t ↦ Subtype.ext <| by
    rw [AddMonoidHom.comp_apply, tateModuleTransition_apply, coe_toTateModuleLevel,
      coe_toTateModuleLevel, coe_limπ_eq_pow_smul t (e * n) e, ← mul_add_one,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul, hp]
    congr 1
    linear_combination (ϖ ^ e * (↑u⁻¹ : R) ^ n) * (Units.mul_inv u)

private theorem coe_proj_toTateModule (hp : (p : R) = u * ϖ ^ e) (t : adicTateModule ϖ M)
    (n : ℕ) :
    (TateModule.proj n (toTateModule hp t) : M) =
      (↑u⁻¹ : R) ^ n • ((torsionTower ϖ M).limπ (e * n) t : M) := by
  rw [toTateModule, ← AddMonoidHom.comp_apply, TateModule.proj_lift, coe_toTateModuleLevel]

/-- The inverse comparison map `T_p M → T_ϖ M`, `x ↦ (ϖ ^ ((e - 1) s) u ^ s x_s)_s`. -/
private def ofTateModule (hp : (p : R) = u * ϖ ^ e) (he : 0 < e) (x : TateModule p M) :
    adicTateModule ϖ M :=
  mk (fun s ↦ (ϖ ^ ((e - 1) * s) * (u : R) ^ s) • (TateModule.proj s x : M))
    (fun s ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      have hx : p ^ s • (TateModule.proj s x : M) = 0 :=
        AddSubgroup.torsionBy.nsmul_iff.1 (TateModule.proj s x).property
      rw [natCast_pow_smul hp] at hx
      rw [smul_smul, Nat.add_sub_cancel, ← hx]
      congr 1
      ring)
    (fun s ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      rw [← TateModule.proj_succ x s, tateModuleTransition_apply, ← Nat.cast_smul_eq_nsmul R,
        smul_smul, smul_smul, hp, Nat.add_sub_cancel]
      congr 1
      ring)

private theorem coe_limπ_ofTateModule (hp : (p : R) = u * ϖ ^ e) (he : 0 < e)
    (x : TateModule p M) (s : ℕ) :
    ((torsionTower ϖ M).limπ s (ofTateModule hp he x) : M) =
      (ϖ ^ ((e - 1) * s) * (u : R) ^ s) • (TateModule.proj s x : M) := by
  rw [ofTateModule, coe_limπ_mk]

/-- **The `ϖ`-adic Tate module is the `p`-adic Tate module** when `p = u ϖ ^ e` in `R`, with `u` a
unit and `e > 0`: the `p ^ n`-torsion of `M` is its `ϖ ^ (e n)`-torsion, and the exponents `e n`
are cofinal. The comparison sends `t` to the family `(u⁻¹) ^ n t_(e n)`
(`TauCeti.adicTateModule.coe_proj_addEquivTateModule`), and commutes with the action of `R`
(`TauCeti.adicTateModule.addEquivTateModule_smul`). -/
def addEquivTateModule (hp : (p : R) = u * ϖ ^ e) (he : 0 < e) :
    adicTateModule ϖ M ≃+ TateModule p M where
  toFun := toTateModule hp
  invFun := ofTateModule hp he
  left_inv t := ext fun s ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [coe_limπ_ofTateModule, coe_proj_toTateModule, smul_smul, Nat.add_sub_cancel,
      coe_limπ_eq_pow_smul t s (k * s), show s + k * s = (k + 1) * s by ring]
    congr 1
    rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  right_inv x := TateModule.ext fun n ↦ Subtype.ext <| by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    have hu : (↑u⁻¹ : R) ^ n * (u : R) ^ n = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
    rw [coe_proj_toTateModule, coe_limπ_ofTateModule, smul_smul, Nat.add_sub_cancel,
      TateModule.coe_proj_eq_pow_nsmul x n (k * n), natCast_pow_smul hp,
      show n + k * n = (k + 1) * n by ring]
    congr 1
    linear_combination ((u : R) ^ (k * n) * ϖ ^ (k * ((k + 1) * n))) * hu
  map_add' := map_add (toTateModule hp)

/-- The `n`-th component of the image of `t` in the `p`-adic Tate module is `(u⁻¹) ^ n t_(e n)`. -/
@[simp]
theorem coe_proj_addEquivTateModule (hp : (p : R) = u * ϖ ^ e) (he : 0 < e)
    (t : adicTateModule ϖ M) (n : ℕ) :
    (TateModule.proj n (addEquivTateModule hp he t) : M) =
      (↑u⁻¹ : R) ^ n • ((torsionTower ϖ M).limπ (e * n) t : M) :=
  coe_proj_toTateModule hp t n

/-- The `s`-th component of the image of `x ∈ T_p M` in the `ϖ`-adic Tate module is
`ϖ ^ ((e - 1) s) u ^ s x_s`. -/
@[simp]
theorem coe_limπ_addEquivTateModule_symm (hp : (p : R) = u * ϖ ^ e) (he : 0 < e)
    (x : TateModule p M) (s : ℕ) :
    ((torsionTower ϖ M).limπ s ((addEquivTateModule hp he).symm x) : M) =
      (ϖ ^ ((e - 1) * s) * (u : R) ^ s) • (TateModule.proj s x : M) :=
  coe_limπ_ofTateModule hp he x s

/-- The comparison with the `p`-adic Tate module commutes with the action of `R`: on `T_p M`,
`c ∈ R` acts through the map induced by multiplication by `c` on `M`. -/
theorem addEquivTateModule_smul (hp : (p : R) = u * ϖ ^ e) (he : 0 < e) (c : R)
    (t : adicTateModule ϖ M) :
    addEquivTateModule hp he (c • t) =
      TateModule.map (DistribSMul.toAddMonoidHom M c) (addEquivTateModule hp he t) :=
  TateModule.ext fun n ↦ Subtype.ext <| by
    rw [coe_proj_addEquivTateModule, TateModule.proj_map, TateModule.levelMap_apply,
      coe_proj_addEquivTateModule, DistribSMul.toAddMonoidHom_apply, map_smul,
      Submodule.coe_smul, smul_comm]

end adicTateModule

/-! ### The Tate module of a cokernel -/

section Cokernel

open ModuleTower Function

open scoped Pointwise

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
  (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- `(ϖ) ^ n M = ϖ ^ n M`. -/
private theorem span_pow_smul_top (n : ℕ) :
    (Ideal.span {ϖ} ^ n • ⊤ : Submodule R M₁) = ϖ ^ n • ⊤ := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]

/-- The connecting map `M₃[ϖ ^ n] → M₁ ⧸ (ϖ) ^ n M₁` of a short exact sequence
`0 → M₁ → M₂ → M₃ → 0`, on the `n`-th term of the torsion tower and with the target written as
the `n`-th level of the `ϖ`-adic completion of `M₁`. -/
private def adicTateModuleLevelδ (n : ℕ) :
    LinearMap.ker (DistribMulAction.toModuleEnd R M₃ ϖ ^ n) →ₗ[R]
      M₁ ⧸ (Ideal.span {ϖ} ^ n • ⊤ : Submodule R M₁) :=
  (Submodule.quotEquivOfEq _ _ (span_pow_smul_top ϖ n).symm).toLinearMap ∘ₗ
    torsionByδ (ϖ ^ n) hfg hf hg ∘ₗ (LinearEquiv.ofEq _ _ (ker_toModuleEnd_pow ϖ M₃ n)).toLinearMap

/-- The level map sends `g y` with `ϖ ^ n y = f z` to the class of `z`. -/
private theorem adicTateModuleLevelδ_eq {n : ℕ}
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M₃ ϖ ^ n)) {y : M₂} (hy : g y = x)
    {z : M₁} (hz : f z = ϖ ^ n • y) :
    adicTateModuleLevelδ ϖ hfg hf hg n x = Submodule.Quotient.mk z := by
  rw [adicTateModuleLevelδ, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    torsionByδ_eq hfg hf hg _ (y := y) hy hz, Submodule.quotEquivOfEq_mk]

/-- Multiplication by `ϖ` on `M₃[ϖ ^ (n + 1)] → M₃[ϖ ^ n]` corresponds to reduction
`M₁ ⧸ (ϖ) ^ (n + 1) M₁ → M₁ ⧸ (ϖ) ^ n M₁`. -/
private theorem adicTateModuleLevelδ_transition (n : ℕ)
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M₃ ϖ ^ (n + 1))) :
    adicTateModuleLevelδ ϖ hfg hf hg n ((torsionTower ϖ M₃).transition n x) =
      AdicCompletion.transitionMap _ M₁ n.le_succ (adicTateModuleLevelδ ϖ hfg hf hg (n + 1) x) := by
  -- lift `x` to `y ∈ M₂`; then `g (ϖ ^ (n + 1) y) = ϖ ^ (n + 1) x = 0`, so `ϖ ^ (n + 1) y = f z`
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z, hz⟩ := (hfg _).1 <| by
    rw [map_smul, hy]
    exact mem_ker_toModuleEnd_pow_iff.1 x.property
  rw [adicTateModuleLevelδ_eq ϖ hfg hf hg x hy hz, adicTateModuleLevelδ_eq ϖ hfg hf hg _
    (y := ϖ • y) (by rw [map_smul, hy, torsionTower_transition_apply])
    (by rw [hz, smul_smul, ← pow_succ])]
  simp only [AdicCompletion.transitionMap, Submodule.factorPow, Submodule.mapQ_apply,
    LinearMap.id_apply]

/-- When multiplication by `ϖ` is bijective on `M₂`, each level map is bijective. -/
private theorem bijective_adicTateModuleLevelδ (hϖ : Bijective fun x : M₂ ↦ ϖ • x) (n : ℕ) :
    Bijective (adicTateModuleLevelδ ϖ hfg hf hg n) := by
  have hn : Bijective fun x : M₂ ↦ ϖ ^ n • x := by
    simpa only [smul_iterate] using hϖ.iterate n
  -- the connecting map is the connecting isomorphism `torsionByδEquiv`
  have he : ⇑(torsionByδ (ϖ ^ n) hfg hf hg) = torsionByδEquiv _ hfg hf hg hn :=
    funext fun x ↦ (torsionByδEquiv_apply hfg hf hg hn x).symm
  simp only [adicTateModuleLevelδ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, he]
  exact (LinearEquiv.bijective _).comp ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _))

/-- The map from the `ϖ`-adic Tate module of `M₃` to the `ϖ`-adic completion of `M₁`, assembled
from the connecting maps. -/
private def adicTateModuleδ :
    adicTateModule ϖ M₃ →ₗ[R] AdicCompletion (Ideal.span {ϖ}) M₁ :=
  AdicCompletion.lift (Ideal.span {ϖ})
    (fun n ↦ adicTateModuleLevelδ ϖ hfg hf hg n ∘ₗ (torsionTower ϖ M₃).limπ n)
    fun {m n} hmn ↦ LinearMap.ext fun t ↦
      (Submodule.eq_factor_of_eq_factor_succ
        (fun _ _ h ↦ Submodule.pow_smul_top_le _ M₁ h :
          Antitone fun n ↦ (Ideal.span {ϖ} ^ n • ⊤ : Submodule R M₁))
        (fun n ↦ adicTateModuleLevelδ ϖ hfg hf hg n ((torsionTower ϖ M₃).limπ n t))
        (fun k ↦ by
          rw [← transition_comp_limπ, LinearMap.comp_apply, adicTateModuleLevelδ_transition])
        hmn).symm

private theorem adicTateModuleδ_apply_val (t : adicTateModule ϖ M₃) (n : ℕ) :
    (adicTateModuleδ ϖ hfg hf hg t).val n =
      adicTateModuleLevelδ ϖ hfg hf hg n ((torsionTower ϖ M₃).limπ n t) :=
  -- `AdicCompletion.eval_lift_apply`, through the definition by `AdicCompletion.lift`
  (rfl)

private theorem bijective_adicTateModuleδ (hϖ : Bijective fun x : M₂ ↦ ϖ • x) :
    Bijective (adicTateModuleδ ϖ hfg hf hg) := by
  have hb := bijective_adicTateModuleLevelδ ϖ hfg hf hg hϖ
  refine ⟨fun t t' h ↦ lim_ext _ fun n ↦ (hb n).1 ?_, fun c ↦ ?_⟩
  · rw [← adicTateModuleδ_apply_val, ← adicTateModuleδ_apply_val, h]
  · choose u hu using fun n ↦ (hb n).2 (c.val n)
    refine ⟨⟨u, (mem_lim _).2 fun n ↦ (hb n).1 ?_⟩, AdicCompletion.ext fun n ↦ ?_⟩
    · rw [adicTateModuleLevelδ_transition, hu, hu]
      exact c.property n.le_succ
    · rw [adicTateModuleδ_apply_val, limπ_apply, hu]

/-- **The Tate module of a cokernel.** Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of
`R`-modules on whose middle term multiplication by `ϖ` is bijective. Then the `ϖ`-adic Tate module
of `M₃` is the `ϖ`-adic completion `lim M₁ ⧸ ϖ ^ n M₁` of `M₁`: a compatible family of torsion
points `g y_n` with `ϖ ^ n y_n = f z_n` goes to the family of classes of the `z_n`
(`TauCeti.adicTateModuleEquivAdicCompletion_apply_val`). -/
def adicTateModuleEquivAdicCompletion (hϖ : Bijective fun x : M₂ ↦ ϖ • x) :
    adicTateModule ϖ M₃ ≃ₗ[R] AdicCompletion (Ideal.span {ϖ}) M₁ :=
  LinearEquiv.ofBijective (adicTateModuleδ ϖ hfg hf hg) (bijective_adicTateModuleδ ϖ hfg hf hg hϖ)

/-- The `n`-th component of the image of `t` in the completion is the class of `z`, where the
`n`-th component of `t` is `g y` and `ϖ ^ n y = f z`. -/
theorem adicTateModuleEquivAdicCompletion_apply_val (hϖ : Bijective fun x : M₂ ↦ ϖ • x)
    (t : adicTateModule ϖ M₃) {n : ℕ} {y : M₂} (hy : g y = (torsionTower ϖ M₃).limπ n t) {z : M₁}
    (hz : f z = ϖ ^ n • y) :
    (adicTateModuleEquivAdicCompletion ϖ hfg hf hg hϖ t).val n = Submodule.Quotient.mk z :=
  adicTateModuleLevelδ_eq ϖ hfg hf hg _ hy hz

end Cokernel

/-! ### The Tate module of `R[1/ϖ] / R` -/

section Localization

variable (E : Type w) [CommRing E] [Algebra R E] [IsLocalization.Away ϖ E]

/-- **The Tate module of `R[1/ϖ] / R` is the `ϖ`-adic completion of `R`**, for a nonzerodivisor
`ϖ` and the localization `E = R[1/ϖ]`: apply `TauCeti.adicTateModuleEquivAdicCompletion` to
`0 → R → E → E / R → 0`. For the fraction field `E` of a complete discrete valuation ring `O` with
uniformizer `ϖ`, this is `T_ϖ (E / O) ≅ O`. -/
def adicTateModuleAwayQuotientEquiv (hϖ : ϖ ∈ nonZeroDivisors R) :
    adicTateModule ϖ (E ⧸ LinearMap.range (Algebra.linearMap R E)) ≃ₗ[R]
      AdicCompletion (Ideal.span {ϖ}) R :=
  adicTateModuleEquivAdicCompletion ϖ (LinearMap.exact_map_mkQ_range _)
    (IsLocalization.injective E (Submonoid.powers_le.2 hϖ)) (Submodule.mkQ_surjective _) <| by
      simpa only [Algebra.smul_def] using
        IsUnit.isUnit_iff_mulLeft_bijective.1 (IsLocalization.Away.algebraMap_isUnit (S := E) ϖ)

/-- The `n`-th component of the image of `t` in `R̂` is the class of `a`, where the `n`-th
component of `t` is the class of `z ∈ E` and `ϖ ^ n z = a`, that is, `z = a / ϖ ^ n`. -/
theorem adicTateModuleAwayQuotientEquiv_apply_val (hϖ : ϖ ∈ nonZeroDivisors R)
    (t : adicTateModule ϖ (E ⧸ LinearMap.range (Algebra.linearMap R E))) {n : ℕ} {z : E}
    (hz : Submodule.Quotient.mk z =
      ((ModuleTower.torsionTower ϖ (E ⧸ LinearMap.range (Algebra.linearMap R E))).limπ n t :
        E ⧸ LinearMap.range (Algebra.linearMap R E)))
    {a : R} (ha : algebraMap R E a = ϖ ^ n • z) :
    (adicTateModuleAwayQuotientEquiv ϖ E hϖ t).val n = Submodule.Quotient.mk a :=
  adicTateModuleEquivAdicCompletion_apply_val ϖ _ _ _ _ t hz ha

end Localization

end TauCeti

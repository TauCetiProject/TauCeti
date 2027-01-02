/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.PowerKernel
public import TauCeti.Algebra.Module.LinearMap.End
public import TauCeti.Algebra.Module.Submodule.Pointwise.IdealSpanSingletonPow
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.BoundedPow
public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.Algebra.Module.Torsion.TateModule
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop

/-!
# The `ϖ`-adic Tate module of a module

Let `R` be a commutative ring, `ϖ ∈ R` and `M` an `R`-module. The `ϖ`-power torsion submodules
form a tower

`M[ϖ⁰] ← M[ϖ¹] ← M[ϖ²] ← ⋯`

whose transitions are multiplication by `ϖ`, not inclusion (`TauCeti.ModuleTower.tateTower`),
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
(`TauCeti.adicTateModuleδEquiv`). When it is only surjective on the middle term, the connecting maps
still assemble to a surjection from `T_ϖ M₃` onto this completion
(`TauCeti.surjective_adicTateModuleδ`). For a nonzerodivisor `ϖ` and the localization
`E = R[1/ϖ]` this identifies the Tate module of the divisible torsion module `E / R` with the
`ϖ`-adic completion of `R` (`TauCeti.adicTateModuleAwayQuotientEquiv`). For a discrete valuation
ring `O` with fraction field `E` this is `T_ϖ (E / O) ≅ Ô`, which is `O` when `O` is complete
(compose with the inverse of `AdicCompletion.ofLinearEquiv`).

The equivalence `TauCeti.tateModuleδEquiv` for the `p`-adic Tate module in
`TauCeti/Algebra/Module/Torsion/TateModule/Snake.lean` is the case `R = ℤ`, `ϖ = p` of this
construction, transported along `TauCeti.adicTateModule.addEquivTateModule`.

## Main definitions

* `TauCeti.ModuleTower.tateTower`: the tower `n ↦ M[ϖ^n]` with transitions multiplication by
  `ϖ`, and `TauCeti.ModuleTower.tateTowerMap` its functoriality.
* `TauCeti.adicTateModule`: the `ϖ`-adic Tate module `T_ϖ M`.
* `TauCeti.adicTateModule.proj`: the projection `T_ϖ M → M[ϖ^n]`.
* `TauCeti.adicTateModule.mk`, `TauCeti.adicTateModule.lift`: points and linear maps into `T_ϖ M`
  from compatible families.
* `TauCeti.adicTateModule.map`: the map of Tate modules induced by a linear map.
* `TauCeti.adicTateModule.addEquivTateModule`: `T_ϖ M ≃ T_p M` when `p = u ϖ^e` with `e > 0`.
* `TauCeti.adicTateModuleδ`: the map `T_ϖ M₃ → M̂₁` assembled from the connecting maps
  `TauCeti.adicTateModuleLevelδ` of `0 → M₁ → M₂ → M₃ → 0`.
* `TauCeti.adicTateModuleδEquiv`: `T_ϖ M₃ ≃ M̂₁` for `0 → M₁ → M₂ → M₃ → 0` with `ϖ`
  bijective on `M₂`.
* `TauCeti.adicTateModuleAwayQuotientEquiv`: `T_ϖ (R[1/ϖ] / R) ≃ R̂`.

## Main results

* `TauCeti.adicTateModule.smul_coe_limπ_succ`: the components satisfy `ϖ t_(n+1) = t_n`.
* `TauCeti.adicTateModule.isSMulRegular`: `ϖ` is regular on `T_ϖ M`.
* `TauCeti.adicTateModule_eq_bot_of_pow_smul_eq_zero`: bounded `ϖ`-power torsion has no Tate
  module.
* `TauCeti.adicTateModuleLevelδ_eq_mk_iff`: the level map sends `x` to the class of `z` exactly when
  `x = g y` with `f z = ϖⁿ y`.
* `TauCeti.exact_torsionByMap_adicTateModuleLevelδ`: the kernel of the level map
  `M₃[ϖ^n] → M₁ ⧸ (ϖ)^n M₁` is the image of `M₂[ϖ^n]`.
* `TauCeti.surjective_adicTateModuleδ`: `T_ϖ M₃ → M̂₁` is surjective when multiplication by `ϖ` is
  surjective on `M₂`.
* `TauCeti.adicTateModuleδ_eq_zero_iff_of_hasBoundedPowTorsion`: if the `ϖ`-power torsion of `M₁` is
  bounded, the kernel of `T_ϖ M₃ → M̂₁` consists of the points which lift to `T_ϖ M₂`. This is
  exactness at `T_ϖ M₃` (`TauCeti.exact_map_adicTateModuleδ_of_hasBoundedPowTorsion`).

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

/-! ### The tower of torsion submodules -/

namespace ModuleTower

/-- The **Tate tower** `M[ϖ⁰] ← M[ϖ¹] ← M[ϖ²] ← ⋯` of an `R`-module `M`, whose
transitions are multiplication by `ϖ`: the power-kernel tower of multiplication by `ϖ`. Its
`n`-th term is the torsion submodule `M[ϖ ^ n]` (`TauCeti.ker_toModuleEnd_pow`). -/
abbrev tateTower : ModuleTower.{v} R :=
  (DistribMulAction.toModuleEnd R M ϖ).powerKernelTower

variable {ϖ M}

/-- The transitions of the Tate tower are multiplication by `ϖ`. -/
@[simp]
theorem tateTower_transition_apply (n : ℕ)
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ (n + 1))) :
    ((tateTower ϖ M).transition n x : M) = ϖ • (x : M) := by
  rw [Module.End.powerKernelTower_transition_apply]
  simp only [DistribMulAction.toModuleEnd_apply, DistribSMul.toLinearMap_apply]

/-- The composite transitions of the Tate tower are multiplication by powers of `ϖ`. -/
@[simp]
theorem tateTower_transitionOfLE_apply {n k : ℕ} (h : n ≤ k)
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ k)) :
    ((tateTower ϖ M).transitionOfLE h x : M) = ϖ ^ (k - n) • (x : M) := by
  rw [Module.End.powerKernelTower_transitionOfLE_apply, ← map_pow,
    DistribMulAction.toModuleEnd_apply, DistribSMul.toLinearMap_apply]

variable (ϖ) {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear map `f : M → N` sends `M[ϖ ^ n]` to `N[ϖ ^ n]` and commutes with multiplication by
`ϖ`, so it induces a morphism of Tate towers. -/
def tateTowerMap (f : M →ₗ[R] N) : tateTower ϖ M ⟶ tateTower ϖ N :=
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

/-- The morphism of Tate towers induced by `f` is `f` on each term. -/
@[simp]
theorem coe_tateTowerMap_app_apply (f : M →ₗ[R] N) (n : ℕ)
    (x : LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ n)) :
    (((tateTowerMap ϖ f).app (op n)).hom x : N) = f x :=
  (rfl)

/-- The identity map induces the identity morphism of Tate towers. -/
@[simp]
theorem tateTowerMap_id :
    tateTowerMap ϖ (LinearMap.id : M →ₗ[R] M) = 𝟙 (tateTower ϖ M) := by
  ext n x
  exact coe_tateTowerMap_app_apply ϖ _ n.unop x

/-- Tate towers are functorial: a composite induces the composite morphism. -/
@[simp]
theorem tateTowerMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    tateTowerMap ϖ (g ∘ₗ f) = tateTowerMap ϖ f ≫ tateTowerMap ϖ g := by
  ext n x
  exact coe_tateTowerMap_app_apply ϖ _ n.unop x

end ModuleTower

/-! ### The Tate module -/

/-- The **`ϖ`-adic Tate module** `T_ϖ M = lim_n M[ϖ ^ n]` of an `R`-module `M`: the limit of the
Tate tower `TauCeti.ModuleTower.tateTower`, whose transitions are multiplication by `ϖ`. Its
points are the families `(t_n)` with `ϖ ^ n t_n = 0` and `ϖ t_(n+1) = t_n`; the `n`-th component
of `t` is `(ModuleTower.tateTower ϖ M).limπ n t`. -/
abbrev adicTateModule : Submodule R (ModuleTower.tateTower ϖ M).Product :=
  (ModuleTower.tateTower ϖ M).lim

namespace adicTateModule

open ModuleTower

variable {ϖ M}

/-- **The components of a Tate-module point are compatible**: `ϖ t_(n+1) = t_n`. -/
@[simp]
theorem smul_coe_limπ_succ (t : adicTateModule ϖ M) (n : ℕ) :
    ϖ • ((tateTower ϖ M).limπ (n + 1) t : M) = ((tateTower ϖ M).limπ n t : M) := by
  rw [← tateTower_transition_apply, ← LinearMap.comp_apply, transition_comp_limπ]

/-- The `n`-th component of a Tate-module point is killed by `ϖ ^ n`. -/
@[simp]
theorem pow_smul_coe_limπ_eq_zero (t : adicTateModule ϖ M) (n : ℕ) :
    ϖ ^ n • ((tateTower ϖ M).limπ n t : M) = 0 :=
  mem_ker_toModuleEnd_pow_iff.1 ((tateTower ϖ M).limπ n t).property

/-- The projection `T_ϖ M → M[ϖ ^ n]` of the Tate module to the `ϖ ^ n`-torsion submodule: the
`n`-th component `(ModuleTower.tateTower ϖ M).limπ n`, with values in `Submodule.torsionBy`. -/
def proj (n : ℕ) : adicTateModule ϖ M →ₗ[R] Submodule.torsionBy R M (ϖ ^ n) :=
  (LinearEquiv.ofEq _ _ (ker_toModuleEnd_pow ϖ M n)).toLinearMap ∘ₗ (tateTower ϖ M).limπ n

/-- The projection to `M[ϖ ^ n]` is the `n`-th component. -/
@[simp]
theorem coe_proj (t : adicTateModule ϖ M) (n : ℕ) :
    (proj n t : M) = ((tateTower ϖ M).limπ n t : M) :=
  (rfl)

/-- The projections of a Tate-module point are compatible: `ϖ t_(n+1) = t_n`. -/
theorem smul_coe_proj_succ (t : adicTateModule ϖ M) (n : ℕ) :
    ϖ • (proj (n + 1) t : M) = (proj n t : M) := by
  rw [coe_proj, coe_proj, smul_coe_limπ_succ]

/-- The components of a Tate-module point satisfy `t_m = ϖ ^ k t_(m+k)`. -/
theorem coe_limπ_eq_pow_smul (t : adicTateModule ϖ M) (m k : ℕ) :
    ((tateTower ϖ M).limπ m t : M) = ϖ ^ k • ((tateTower ϖ M).limπ (m + k) t : M) := by
  rw [← transitionOfLE_comp_limπ (tateTower ϖ M) (Nat.le_add_right m k), LinearMap.comp_apply,
    tateTower_transitionOfLE_apply, Nat.add_sub_cancel_left]

/-- A Tate-module point is determined by its components in `M`. -/
theorem ext {t t' : adicTateModule ϖ M}
    (h : ∀ n, ((tateTower ϖ M).limπ n t : M) = ((tateTower ϖ M).limπ n t' : M)) : t = t' :=
  lim_ext _ fun n ↦ Subtype.ext (h n)

/-- The Tate-module point with prescribed components `x n ∈ M`, which must satisfy
`ϖ ^ n x_n = 0` and `ϖ x_(n+1) = x_n`. -/
def mk (x : ℕ → M) (hx : ∀ n, ϖ ^ n • x n = 0) (hc : ∀ n, ϖ • x (n + 1) = x n) :
    adicTateModule ϖ M :=
  ⟨fun n ↦ (⟨x n, mem_ker_toModuleEnd_pow_iff.2 (hx n)⟩ :
      LinearMap.ker (DistribMulAction.toModuleEnd R M ϖ ^ n)),
    (mem_lim _).2 fun n ↦ Subtype.ext ((tateTower_transition_apply n _).trans (hc n))⟩

/-- The components of `TauCeti.adicTateModule.mk x` are the prescribed `x n`. -/
@[simp]
theorem coe_limπ_mk (x : ℕ → M) (hx : ∀ n, ϖ ^ n • x n = 0) (hc : ∀ n, ϖ • x (n + 1) = x n)
    (n : ℕ) : ((tateTower ϖ M).limπ n (mk x hx hc) : M) = x n := by
  rw [limπ_apply]
  rfl

section Lift

variable {Q : Type*} [AddCommGroup Q] [Module R Q] (f : ℕ → Q →ₗ[R] M)
  (hf : ∀ n x, ϖ ^ n • f n x = 0) (hc : ∀ n x, ϖ • f (n + 1) x = f n x)

/-- **The universal property of the Tate module**: linear maps `f n : Q → M` with values killed by
`ϖ ^ n` and satisfying `ϖ f_(n+1) = f_n` induce a linear map `Q → T_ϖ M`. -/
def lift : Q →ₗ[R] adicTateModule ϖ M :=
  (tateTower ϖ M).limLift
    (fun n ↦ (f n).codRestrict _ fun x ↦ mem_ker_toModuleEnd_pow_iff.2 (hf n x))
    fun n ↦ LinearMap.ext fun x ↦ Subtype.ext ((tateTower_transition_apply n _).trans (hc n x))

/-- The components of the map induced by a compatible family are the maps of the family. -/
@[simp]
theorem coe_limπ_lift (x : Q) (n : ℕ) :
    ((tateTower ϖ M).limπ n (lift f hf hc x) : M) = f n x := by
  rw [lift, ← LinearMap.comp_apply, limπ_comp_limLift, LinearMap.codRestrict_apply]

/-- The linear map induced by a compatible family is the only one with the maps of the family as
components. -/
theorem lift_unique {φ : Q →ₗ[R] adicTateModule ϖ M}
    (hφ : ∀ n x, ((tateTower ϖ M).limπ n (φ x) : M) = f n x) : φ = lift f hf hc :=
  LinearMap.ext fun x ↦ ext fun n ↦ (hφ n x).trans (coe_limπ_lift f hf hc x n).symm

end Lift

section Map

variable (ϖ) {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The map of `ϖ`-adic Tate modules induced by a linear map, componentwise. -/
def map (f : M →ₗ[R] N) : adicTateModule ϖ M →ₗ[R] adicTateModule ϖ N :=
  limMap (tateTowerMap ϖ f)

/-- The map of Tate modules induced by `f` applies `f` to each component. -/
@[simp]
theorem coe_limπ_map (f : M →ₗ[R] N) (t : adicTateModule ϖ M) (n : ℕ) :
    ((tateTower ϖ N).limπ n (map ϖ f t) : N) = f ((tateTower ϖ M).limπ n t : M) := by
  rw [map, ← LinearMap.comp_apply, limπ_comp_limMap, LinearMap.comp_apply,
    coe_tateTowerMap_app_apply]

/-- The identity map induces the identity of Tate modules. -/
@[simp]
theorem map_id : map ϖ (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  rw [map, tateTowerMap_id, limMap_id]

/-- The Tate module is functorial: a composite induces the composite map. -/
@[simp]
theorem map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map ϖ (g ∘ₗ f) = map ϖ g ∘ₗ map ϖ f := by
  rw [map, tateTowerMap_comp, limMap_comp, map, map]

end Map

/-- **The Tate module is `ϖ`-torsion-free**: multiplication by `ϖ` on `T_ϖ M` is injective. If
`ϖ t = 0`, then each component `t_n = ϖ t_(n+1)` vanishes. -/
theorem isSMulRegular : IsSMulRegular (adicTateModule ϖ M) ϖ := by
  intro t t' h
  refine ext fun n ↦ ?_
  have h' := congrArg (fun s : adicTateModule ϖ M ↦ ((tateTower ϖ M).limπ (n + 1) s : M)) h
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
    (((↑u⁻¹ : R) ^ n • ((Submodule.subtype _).comp ((tateTower ϖ M).limπ (e * n)))) :
      adicTateModule ϖ M →ₗ[R] M).toAddMonoidHom _ fun t ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, natCast_pow_smul hp, smul_smul,
      show (u : R) ^ n * ϖ ^ (e * n) * (↑u⁻¹ : R) ^ n = ϖ ^ (e * n) by
        rw [mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul],
      pow_smul_coe_limπ_eq_zero]

private theorem coe_toTateModuleLevel (hp : (p : R) = u * ϖ ^ e) (n : ℕ)
    (t : adicTateModule ϖ M) :
    (toTateModuleLevel hp n t : M) = (↑u⁻¹ : R) ^ n • ((tateTower ϖ M).limπ (e * n) t : M) :=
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
      (↑u⁻¹ : R) ^ n • ((tateTower ϖ M).limπ (e * n) t : M) := by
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
    ((tateTower ϖ M).limπ s (ofTateModule hp he x) : M) =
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
      (↑u⁻¹ : R) ^ n • ((tateTower ϖ M).limπ (e * n) t : M) :=
  coe_proj_toTateModule hp t n

/-- The `s`-th component of the image of `x ∈ T_p M` in the `ϖ`-adic Tate module is
`ϖ ^ ((e - 1) s) u ^ s x_s`. -/
@[simp]
theorem coe_limπ_addEquivTateModule_symm (hp : (p : R) = u * ϖ ^ e) (he : 0 < e)
    (x : TateModule p M) (s : ℕ) :
    ((tateTower ϖ M).limπ s ((addEquivTateModule hp he).symm x) : M) =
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

/-- The connecting map `M₃[ϖ ^ n] → M₁ ⧸ (ϖ) ^ n M₁` of a short exact sequence
`0 → M₁ → M₂ → M₃ → 0`, with the target written as the `n`-th level of the `ϖ`-adic completion of
`M₁`. -/
def adicTateModuleLevelδ (n : ℕ) :
    Submodule.torsionBy R M₃ (ϖ ^ n) →ₗ[R] M₁ ⧸ (Ideal.span {ϖ} ^ n • ⊤ : Submodule R M₁) :=
  (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_pow_smul ϖ n ⊤).symm).toLinearMap ∘ₗ
    torsionByδ (ϖ ^ n) hfg hf hg

/-- The level map sends `g y` with `ϖ ^ n y = f z` to the class of `z`. -/
theorem adicTateModuleLevelδ_eq {n : ℕ} (x : Submodule.torsionBy R M₃ (ϖ ^ n)) {y : M₂}
    (hy : g y = x) {z : M₁} (hz : f z = ϖ ^ n • y) :
    adicTateModuleLevelδ ϖ hfg hf hg n x = Submodule.Quotient.mk z := by
  rw [adicTateModuleLevelδ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    torsionByδ_eq hfg hf hg _ hy hz, Submodule.quotEquivOfEq_mk]

/-- **The value of the level map.** The level map sends `x ∈ M₃[ϖⁿ]` to the class of `z ∈ M₁`
exactly when `x` has a preimage `y` in `M₂` with `ϖⁿ y = f z`. -/
theorem adicTateModuleLevelδ_eq_mk_iff {n : ℕ} {x : Submodule.torsionBy R M₃ (ϖ ^ n)} {z : M₁} :
    adicTateModuleLevelδ ϖ hfg hf hg n x = Submodule.Quotient.mk z ↔
      ∃ y, g y = x ∧ f z = ϖ ^ n • y := by
  rw [← torsionByδ_eq_mk_iff hfg hf hg, adicTateModuleLevelδ, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← Submodule.quotEquivOfEq_mk _ _
      (Submodule.ideal_span_singleton_pow_smul ϖ n ⊤).symm, EmbeddingLike.apply_eq_iff_eq]

/-- **Compatibility with the transition maps.** Multiplication by `ϖ` on
`M₃[ϖ ^ (n + 1)] → M₃[ϖ ^ n]` corresponds to reduction
`M₁ ⧸ (ϖ) ^ (n + 1) M₁ → M₁ ⧸ (ϖ) ^ n M₁`. -/
theorem adicTateModuleLevelδ_eq_factorPow_of_eq_smul {n : ℕ}
    (x : Submodule.torsionBy R M₃ (ϖ ^ (n + 1))) (y : Submodule.torsionBy R M₃ (ϖ ^ n))
    (hy : (y : M₃) = ϖ • (x : M₃)) :
    adicTateModuleLevelδ ϖ hfg hf hg n y =
      Submodule.factorPow (Ideal.span {ϖ}) M₁ n.le_succ
        (adicTateModuleLevelδ ϖ hfg hf hg (n + 1) x) := by
  -- `torsionByδ_apply_eq_factor_of_eq_smul`, with `ϖ ^ (n + 1)` in place of `ϖ * ϖ ^ n`
  have key : ∀ (r : R) (_ : r = ϖ * ϖ ^ n) (hle : r • (⊤ : Submodule R M₁) ≤ ϖ ^ n • ⊤)
      (x : Submodule.torsionBy R M₃ r), (y : M₃) = ϖ • (x : M₃) →
      torsionByδ (ϖ ^ n) hfg hf hg y = Submodule.factor hle (torsionByδ r hfg hf hg x) := by
    rintro _ rfl _ x hy
    exact torsionByδ_apply_eq_factor_of_eq_smul hfg hf hg x y hy
  have hle : ϖ ^ (n + 1) • (⊤ : Submodule R M₁) ≤ ϖ ^ n • ⊤ := by
    rw [← Submodule.ideal_span_singleton_pow_smul, ← Submodule.ideal_span_singleton_pow_smul]
    exact Submodule.pow_smul_top_le _ M₁ n.le_succ
  simp only [adicTateModuleLevelδ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    key _ (pow_succ' ϖ n) hle x hy]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (torsionByδ (ϖ ^ (n + 1)) hfg hf hg x)
  rw [← hz]
  simp [Submodule.factorPow]

/-- **Exactness at `M₃[ϖ ^ n]`.** The kernel of the level map `M₃[ϖ ^ n] → M₁ ⧸ (ϖ) ^ n M₁` is the
image of `M₂[ϖ ^ n]`: this is `TauCeti.exact_torsionByMap_torsionByδ`. -/
theorem exact_torsionByMap_adicTateModuleLevelδ (n : ℕ) :
    Exact (torsionByMap (ϖ ^ n) g) (adicTateModuleLevelδ ϖ hfg hf hg n) := by
  rw [adicTateModuleLevelδ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (exact_torsionByMap_torsionByδ hfg hf hg).comp_injective _ (LinearEquiv.injective _)
    (map_zero _)

/-- When multiplication by `ϖ` is surjective on `M₂`, each level map is surjective. -/
theorem surjective_adicTateModuleLevelδ (hϖ : Surjective fun x : M₂ ↦ ϖ • x) (n : ℕ) :
    Surjective (adicTateModuleLevelδ ϖ hfg hf hg n) := by
  have hn : Surjective fun x : M₂ ↦ ϖ ^ n • x := by
    simpa only [smul_iterate] using hϖ.iterate n
  rw [adicTateModuleLevelδ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.surjective _).comp (surjective_torsionByδ hfg hf hg hn)

/-- When multiplication by `ϖ` is bijective on `M₂`, each level map is bijective. -/
theorem bijective_adicTateModuleLevelδ (hϖ : Bijective fun x : M₂ ↦ ϖ • x) (n : ℕ) :
    Bijective (adicTateModuleLevelδ ϖ hfg hf hg n) := by
  refine ⟨?_, surjective_adicTateModuleLevelδ ϖ hfg hf hg hϖ.2 n⟩
  have hn : Injective fun x : M₂ ↦ ϖ ^ n • x := by
    simpa only [smul_iterate] using hϖ.1.iterate n
  rw [adicTateModuleLevelδ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp (injective_torsionByδ hfg hf hg hn)

/-- The level maps on the components of a Tate-module point are compatible with reduction. -/
private theorem transitionMap_comp_adicTateModuleLevelδ_comp_proj {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap (Ideal.span {ϖ}) M₁ hmn ∘ₗ
        adicTateModuleLevelδ ϖ hfg hf hg n ∘ₗ adicTateModule.proj n =
      adicTateModuleLevelδ ϖ hfg hf hg m ∘ₗ adicTateModule.proj m :=
  IsAdicComplete.StrictMono.factorPow_comp_eq_of_factorPow_comp_succ_eq
    (I := Ideal.span {ϖ}) (a := id) strictMono_id
    (fun n ↦ adicTateModuleLevelδ ϖ hfg hf hg n ∘ₗ adicTateModule.proj n)
    (LinearMap.ext fun t ↦ (adicTateModuleLevelδ_eq_factorPow_of_eq_smul ϖ hfg hf hg _ _
      (adicTateModule.smul_coe_proj_succ t _).symm).symm) hmn

/-- The map from the `ϖ`-adic Tate module of `M₃` to the `ϖ`-adic completion of `M₁`, assembled
from the level maps. -/
def adicTateModuleδ : adicTateModule ϖ M₃ →ₗ[R] AdicCompletion (Ideal.span {ϖ}) M₁ :=
  AdicCompletion.lift (Ideal.span {ϖ})
    (fun n ↦ adicTateModuleLevelδ ϖ hfg hf hg n ∘ₗ adicTateModule.proj n)
    (transitionMap_comp_adicTateModuleLevelδ_comp_proj ϖ hfg hf hg)

/-- The `n`-th component of the image of a Tate-module point is the image of its `n`-th level. -/
@[simp]
theorem adicTateModuleδ_apply_val (t : adicTateModule ϖ M₃) (n : ℕ) :
    (adicTateModuleδ ϖ hfg hf hg t).val n =
      adicTateModuleLevelδ ϖ hfg hf hg n (adicTateModule.proj n t) :=
  AdicCompletion.eval_lift_apply (Ideal.span {ϖ}) _
    (transitionMap_comp_adicTateModuleLevelδ_comp_proj ϖ hfg hf hg) n t

/-- **Surjectivity onto the completion.** If multiplication by `ϖ` is surjective on `M₂`, every
element of the `ϖ`-adic completion of `M₁` comes from the Tate module of `M₃`. -/
theorem surjective_adicTateModuleδ (hϖ : Surjective fun x : M₂ ↦ ϖ • x) :
    Surjective (adicTateModuleδ ϖ hfg hf hg) := by
  intro c
  -- Representatives `z n` of the components of `c` satisfy `z (n + 1) = z n + ϖ ^ n • w n`.
  obtain ⟨z, rfl⟩ := AdicCompletion.mk_surjective (Ideal.span {ϖ}) M₁ c
  have hzw (n : ℕ) : ∃ w, ϖ ^ n • w = z (n + 1) - z n := by
    have hmem := (Submodule.Quotient.eq _).1 (z.mk_eq_mk n.le_succ)
    rwa [Submodule.ideal_span_singleton_pow_smul, Submodule.mem_smul_top_iff_exists] at hmem
  choose w hw using hzw
  choose r hr using hϖ
  -- Choose `y n` with `ϖ • y (n + 1) = y n + f (w n)`, so that `ϖ ^ n • y n = f (z n)`. Then the
  -- family `g (y n)` is compatible, and the level maps send it to the classes of the `z n`.
  let y (n : ℕ) : M₂ := Nat.rec (f (z 0)) (fun n y ↦ r (y + f (w n))) n
  have hy0 : y 0 = f (z 0) := rfl
  have hy (n : ℕ) : ϖ • y (n + 1) = y n + f (w n) := hr _
  have hyz (n : ℕ) : f (z n) = ϖ ^ n • y n := by
    induction n with
    | zero => rw [pow_zero, one_smul, hy0]
    | succ n ih =>
      rw [pow_succ, mul_smul, hy, smul_add, ← ih, ← map_smul, hw, map_sub, add_sub_cancel]
  refine ⟨adicTateModule.mk (fun n ↦ g (y n))
    (fun n ↦ by rw [← map_smul, ← hyz, hfg.apply_apply_eq_zero])
    (fun n ↦ by rw [← map_smul, hy, map_add, hfg.apply_apply_eq_zero, add_zero]),
    AdicCompletion.ext fun n ↦ ?_⟩
  rw [adicTateModuleδ_apply_val, AdicCompletion.mk_apply_coe, Submodule.mkQ_apply]
  exact adicTateModuleLevelδ_eq ϖ hfg hf hg _
    (by rw [adicTateModule.coe_proj, adicTateModule.coe_limπ_mk]) (hyz n)

/-- **The kernel of the map to the completion, for bounded torsion.** If the `ϖ`-power torsion of
`M₁` is bounded, a point of `T_ϖ M₃` goes to zero in the completion of `M₁` exactly when it lifts to
`T_ϖ M₂`. The modules may lie in different universes. -/
theorem adicTateModuleδ_eq_zero_iff_of_hasBoundedPowTorsion
    (hb : Module.HasBoundedPowTorsion M₁ ϖ) {t : adicTateModule ϖ M₃} :
    adicTateModuleδ ϖ hfg hf hg t = 0 ↔ ∃ s : adicTateModule ϖ M₂,
      ∀ n, g (adicTateModule.proj n s) = adicTateModule.proj n t := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ AdicCompletion.ext fun n ↦ ?_⟩
  · -- choose `y n ∈ M₂[ϖⁿ]` above the `n`-th component of `t`; if `ϖ ^ N` kills the `ϖ`-power
    -- torsion of `M₁`, then the lifts `ϖ ^ N • y (N + n)` of the components of `t` are compatible
    have h' (n : ℕ) : ∃ y, g y = adicTateModule.proj n t ∧ f 0 = ϖ ^ n • y := by
      rw [← adicTateModuleLevelδ_eq_mk_iff ϖ hfg hf hg, ← adicTateModuleδ_apply_val, h,
        AdicCompletion.val_zero_apply, Submodule.Quotient.mk_zero]
    choose y hy hy0 using h'
    obtain ⟨N, hN⟩ := Module.hasBoundedPowTorsion_iff.mp hb
    simp only [map_zero, eq_comm (a := (0 : M₂))] at hy0
    have hcomp (m : ℕ) : ϖ • ϖ ^ N • y (m + 1) = ϖ ^ N • y m := by
      obtain ⟨z, hz⟩ := (hfg (ϖ • y (m + 1) - y m)).1 <| by
        rw [map_sub, map_smul, hy, hy, adicTateModule.smul_coe_proj_succ, sub_self]
      have hzϖ : ϖ ^ (m + 1) • z = 0 := hf <| by
        simp only [map_smul, hz, map_zero]
        linear_combination (norm := module) ϖ • hy0 (m + 1) - ϖ • hy0 m
      have hNz : ϖ ^ N • (ϖ • y (m + 1) - y m) = 0 := by
        rw [← hz, ← map_smul, hN z _ hzϖ, map_zero]
      linear_combination (norm := module) hNz
    refine ⟨adicTateModule.mk (fun n ↦ ϖ ^ N • y (N + n))
      (fun n ↦ by rw [smul_smul, ← pow_add, Nat.add_comm, hy0]) fun n ↦ hcomp (N + n), fun n ↦ ?_⟩
    rw [adicTateModule.coe_proj, adicTateModule.coe_limπ_mk, map_smul, hy, adicTateModule.coe_proj,
      adicTateModule.coe_proj, Nat.add_comm, ← adicTateModule.coe_limπ_eq_pow_smul]
  · rw [adicTateModuleδ_apply_val, AdicCompletion.val_zero_apply, ← Submodule.Quotient.mk_zero,
      adicTateModuleLevelδ_eq_mk_iff]
    exact ⟨_, hs n, by
      rw [map_zero, adicTateModule.coe_proj, adicTateModule.pow_smul_coe_limπ_eq_zero]⟩

/-- **Exactness at `T_ϖ M₃` for bounded torsion.** If the `ϖ`-power torsion of `M₁` is bounded, the
kernel of `T_ϖ M₃ → M̂₁` is the image of `T_ϖ M₂`. -/
theorem exact_map_adicTateModuleδ_of_hasBoundedPowTorsion {M₂ M₃ : Type v} [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hb : Module.HasBoundedPowTorsion M₁ ϖ) :
    Exact (adicTateModule.map ϖ g) (adicTateModuleδ ϖ hfg hf hg) := fun t ↦ by
  rw [adicTateModuleδ_eq_zero_iff_of_hasBoundedPowTorsion ϖ hfg hf hg hb]
  refine exists_congr fun s ↦ ⟨fun h ↦ adicTateModule.ext fun n ↦ ?_, ?_⟩
  · rw [adicTateModule.coe_limπ_map, ← adicTateModule.coe_proj, h, adicTateModule.coe_proj]
  · rintro rfl n
    rw [adicTateModule.coe_proj, adicTateModule.coe_proj, adicTateModule.coe_limπ_map]

/-- When multiplication by `ϖ` is bijective on `M₂`, the map from the Tate module of `M₃` to the
`ϖ`-adic completion of `M₁` is bijective. -/
theorem bijective_adicTateModuleδ (hϖ : Bijective fun x : M₂ ↦ ϖ • x) :
    Bijective (adicTateModuleδ ϖ hfg hf hg) := by
  refine ⟨fun t t' h ↦ adicTateModule.ext fun n ↦ ?_, surjective_adicTateModuleδ ϖ hfg hf hg hϖ.2⟩
  rw [← adicTateModule.coe_proj, ← adicTateModule.coe_proj]
  refine congrArg Subtype.val ((bijective_adicTateModuleLevelδ ϖ hfg hf hg hϖ n).1 ?_)
  rw [← adicTateModuleδ_apply_val, ← adicTateModuleδ_apply_val, h]

/-- **The Tate module of a cokernel.** Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of
`R`-modules on whose middle term multiplication by `ϖ` is bijective. Then the `ϖ`-adic Tate module
of `M₃` is the `ϖ`-adic completion `lim M₁ ⧸ ϖ ^ n M₁` of `M₁`: a compatible family of torsion
points `g y_n` with `ϖ ^ n y_n = f z_n` goes to the family of classes of the `z_n`
(`TauCeti.adicTateModuleδEquiv_apply_val`). -/
def adicTateModuleδEquiv (hϖ : Bijective fun x : M₂ ↦ ϖ • x) :
    adicTateModule ϖ M₃ ≃ₗ[R] AdicCompletion (Ideal.span {ϖ}) M₁ :=
  LinearEquiv.ofBijective (adicTateModuleδ ϖ hfg hf hg) (bijective_adicTateModuleδ ϖ hfg hf hg hϖ)

/-- The equivalence is the map assembled from the level maps. -/
@[simp]
theorem adicTateModuleδEquiv_apply (hϖ : Bijective fun x : M₂ ↦ ϖ • x)
    (t : adicTateModule ϖ M₃) :
    adicTateModuleδEquiv ϖ hfg hf hg hϖ t = adicTateModuleδ ϖ hfg hf hg t :=
  (rfl)

/-- The `n`-th component of the image of `t` in the completion is the class of `z`, where the
`n`-th component of `t` is `g y` and `ϖ ^ n y = f z`. -/
theorem adicTateModuleδEquiv_apply_val (hϖ : Bijective fun x : M₂ ↦ ϖ • x)
    (t : adicTateModule ϖ M₃) {n : ℕ} {y : M₂} (hy : g y = adicTateModule.proj n t) {z : M₁}
    (hz : f z = ϖ ^ n • y) :
    (adicTateModuleδEquiv ϖ hfg hf hg hϖ t).val n = Submodule.Quotient.mk z := by
  rw [adicTateModuleδEquiv_apply, adicTateModuleδ_apply_val,
    adicTateModuleLevelδ_eq ϖ hfg hf hg _ hy hz]

/-- The inverse equivalence sends a compatible family of classes to the Tate-module point whose
`n`-th level is sent to the `n`-th class. -/
@[simp]
theorem adicTateModuleLevelδ_proj_adicTateModuleδEquiv_symm (hϖ : Bijective fun x : M₂ ↦ ϖ • x)
    (c : AdicCompletion (Ideal.span {ϖ}) M₁) (n : ℕ) :
    adicTateModuleLevelδ ϖ hfg hf hg n
        (adicTateModule.proj n ((adicTateModuleδEquiv ϖ hfg hf hg hϖ).symm c)) =
      c.val n := by
  rw [← adicTateModuleδ_apply_val, ← adicTateModuleδEquiv_apply ϖ hfg hf hg hϖ,
    LinearEquiv.apply_symm_apply]

/-- The `n`-th level of the inverse image of `c` is the torsion point that the level map sends to
the `n`-th class of `c`. -/
theorem proj_adicTateModuleδEquiv_symm_eq_of_adicTateModuleLevelδ_eq
    (hϖ : Bijective fun x : M₂ ↦ ϖ • x) (c : AdicCompletion (Ideal.span {ϖ}) M₁) {n : ℕ}
    {y : Submodule.torsionBy R M₃ (ϖ ^ n)} (hy : adicTateModuleLevelδ ϖ hfg hf hg n y = c.val n) :
    adicTateModule.proj n ((adicTateModuleδEquiv ϖ hfg hf hg hϖ).symm c) = y :=
  (bijective_adicTateModuleLevelδ ϖ hfg hf hg hϖ n).1 <| by
    rw [adicTateModuleLevelδ_proj_adicTateModuleδEquiv_symm, hy]

/-- The `n`-th level of the inverse image of `c` is `g y`, where the `n`-th component of `c` is
the class of `z` and `ϖ ^ n y = f z`. -/
theorem coe_proj_adicTateModuleδEquiv_symm (hϖ : Bijective fun x : M₂ ↦ ϖ • x)
    (c : AdicCompletion (Ideal.span {ϖ}) M₁) {n : ℕ} {z : M₁}
    (hz : Submodule.Quotient.mk z = c.val n) {y : M₂} (hy : f z = ϖ ^ n • y) :
    (adicTateModule.proj n ((adicTateModuleδEquiv ϖ hfg hf hg hϖ).symm c) : M₃) = g y := by
  have hmem : g y ∈ Submodule.torsionBy R M₃ (ϖ ^ n) :=
    (Submodule.mem_torsionBy_iff _ _).2 <| by rw [← map_smul, ← hy, hfg.apply_apply_eq_zero]
  rw [proj_adicTateModuleδEquiv_symm_eq_of_adicTateModuleLevelδ_eq ϖ hfg hf hg hϖ c
    (y := ⟨g y, hmem⟩) (by rw [adicTateModuleLevelδ_eq ϖ hfg hf hg _ rfl hy, hz])]

end Cokernel

/-! ### The Tate module of `R[1/ϖ] / R` -/

section Localization

variable (E : Type w) [CommRing E] [Algebra R E] [IsLocalization.Away ϖ E]

/-- **The Tate module of `R[1/ϖ] / R` is the `ϖ`-adic completion of `R`**, for a nonzerodivisor
`ϖ` and the localization `E = R[1/ϖ]`: apply `TauCeti.adicTateModuleδEquiv` to
`0 → R → E → E / R → 0`. For the fraction field `E` of a discrete valuation ring `O` with
uniformizer `ϖ`, this is `T_ϖ (E / O) ≅ Ô`. If `O` is `ϖ`-adically complete, composing with the
inverse of `AdicCompletion.ofLinearEquiv` gives `T_ϖ (E / O) ≅ O`. -/
def adicTateModuleAwayQuotientEquiv (hϖ : ϖ ∈ nonZeroDivisors R) :
    adicTateModule ϖ (E ⧸ LinearMap.range (Algebra.linearMap R E)) ≃ₗ[R]
      AdicCompletion (Ideal.span {ϖ}) R :=
  adicTateModuleδEquiv ϖ (LinearMap.exact_map_mkQ_range _)
    (IsLocalization.injective E (Submonoid.powers_le.2 hϖ)) (Submodule.mkQ_surjective _) <| by
      simpa only [Algebra.smul_def] using
        IsUnit.isUnit_iff_mulLeft_bijective.1 (IsLocalization.Away.algebraMap_isUnit (S := E) ϖ)

/-- The `n`-th component of the image of `t` in `R̂` is the class of `a`, where the `n`-th
component of `t` is the class of `z ∈ E` and `ϖ ^ n z = a`, that is, `z = a / ϖ ^ n`. -/
theorem adicTateModuleAwayQuotientEquiv_apply_val (hϖ : ϖ ∈ nonZeroDivisors R)
    (t : adicTateModule ϖ (E ⧸ LinearMap.range (Algebra.linearMap R E))) {n : ℕ} {z : E}
    (hz : Submodule.Quotient.mk z =
      (adicTateModule.proj n t : E ⧸ LinearMap.range (Algebra.linearMap R E)))
    {a : R} (ha : algebraMap R E a = ϖ ^ n • z) :
    (adicTateModuleAwayQuotientEquiv ϖ E hϖ t).val n = Submodule.Quotient.mk a :=
  adicTateModuleδEquiv_apply_val ϖ _ _ _ _ t hz ha

/-- The `n`-th component of the inverse image of `c ∈ R̂` is the class of `z ∈ E`, where the
`n`-th component of `c` is the class of `a` and `ϖ ^ n z = a`, that is, `z = a / ϖ ^ n`. -/
theorem coe_proj_adicTateModuleAwayQuotientEquiv_symm (hϖ : ϖ ∈ nonZeroDivisors R)
    (c : AdicCompletion (Ideal.span {ϖ}) R) {n : ℕ} {a : R}
    (ha : Submodule.Quotient.mk a = c.val n) {z : E} (hz : algebraMap R E a = ϖ ^ n • z) :
    (adicTateModule.proj n ((adicTateModuleAwayQuotientEquiv ϖ E hϖ).symm c) :
        E ⧸ LinearMap.range (Algebra.linearMap R E)) =
      Submodule.Quotient.mk z :=
  coe_proj_adicTateModuleδEquiv_symm ϖ _ _ _ _ c ha hz

end Localization

end TauCeti

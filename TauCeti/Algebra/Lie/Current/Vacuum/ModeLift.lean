/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Basic
public import TauCeti.Algebra.Lie.Current.SmoothAction

/-!
# Linear maps out of the vacuum module from families of modes

Let `V = U / I₀` be the vacuum module of an invariant symmetric form `Φ` on a Lie algebra `L` at
the central value `a` (`TauCeti.CurrentAlgebra.VacuumModule`). By its universal property
(`TauCeti.CurrentAlgebra.vacuumHomEquiv`), a vector killed by the nonnegative currents in a module
over the level enveloping algebra `U` gives a map out of `V`. In practice one often has less than a
module over `U`: only operators `ρ n x` on an `R`-module `W`, for `n : ℤ` and `x : L`, with the
commutator relations of the affine modes `xₙ = x ⊗ tⁿ`,

`[ρ m x, ρ n y] = ρ (m + n) [x, y] + a n δ_{m + n, 0} Φ(x, y)`,

and no smoothness. Examples are the modes of affine currents in a vertex algebra, and the operators
`B ↦ J^x(z)₍ₙ₎ B` on all fields on a smooth module.

This file shows that such a family is enough. If `w : W` satisfies `ρ n x w = 0` for all `n ≥ 0`,
there is a unique `R`-linear map `V → W` sending `|0⟩` to `w` and intertwining `xₙ` with `ρ n x`
(`TauCeti.CurrentAlgebra.vacuumModeLift`, `TauCeti.CurrentAlgebra.eq_vacuumModeLift`).

The proof passes to the subspace of vectors killed by all `ρ n x` with `n` above a cutoff which does
not depend on `x`. The modes preserve it, and there they give a smooth representation of the
polynomial currents. It extends by finite truncation to the formal currents and hence to `U`. The
subspace contains `w`, whose orbit map factors through `V`.

## Main definitions

* `TauCeti.CurrentAlgebra.vacuumModeLift`: the linear map `V → W` attached to a family of modes and
  a vector killed by the nonnegative ones.

## Main results

* `TauCeti.CurrentAlgebra.vacuumModeLift_vacuum`: the lift sends `|0⟩` to the given vector.
* `TauCeti.CurrentAlgebra.vacuumModeLift_ncoeff_currentField_apply`: it intertwines the modes.
* `TauCeti.CurrentAlgebra.vacuumModule_linearMap_ext`: linear maps out of `V` which intertwine the
  modes with the same family agree once they agree on `|0⟩`.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.4, for the vacuum
  module as an induced module.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §2.2.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup W] [Module R W]

/-! ### Uniqueness -/

section Ext

variable {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-- **Linear maps out of the vacuum module are determined by the modes.** Two `R`-linear maps
`V → W` which agree on `|0⟩` and intertwine the modes `xₙ = J^x[[n]]` with the same operators
`ρ n x` are equal. No relation between the operators is needed. -/
theorem vacuumModule_linearMap_ext {f g : VacuumModule Φ hΦ hΦs a →ₗ[R] W}
    {ρ : ℤ → L → Module.End R W} (h₀ : f (vacuum Φ hΦ hΦs a) = g (vacuum Φ hΦ hΦs a))
    (hf : ∀ (x : L) (n : ℤ) (v : VacuumModule Φ hΦ hΦs a), f (((J x)[[n]]) v) = ρ n x (f v))
    (hg : ∀ (x : L) (n : ℤ) (v : VacuumModule Φ hΦ hΦs a), g (((J x)[[n]]) v) = ρ n x (g v)) :
    f = g :=
  LinearMap.eqLocus_eq_top.1 <| eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem h₀
    fun x n v hv ↦ by rw [LinearMap.mem_eqLocus, hf, hg, LinearMap.mem_eqLocus.1 hv]

end Ext

/-! ### Existence -/

section Lift

variable {Φ : LinearMap.BilinForm R L} {a : R} {ρ : ℤ → L →ₗ[R] Module.End R W}

local notation "P" => LieAlgebra.loopAlgebra R ℤ L

/-! #### The bounded subspace -/

variable (ρ) in
/-- The vectors killed by every mode `ρ n x` of order above a cutoff which does not depend on
`x`. On this subspace the modes form a smooth representation. -/
private def boundedSubmodule : Submodule R W where
  carrier := {w | ∃ N : ℤ, ∀ (x : L) (n : ℤ), N ≤ n → ρ n x w = 0}
  add_mem' := by
    rintro w w' ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨max N N', fun x n hn ↦ by
      rw [map_add, hN x n (le_of_max_le_left hn), hN' x n (le_of_max_le_right hn), add_zero]⟩
  zero_mem' := ⟨0, fun _ _ _ ↦ map_zero _⟩
  smul_mem' := by
    rintro r w ⟨N, hN⟩
    exact ⟨N, fun x n hn ↦ by rw [map_smul, hN x n hn, smul_zero]⟩

/-- A vector killed by the nonnegative modes lies in the bounded subspace. -/
private theorem mem_boundedSubmodule {w : W} (hw : ∀ (x : L) (n : ℤ), 0 ≤ n → ρ n x w = 0) :
    w ∈ boundedSubmodule ρ :=
  ⟨0, hw⟩

variable (hρ : ∀ (x y : L) (m n : ℤ), ρ m x * ρ n y - ρ n y * ρ m x =
  ρ (m + n) ⁅x, y⁆ + algebraMap R (Module.End R W) (if m + n = 0 then a * n * Φ x y else 0))
include hρ

/-- The bounded subspace is stable under the modes. -/
private theorem mode_apply_mem_boundedSubmodule (y : L) (m : ℤ) {w : W}
    (hw : w ∈ boundedSubmodule ρ) : ρ m y w ∈ boundedSubmodule ρ := by
  obtain ⟨N, hN⟩ := hw
  refine ⟨max N (max (N - m) (1 - m)), fun x n hn ↦ ?_⟩
  -- Commute `ρ n x` past `ρ m y`; the central term vanishes since `n + m > 0`.
  have h := LinearMap.congr_fun (hρ x y n m) w
  simpa only [LinearMap.sub_apply, mul_apply_eq_comp, hN x n (by omega),
    hN ⁅x, y⁆ (n + m) (by omega), ite_eq_right (show ¬n + m = 0 by omega), map_zero,
    LinearMap.add_apply, add_zero, sub_zero] using h

/-- The mode `ρ n x` restricted to the bounded subspace, as a linear function of `x`. -/
private def boundedMode (n : ℤ) : L →ₗ[R] Module.End R (boundedSubmodule ρ) where
  toFun x := (ρ n x).restrict
    fun _ hw ↦ mode_apply_mem_boundedSubmodule hρ x n hw
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

private theorem coe_boundedMode_apply (n : ℤ) (x : L) (w : boundedSubmodule ρ) :
    (boundedMode hρ n x w : W) = ρ n x w :=
  (rfl)

/-! #### The action of the polynomial currents -/

/-- The action of the polynomial currents on the bounded subspace, `x ⊗ tⁿ ↦ ρ n x`. -/
private def loopAction : P →ₗ[R] Module.End R (boundedSubmodule ρ) :=
  Finsupp.lsum R (boundedMode hρ) ∘ₗ (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).toLinearMap

private theorem loopAction_single_tmul (n : ℤ) (x : L) :
    loopAction hρ (AddMonoidAlgebra.single n 1 ⊗ₜ x) = boundedMode hρ n x := by
  rw [← LieAlgebra.LoopAlgebra.toFinsupp_symm_single, loopAction, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, Finsupp.lsum_single]

/-- The commutator relations of the polynomial currents on the bounded subspace. -/
private theorem loopAction_mul_sub_mul (p q : P) :
    loopAction hρ p * loopAction hρ q - loopAction hρ q * loopAction hρ p =
      loopAction hρ ⁅p, q⁆ + algebraMap R (Module.End R (boundedSubmodule ρ))
        (a * LieAlgebra.LoopAlgebra.residuePairing R ℤ L Φ p q) := by
  -- Both sides are biadditive, so it suffices to compare them on the modes `x ⊗ tᵐ`.
  obtain ⟨f, rfl⟩ := (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).symm.surjective p
  obtain ⟨g, rfl⟩ := (LieAlgebra.LoopAlgebra.toFinsupp R ℤ L).symm.surjective q
  induction f using Finsupp.induction_linear with
  | zero => simp [zero_lie (L := P) (M := P)]
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, add_lie (L := P) (M := P), LinearMap.add_apply, mul_add, add_mul] at h₁ h₂ ⊢
    rw [add_sub_add_comm, h₁, h₂]
    abel
  | single m x =>
  induction g using Finsupp.induction_linear with
  | zero => simp [lie_zero (L := P) (M := P)]
  | add g₁ g₂ h₁ h₂ =>
    simp only [map_add, lie_add (L := P) (M := P), mul_add, add_mul] at h₁ h₂ ⊢
    rw [add_sub_add_comm, h₁, h₂]
    abel
  | single n y =>
    ext w
    have h := LinearMap.congr_fun (hρ x y m n) (w : W)
    simp only [LieAlgebra.LoopAlgebra.toFinsupp_symm_single, LieAlgebra.ExtendScalars.bracket_tmul,
      AddMonoidAlgebra.single_mul_single, mul_one, loopAction_single_tmul,
      LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
      LieAlgebra.LoopAlgebra.toFinsupp_single_tmul] at h ⊢
    rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
      Module.algebraMap_end_apply, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      coe_boundedMode_apply] at h ⊢
    rw [h]
    congr 1
    by_cases hmn : m + n = 0
    · rw [ite_eq_left hmn, ite_eq_left (by omega), zsmul_eq_mul, mul_assoc]
    · rw [ite_eq_right hmn, ite_eq_right (by omega)]
      simp

private theorem isLoopSmooth_loopAction : IsLoopSmooth (loopAction hρ) := by
  rw [isLoopSmooth_iff_modes]
  rintro ⟨w, N, hN⟩
  refine ⟨N, fun n hn x ↦ ?_⟩
  rw [loopAction_single_tmul]
  ext
  rw [coe_boundedMode_apply, hN x n hn, ZeroMemClass.coe_zero]

/-! #### The lift -/

variable (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "UK" => CentralQuotient R (centralElement c) a

/-- The level enveloping algebra acts on the bounded subspace, through the extension of the action
of the polynomial currents to the formal ones. -/
private def envelopingHom : UK →ₐ[R] Module.End R (boundedSubmodule ρ) :=
  liftOfCurrents Φ hΦ hΦs a (extendAction (loopAction hρ) (isLoopSmooth_loopAction hρ))
    (extendAction_mul_sub_mul _ _ Φ a (loopAction_mul_sub_mul hρ))

private theorem envelopingHom_envelopingι_single (n : ℤ) (x : L) :
    envelopingHom hρ hΦ hΦs (envelopingι c a (HahnSeries.single n 1 ⊗ₜ x)) =
      boundedMode hρ n x := by
  have h := extendAction_ofLoop (loopAction hρ) (isLoopSmooth_loopAction hρ)
    (AddMonoidAlgebra.single n 1 ⊗ₜ x)
  rw [ofLoop_tmul, LaurentPolynomial.toLaurentSeries_single] at h
  rw [envelopingHom, liftOfCurrents_envelopingι, h, loopAction_single_tmul]

variable {w : W} (hw : ∀ (x : L) (n : ℤ), 0 ≤ n → ρ n x w = 0)

/-- If the nonnegative modes kill `w`, then so do the currents of nonnegative order. -/
private theorem envelopingHom_envelopingι_apply_eq_zero {u : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L 0) :
    envelopingHom hρ hΦ hΦs (envelopingι c a u) ⟨w, mem_boundedSubmodule hw⟩ = 0 := by
  -- A current of nonnegative order acts on `w` through its truncation below `0`.
  have hw' : ∀ n : ℤ, 0 ≤ n → ∀ x : L,
      loopAction hρ (AddMonoidAlgebra.single n 1 ⊗ₜ x) ⟨w, mem_boundedSubmodule hw⟩ = 0 :=
    fun n hn x ↦ by
      rw [loopAction_single_tmul]
      ext
      rw [coe_boundedMode_apply, hw x n hn, ZeroMemClass.coe_zero]
  rw [envelopingHom, liftOfCurrents_envelopingι, extendAction_apply_of_forall _ _ hw',
    trunc_eq_zero_of_mem_orderSubmodule R L hu, map_zero, LinearMap.zero_apply]

/-- **The linear map out of the vacuum module attached to a family of modes.** If the operators
`ρ n x` on `W` satisfy the commutator relations of the affine modes and `ρ n x w = 0` for all
`n ≥ 0`, this is the linear map `V → W` which sends `|0⟩` to `w` and intertwines `xₙ` with `ρ n x`.
It is unique by `TauCeti.CurrentAlgebra.eq_vacuumModeLift`. -/
def vacuumModeLift : VacuumModule Φ hΦ hΦs a →ₗ[R] W :=
  letI : Module UK (boundedSubmodule ρ) := Module.compHom _ (envelopingHom hρ hΦ hΦs).toRingHom
  haveI : IsScalarTower R UK (boundedSubmodule ρ) :=
    .of_algebraMap_smul fun r w ↦ by
      -- By `Module.compHom`, an element of `U` acts through `envelopingHom`.
      change envelopingHom hρ hΦ hΦs (algebraMap R UK r) w = r • w
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
  (boundedSubmodule ρ).subtype ∘ₗ (vacuumLift ⟨w, mem_boundedSubmodule hw⟩
    fun _ hu ↦ envelopingHom_envelopingι_apply_eq_zero hρ hΦ hΦs hw hu).restrictScalars R

private theorem vacuumModeLift_smul_vacuum (u : UK) :
    vacuumModeLift hρ hΦ hΦs hw (u • vacuum Φ hΦ hΦs a) =
      (envelopingHom hρ hΦ hΦs u ⟨w, mem_boundedSubmodule hw⟩ : W) := by
  let : Module UK (boundedSubmodule ρ) := Module.compHom _ (envelopingHom hρ hΦ hΦs).toRingHom
  simp only [vacuumModeLift, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_restrictScalars, vacuumLift_smul_vacuum, Submodule.subtype_apply]
  -- The scalar action of `U` on the bounded subspace is `envelopingHom`.
  rfl

/-- The lift sends the vacuum to `w`. -/
@[simp]
theorem vacuumModeLift_vacuum :
    vacuumModeLift hρ hΦ hΦs hw (vacuum Φ hΦ hΦs a) = w := by
  simpa using vacuumModeLift_smul_vacuum hρ hΦ hΦs hw 1

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

-- Not a simp lemma: the simp normal form of a mode `J^x[[n]]` is the action of its current
-- (`ncoeff_currentField`).
/-- The lift intertwines the mode `xₙ = J^x[[n]]` of the vacuum module with `ρ n x`. -/
theorem vacuumModeLift_ncoeff_currentField_apply (x : L) (n : ℤ)
    (v : VacuumModule Φ hΦ hΦs a) :
    vacuumModeLift hρ hΦ hΦs hw (((J x)[[n]]) v) = ρ n x (vacuumModeLift hρ hΦ hΦs hw v) := by
  obtain ⟨u, rfl⟩ := exists_smul_vacuum_eq v
  rw [ncoeff_currentField, envelopingAction_apply, smul_smul, vacuumModeLift_smul_vacuum,
    vacuumModeLift_smul_vacuum, map_mul, mul_apply_eq_comp, envelopingHom_envelopingι_single,
    coe_boundedMode_apply]

/-- **Uniqueness of the lift.** A linear map `V → W` which sends `|0⟩` to `w` and intertwines the
modes `xₙ` with `ρ n x` is the lift. -/
theorem eq_vacuumModeLift {f : VacuumModule Φ hΦ hΦs a →ₗ[R] W} (h₀ : f (vacuum Φ hΦ hΦs a) = w)
    (hf : ∀ (x : L) (n : ℤ) (v : VacuumModule Φ hΦ hΦs a), f (((J x)[[n]]) v) = ρ n x (f v)) :
    f = vacuumModeLift hρ hΦ hΦs hw :=
  vacuumModule_linearMap_ext (by rw [h₀, vacuumModeLift_vacuum]) hf
    (vacuumModeLift_ncoeff_currentField_apply hρ hΦ hΦs hw)

end Lift

end TauCeti.CurrentAlgebra

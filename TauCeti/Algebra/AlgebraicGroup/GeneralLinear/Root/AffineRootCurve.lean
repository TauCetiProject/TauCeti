/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.StringLength
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Transvection

/-!
# The affine root curves of `GLₙ` contained in a Schubert variety

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, for instance
`R = k[[t]]` and `ϖ = t`. The Schubert variety of a coweight `μ` of `GLₙ` consists of the classes
of the `g ∈ GLₙ(K)` whose Cartan exponents, viewed as a coweight, belong to the saturated set of
`μ` for the coroot order.

For a coweight `λ` in that set, a root `α = eᵢ - eⱼ` and `m ≥ 0`, this file decides for which `m`
the points `ϖ^λ xᵢⱼ(ϖ^(-m) c)` with `c ∈ R` lie in the Schubert variety of `μ`: all of them do
exactly when `m ≤ k_α`, where `k_α` is the string length
`RootPairing.saturatedStringLength` for the dual root datum. For a unit `c` the single point
already decides this. This is the statement on points behind the affine root curves
`c ↦ t^λ x_α(t^(-m) c)` of Kisin, Pappas and Zhou.

## Main results

* `TauCeti.GeneralLinear.mem_saturatedSet_flip_comp_perm_iff`: permuting the entries of a coweight
  of `GLₙ` does not affect membership in a saturated set.
* `TauCeti.GeneralLinear.cartanExponents_mem_saturatedSet_iff`: an element of the double coset of
  `ϖ^λ` has its exponents in the saturated set exactly when `λ` is a member.
* `TauCeti.GeneralLinear.cartanExponents_transvectionUnit_mem_saturatedSet_iff`: for a unit `u`,
  `ϖ^λ x_α(ϖ^(-m) u)` lies in the Schubert variety of `μ` exactly when `m ≤ k_α`.
* `TauCeti.GeneralLinear.forall_cartanExponents_transvectionUnit_mem_saturatedSet_iff`: the same
  condition characterizes that `ϖ^λ x_α(ϖ^(-m) c)` lies there for all `c ∈ R`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.
-/

public section

open DoubleCoset Matrix RootPairing

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ} {b : (diagonalRootDatum.{u} n).flip.Base} {μ lam : ULift.{u} (Fin n) → ℤ}

/-- **Permuting the entries of a coweight of `GLₙ` does not affect membership in a saturated
set.** -/
theorem mem_saturatedSet_flip_comp_perm_iff (σ : Equiv.Perm (ULift.{u} (Fin n))) :
    lam ∘ σ ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ ↔
      lam ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ := by
  induction σ using Equiv.Perm.swap_induction_on generalizing lam with
  | one => simp
  | swap_mul τ i j hij ih =>
    have hswap : lam ∘ Equiv.swap i j =
        (diagonalRootDatum.{u} n).flip.reflection ⟨(i, j), hij⟩ lam := by
      ext a
      rw [← coreflection_eq_flip_reflection, diagonalRootDatum_coreflection_apply,
        Function.comp_apply]
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, hswap, reflection_mem_saturatedSet_iff]

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ}

/-- An element of the double coset of `ϖ^λ` has its Cartan exponents in a saturated set exactly
when `λ` is a member. -/
theorem cartanExponents_mem_saturatedSet_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {g : GL (Fin n) K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ lam (ULift.up i))
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range) :
    (fun i ↦ g.cartanExponents R i.down) ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ ↔
      lam ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ := by
  obtain ⟨σ, hσ⟩ := GeneralLinearGroup.exists_perm_cartanExponents_eq hϖ hπ hg
  have hperm : (fun i : ULift.{u} (Fin n) ↦ g.cartanExponents R i.down) =
      lam ∘ Equiv.ulift.symm.permCongr σ := by
    ext i
    simp [hσ]
  rw [hperm, mem_saturatedSet_flip_comp_perm_iff]

/-- **The points of an affine root curve with unit parameter.** Let `λ` lie in the saturated set of
`μ`. For a root `α` and a unit `u` of `R`, the relative position of `ϖ^λ x_α(ϖ^(-m) u)` lies in the
saturated set of `μ` exactly when `m` is at most the length of the string of `α^∨` through `λ`. -/
theorem cartanExponents_transvectionUnit_mem_saturatedSet_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    (hlam : lam ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ) (p : DiagonalRootIndex.{u} n)
    (m : ℕ) (u : Rˣ) :
    (fun i ↦ (GeneralLinearGroup.diagonal (fun l ↦ π ^ lam (ULift.up l)) *
        transvectionUnit (ULift.down_injective.ne p.property)
          (((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K u)).cartanExponents R i.down) ∈
        (diagonalRootDatum.{u} n).flip.saturatedSet b μ ↔
      m ≤ (diagonalRootDatum.{u} n).flip.saturatedStringLength b μ lam p := by
  obtain hm | hm := le_total (m : ℤ) (lam p.val.1 - lam p.val.2)
  · refine iff_of_true ((cartanExponents_mem_saturatedSet_iff hϖ hπ
      (GeneralLinearGroup.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_self hπ
        (ULift.down_injective.ne p.property) (a := fun l ↦ lam (ULift.up l)) hm _)).mpr hlam) ?_
    have h := saturatedStringLength_eq_add_reflectionPerm_self hlam (i := p)
      (m := lam p.val.1 - lam p.val.2) (diagonalRootDatum_root'_apply p lam)
    omega
  · rw [← sub_nsmul_root_mem_saturatedSet_iff hlam]
    refine cartanExponents_mem_saturatedSet_iff hϖ hπ ?_
    convert GeneralLinearGroup.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub hπ
      (ULift.down_injective.ne p.property) (a := fun l ↦ lam (ULift.up l)) hm u using 5 with l
    simp [Pi.single_apply]

/-- **The affine root curves contained in a Schubert variety.** Let `λ` lie in the saturated set of
`μ`. The relative position of `ϖ^λ x_α(ϖ^(-m) c)` lies in the saturated set of `μ` for every
`c ∈ R` exactly when `m` is at most the length of the string of `α^∨` through `λ`. -/
theorem forall_cartanExponents_transvectionUnit_mem_saturatedSet_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    (hlam : lam ∈ (diagonalRootDatum.{u} n).flip.saturatedSet b μ) (p : DiagonalRootIndex.{u} n)
    (m : ℕ) :
    (∀ c : R, (fun i ↦ (GeneralLinearGroup.diagonal (fun l ↦ π ^ lam (ULift.up l)) *
        transvectionUnit (ULift.down_injective.ne p.property)
          (((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K c)).cartanExponents R i.down) ∈
        (diagonalRootDatum.{u} n).flip.saturatedSet b μ) ↔
      m ≤ (diagonalRootDatum.{u} n).flip.saturatedStringLength b μ lam p := by
  refine ⟨fun h ↦ (cartanExponents_transvectionUnit_mem_saturatedSet_iff hϖ hπ hlam p m 1).mp
    (by simpa using h 1), fun hm c ↦ ?_⟩
  -- an integral parameter does not change the relative position of `ϖ^λ`
  have hint {x : K} (c' : R) (hx : x = algebraMap R K c') :
      (fun i ↦ (GeneralLinearGroup.diagonal (fun l ↦ π ^ lam (ULift.up l)) *
        transvectionUnit (ULift.down_injective.ne p.property) x).cartanExponents R i.down) ∈
        (diagonalRootDatum.{u} n).flip.saturatedSet b μ := by
    rw [hx, ← map_transvectionUnit, GeneralLinearGroup.cartanExponents_mul_map_right]
    exact (cartanExponents_mem_saturatedSet_iff hϖ hπ (mem_doubleCoset_self _ _ _)).mpr hlam
  obtain rfl | hc := eq_or_ne c 0
  · exact hint 0 (by simp)
  obtain ⟨s, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have hval : ((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K (u * ϖ ^ s) =
      ((π ^ ((s : ℤ) - m) : Kˣ) : K) * algebraMap R K u := by
    rw [map_mul, map_pow, hπ, ← Units.val_pow_eq_pow_val, mul_left_comm, ← Units.val_mul,
      ← zpow_natCast, ← _root_.zpow_add, mul_comm, neg_add_eq_sub]
  rw [hval]
  obtain hsm | hms := le_total s m
  · rw [← neg_sub, ← Nat.cast_sub hsm]
    exact (cartanExponents_transvectionUnit_mem_saturatedSet_iff hϖ hπ hlam p (m - s) u).mpr
      ((Nat.sub_le m s).trans hm)
  · refine hint (ϖ ^ (s - m) * u) ?_
    rw [← Nat.cast_sub hms, zpow_natCast, map_mul, map_pow, hπ, Units.val_pow_eq_pow_val]

end TauCeti.GeneralLinear

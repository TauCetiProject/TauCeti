/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.VirtualDimension
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.CoxeterReduction
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Defect
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Parity
import TauCeti.Data.ZMod.Units
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange

/-!
# Superbasic elements of the Iwahori–Weyl group of `GL_n`

Let `v = (a, τ)` be an element of the Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` of `GL_(n+1)` whose
permutation `τ` is a cycle on all `n + 1` indices. The lifts of such elements to monomial matrices
are superbasic if the sum of `a` is prime to `n + 1`. This file computes the invariants of `v` which
occur in the virtual dimension of affine Deligne–Lusztig varieties:

* all roots vanish on the Newton point of `v`;
* the defect of `v` is `n`, because the cocharacters fixed by `τ` are the constant ones.

For an element `x t_λ` with a permutation `x` and a decreasing vector `λ`, the virtual dimension is
therefore `ℓ(x) + (⟨2ρ, λ⟩ - n) / 2`.

## Main definitions

* `TauCeti.GeneralLinear.superbasicIwahoriWeylElement h m`: the element of the Iwahori–Weyl group
  of `GL_h` which lifts to the superbasic element of slope `m / h`.

## Main results

* `TauCeti.GeneralLinear.isCycleOn_superbasicIwahoriWeylElement_right`: its permutation is a cycle
  on all indices if `m` is prime to `h`.
* `TauCeti.GeneralLinear.dominantNewtonPoint_mem_corootKer_of_isCycleOn`: the Newton point of `v` is
  central.
* `TauCeti.GeneralLinear.defect_eq_of_isCycleOn`: the defect of `v` is `n`.
* `TauCeti.GeneralLinear.virtualDimension_inr_mul_inl_of_isCycleOn`: the virtual dimension of
  `x t_λ` and `v`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §10.1.
* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Dimensions of some affine
  Deligne–Lusztig varieties*, Ann. Sci. École Norm. Sup. (4) 39 (2006), 467–511, §5.9, for
  the role of superbasic elements.
-/

public section

open Equiv Module RootPairing RootPairing.Base Set

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}
  {v : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

/-- The element of the Iwahori–Weyl group `ℤ ^ h ⋊ S_h` whose lift to monomial matrices is the
superbasic element of slope `m / h`, with `b e_i = e_{i+m}` and `e_{i+h} = ϖ e_i`
(`TauCeti.ADLV.iwahoriWeylLift_superbasicIwahoriWeylElement`). Its permutation is `i ↦ i + m`. -/
def superbasicIwahoriWeylElement (h m : ℕ) [NeZero h] :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin h)) (Fin h) :=
  ⟨fun i ↦ .ofAdd (-(((i - Fin.ofNat h m : Fin h) + m) / h : ℕ)), Equiv.addRight (Fin.ofNat h m)⟩

/-- The translation part of the superbasic element. -/
@[simp]
theorem superbasicIwahoriWeylElement_left_apply (h m : ℕ) [NeZero h] (i : Fin h) :
    (superbasicIwahoriWeylElement h m).left i =
      .ofAdd (-(((i - Fin.ofNat h m : Fin h) + m) / h : ℕ)) :=
  (rfl)

/-- The permutation of the superbasic element is `i ↦ i + m`. -/
@[simp]
theorem superbasicIwahoriWeylElement_right (h m : ℕ) [NeZero h] :
    (superbasicIwahoriWeylElement h m).right = Equiv.addRight (Fin.ofNat h m) :=
  (rfl)

/-- If `m` is prime to `h`, the permutation of the superbasic element of slope `m / h` is a cycle on
all indices. -/
theorem isCycleOn_superbasicIwahoriWeylElement_right {h m : ℕ} [NeZero h] (hm : m.Coprime h) :
    (superbasicIwahoriWeylElement h m).right.IsCycleOn univ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne h)
  -- By definition, `ZMod (n + 1)` is `Fin (n + 1)`, and the cast of `m` is `Fin.ofNat (n + 1) m`.
  exact Equiv.isCycleOn_addRight_univ_iff.2
    (ZMod.zmultiples_coe_unit_eq_top (ZMod.unitOfCoprime m hm))

/-- **The Newton point is central**: if the permutation of `v` is a cycle on all indices, all roots
vanish on the dominant Newton point of `v`. -/
theorem dominantNewtonPoint_mem_corootKer_of_isCycleOn (hv : v.right.IsCycleOn univ) :
    (diagonalRootBase.{u} n).dominantNewtonPoint (.id _)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) ∈
      ((diagonalRootDatum.{u} (n + 1)).flip.baseChange ℚ).corootKer := by
  have := (diagonalRootDatum.{u} (n + 1)).finite_weylGroup_of_base (diagonalRootBase n)
  obtain ⟨m, y, h⟩ := RootPairing.exists_isNormTranslation (σ := .id _)
    (w := diagonalExtendedAffineWeylGroupMulEquiv.{u} _ v) (by simp [Function.periodicPts_id])
  have hy : y ∈ (diagonalRootDatum.{u} (n + 1)).flip.corootKer :=
    mem_corootKer_flip_diagonalRootDatum_iff.2 fun i j ↦
      (hv.2 (mem_univ i.down) (mem_univ j.down)).apply_eq_of_apply_eq (f := fun i ↦ y (.up i))
        (apply_up_right_apply_eq_of_isNormTranslation h)
  rw [(diagonalRootBase n).dominantNewtonPoint_eq_tmul h, dominantRepresentative_eq_self_iff.2
    (mem_dominantChamber_flip_diagonalRootBase_iff.2 fun i j _ ↦
      (mem_corootKer_flip_diagonalRootDatum_iff.1 hy _ _).le)]
  exact mem_corootKer.2 fun i ↦ by
    rw [baseChange_coroot'_tmul, mem_corootKer.1 hy i, map_zero, mul_zero]

/-- **The defect is `n`** if the permutation of `v` is a cycle on all `n + 1` indices. -/
theorem defect_eq_of_isCycleOn (hv : v.right.IsCycleOn univ) :
    (diagonalRootDatum.{u} (n + 1)).defect 1 (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) =
      n := by
  rw [defect_diagonalExtendedAffineWeylGroupMulEquiv,
    orbitCount_eq_one_of_forall_sameCycle fun x y ↦ hv.2 (mem_univ x) (mem_univ y)]
  simp

/-- **The virtual dimension of `x t_λ`** for a permutation `x`, a decreasing vector `λ`, and an
element `v` whose permutation is a cycle on all `n + 1` indices, is `ℓ(x) + (⟨2ρ, λ⟩ - n) / 2`,
where `2ρ = (n, n - 2, …, -n)` is the sum of the positive roots. -/
theorem virtualDimension_inr_mul_inl_of_isCycleOn
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (hv : v.right.IsCycleOn univ) {a : Fin (n + 1) → Multiplicative ℤ} (ha : Antitone a)
    (x : Perm (Fin (n + 1))) :
    (diagonalRootBase.{u} n).virtualDimension 1
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (.inr x * .inl a))
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) =
      (permCoxeterSystem (n + 1)).length x +
        (∑ i : Fin (n + 1), ((n : ℚ) - 2 * (i : ℕ)) * (a i).toAdd - n) / 2 := by
  have hid : ((diagonalRootDatum.{u} (n + 1)).conjExtendedAffineWeylGroup
      ((1 : (diagonalRootBase.{u} n).basedAut) : (diagonalRootDatum.{u} (n + 1)).Aut)).toMonoidHom =
      .id _ := by ext1; simp
  have hx := iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr.{u} n x
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inr,
    iwahoriWeylLength_weylGroupToExtendedAffine] at hx
  have hker := dominantNewtonPoint_mem_corootKer_of_isCycleOn.{u} hv
  rw [← hid] at hker
  rw [map_mul, diagonalExtendedAffineWeylGroupMulEquiv_inl,
    diagonalExtendedAffineWeylGroupMulEquiv_inr,
    virtualDimension_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
      _ _ _ (toAdd_comp_down_mem_dominantChamber.{u} ha),
    toLinearMap_weylVector_baseChange_eq_zero_of_mem_corootKer ℚ _ hker, sub_zero,
    OneMemClass.coe_one, defect_eq_of_isCycleOn hv, hx,
    toLinearMap_twoWeylVector_diagonalRootBase_apply, ← Equiv.ulift.{u}.symm.sum_comp]
  simp only [Equiv.ulift_symm_down]
  push_cast
  ring

end TauCeti.GeneralLinear

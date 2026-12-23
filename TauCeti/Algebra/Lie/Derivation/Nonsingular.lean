/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.BaseChange.Radical
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.Derivation.Solvable
import TauCeti.RepresentationTheory.Lie.AdNilpotent

/-!
# Lie algebras with an injective derivation are nilpotent

A finite-dimensional Lie algebra `L` over a field of characteristic zero with an injective
derivation is nilpotent.

Over an algebraically closed field the semisimple part `S` of the derivation is a derivation with
the same generalized eigenspaces, so `L` is the sum of the eigenspaces of `S`, none of them for the
eigenvalue `0`. The Killing form of `L` vanishes: for eigenvectors `x` and `y` with eigenvalues `a`
and `b`, the operator `ad x ∘ ad y` is an eigenvector of the derivation `[S, ·]` of `End L` with
eigenvalue `a + b`, hence nilpotent if `a + b ≠ 0`, while for `a + b = 0` the bracket `[x, y]` is
killed by `S`, hence zero, and `ad x` is a nilpotent operator commuting with `ad y`. By Cartan's
criterion `L` is solvable. A derivation of a solvable Lie algebra takes values in the nilradical,
and `S` is surjective, so `L` is nilpotent. The general case follows by base change.

## Main results

* `LieDerivation.isNilpotent_of_injective_of_iSup_eigenspace_eq_top`: the case of a diagonalizable
  derivation.
* `LieDerivation.isNilpotent_of_injective_of_iSup_maxGenEigenspace_eq_top`: the case of a
  derivation whose generalized eigenspaces span.
* `LieDerivation.isNilpotent_of_injective`: a finite-dimensional Lie algebra over a field of
  characteristic zero with an injective derivation is nilpotent.
-/

public section

open LieAlgebra Module Module.End
open scoped TensorProduct

-- Endomorphism algebras carry the associative commutator bracket locally.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieDerivation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- **A Lie algebra with an injective diagonalizable derivation is nilpotent**, in finite dimension
over a field of characteristic zero. -/
theorem isNilpotent_of_injective_of_iSup_eigenspace_eq_top (D : LieDerivation K L L)
    (hinj : Function.Injective D) (hD : ⨆ c, eigenspace (D : Module.End K L) c = ⊤) :
    LieRing.IsNilpotent L := by
  set T : Module.End K L := (D : L →ₗ[K] L)
  have hT (x : L) : T x = D x := congrFun (LieDerivation.coeFn_coe D) x
  -- an eigenvector of `[T, ·]` on `End L` with nonzero eigenvalue is nilpotent
  have hnil {f : Module.End K L} {c : K} (hc : c ≠ 0) (h : T * f - f * T = c • f) :
      IsNilpotent f :=
    TauCeti.isNilpotent_apply_of_lie_eq_smul (ρ := (LieHom.id : Module.End K L →ₗ⁅K⁆ _)) hc
      (y := T) ((LieRing.of_associative_ring_bracket T f).trans h)
  have hbr {x : L} {a : K} (hx : D x = a • x) :
      T * LieAlgebra.ad K L x - LieAlgebra.ad K L x * T = a • LieAlgebra.ad K L x := by
    ext z
    simp [hT, D.apply_lie_eq_add, hx]
  -- the Killing form vanishes on pairs of eigenvectors
  have hκ {x y : L} {a b : K} (hx : D x = a • x) (hy : D y = b • y) :
      killingForm K L x y = 0 := by
    rw [killingForm_apply_apply, ← Module.End.mul_eq_comp]
    refine (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero
    by_cases hab : a + b = 0
    · -- `[x, y]` is killed by `D`, so `ad x` and `ad y` commute
      have hxy : ⁅x, y⁆ = 0 := hinj <| by
        rw [map_zero, D.apply_lie_eq_add, hx, hy, lie_smul, smul_lie, ← add_smul, add_comm, hab,
          zero_smul]
      have hcomm : Commute (LieAlgebra.ad K L x) (LieAlgebra.ad K L y) := by
        rw [commute_iff_lie_eq, ← LieHom.map_lie, hxy, map_zero]
      by_cases ha : a = 0
      · have hx0 : x = 0 := hinj (by rw [hx, ha, zero_smul, map_zero])
        simp [hx0]
      · exact hcomm.isNilpotent_mul_right (hnil ha (hbr hx))
    · refine hnil hab ?_
      rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← hbr hx, ← hbr hy]
      noncomm_ring
  have hκ0 : killingForm K L = 0 := by
    ext x y
    have hx : x ∈ ⨆ c, eigenspace T c := hD ▸ Submodule.mem_top
    have hy : y ∈ ⨆ c, eigenspace T c := hD ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem b y hy => exact hκ (mem_eigenspace_iff.1 hx) (mem_eigenspace_iff.1 hy)
      | zero => simp
      | add _ _ _ _ h h' => simpa [h] using h'
    | zero => simp
    | add _ _ _ _ h h' => simpa [h] using h'
  have : IsSolvable L := isSolvable_of_killingForm_apply_lie_eq_zero (R := K) (by simp [hκ0])
  -- `D` is surjective with values in the nilradical
  refine (TauCeti.LieAlgebra.nilradical_eq_top_iff K L).1 (eq_top_iff.2 fun x _ ↦ ?_)
  obtain ⟨y, rfl⟩ := LinearMap.surjective_of_injective (f := T) hinj x
  exact D.apply_mem_nilradical_of_isSolvable y

/-- **A Lie algebra with an injective split derivation is nilpotent**: it suffices that the
generalized eigenspaces of the derivation span. -/
theorem isNilpotent_of_injective_of_iSup_maxGenEigenspace_eq_top (D : LieDerivation K L L)
    (hinj : Function.Injective D)
    (hD : ⨆ c, maxGenEigenspace (D : Module.End K L) c = ⊤) : LieRing.IsNilpotent L := by
  obtain ⟨N, S, -, hS, hNnil, hSss, hNS⟩ :=
    D.exists_isNilpotent_isSemisimple_of_iSup_maxGenEigenspace_eq_top hD
  have hDN : (D : Module.End K L) = N + S := by rw [hNS, coe_add_linearMap]
  have hDS : Commute (D : Module.End K L) S := Algebra.commute_of_mem_adjoin_self hS
  -- a generalized eigenvector of `D` is an eigenvector of `S`
  have hle (c : K) : maxGenEigenspace (D : Module.End K L) c ≤ eigenspace (S : Module.End K L) c :=
    fun x hx ↦ mem_eigenspace_iff.2 <|
      apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hx hDS hSss.isFinitelySemisimple
        (by rwa [hDN, add_sub_cancel_right])
  have hStop : ⨆ c, eigenspace (S : Module.End K L) c = ⊤ :=
    eq_top_iff.2 (hD.ge.trans (iSup_mono hle))
  refine S.isNilpotent_of_injective_of_iSup_eigenspace_eq_top ?_ hStop
  -- on the kernel of `S`, the injective map `D` agrees with the nilpotent map `N`
  refine (injective_iff_map_eq_zero S).2 fun x hx ↦ ?_
  have hpow (k : ℕ) : ((D : Module.End K L) ^ k) x = ((N : Module.End K L) ^ k) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hSk : S (((D : Module.End K L) ^ k) x) = 0 := by
        have := congr($((hDS.pow_left k).eq) x)
        simpa [hx] using this.symm
      have hstep : D (((D : Module.End K L) ^ k) x) = N (((D : Module.End K L) ^ k) x) := by
        nth_rw 1 [hNS]
        simp [hSk]
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      exact hstep
  obtain ⟨k, hk⟩ := hNnil
  have h0 := hpow k
  rw [hk, LinearMap.zero_apply, pow_apply_eq_iterate] at h0
  exact hinj.iterate k (h0.trans (Function.iterate_fixed (map_zero D) k).symm)

/-- **A Lie algebra with an injective derivation is nilpotent**, in finite dimension over a field of
characteristic zero. -/
theorem isNilpotent_of_injective (D : LieDerivation K L L) (hinj : Function.Injective D) :
    LieRing.IsNilpotent L := by
  let A := AlgebraicClosure K
  have hinj' : Function.Injective (D.baseChange A) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := A) (D : Module.End K L) hinj
    rwa [← LinearMap.baseChange_eq_lTensor (A := A), ← baseChange_toLinearMap] at h
  have hnil : LieRing.IsNilpotent (A ⊗[K] L) :=
    (D.baseChange A).isNilpotent_of_injective_of_iSup_maxGenEigenspace_eq_top hinj'
      (iSup_maxGenEigenspace_eq_top _)
  refine (LieIdeal.topEquiv (R := K) (L := L)).nilpotent_iff_equiv_nilpotent.1 ?_
  refine (LieIdeal.isNilpotent_baseChange_iff A (⊤ : LieIdeal K L)).1 ?_
  rw [LieSubmodule.baseChange_top]
  exact LieIdeal.topEquiv.nilpotent_iff_equiv_nilpotent.2 hnil

end LieDerivation

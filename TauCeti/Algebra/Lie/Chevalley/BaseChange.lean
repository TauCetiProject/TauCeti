/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
import TauCeti.Algebra.Lie.Chevalley.Reductive

/-!
# Rationalized Chevalley brackets and the full Cartan lattice

Scalar extension to ℚ preserves the commuting Cartan vectors and the opposite-root
`sl₂` relations. Every rationalized Cartan vector remains in the integer span of
any integral basis of the full cocharacter lattice. These facts allow integral
straightening to use the actual coroot without choosing a central/coroot splitting.

For every root `i` the vectors `(H_{αᵢ∨}, eᵢ, e_{-i})` form an `sl₂` triple, the root vector `eᵢ`
acts locally nilpotently, and the vectors on which every `H_y` acts by `⟨αᵢ, y⟩` are the multiples
of `eᵢ`.

## Main results

* `RootPairing.ChevalleyLieAlgebra.isSl2Triple_tmul_root`: the `sl₂` triple of a root.
* `RootPairing.ChevalleyLieAlgebra.exists_ad_tmul_root_pow_apply_eq_zero`: root vectors act
  locally nilpotently.
* `RootPairing.ChevalleyLieAlgebra.exists_eq_smul_tmul_root_of_forall_cartan_lie`: the root spaces
  are one-dimensional.
-/

public section

namespace RootPairing.ChevalleyLieAlgebra

open LieAlgebra Module Set
open scoped TensorProduct

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

/-- Rationalized Cartan vectors commute. -/
theorem tmul_cartan_lie_tmul_cartan (y z : Y) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c y, (1 : ℚ) ⊗ₜ[ℤ] cartan c z⁆ = 0 := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul]

/-- The bracket of rationalized opposite root vectors is the rationalized coroot. -/
theorem tmul_root_lie_tmul_root_reflectionPerm (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] root c i, (1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆ =
      (1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i) := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul]

/-- A rationalized coroot acts with weight two on its root vector. -/
theorem tmul_cartan_coroot_lie_tmul_root (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i), (1 : ℚ) ⊗ₜ[ℤ] root c i⁆ =
      2 • ((1 : ℚ) ⊗ₜ[ℤ] root c i) := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul, P.root_coroot_eq_pairing,
    two_smul, TensorProduct.tmul_add]

/-- A rationalized coroot acts with weight minus two on its opposite root vector. -/
theorem tmul_cartan_coroot_lie_tmul_root_reflectionPerm (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i),
      (1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆ =
      -(2 • ((1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i))) := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul, P.root_coroot_eq_pairing,
    two_smul, TensorProduct.tmul_add, TensorProduct.tmul_neg]

/-- A rationalized Cartan vector acts on a root vector by the integral weight of the root. -/
theorem tmul_cartan_lie_tmul_root (y : Y) (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c y, (1 : ℚ) ⊗ₜ[ℤ] root c i⁆ =
      (P.toLinearMap (P.root i) y : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] root c i) := by
  rw [Int.cast_smul_eq_zsmul]
  simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_smul]

/-- A rationalized Cartan vector acts on the opposite root vector by the opposite weight. -/
theorem tmul_cartan_lie_tmul_root_reflectionPerm (y : Y) (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c y, (1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆ =
      -((P.toLinearMap (P.root i) y : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i))) := by
  rw [tmul_cartan_lie_tmul_root]
  simp [P.root_reflectionPerm, P.reflection_apply_self]

/-- Rationalized root vectors are nonzero. -/
theorem tmul_root_ne_zero (i : ι) : (1 : ℚ) ⊗ₜ[ℤ] root c i ≠ 0 := fun h ↦ by
  simpa using congrArg (fun z ↦ (baseChangeEquiv c ℚ z).2 i) h

/-- Rationalized coroots are nonzero. -/
theorem tmul_cartan_coroot_ne_zero (i : ι) : (1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i) ≠ 0 := fun h ↦ by
  have := tmul_cartan_lie_tmul_root c (P.coroot i) i
  rw [h, zero_lie, P.root_coroot_eq_pairing, P.pairing_same] at this
  exact tmul_root_ne_zero c i ((smul_eq_zero_iff_right (by norm_num)).mp this.symm)

/-- Every rationalized Cartan vector lies in the integer span of the rationalized
Cartan vectors attached to an integral basis of the full cocharacter lattice. -/
theorem tmul_cartan_mem_span_tmul_cartan_basis {J : Type*} (bY : Basis J ℤ Y) (y : Y) :
    (1 : ℚ) ⊗ₜ[ℤ] cartan c y ∈
      Submodule.span ℤ (Set.range fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) := by
  let f : Y →ₗ[ℤ] ℚ ⊗[ℤ] ChevalleyLieAlgebra c :=
    (TensorProduct.mk ℤ ℚ _ 1).comp (cartan c)
  have hspan : Submodule.span ℤ (Set.range (f ∘ bY)) = LinearMap.range f := by
    rw [Set.range_comp, ← Submodule.map_span, bY.span_eq, Submodule.map_top]
  exact hspan.symm ▸ (LinearMap.mem_range_self f y)

/-! ### The `sl₂` triples of the roots -/

local notation "Lℚ" => ℚ ⊗[ℤ] ChevalleyLieAlgebra c
local notation "e[" i "]" => ((1 : ℚ) ⊗ₜ[ℤ] root c i : Lℚ)
local notation "H[" y "]" => ((1 : ℚ) ⊗ₜ[ℤ] cartan c y : Lℚ)

/-- **The `sl₂` triple of a root** in the rational Chevalley Lie algebra. -/
theorem isSl2Triple_tmul_root (i : ι) :
    IsSl2Triple H[P.coroot i] e[i] e[P.reflectionPerm i i] where
  h_ne_zero := tmul_cartan_coroot_ne_zero c i
  lie_e_f := tmul_root_lie_tmul_root_reflectionPerm c i
  lie_h_e_nsmul := tmul_cartan_coroot_lie_tmul_root c i
  lie_h_f_nsmul := tmul_cartan_coroot_lie_tmul_root_reflectionPerm c i

/-! ### Local nilpotence of the root vectors -/

private theorem ad_tmul_root_pow_two_tmul_cartan (i : ι) (y : Y) :
    (ad ℚ Lℚ e[i] ^ 2) H[y] = 0 := by
  have h : ⁅e[i], H[y]⁆ = -((P.toLinearMap (P.root i) y : ℚ) • e[i]) := by
    rw [← lie_skew, tmul_cartan_lie_tmul_root]
  simp [pow_two, _root_.mul_apply_eq_comp, h]

private theorem exists_ad_pow_apply_tmul_root_eq_zero (i : ι) :
    ∀ (n : ℕ) (j : ι), (∀ k, P.pairing k i < P.pairing j i + 2 * n) →
      ∃ m, (ad ℚ Lℚ e[i] ^ m) e[j] = 0
  | 0, j, h => absurd (h j) (by simp)
  | n + 1, j, h => by
    by_cases h0 : P.root i + P.root j = 0
    · refine ⟨2 + 1, ?_⟩
      rw [pow_succ, _root_.mul_apply_eq_comp, ad_apply]
      have : ⁅e[i], e[j]⁆ = H[P.coroot i] := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, root_lie_root_of_add_eq_zero c h0, one_mul]
      rw [this, ad_tmul_root_pow_two_tmul_cartan]
    by_cases hmem : P.root i + P.root j ∈ range P.root
    · obtain ⟨k, hk⟩ := hmem
      have hp : P.pairing k i = P.pairing j i + 2 := by
        rw [← P.root_coroot_eq_pairing k i, hk, map_add, LinearMap.add_apply,
          P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, P.pairing_same, add_comm]
      obtain ⟨m, hm⟩ := exists_ad_pow_apply_tmul_root_eq_zero i n k fun l ↦ by
        have := h l
        push_cast at this
        omega
      obtain ⟨a, ha⟩ : ∃ a : ℤ, ⁅e[i], e[j]⁆ = a • e[k] :=
        ⟨_, by rw [LieAlgebra.ExtendScalars.bracket_tmul, root_lie_root_of_root_eq_add c hk,
          TensorProduct.tmul_smul, one_mul]⟩
      refine ⟨m + 1, ?_⟩
      rw [pow_succ, _root_.mul_apply_eq_comp, ad_apply, ha]
      simp [hm]
    · refine ⟨1, ?_⟩
      rw [pow_one, ad_apply, LieAlgebra.ExtendScalars.bracket_tmul,
        root_lie_root_of_notMem_of_add_ne_zero c hmem h0, TensorProduct.tmul_zero]

/-- **Root vectors act locally nilpotently** on the rational Chevalley Lie algebra. -/
theorem exists_ad_tmul_root_pow_apply_eq_zero (i : ι) (x : Lℚ) :
    ∃ n, (ad ℚ Lℚ e[i] ^ n) x = 0 := by
  let N := (ad ℚ Lℚ e[i]).maxGenEigenspace 0
  have hN (z : Lℚ) : z ∈ N ↔ ∃ n, (ad ℚ Lℚ e[i] ^ n) z = 0 := by
    simp [N, End.mem_maxGenEigenspace]
  -- The vectors killed by a power of `ad eᵢ` form a subspace, which contains the generators.
  have h : N.mkQ = 0 := by
    refine baseChange_linearMap_ext c (fun y ↦ ?_) fun j ↦ ?_
    · simpa using (hN _).mpr ⟨2, ad_tmul_root_pow_two_tmul_cartan c i y⟩
    · obtain ⟨M, hM⟩ := (finite_range fun k ↦ P.pairing k i).bddAbove
      simpa using (hN _).mpr
        (exists_ad_pow_apply_tmul_root_eq_zero c i (M - P.pairing j i + 1).toNat j fun k ↦ by
          have hk := hM (mem_range_self k)
          have hj := hM (mem_range_self j)
          omega)
  exact (hN x).mp (by simpa using LinearMap.congr_fun h x)

/-! ### Root spaces -/

/-- **The root spaces of the rational Chevalley Lie algebra are lines**: a vector on which every
`H_y` acts by `⟨αᵢ, y⟩` is a multiple of `eᵢ`. -/
theorem exists_eq_smul_tmul_root_of_forall_cartan_lie {i : ι} {x : Lℚ}
    (hx : ∀ y, ⁅H[y], x⁆ = (P.toLinearMap (P.root i) y : ℚ) • x) : ∃ a : ℚ, x = a • e[i] := by
  classical
  refine ⟨(baseChangeEquiv c ℚ x).2 i, (baseChangeEquiv c ℚ).injective (Prod.ext ?_ ?_)⟩
  · have h := baseChangeEquiv_tmul_cartan_lie_fst c ℚ (P.coroot i) x
    rw [hx, map_smul, Prod.smul_fst, P.root_coroot_eq_pairing, P.pairing_same] at h
    rw [(smul_eq_zero_iff_right (by norm_num)).mp h]
    simp
  · ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    obtain ⟨y, hy⟩ : ∃ y, P.toLinearMap (P.root j) y ≠ P.toLinearMap (P.root i) y := by
      by_contra! h
      have := P.isPerfPair_toLinearMap
      exact hj (P.root.injective
        ((LinearMap.IsPerfPair.bijective_left P.toLinearMap).1 (LinearMap.ext h)))
    have h := baseChangeEquiv_tmul_cartan_lie_snd_apply c ℚ y x j
    rw [hx, map_smul, Prod.smul_snd, smul_apply, smul_eq_mul] at h
    have h0 : (baseChangeEquiv c ℚ x).2 j = 0 := by
      by_contra h0
      exact hy (by exact_mod_cast (mul_right_cancel₀ h0 h).symm)
    simp [h0, Finsupp.single_eq_of_ne hj]

end RootPairing.ChevalleyLieAlgebra

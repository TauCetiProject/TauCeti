/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Finite
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest.Existence

import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan

/-!
# Orthogonal layers of the compact block filtration

A compact Casimir eigenspace in an orthogonal layer has a highest vector with the same
eigenvalue. In the first layer, signature adjointness gives a one-root weight shift.
-/

public section

namespace TauCeti

open Matrix Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {l : n → ℤ} {ν : n → ℂ} {x : H}

/-- A nonzero compact Casimir eigenvector in a successive orthogonal layer yields a highest
vector in that layer with the same compact Casimir eigenvalue. -/
theorem IsKHighest.exists_isKHighest_mem_orthogonal_layer_of_glBlockCasimir_eq_smul
    (hx : IsKHighest ρ ε l ν x) (hl : ∀ a b, ε a = ε b → l a = l b → a = b)
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    {s : ℕ} {c : ℂ} {y : H}
    (hy : y ∈ glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ)
    (hy0 : y ≠ 0) (hyc : glBlockCasimir ρ ε y = c • y) :
    ∃ μ : n → ℂ, ∃ v ∈ glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ,
      v ≠ 0 ∧ IsKHighest ρ ε l μ v ∧ glBlockCasimir ρ ε v = c • v := by
  let W := (glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ) ⊓
    (glBlockCasimir ρ ε).eigenspace c
  have hyW : y ∈ W := ⟨hy, Module.End.mem_eigenspace_iff.mpr hyc⟩
  let _ := hx.finite_glBlockFiltration hl hρ (s + 1)
  have : Module.Finite ℂ W := Submodule.finiteDimensional_of_le
    (S₂ := glBlockFiltration ρ ε x (s + 1)) (inf_le_left.trans inf_le_left)
  have hs (a b : n) (hab : ε a = ε b) : Set.MapsTo (ρ (single a b 1)) (W : Set H) W :=
    fun v ⟨⟨hv, hperp⟩, hc⟩ ↦ ⟨⟨map_single_mem_glBlockFiltration hab hv,
      map_single_mem_orthogonal_of_stable hρ hab.symm
        (fun _ hu ↦ map_single_mem_glBlockFiltration hab.symm hu) hperp⟩,
      map_single_mem_eigenspace_glBlockCasimir ρ hab hc⟩
  obtain ⟨μ, v, hv, hv0, hh⟩ :=
    exists_isKHighest_of_stable l W (W.ne_bot_iff.mpr ⟨y, hyW, hy0⟩) hs
  exact ⟨μ, v, hv.1, hv0, hh, Module.End.mem_eigenspace_iff.mp hv.2⟩

/-- A nonzero highest vector in the first orthogonal layer has the weight of the generating
highest vector shifted by a noncompact root. -/
theorem IsKHighest.exists_noncompact_root_shift_of_mem_first_orthogonal_layer
    {𝕜 V α : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [LinearOrder α]
    {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 V} {l : n → α} {ν : n → 𝕜} {x : V}
    (hx : IsKHighest ρ ε l ν x) (hl : ∀ a b, ε a = ε b → l a = l b → a = b)
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) {μ : n → 𝕜} {z : V}
    (hz : IsKHighest ρ ε l μ z) (hz0 : z ≠ 0)
    (hzmem : z ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ) :
    ∃ a b, ε a ≠ ε b ∧ μ = ν + (Pi.single a 1 - Pi.single b 1) := by
  have hpair : ∃ a b, ε a ≠ ε b ∧ ⟪z, ρ (single a b 1) x⟫_𝕜 ≠ 0 := by
    by_contra! hn
    let T : Submodule 𝕜 V := ⨅ a : n, ⨅ b : n,
      LinearMap.ker ((innerₛₗ 𝕜 z).comp (ρ (single a b 1)))
    have hT (v : V) : v ∈ T ↔ ∀ a b, ⟪z, ρ (single a b 1) v⟫_𝕜 = 0 := by
      simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
        innerₛₗ_apply_apply]
    have hxT : x ∈ T := (hT _).mpr fun a b ↦ by
      by_cases hab : ε a = ε b
      · exact inner_left_of_mem_orthogonal
          (map_single_mem_glBlockSpan ρ hab (self_mem_glBlockSpan ρ ε x)) hzmem.2
      · exact hn a b hab
    have hspan : glBlockSpan ρ ε x ≤ T := hx.glBlockSpan_le_of_lowering_stable hl hxT (by
      intro c d hcd hlt v hv
      refine (hT _).mpr fun a b ↦ ?_
      have h := ρ.map_single_mul_sub_mul_apply a b c d v
      have hleft := hρ.inner_eq_of_eq hcd.symm hcd.symm z (ρ (single a b 1) v)
      rw [hz.map_single_apply_eq_zero hcd.symm hlt, inner_zero_left] at hleft
      rw [sub_eq_iff_eq_add'.mp h, inner_add_right, ← hleft, zero_add, inner_sub_right]
      have hv' := (hT _).mp hv
      split_ifs <;> simp only [hv', inner_zero_right, sub_self])
    let Z : Submodule 𝕜 V := LinearMap.ker (innerₛₗ 𝕜 z)
    have hstep : glBlockFiltration ρ ε x 1 ≤ Z := (glBlockFiltration_succ_le_iff (s := 0)).mpr
      ⟨fun _ hv ↦ inner_left_of_mem_orthogonal (by simpa only [glBlockFiltration_zero] using hv)
          hzmem.2,
        fun a b v hv ↦ (hT _).mp (hspan (by simpa only [glBlockFiltration_zero] using hv)) a b⟩
    exact hz0 (inner_self_eq_zero.mp (hstep hzmem.1))
  obtain ⟨a, b, hab, hp⟩ := hpair
  refine ⟨a, b, hab, funext fun i ↦ ?_⟩
  have hreal : starRingEnd 𝕜 (μ i) = μ i := by
    have h := hρ.inner_eq_of_eq (a := i) (b := i) rfl rfl z z
    rw [hz.map_single_self_apply, inner_smul_left, inner_smul_right] at h
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hz0) h
  have hw := ρ.map_single_self_map_single_eq_smul hx.map_single_self_apply a b i
  have h := hρ.inner_eq_of_eq (a := i) (b := i) rfl rfl z (ρ (single a b 1) x)
  rw [hz.map_single_self_apply, hw, inner_smul_left, inner_smul_right,
    hreal] at h
  exact mul_right_cancel₀ hp h

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.FiltrationFinite
public import TauCeti.Algebra.Lie.GeneralLinear.KHighestExistence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Orthogonal layers of the compact block filtration

Finite-dimensional steps admit orthogonal projections. Restricting a nonzero orthogonal-layer
Casimir eigenspace to the compact action gives a highest vector at the same eigenvalue.
-/

public section

namespace TauCeti

open Matrix Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {l : n → ℤ} {ν : n → ℂ} {x : H}

/-- Each finite-dimensional filtration step admits an orthogonal projection from the ambient
inner product space. -/
theorem IsKHighest.hasOrthogonalProjection_glBlockFiltration (hx : IsKHighest ρ ε l ν x)
    (hl : ∀ a b, ε a = ε b → l a = l b → a = b)
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) (s : ℕ) :
    (glBlockFiltration ρ ε x s).HasOrthogonalProjection := by
  let _ := hx.finite_glBlockFiltration hl hρ s
  infer_instance

/-- A nonzero compact Casimir eigenvector in a successive orthogonal layer yields a highest
vector in that layer with the same compact Casimir eigenvalue. -/
theorem IsKHighest.exists_isKHighest_in_glBlockFiltration_eigenlayer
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
  have hW : W ≠ ⊥ := by
    intro he
    have hbot : y ∈ (⊥ : Submodule ℂ H) := he ▸ hyW
    exact hy0 (by simpa using hbot)
  let _ := hx.finite_glBlockFiltration hl hρ (s + 1)
  have : Module.Finite ℂ W :=
    Module.Finite.of_injective (inclusion (show W ≤ glBlockFiltration ρ ε x (s + 1) from
      inf_le_left.trans inf_le_left)) (inclusion_injective _)
  have hs (a b : n) (hab : ε a = ε b) : Set.MapsTo (ρ (single a b 1)) (W : Set H) W := by
    rintro v ⟨⟨hv, hperp⟩, hc⟩
    refine ⟨⟨map_single_mem_glBlockFiltration hab hv, ?_⟩, ?_⟩
    · intro u hu
      have he := hρ.inner_eq hab.symm u v
      rw [ite_eq_left hab.symm, one_mul] at he
      rw [← he]
      exact hperp _ (map_single_mem_glBlockFiltration hab.symm hu)
    · have he : Set.MapsTo (ρ (single a b 1))
          ((glBlockCasimir ρ ε).eigenspace c : Set H)
          ((glBlockCasimir ρ ε).eigenspace c : Set H) := by
        simpa only [Module.End.genEigenspace_one] using
          Module.End.mapsTo_genEigenspace_of_comm (commute_map_single_glBlockCasimir ρ hab).symm c 1
      exact he hc
  obtain ⟨μ, v, hv, hv0, hh⟩ := exists_isKHighest_of_stable l W hW hs
  exact ⟨μ, v, hv.1, hv0, hh, Module.End.mem_eigenspace_iff.mp hv.2⟩

/-- A nonzero highest vector in the first orthogonal layer has the weight of the generating
highest vector shifted by a noncompact root. -/
theorem IsKHighest.exists_noncompact_root_shift_of_mem_glBlockFiltration_one
    (hx : IsKHighest ρ ε l ν x) (hl : ∀ a b, ε a = ε b → l a = l b → a = b)
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b)) {μ : n → ℂ} {z : H}
    (hz : IsKHighest ρ ε l μ z) (hz0 : z ≠ 0)
    (hzmem : z ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ) :
    ∃ a b, ε a ≠ ε b ∧ μ = ν + (Pi.single a 1 - Pi.single b 1) := by
  have hpair : ∃ a b, ε a ≠ ε b ∧ ⟪z, ρ (single a b 1) x⟫_ℂ ≠ 0 := by
    by_contra! hn
    let T : Submodule ℂ H := ⨅ a : n, ⨅ b : n,
      LinearMap.ker ((innerₛₗ ℂ z).comp (ρ (single a b 1)))
    have hT (v : H) : v ∈ T ↔ ∀ a b, ⟪z, ρ (single a b 1) v⟫_ℂ = 0 := by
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
      have h := LinearMap.congr_fun (ρ.map_single_mul_sub_mul a b c d) v
      simp only [LinearMap.sub_apply, mul_apply_eq_comp,
        apply_ite (fun A : Module.End ℂ H ↦ A v), LinearMap.zero_apply] at h
      have hleft := hρ.inner_eq hcd.symm z (ρ (single a b 1) v)
      rw [ite_eq_left hcd.symm, one_mul, hz.map_single_apply_eq_zero hcd.symm hlt,
        inner_zero_left] at hleft
      rw [sub_eq_iff_eq_add'.mp h, inner_add_right, ← hleft, zero_add, inner_sub_right]
      have hv' := (hT _).mp hv
      split_ifs <;> simp only [hv', inner_zero_right, sub_self])
    let Z : Submodule ℂ H := LinearMap.ker (innerₛₗ ℂ z)
    have hstep : glBlockFiltration ρ ε x 1 ≤ Z := (glBlockFiltration_succ_le_iff (s := 0)).mpr
      ⟨fun _ hv ↦ inner_left_of_mem_orthogonal (by simpa only [glBlockFiltration_zero] using hv)
          hzmem.2,
        fun a b v hv ↦ (hT _).mp (hspan (by simpa only [glBlockFiltration_zero] using hv)) a b⟩
    exact hz0 (inner_self_eq_zero.mp (hstep hzmem.1))
  obtain ⟨a, b, hab, hp⟩ := hpair
  refine ⟨a, b, hab, funext fun i ↦ ?_⟩
  have hreal : starRingEnd ℂ (μ i) = μ i := by
    have h := hρ.inner_eq (a := i) (b := i) rfl z z
    rw [ite_eq_left rfl, one_mul, hz.map_single_self_apply, inner_smul_left, inner_smul_right] at h
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hz0) h
  have hw := map_single_self_map_single_eq_smul hx.map_single_self_apply a b i
  have h := hρ.inner_eq (a := i) (b := i) rfl z (ρ (single a b 1) x)
  rw [ite_eq_left rfl, one_mul, hz.map_single_self_apply, hw, inner_smul_left, inner_smul_right,
    hreal] at h
  exact mul_right_cancel₀ hp h

end TauCeti

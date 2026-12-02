/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Semisimple

/-!
# Orthogonality from compact Casimir bounds on the successive layers

A spectral lower bound at each layer propagates orthogonality from one step to every step
for an ambient compact Casimir eigenvector below the next threshold.
-/

public section

namespace TauCeti

open Matrix Finset Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool}

private theorem eigenvector_in_layer {x a : H} {s : ℕ} {θ : ℝ}
    (h : IsSignatureAdjointOn ρ ε (fun i j ↦ ε i = ε j))
    (hcomplete : (glBlockFiltration ρ ε x (s + 1)).HasOrthogonalProjection)
    (ha : glBlockCasimir ρ ε a = (θ : ℂ) • a)
    (hperp : a ∈ (glBlockFiltration ρ ε x s)ᗮ)
    (hhit : a ∉ (glBlockFiltration ρ ε x (s + 1))ᗮ) :
    ∃ b ∈ glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ,
      b ≠ 0 ∧ glBlockCasimir ρ ε b = (θ : ℂ) • b := by
  let M := glBlockFiltration ρ ε x (s + 1)
  let : M.HasOrthogonalProjection := hcomplete
  obtain ⟨b, hb, c, hc, hab⟩ := M.exists_add_mem_mem_orthogonal a
  have hcperp : c ∈ (glBlockFiltration ρ ε x s)ᗮ :=
    orthogonal_le (glBlockFiltration_mono ρ ε x (Nat.le_succ s)) hc
  have hbperp : b ∈ (glBlockFiltration ρ ε x s)ᗮ := by
    rw [hab, add_mem_cancel_right hcperp] at hperp
    exact hperp
  have hbne : b ≠ 0 := by
    intro hzero
    apply hhit
    simpa only [hab, hzero, zero_add] using hc
  have hcA : glBlockCasimir ρ ε c ∈ Mᗮ :=
    (glBlockCasimir_isSymmetric h).orthogonalComplement_mem_invtSubmodule
      (p := M) (fun _ hy ↦ glBlockCasimir_mem_glBlockFiltration hy) hc
  have hmem : glBlockCasimir ρ ε b - (θ : ℂ) • b ∈ M :=
    sub_mem (glBlockCasimir_mem_glBlockFiltration hb) (smul_mem M _ hb)
  have hsub : glBlockCasimir ρ ε b - (θ : ℂ) • b =
      (θ : ℂ) • c - glBlockCasimir ρ ε c := by
    rw [hab, map_add, smul_add] at ha
    calc
      _ = (glBlockCasimir ρ ε b + glBlockCasimir ρ ε c) -
          (θ : ℂ) • b - glBlockCasimir ρ ε c := by abel
      _ = _ := by rw [ha]; abel
  have hsubperp : glBlockCasimir ρ ε b - (θ : ℂ) • b ∈ Mᗮ := by
    rw [hsub]
    exact sub_mem (smul_mem _ _ hc) hcA
  exact ⟨b, ⟨hb, hbperp⟩, hbne, sub_eq_zero.mp
    (inner_self_eq_zero.mp (hsubperp _ hmem))⟩

/-- A compact Casimir spectral bound on each successive orthogonal layer propagates
orthogonality of ambient eigenvectors below the next threshold. -/
theorem mem_orthogonal_glBlockFiltration_of_layer_bound {x a : H} {C θ : ℝ} {s : ℕ}
    (h : IsSignatureAdjointOn ρ ε (fun i j ↦ ε i = ε j))
    (hcomplete : ∀ j, (glBlockFiltration ρ ε x j).HasOrthogonalProjection)
    (hlayer : ∀ (j : ℕ) (b : H),
      b ∈ glBlockFiltration ρ ε x (j + 1) ⊓ (glBlockFiltration ρ ε x j)ᗮ →
      b ≠ 0 → glBlockCasimir ρ ε b = (θ : ℂ) • b → C + 2 * ((j : ℝ) + 1) ≤ θ)
    (ha : glBlockCasimir ρ ε a = (θ : ℂ) • a) (hθ : θ < C + 2 * ((s : ℝ) + 1))
    (hperp : a ∈ (glBlockFiltration ρ ε x s)ᗮ) (t : ℕ) :
    a ∈ (glBlockFiltration ρ ε x t)ᗮ := by
  induction t with
  | zero => exact orthogonal_le (glBlockFiltration_mono ρ ε x (Nat.zero_le s)) hperp
  | succ j ih =>
    by_cases hj : j + 1 ≤ s
    · exact orthogonal_le (glBlockFiltration_mono ρ ε x hj) hperp
    by_contra hhit
    obtain ⟨b, hb, hne, heig⟩ := eigenvector_in_layer h (hcomplete (j + 1)) ha ih hhit
    have hsj : s ≤ j := by omega
    have hsj' : (s : ℝ) ≤ j := by exact_mod_cast hsj
    linarith only [hlayer j b hb hne heig, hθ, hsj']

end TauCeti

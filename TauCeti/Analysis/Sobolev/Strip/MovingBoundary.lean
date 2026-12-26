/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Test sections of the strip with moving boundary conditions

The linearization of the Cauchy–Riemann equation at a strip `u` with boundary lines on two
submanifolds acts on sections `ξ` of `u^* TM` whose boundary value at `(s, j)` is tangent to the
corresponding submanifold at `u(s, j)`. In a trivialization of `u^* TM` with fibre `V` the
boundary condition is a path of subspaces of `V` along each boundary line, in general not constant.

This file defines the test sections for such a condition: for two families of subspaces
`ℓ₀, ℓ₁ : ℝ → Submodule ℝ V`, `TauCeti.StripSobolev.movingTestSection ℓ₀ ℓ₁` consists of the `C²`
maps `ξ : ℝ × ℝ → V`, zero for `|s|` large, with `ξ (s, 0) ∈ ℓ₀ s` and `ξ (s, 1) ∈ ℓ₁ s`. The
Sobolev space `W^{1,p}` with moving boundary conditions is the closure
`TauCeti.StripSobolev.jetClosure p (movingTestSection ℓ₀ ℓ₁)` of their jets, the construction
shared with the strip with constant boundary conditions and with the cylinder. For constant
families these are the test sections `TauCeti.StripSobolev.testSection`
(`TauCeti.StripSobolev.movingTestSection_const`), and a `C²` frame which carries one pair of
families into another carries test sections to test sections
(`TauCeti.StripSobolev.clm_apply_mem_movingTestSection`).

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, §2.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §7 (Cauchy–Riemann operators on the strip with moving Lagrangian boundary
  conditions).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The test sections of the trivial bundle with fibre `V` over the strip `ℝ × [0, 1]` with moving
boundary values in `ℓ₀` and `ℓ₁`: the `C²` maps `ξ : ℝ × ℝ → V` that vanish for `|s|` large, with
`ξ (s, 0) ∈ ℓ₀ s` and `ξ (s, 1) ∈ ℓ₁ s` for every `s`. -/
def movingTestSection (ℓ₀ ℓ₁ : ℝ → Submodule ℝ V) : Submodule ℝ (ℝ × ℝ → V) where
  carrier := {ξ | ξ ∈ testSection (⊤ : Submodule ℝ V) ⊤ ∧
    (∀ s, ξ (s, 0) ∈ ℓ₀ s) ∧ ∀ s, ξ (s, 1) ∈ ℓ₁ s}
  zero_mem' := ⟨zero_mem _, fun s ↦ (ℓ₀ s).zero_mem, fun s ↦ (ℓ₁ s).zero_mem⟩
  add_mem' := fun ⟨hξ, hξ₀, hξ₁⟩ ⟨hη, hη₀, hη₁⟩ ↦ ⟨add_mem hξ hη,
    fun s ↦ (ℓ₀ s).add_mem (hξ₀ s) (hη₀ s), fun s ↦ (ℓ₁ s).add_mem (hξ₁ s) (hη₁ s)⟩
  smul_mem' := fun c _ ⟨hξ, hξ₀, hξ₁⟩ ↦ ⟨Submodule.smul_mem _ c hξ,
    fun s ↦ (ℓ₀ s).smul_mem c (hξ₀ s), fun s ↦ (ℓ₁ s).smul_mem c (hξ₁ s)⟩

variable {ℓ₀ ℓ₁ : ℝ → Submodule ℝ V} {ξ : ℝ × ℝ → V}

/-- Membership in the test sections with moving boundary conditions. -/
theorem mem_movingTestSection_iff : ξ ∈ movingTestSection ℓ₀ ℓ₁ ↔ ContDiff ℝ 2 ξ ∧
    (∀ s, ξ (s, 0) ∈ ℓ₀ s) ∧ (∀ s, ξ (s, 1) ∈ ℓ₁ s) ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 := by
  have h : ξ ∈ movingTestSection ℓ₀ ℓ₁ ↔ ξ ∈ testSection (⊤ : Submodule ℝ V) ⊤ ∧
    (∀ s, ξ (s, 0) ∈ ℓ₀ s) ∧ ∀ s, ξ (s, 1) ∈ ℓ₁ s := Iff.rfl
  simp only [h, mem_testSection_iff, Submodule.mem_top, implies_true, true_and]
  tauto

/-- For constant families of subspaces, the test sections with moving boundary conditions are
the test sections `TauCeti.StripSobolev.testSection`. -/
@[simp]
theorem movingTestSection_const (F₀ F₁ : Submodule ℝ V) :
    movingTestSection (fun _ ↦ F₀) (fun _ ↦ F₁) = testSection F₀ F₁ := by
  ext ξ
  rw [mem_movingTestSection_iff, mem_testSection_iff]

/-- A test section with moving boundary conditions is a test section without boundary
conditions. -/
theorem movingTestSection_le_testSection_top :
    movingTestSection ℓ₀ ℓ₁ ≤ testSection (⊤ : Submodule ℝ V) ⊤ := fun _ hξ ↦ hξ.1

/-- Weakening the boundary conditions enlarges the test sections. -/
theorem movingTestSection_mono {ℓ₀' ℓ₁' : ℝ → Submodule ℝ V} (h₀ : ℓ₀ ≤ ℓ₀') (h₁ : ℓ₁ ≤ ℓ₁') :
    movingTestSection ℓ₀ ℓ₁ ≤ movingTestSection ℓ₀' ℓ₁' :=
  fun _ ⟨hξ, hξ₀, hξ₁⟩ ↦ ⟨hξ, fun s ↦ h₀ s (hξ₀ s), fun s ↦ h₁ s (hξ₁ s)⟩

/-- The test sections with moving boundary conditions are differentiable with jets in every
`Lᵖ`. -/
instance (p : ℝ≥0∞) : HasLpJets p (movingTestSection ℓ₀ ℓ₁) :=
  ⟨fun _ hξ ↦ HasLpJets.differentiable p _ (movingTestSection_le_testSection_top hξ),
    fun _ hξ ↦ memLp_jet (movingTestSection_le_testSection_top hξ) p⟩

/-- Reading a test section with moving boundary values in `ℓ₀` and `ℓ₁` in a `C²` frame `Φ` which
carries `ℓ₀ s` into `m₀ s` at `(s, 0)` and `ℓ₁ s` into `m₁ s` at `(s, 1)` gives a test section with
moving boundary values in `m₀` and `m₁`. -/
theorem clm_apply_mem_movingTestSection {m₀ m₁ : ℝ → Submodule ℝ W} {Φ : ℝ × ℝ → V →L[ℝ] W}
    (hΦ : ContDiff ℝ 2 Φ) (hΦ₀ : ∀ s, Set.MapsTo (Φ (s, 0)) (ℓ₀ s) (m₀ s))
    (hΦ₁ : ∀ s, Set.MapsTo (Φ (s, 1)) (ℓ₁ s) (m₁ s)) (hξ : ξ ∈ movingTestSection ℓ₀ ℓ₁) :
    (fun w ↦ Φ w (ξ w)) ∈ movingTestSection m₀ m₁ := by
  obtain ⟨hξ2, hξ₀, hξ₁, R, hR⟩ := mem_movingTestSection_iff.1 hξ
  exact mem_movingTestSection_iff.2 ⟨hΦ.clm_apply hξ2, fun s ↦ hΦ₀ s (hξ₀ s),
    fun s ↦ hΦ₁ s (hξ₁ s), R, fun s t hs ↦ by simp only [hR s t hs, map_zero]⟩

end TauCeti.StripSobolev

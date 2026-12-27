/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
module

public import TauCeti.Data.ZMod.Two
public import TauCeti.Algebra.Group.AddChar.Int
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Parity gradings and their Koszul operators

Modified port of `VOA/Maintained/Foundations/Foundations/Parity.lean` from
`jcguu95/Lean_VOA`, commit `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
The source copyright and Apache 2.0 license are retained. The original project and
accompanying book disclose assistance from Claude (Anthropic). This port is
by J. C. Guu, aided by Muse Spark and Codex.

A parity grading is an internal direct-sum decomposition of a complex vector space.
It imposes no conformal grading or spin-statistics condition. Its fermion-number
operator acts by +1 on the even component and -1 on the odd component. The operator
`ParityGrading.koszulOp` realizes the existing `koszulBichar` on homogeneous vectors;
the source sign definitions are replaced by the canonical Tau Ceti API.

Reference: Fedor Popov and Leonardo Rastelli, with Claude (Anthropic),
*Vertex Operator Algebras in Lean*, release v1.1 (2026-11-17), Chapter 3,
Section 3.14.4, Definition 3.27, printed page 150.
-/

public section

namespace TauCeti

/-- An internal **`ℤ/2` (parity) grading** `𝒱 = 𝒱₀̄ ⊕ 𝒱₁̄` of a `ℂ`-vector space.

This bundle only records the parity decomposition, with no conformal weights or
relation between weight and parity. -/
structure ParityGrading (𝒱 : Type*) [AddCommGroup 𝒱] [Module ℂ 𝒱] where
  /-- The two homogeneous components `𝒱₀̄` (even) and `𝒱₁̄` (odd). -/
  parity : ZMod 2 → Submodule ℂ 𝒱
  /-- The parity grading is a genuine internal direct-sum decomposition. -/
  isInternal : DirectSum.IsInternal parity

namespace ParityGrading

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- `u` is **parity-homogeneous of parity `p`** when it lies in the `p`-component. -/
def IsHomog (P : ParityGrading 𝒱) (u : 𝒱) (p : ZMod 2) : Prop := u ∈ P.parity p

/-- The **purely even** parity grading: `𝒱₀̄ = 𝒱`, `𝒱₁̄ = 0`. -/
def even (𝒱 : Type*) [AddCommGroup 𝒱] [Module ℂ 𝒱] : ParityGrading 𝒱 where
  parity p := if p = 0 then ⊤ else ⊥
  isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun p => ?_, le_antisymm le_top (le_iSup_of_le 0 (by simp))⟩
    by_cases hp : p = 0
    · subst hp
      have hbot : (⨆ j, ⨆ (_ : j ≠ (0 : ZMod 2)),
          (if j = 0 then (⊤ : Submodule ℂ 𝒱) else ⊥)) = ⊥ :=
        le_antisymm (iSup₂_le fun j hj => by simp [hj]) bot_le
      rw [hbot]
      exact disjoint_bot_right
    · simp [hp]

/-- The even component of the purely even grading is everything. -/
@[simp] theorem even_parity_zero : (even 𝒱).parity 0 = ⊤ := by simp [even]

/-- The odd component of the purely even grading is trivial. -/
theorem even_parity_of_ne {p : ZMod 2} (hp : p ≠ 0) : (even 𝒱).parity p = ⊥ := by
  simp [even, hp]

/-- In the purely even grading, an odd vector is zero. -/
theorem eq_zero_of_mem_even_of_ne {p : ZMod 2} (hp : p ≠ 0) {u : 𝒱}
    (hu : u ∈ (even 𝒱).parity p) : u = 0 := by
  rw [even_parity_of_ne hp] at hu
  simpa using hu

/-- In the purely even grading every vector is even. -/
@[simp] theorem even_isHomog_zero (u : 𝒱) : (even 𝒱).IsHomog u 0 := by
  simp [IsHomog, even]

/-! ### The fermion-number involution `(-1)^F`

The operator acts as `+1` on the even part and `-1` on the odd part. Raising it to the
parity of one argument implements the Koszul sign on a homogeneous second argument. -/

/-- The even and odd parts are complementary submodules. -/
theorem isCompl01 (P : ParityGrading 𝒱) : IsCompl (P.parity 0) (P.parity 1) :=
  P.isInternal.isCompl (by decide) (by ext p; simpa using ZMod.eq_zero_or_eq_one p)

/-- Every vector splits as even `+` odd. -/
theorem exists_parity_decomp (P : ParityGrading 𝒱) (u : 𝒱) :
    ∃ u₀ ∈ P.parity 0, ∃ u₁ ∈ P.parity 1, u₀ + u₁ = u := by
  refine Submodule.mem_sup.1 ?_
  rw [P.isCompl01.sup_eq_top]
  trivial

/-- **The fermion-number involution `(-1)^F`**: `+1` on `𝒱₀̄`, `-1` on `𝒱₁̄`. -/
noncomputable def parityInvol (P : ParityGrading 𝒱) : Module.End ℂ 𝒱 :=
  (2 : ℂ) • ((P.parity 0).projection (P.parity 1) P.isCompl01) - LinearMap.id

@[simp] theorem parityInvol_even (P : ParityGrading 𝒱) {u : 𝒱} (hu : u ∈ P.parity 0) :
    P.parityInvol u = u := by
  have h : (P.parity 0).projection (P.parity 1) P.isCompl01 u = u := by
    simpa using Submodule.projection_apply_left (q := P.parity 1) P.isCompl01 ⟨u, hu⟩
  simp only [parityInvol, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, h]
  rw [two_smul]; abel

@[simp] theorem parityInvol_odd (P : ParityGrading 𝒱) {u : 𝒱} (hu : u ∈ P.parity 1) :
    P.parityInvol u = -u := by
  have h : (P.parity 0).projection (P.parity 1) P.isCompl01 u = 0 := by
    rw [Submodule.projection_apply]
    have h0 : (P.parity 0).projectionOnto (P.parity 1) P.isCompl01 u = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff P.isCompl01).2 hu
    rw [h0]; rfl
  simp only [parityInvol, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, h]
  rw [smul_zero, zero_sub]

/-- On a parity-homogeneous vector, `(-1)^F` is multiplication by the sign character. -/
theorem parityInvol_homog (P : ParityGrading 𝒱) {p : ZMod 2} {u : 𝒱} (hu : u ∈ P.parity p) :
    P.parityInvol u = koszulBichar ℂ (1 : ZMod 2) p • u := by
  rcases ZMod.eq_zero_or_eq_one p with hp | hp <;> subst hp
  · rw [P.parityInvol_even hu]; simp
  · rw [P.parityInvol_odd hu]; simp

/-- Applying the fermion-number operator twice gives the original vector. -/
theorem parityInvol_involutive (P : ParityGrading 𝒱) : Function.Involutive P.parityInvol := by
  intro u
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := P.exists_parity_decomp u
  simp only [map_add, P.parityInvol_even h₀, P.parityInvol_odd h₁, map_neg, neg_neg]

/-- The operator implementing the Koszul sign `(-1)^{p·|·|}` as a function of the *argument's*
parity: the identity when `p` is even, and `(-1)^F` when `p` is odd. -/
noncomputable def koszulOp (P : ParityGrading 𝒱) (p : ZMod 2) : Module.End ℂ 𝒱 :=
  if p = 0 then LinearMap.id else P.parityInvol

/-- **The defining property of `koszulOp`**: on a homogeneous vector it is the Koszul sign. -/
theorem koszulOp_homog (P : ParityGrading 𝒱) (p : ZMod 2) {q : ZMod 2} {u : 𝒱}
    (hu : u ∈ P.parity q) : P.koszulOp p u = koszulBichar ℂ p q • u := by
  rcases ZMod.eq_zero_or_eq_one p with hp | hp <;> subst hp
  · simp [koszulOp]
  · simp only [koszulOp, one_ne_zero, ite_false]
    exact P.parityInvol_homog hu

end ParityGrading

end TauCeti

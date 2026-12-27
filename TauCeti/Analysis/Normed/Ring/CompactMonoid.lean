/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Group.Generation.Basic

/-!
# Continuous homomorphisms from a compact monoid into a normed ring

A continuous homomorphism `f` from a compact monoid into the units of a seminormed ring with
multiplicative norm and `‖1‖ = 1` (for instance a normed division ring) takes values of norm `1`:
the norms `‖f (g ^ n)‖ = ‖f g‖ ^ n` and `‖(f (g ^ n))⁻¹‖ = ‖(f g)⁻¹‖ ^ n` stay bounded for all
`n : ℕ`, so both `‖f g‖` and `‖(f g)⁻¹‖` are at most `1`, while their product is `1`.
For `𝕜 = ℂ` this says that a continuous character of a compact group is unitary.
A continuous homomorphism from a compact topological group into the ring itself takes values in
the units, so its values also have norm `1`.

For ultrametric seminorms, `MonoidHom.forall_norm_sub_one_le_iff_of_generators` and
`MonoidHom.forall_norm_sub_one_lt_iff_of_generators` test bounds on the distance from one
on any topologically generating family of a compact group.
`MonoidHom.exists_forall_norm_sub_one_le_of_generators` gives a uniform bound below one
for compact families from strict bounds on finitely many generators.
-/

public section

namespace ContinuousMonoidHom

variable {M R : Type*} [Monoid M] [TopologicalSpace M] [CompactSpace M]
  [SeminormedRing R] [NormMulClass R] [NormOneClass R]

/-- **A continuous homomorphism from a compact monoid into the units of a seminormed ring with
multiplicative norm takes values of norm `1`.** -/
theorem norm_apply_eq_one_of_compactSpace (f : M →ₜ* Rˣ) (g : M) : ‖(f g : R)‖ = 1 := by
  -- A continuous map `u` with `u (g ^ n) = u g ^ n` has bounded norms, hence `‖u g‖ ≤ 1`.
  have hle (u : M → R) (hu : Continuous u) (hpow : ∀ n : ℕ, u (g ^ n) = u g ^ n) :
      ‖u g‖ ≤ 1 := by
    obtain ⟨B, hB⟩ := (isCompact_range hu.norm).bddAbove
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    exact hn.not_ge (by simpa [hpow, norm_pow] using hB ⟨g ^ n, rfl⟩)
  have h₁ := hle (fun x ↦ (f x : R)) (Units.continuous_val.comp f.continuous) fun n ↦ by simp
  have h₂ := hle (fun x ↦ (↑(f x)⁻¹ : R)) (Units.continuous_coe_inv.comp f.continuous)
    fun n ↦ by simp
  have hmul : ‖(f g : R)‖ * ‖(↑(f g)⁻¹ : R)‖ = 1 := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  exact h₁.antisymm (hmul.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) h₂))

/-- **A continuous homomorphism from a compact group into a seminormed ring with multiplicative
norm takes values of norm `1`.** Its values are units, with inverses `f g⁻¹`. -/
theorem norm_apply_eq_one_of_compactSpace_of_group {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] [CompactSpace G] (f : G →ₜ* R) (g : G) : ‖f g‖ = 1 :=
  norm_apply_eq_one_of_compactSpace ⟨(f : G →* R).toHomUnits, .of_coeHom_comp f.continuous⟩ g

end ContinuousMonoidHom

namespace MonoidHom

variable {G R ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SeminormedRing R] {u : ι → G}

variable [IsUltrametricDist R] {B : ℝ}

/-- A closed bound in the unit interval holds throughout a compact group if and only if
it holds on topological generators. -/
theorem forall_norm_sub_one_le_iff_of_generators (χ : G →* R) (hχ : Continuous χ)
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (hB : 0 ≤ B) (hB' : B ≤ 1) :
    (∀ g, ‖χ g - 1‖ ≤ B) ↔ ∀ i, ‖χ (u i) - 1‖ ≤ B := by
  let S : Submonoid R :=
    { carrier := {a | ‖a - 1‖ ≤ B}
      one_mem' := by simpa using hB
      mul_mem' := fun ha hb ↦ TauCeti.norm_mul_sub_one_le hB' ha hb }
  exact χ.forall_mem_iff_of_generators hχ hu S
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- The strict test also works for infinite generating families since ultrametric open
balls are closed. -/
theorem forall_norm_sub_one_lt_iff_of_generators (χ : G →* R) (hχ : Continuous χ)
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (hB : 0 < B) (hB' : B ≤ 1) :
    (∀ g, ‖χ g - 1‖ < B) ↔ ∀ i, ‖χ (u i) - 1‖ < B := by
  let S : Submonoid R :=
    { carrier := {a | ‖a - 1‖ < B}
      one_mem' := by simpa using hB
      mul_mem' := fun ha hb ↦ TauCeti.norm_mul_sub_one_lt hB' ha hb }
  apply χ.forall_mem_iff_of_generators hχ hu S
  change IsClosed {a : R | ‖a - 1‖ < B}
  simp only [← dist_eq_norm]
  exact IsUltrametricDist.isClosed_ball 1 B

/-- For a compact family of characters, continuous distances strictly below one on
finitely many topological generators give a uniform bound below one on the whole group. -/
theorem exists_forall_norm_sub_one_le_of_generators [Finite ι]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (χ : X → G →* R) (hχ : ∀ x, Continuous (χ x))
    (hc : ∀ i, Continuous fun x ↦ ‖χ x (u i) - 1‖)
    (hlt : ∀ i x, ‖χ x (u i) - 1‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ B < 1 ∧ ∀ x g, ‖χ x g - 1‖ ≤ B := by
  let s := insert (0 : ℝ) (⋃ i, Set.range fun x ↦ ‖χ x (u i) - 1‖)
  have hs : IsCompact s := (isCompact_iUnion fun i ↦ isCompact_range (hc i)).insert 0
  have h0 : 0 ∈ s := Set.mem_insert _ _
  obtain ⟨B, hB, hmax⟩ := hs.exists_isMaxOn ⟨0, h0⟩ continuousOn_id
  have hltB : B < 1 := by
    rcases hB with rfl | hB
    · exact zero_lt_one
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hB
    exact hlt i x
  refine ⟨B, hmax h0, hltB, fun x ↦ ?_⟩
  apply ((χ x).forall_norm_sub_one_le_iff_of_generators (hχ x) hu (hmax h0) hltB.le).mpr
  exact fun i ↦ hmax (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, x, rfl⟩))

end MonoidHom

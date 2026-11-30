/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RootSystem
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive.Basic
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
public import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Positive restricted root systems, Weyl chambers, and simple restricted roots

Let `θ` be a Cartan involution of a real semisimple Lie algebra `𝔤₀` and `𝔞` a maximal
abelian subspace of its `-1`-eigenspace `𝔭`. Any regular element `H₀ ∈ 𝔞` (avoiding every root
hyperplane `ker λ`, `λ ∈ Σ`; see `Submodule.exists_forall_restrictedRoots_apply_ne_zero` in
`TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular`) partitions the restricted roots `Σ`
into positive roots `Σ⁺(H₀) = {λ ∈ Σ | λ(H₀) > 0}` (`Submodule.positiveRestrictedRoots`) and
negative roots `-Σ⁺(H₀)`. The order-only API for `Submodule.positiveRestrictedRoots`,
`Submodule.IsPositiveRestrictedRootSystem`, and `Submodule.positiveRestrictedRootSpace` (`𝔫`) is
in `TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive.Basic`.

Passing to the indivisible reduced subsystem `Σ_indiv` (`indivisibleRestrictedRootPairing`), the
open Weyl chambers of `Σ` in `𝔞` are the open dominant chambers
`(indivisibleRestrictedRootPairing).flip.openDominantChamber b.flip` indexed by bases `b` of
`Σ_indiv`. This file establishes:

* existence of positive restricted root systems (`Submodule.exists_isPositiveRestrictedRootSystem`);
* the explicit bijection between positive restricted root systems `Σ⁺` and bases `b` of
  `Σ_indiv` (`LieEquiv.IsCartanInvolution.baseEquivPositiveRestrictedRootSystem`), with every `H₀`
  in the open dominant chamber of `b.flip` in `𝔞` inducing `Σ⁺(b)`;
* integrality and sign of restricted root coordinates: relative to `b`, every restricted root is
  either a `ℤ`-linear combination of `b.support` with all coefficients `≥ 0` or one with all
  coefficients `≤ 0`
  (`LieEquiv.IsCartanInvolution.exists_int_nonneg_or_nonpos_of_mem_restrictedRoots`), with the sign
  determined by membership in `Σ⁺(b)`
  (`LieEquiv.IsCartanInvolution.exists_nat_eq_sum_of_mem_positiveRestrictedRootsOfBase`,
  `LieEquiv.IsCartanInvolution.exists_int_nonpos_eq_sum_of_notMem_positiveRestrictedRootsOfBase`);
* the transitive and simply transitive action of the restricted Weyl group `W(Σ)` on positive
  restricted root systems
  (`LieEquiv.IsCartanInvolution.existsUnique_weylGroup_smul_positiveRestrictedRoots`), obtained by
  transporting `RootPairing.Base.existsUnique_map_eq` along `restrictedWeylGroupEquiv`.

## Main definitions

* `LieEquiv.IsCartanInvolution.positiveRestrictedRootsOfBase`: the positive restricted root system
  `Σ ∩ posRootCone(b)` induced by a base `b` of `Σ_indiv`.
* `LieEquiv.IsCartanInvolution.baseEquivPositiveRestrictedRootSystem`: the equivalence between bases
  of `Σ_indiv` and positive restricted root systems.

## Main results

* `Submodule.exists_isPositiveRestrictedRootSystem`: there exists at least one positive
  restricted root system for `𝔞`.
* `positiveRestrictedRootsOfBase_eq_positiveRestrictedRoots_of_mem_openDominantChamber`: every
  `H₀` in the open dominant chamber of `b.flip` induces `Σ⁺(b)`.
* `LieEquiv.IsCartanInvolution.exists_int_nonneg_or_nonpos_of_mem_restrictedRoots`: every
  restricted root is a `ℤ`-linear combination of the simple restricted roots with all coefficients
  `≥ 0` or all `≤ 0`.
* `LieEquiv.IsCartanInvolution.existsUnique_weylGroup_smul_positiveRestrictedRoots`: `W(Σ)` acts
  simply transitively on the positive restricted root systems.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter VII, §2.
-/

public section

open LieAlgebra LieModule Module

namespace Submodule

section RegularExists

/-- Over an infinite ordered field `K`, if `L` is Noetherian over `K`, there exists at least one
positive restricted root system for `𝔞`. -/
theorem exists_isPositiveRestrictedRootSystem {K L : Type*} [Field K] [Infinite K] [LT K]
    [LieRing L] [LieAlgebra K L] [IsNoetherian K L] (𝔞 : Submodule K L) :
    ∃ S : Set (Dual K 𝔞), 𝔞.IsPositiveRestrictedRootSystem S := by
  have := Module.IsNoetherian.finite K L
  obtain ⟨H₀, hreg⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  exact ⟨𝔞.positiveRestrictedRoots H₀, isPositiveRestrictedRootSystem_iff.mpr ⟨H₀, hreg, rfl⟩⟩

end RegularExists

end Submodule

namespace LieEquiv.IsCartanInvolution

open Submodule

section BasesAndChambers

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}
  {𝔞 : Submodule ℝ L} (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)

/-- `H ∈ 𝔞` is a regular weight of the flipped indivisible root system iff no restricted root
(including the divisible ones) vanishes at `H`. -/
theorem isRegularWeight_flip_indivisible_iff (H : 𝔞) :
    (hθ.indivisibleRestrictedRootPairing h𝔞).flip.IsRegularWeight H ↔
      ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0 := by
  rw [RootPairing.isRegularWeight_iff]
  constructor
  · intro h μ hμ
    rcases hθ.mem_indivisibleRestrictedRoots_or_exists_eq_two_smul h𝔞 hμ with
      hindiv | ⟨γ, hγ, rfl⟩
    · simpa only [indivisibleRestrictedRootPairing_flip_coroot'_apply] using
        h ⟨μ, hindiv⟩
    · have h0 := h ⟨γ, hγ⟩
      rw [indivisibleRestrictedRootPairing_flip_coroot'_apply] at h0
      rw [LinearMap.smul_apply, smul_eq_mul]
      exact mul_ne_zero two_ne_zero h0
  · intro h γ
    rw [indivisibleRestrictedRootPairing_flip_coroot'_apply]
    exact h γ.val (mem_indivisibleRestrictedRoots.mp γ.property).left

/-- Membership in the open dominant chamber of `b.flip` inside `𝔞` means every simple
restricted root is strictly positive on `H`. -/
theorem mem_openDominantChamber_flip_indivisible_iff
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) (H : 𝔞) :
    H ∈ (hθ.indivisibleRestrictedRootPairing h𝔞).flip.openDominantChamber b.flip ↔
      ∀ α ∈ b.support, 0 < (α : Dual ℝ 𝔞) H := by
  simp only [RootPairing.mem_openDominantChamber, RootPairing.Base.flip_support,
    indivisibleRestrictedRootPairing_flip_coroot'_apply]

/-- Membership in the closed dominant chamber of `b.flip` inside `𝔞` means every simple
restricted root is nonnegative on `H`. -/
theorem mem_dominantChamber_flip_indivisible_iff
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) (H : 𝔞) :
    H ∈ (hθ.indivisibleRestrictedRootPairing h𝔞).flip.dominantChamber b.flip ↔
      ∀ α ∈ b.support, 0 ≤ (α : Dual ℝ 𝔞) H := by
  simp only [RootPairing.mem_dominantChamber, RootPairing.Base.flip_support,
    indivisibleRestrictedRootPairing_flip_coroot'_apply]

private theorem root'_pos_of_mem_openDominantChamber_flip
    {b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base} {H₀ : 𝔞}
    (hH₀ :
      H₀ ∈ (hθ.indivisibleRestrictedRootPairing h𝔞).flip.openDominantChamber b.flip) :
    ∀ α ∈ b.support, 0 < (hθ.indivisibleRestrictedRootPairing h𝔞).root' α H₀ := by
  intro α hα
  rw [indivisibleRestrictedRootPairing_root'_apply]
  exact (hθ.mem_openDominantChamber_flip_indivisible_iff h𝔞 b H₀).mp hH₀ α hα

/-- Every `H₀` in the open Weyl chamber of `b.flip` in `𝔞` is regular for `Σ`: no restricted root
vanishes at `H₀`. -/
theorem ne_zero_of_mem_openDominantChamber_flip_indivisible
    {b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base} {H₀ : 𝔞}
    (hH₀ :
      H₀ ∈ (hθ.indivisibleRestrictedRootPairing h𝔞).flip.openDominantChamber b.flip)
    {μ : Dual ℝ 𝔞} (hμ : μ ∈ 𝔞.restrictedRoots) :
    μ H₀ ≠ 0 :=
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  (hθ.isRegularWeight_flip_indivisible_iff h𝔞 H₀).mp
    (RootPairing.isRegularWeight_of_mem_openDominantChamber _ b.flip hH₀) μ hμ

/-- An indivisible restricted root that pairs positively with an element of the open Weyl chamber
of `b.flip` is a positive root for `b`. -/
theorem isPos_of_pos_of_mem_openDominantChamber
    {b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base} {H₀ : 𝔞}
    (hH₀ :
      H₀ ∈ (hθ.indivisibleRestrictedRootPairing h𝔞).flip.openDominantChamber b.flip)
    {γ : 𝔞.indivisibleRestrictedRoots} (hγ : 0 < (γ : Dual ℝ 𝔞) H₀) :
    b.IsPos γ := by
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  by_contra hnot
  have hlt := RootPairing.root'_neg_of_not_isPos
    (hθ.root'_pos_of_mem_openDominantChamber_flip h𝔞 hH₀) hnot
  rw [indivisibleRestrictedRootPairing_root'_apply] at hlt
  exact hγ.not_gt hlt

/-- The **positive restricted roots determined by a base** `b` of `Σ_indiv`: the restricted
roots lying in the nonnegative integer cone `TauCeti.posRootCone` generated by `b`. -/
noncomputable def positiveRestrictedRootsOfBase
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) : Set (Dual ℝ 𝔞) :=
  {μ ∈ 𝔞.restrictedRoots |
    μ ∈ TauCeti.posRootCone (hθ.indivisibleRestrictedRootPairing h𝔞) b}

@[simp]
theorem mem_positiveRestrictedRootsOfBase
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) {μ : Dual ℝ 𝔞} :
    μ ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b ↔
      μ ∈ 𝔞.restrictedRoots ∧
        μ ∈ TauCeti.posRootCone (hθ.indivisibleRestrictedRootPairing h𝔞) b :=
  Iff.rfl

theorem positiveRestrictedRootsOfBase_subset
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) :
    hθ.positiveRestrictedRootsOfBase h𝔞 b ⊆ 𝔞.restrictedRoots :=
  fun _ h ↦ h.left

/-- An indivisible restricted root belongs to `Σ⁺(b)` iff it is positive for `b`. -/
theorem mem_positiveRestrictedRootsOfBase_iff_isPos
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base)
    (γ : 𝔞.indivisibleRestrictedRoots) :
    (γ : Dual ℝ 𝔞) ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b ↔ b.IsPos γ := by
  rw [mem_positiveRestrictedRootsOfBase,
    and_iff_right (mem_indivisibleRestrictedRoots.mp γ.property).left,
    ← indivisibleRestrictedRootPairing_root_apply hθ h𝔞 γ,
    ← TauCeti.mem_posRoots_iff_root_mem_posRootCone, TauCeti.mem_posRoots]

/-- Every simple restricted root belongs to `Σ⁺(b)`. -/
theorem mem_positiveRestrictedRootsOfBase_of_mem_support
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base)
    {α : 𝔞.indivisibleRestrictedRoots} (hα : α ∈ b.support) :
    (α : Dual ℝ 𝔞) ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b :=
  (hθ.mem_positiveRestrictedRootsOfBase_iff_isPos h𝔞 b α).mpr (b.isPos_of_mem_support hα)

/-- **Chamber characterization of positive systems.** Every `H₀` in the open Weyl chamber of
`b.flip` in `𝔞` cuts out `positiveRestrictedRootsOfBase hθ h𝔞 b`. -/
theorem positiveRestrictedRootsOfBase_eq_positiveRestrictedRoots_of_mem_openDominantChamber
    {b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base} {H₀ : 𝔞}
    (hH₀ :
      H₀ ∈ (hθ.indivisibleRestrictedRootPairing h𝔞).flip.openDominantChamber b.flip) :
    hθ.positiveRestrictedRootsOfBase h𝔞 b = 𝔞.positiveRestrictedRoots H₀ := by
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  ext μ
  simp only [mem_positiveRestrictedRootsOfBase, mem_positiveRestrictedRoots]
  refine ⟨fun ⟨hμ, hcone⟩ ↦ ⟨hμ, ?_⟩, fun ⟨hμ, hgt⟩ ↦ ⟨hμ, ?_⟩⟩
  · have hnonneg := RootPairing.toLinearMap_apply_nonneg_of_mem_posRootCone
      (fun α hα ↦ (hθ.root'_pos_of_mem_openDominantChamber_flip h𝔞 hH₀ α hα).le) hcone
    rw [indivisibleRestrictedRootPairing_toLinearMap_apply] at hnonneg
    exact lt_of_le_of_ne hnonneg
      (Ne.symm (hθ.ne_zero_of_mem_openDominantChamber_flip_indivisible h𝔞 hH₀ hμ))
  · rcases hθ.mem_indivisibleRestrictedRoots_or_exists_eq_two_smul h𝔞 hμ with
      hindiv | ⟨γ, hγ, rfl⟩
    · have hγpos := hθ.isPos_of_pos_of_mem_openDominantChamber h𝔞 hH₀
        (γ := ⟨μ, hindiv⟩) hgt
      simpa only [indivisibleRestrictedRootPairing_root_apply] using
        TauCeti.root_mem_posRootCone_of_mem_posRoots (hθ.indivisibleRestrictedRootPairing h𝔞) b
          ((TauCeti.mem_posRoots _ b _).mpr hγpos)
    · have hγgt : 0 < γ H₀ := by
        simpa only [LinearMap.smul_apply, smul_eq_mul, Nat.ofNat_pos, mul_pos_iff_of_pos_left]
          using hgt
      have hγpos := hθ.isPos_of_pos_of_mem_openDominantChamber h𝔞 hH₀ (γ := ⟨γ, hγ⟩) hγgt
      have hmem := TauCeti.root_mem_posRootCone_of_mem_posRoots
        (hθ.indivisibleRestrictedRootPairing h𝔞) b ((TauCeti.mem_posRoots _ b _).mpr hγpos)
      simpa only [indivisibleRestrictedRootPairing_root_apply, two_smul] using
        AddSubmonoid.add_mem _ hmem hmem

/-- Every base `b` of `Σ_indiv` yields a positive restricted root system. -/
theorem isPositiveRestrictedRootSystem_positiveRestrictedRootsOfBase
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) :
    𝔞.IsPositiveRestrictedRootSystem (hθ.positiveRestrictedRootsOfBase h𝔞 b) := by
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  obtain ⟨H₀, hH₀⟩ :=
    TauCeti.openDominantChamber_nonempty (hθ.indivisibleRestrictedRootPairing h𝔞).flip b.flip
  exact isPositiveRestrictedRootSystem_iff.mpr
    ⟨H₀, fun _ hμ ↦ hθ.ne_zero_of_mem_openDominantChamber_flip_indivisible h𝔞 hH₀ hμ,
      hθ.positiveRestrictedRootsOfBase_eq_positiveRestrictedRoots_of_mem_openDominantChamber
        h𝔞 hH₀⟩

/-- Every positive restricted root system equals `positiveRestrictedRootsOfBase b` for some base `b`
of `Σ_indiv`. -/
theorem exists_base_positiveRestrictedRootsOfBase_eq {S : Set (Dual ℝ 𝔞)}
    (hS : 𝔞.IsPositiveRestrictedRootSystem S) :
    ∃ b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base,
      hθ.positiveRestrictedRootsOfBase h𝔞 b = S := by
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  obtain ⟨H₀, hreg, rfl⟩ := isPositiveRestrictedRootSystem_iff.mp hS
  obtain ⟨b₀⟩ := (hθ.indivisibleRestrictedRootPairing h𝔞).nonempty_base
  obtain ⟨u, hu⟩ := RootPairing.exists_mem_dominantChamber
    (hθ.indivisibleRestrictedRootPairing h𝔞).flip b₀.flip H₀
  have hu_reg : (hθ.indivisibleRestrictedRootPairing h𝔞).flip.IsRegularWeight (u • H₀) :=
    (RootPairing.isRegularWeight_smul _ u H₀).mpr
      ((hθ.isRegularWeight_flip_indivisible_iff h𝔞 H₀).mpr hreg)
  have hu_open := RootPairing.mem_openDominantChamber_of_isRegularWeight _ b₀.flip hu hu_reg
  have hH₀_open : H₀ ∈ (hθ.indivisibleRestrictedRootPairing h𝔞).flip.openDominantChamber
      (b₀.flip.map (u⁻¹ : (hθ.indivisibleRestrictedRootPairing h𝔞).flip.Aut)) := by
    rw [← RootPairing.smul_openDominantChamber]
    refine ⟨u • H₀, hu_open, ?_⟩
    simp only [← Subgroup.coe_inv, ← Subgroup.smul_def, inv_smul_smul]
  refine
    ⟨(b₀.flip.map (u⁻¹ : (hθ.indivisibleRestrictedRootPairing h𝔞).flip.Aut)).flip, ?_⟩
  exact
    hθ.positiveRestrictedRootsOfBase_eq_positiveRestrictedRoots_of_mem_openDominantChamber
      h𝔞 hH₀_open

/-- Different bases of `Σ_indiv` determine different positive restricted root systems. -/
theorem positiveRestrictedRootsOfBase_injective :
    Function.Injective (hθ.positiveRestrictedRootsOfBase h𝔞) := by
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  intro b₁ b₂ hEq
  have hpos :
      ∀ γ : 𝔞.indivisibleRestrictedRoots, b₁.IsPos γ ↔ b₂.IsPos γ := fun γ ↦ by
    have hmem : (γ : Dual ℝ 𝔞) ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b₁ ↔
        (γ : Dual ℝ 𝔞) ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b₂ := by
      rw [hEq]
    simpa only [mem_positiveRestrictedRootsOfBase_iff_isPos] using hmem
  ext γ
  simp only [TauCeti.mem_support_iff_isPos_and_forall_ne_add, hpos,
    indivisibleRestrictedRootPairing_root_apply]

/-- **Bijection between bases of `Σ_indiv` and positive restricted root systems.** -/
noncomputable def baseEquivPositiveRestrictedRootSystem :
    (hθ.indivisibleRestrictedRootPairing h𝔞).Base ≃
      {S : Set (Dual ℝ 𝔞) // 𝔞.IsPositiveRestrictedRootSystem S} :=
  Equiv.ofBijective
    (fun b ↦ ⟨hθ.positiveRestrictedRootsOfBase h𝔞 b,
      hθ.isPositiveRestrictedRootSystem_positiveRestrictedRootsOfBase h𝔞 b⟩)
    ⟨fun _ _ h ↦ hθ.positiveRestrictedRootsOfBase_injective h𝔞 (congrArg Subtype.val h),
      fun ⟨S, hS⟩ ↦ by
        obtain ⟨b, hb⟩ := hθ.exists_base_positiveRestrictedRootsOfBase_eq h𝔞 hS
        exact ⟨b, Subtype.ext hb⟩⟩

@[simp]
theorem baseEquivPositiveRestrictedRootSystem_apply
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) :
    (hθ.baseEquivPositiveRestrictedRootSystem h𝔞 b : Set (Dual ℝ 𝔞)) =
      hθ.positiveRestrictedRootsOfBase h𝔞 b :=
  (rfl)

/-! ### Simple restricted roots and integer coordinates -/

/-- Every positive restricted root for `b` is a nonnegative integer combination of the simple
restricted roots of `b`. -/
theorem exists_nat_eq_sum_of_mem_positiveRestrictedRootsOfBase
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) {μ : Dual ℝ 𝔞}
    (hμ : μ ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b) :
    ∃ c : b.support → ℕ, μ = ∑ α : b.support, c α • (α.val : Dual ℝ 𝔞) := by
  obtain ⟨f, hf⟩ :=
    (TauCeti.mem_posRootCone (hθ.indivisibleRestrictedRootPairing h𝔞) b).mp hμ.right
  refine ⟨fun α ↦ f α.val, ?_⟩
  rw [hf, ← Finset.sum_coe_sort b.support]
  simp only [indivisibleRestrictedRootPairing_root_apply]

/-- Every restricted root outside `Σ⁺(b)` is a nonpositive integer combination of the simple
restricted roots of `b`. -/
theorem exists_int_nonpos_eq_sum_of_notMem_positiveRestrictedRootsOfBase
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) {μ : Dual ℝ 𝔞}
    (hμ : μ ∈ 𝔞.restrictedRoots) (hnot : μ ∉ hθ.positiveRestrictedRootsOfBase h𝔞 b) :
    ∃ c : b.support → ℤ,
      (∀ α, c α ≤ 0) ∧ μ = ∑ α : b.support, c α • (α.val : Dual ℝ 𝔞) := by
  have hS := hθ.isPositiveRestrictedRootSystem_positiveRestrictedRootsOfBase h𝔞 b
  have hneg : -μ ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b :=
    (hS.neg_mem_iff_notMem h𝔞.le_cartanP hμ).mpr hnot
  obtain ⟨f, hf⟩ := hθ.exists_nat_eq_sum_of_mem_positiveRestrictedRootsOfBase h𝔞 b hneg
  refine ⟨fun α ↦ -(f α : ℤ),
    fun α ↦ Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), ?_⟩
  calc
    μ = -(-μ) := (neg_neg μ).symm
    _ = -∑ α : b.support, f α • (α.val : Dual ℝ 𝔞) := by rw [hf]
    _ = ∑ α : b.support, (-(f α : ℤ)) • (α.val : Dual ℝ 𝔞) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [neg_smul, natCast_zsmul]

/-- **Integrality and sign of restricted root coordinates**: relative to a base `b` of `Σ_indiv`,
every restricted root is either a `ℤ`-linear combination of `b.support` with all coefficients `≥ 0`
or one with all coefficients `≤ 0`. See `exists_nat_eq_sum_of_mem_positiveRestrictedRootsOfBase`
and `exists_int_nonpos_eq_sum_of_notMem_positiveRestrictedRootsOfBase` for the versions separated by
membership in `Σ⁺(b)`. -/
theorem exists_int_nonneg_or_nonpos_of_mem_restrictedRoots
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) {μ : Dual ℝ 𝔞}
    (hμ : μ ∈ 𝔞.restrictedRoots) :
    (∃ c : b.support → ℤ,
        (∀ α, 0 ≤ c α) ∧ μ = ∑ α : b.support, c α • (α.val : Dual ℝ 𝔞)) ∨
      (∃ c : b.support → ℤ,
        (∀ α, c α ≤ 0) ∧ μ = ∑ α : b.support, c α • (α.val : Dual ℝ 𝔞)) := by
  by_cases hpos : μ ∈ hθ.positiveRestrictedRootsOfBase h𝔞 b
  · obtain ⟨f, hf⟩ := hθ.exists_nat_eq_sum_of_mem_positiveRestrictedRootsOfBase h𝔞 b hpos
    exact Or.inl ⟨fun α ↦ f α, fun α ↦ Int.natCast_nonneg _,
      by simpa only [natCast_zsmul] using hf⟩
  · exact Or.inr
      (hθ.exists_int_nonpos_eq_sum_of_notMem_positiveRestrictedRootsOfBase h𝔞 b hμ hpos)

/-! ### Weyl group action on positive restricted root systems -/

section WeylAction

open Pointwise

/-- A Weyl-group element `w ∈ W(Σ)` acts on `Σ⁺(H₀)` by sending it to
`Σ⁺(w⁻¹ • H₀)` (via the coweight action on `𝔞`). -/
theorem smul_positiveRestrictedRoots (w : (hθ.restrictedRootPairing h𝔞).weylGroup)
    (H₀ : 𝔞) :
    w • 𝔞.positiveRestrictedRoots H₀ =
      𝔞.positiveRestrictedRoots
        (((w⁻¹ : (hθ.restrictedRootPairing h𝔞).Aut)).coweightEquiv H₀) := by
  ext μ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_positiveRestrictedRoots, mem_positiveRestrictedRoots,
    hθ.smul_mem_restrictedRoots_iff h𝔞 w⁻¹, ← Subgroup.coe_inv,
    hθ.restrictedRootPairing_weylGroup_smul_apply h𝔞]

/-- The Weyl group `W(Σ)` preserves the property of being a positive restricted root system. -/
theorem isPositiveRestrictedRootSystem_smul (w : (hθ.restrictedRootPairing h𝔞).weylGroup)
    {S : Set (Dual ℝ 𝔞)} (hS : 𝔞.IsPositiveRestrictedRootSystem S) :
    𝔞.IsPositiveRestrictedRootSystem (w • S) := by
  obtain ⟨H₀, hreg, rfl⟩ := isPositiveRestrictedRootSystem_iff.mp hS
  refine isPositiveRestrictedRootSystem_iff.mpr
    ⟨((w⁻¹ : (hθ.restrictedRootPairing h𝔞).Aut)).coweightEquiv H₀,
      fun μ hμ ↦ ?_, hθ.smul_positiveRestrictedRoots h𝔞 w H₀⟩
  rw [← Subgroup.coe_inv, ← hθ.restrictedRootPairing_weylGroup_smul_apply h𝔞 w⁻¹]
  exact hreg _ ((hθ.smul_mem_restrictedRoots_iff h𝔞 w⁻¹).mpr hμ)

/-- The action of `W(Σ)` on positive restricted root systems matches the transport of bases of
`Σ_indiv` along `restrictedWeylGroupEquiv`. -/
theorem smul_positiveRestrictedRootsOfBase (w : (hθ.restrictedRootPairing h𝔞).weylGroup)
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) :
    w • hθ.positiveRestrictedRootsOfBase h𝔞 b =
      hθ.positiveRestrictedRootsOfBase h𝔞
        (b.map (hθ.restrictedWeylGroupEquiv h𝔞 w :
          (hθ.indivisibleRestrictedRootPairing h𝔞).Aut)) := by
  ext μ
  simp only [Set.mem_smul_set_iff_inv_smul_mem, mem_positiveRestrictedRootsOfBase,
    hθ.smul_mem_restrictedRoots_iff h𝔞 w⁻¹, TauCeti.posRootCone_map, AddSubmonoid.mem_map,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, RootPairing.Equiv.weightEquiv_apply,
    restrictedWeylGroupEquiv_weightMap_apply]
  exact and_congr Iff.rfl
    ⟨fun hmem ↦ ⟨w⁻¹ • μ, hmem, smul_inv_smul _ _⟩,
      fun ⟨ν, hν, hEq⟩ ↦ by rwa [← hEq, inv_smul_smul]⟩

/-- **Simple transitivity of `W(Σ)` on positive restricted root systems.** For any two positive
restricted root systems `S₁` and `S₂`, there exists a unique `w ∈ W(Σ)` such that
`w • S₁ = S₂`. -/
theorem existsUnique_weylGroup_smul_positiveRestrictedRoots {S₁ S₂ : Set (Dual ℝ 𝔞)}
    (hS₁ : 𝔞.IsPositiveRestrictedRootSystem S₁)
    (hS₂ : 𝔞.IsPositiveRestrictedRootSystem S₂) :
    ∃! w : (hθ.restrictedRootPairing h𝔞).weylGroup, w • S₁ = S₂ := by
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  obtain ⟨b₁, rfl⟩ := hθ.exists_base_positiveRestrictedRootsOfBase_eq h𝔞 hS₁
  obtain ⟨b₂, rfl⟩ := hθ.exists_base_positiveRestrictedRootsOfBase_eq h𝔞 hS₂
  obtain ⟨w', hw', hw'_uniq⟩ := RootPairing.Base.existsUnique_map_eq b₁ b₂
  refine ⟨(hθ.restrictedWeylGroupEquiv h𝔞).symm w', ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [hθ.smul_positiveRestrictedRootsOfBase h𝔞, MulEquiv.apply_symm_apply, hw']
  · dsimp only at hv
    rw [hθ.smul_positiveRestrictedRootsOfBase h𝔞] at hv
    have hmap : b₁.map (hθ.restrictedWeylGroupEquiv h𝔞 v :
        (hθ.indivisibleRestrictedRootPairing h𝔞).Aut) = b₂ :=
      hθ.positiveRestrictedRootsOfBase_injective h𝔞 hv
    exact (hθ.restrictedWeylGroupEquiv h𝔞).eq_symm_apply.mpr (hw'_uniq _ hmap)

/-- Every `H ∈ 𝔞` is conjugate by some `w ∈ W(Σ)` (via its coweight action) into the closed
dominant Weyl chamber of `b.flip`. -/
theorem exists_weylGroup_coweightEquiv_mem_dominantChamber
    (b : (hθ.indivisibleRestrictedRootPairing h𝔞).Base) (H : 𝔞) :
    ∃ w : (hθ.restrictedRootPairing h𝔞).weylGroup,
      (w : (hθ.restrictedRootPairing h𝔞).Aut).coweightEquiv H ∈
        (hθ.indivisibleRestrictedRootPairing h𝔞).flip.dominantChamber b.flip := by
  have := hθ.finite_indivisibleRestrictedRoots_subtype 𝔞
  obtain ⟨u, hu⟩ :=
    RootPairing.exists_mem_dominantChamber
      (hθ.indivisibleRestrictedRootPairing h𝔞).flip b.flip H
  obtain ⟨w', hw'⟩ := RootPairing.exists_weylGroup_coweightEquiv_eq_flip_smul _ u
  refine ⟨(hθ.restrictedWeylGroupEquiv h𝔞).symm w', ?_⟩
  rw [← hθ.coweightEquiv_restrictedWeylGroupEquiv h𝔞, MulEquiv.apply_symm_apply, hw']
  exact hu

end WeylAction

end BasesAndChambers

end LieEquiv.IsCartanInvolution

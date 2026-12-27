/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Module.Torsion.Localization
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Ideal.Operations

/-!
# Generic fibres of lattices over a discrete valuation ring

Let `O` be a discrete valuation ring and `K` a fraction field of `O`. A
torsion-free `O`-module `W` embeds in its generic fibre `K ⊗_O W` under
`x ↦ 1 ⊗ x` (`Module.IsTorsionFree.mk_one_injective_of_isFractionRing`, in
`TauCeti.Algebra.Module.Torsion.Localization`), and every vector of the
generic fibre has a nonzero multiple in the image of `W`, and Mathlib's
lattice correspondence for submodules of a localization
(`Submodule.localized'gi`) identifies every subspace of `K ⊗_O W` with the
localization of its lattice in `W`.

These two facts give a criterion for irreducibility after base change: if `ρ`
is a representation of a monoid `H` on a nonzero finitely generated
torsion-free `O`-module `W` such that every `H`-stable submodule of `W`
reduces modulo a uniformizer to `0` or to all of `W`, then the base change of
`ρ` to `K` is irreducible. This is the generic-fibre step in lifting simple
modules from the residue field of `O` to a fraction field of `O`.

## Main results

* `Representation.isIrreducible_baseChange_of_isFractionRing`: a lattice whose
  stable submodules all reduce to `0` or to everything has irreducible
  generic fibre.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in
  Mathematics 42, Springer (1977), Part III, §15.5 and §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), §9.4.
-/

public section

namespace TauCeti


section GenericFibreIrreducible

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {H : Type*}
  [Monoid H] {W : Type*} [AddCommGroup W] [Module O W] (K : Type*) [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- **A lattice with simple reduction has a simple generic fibre.** Let `ρ` be a representation of
`H` on a nonzero finitely generated torsion-free module `W` over a discrete valuation ring `O`
with uniformizer `ϖ`, such that every `H`-stable submodule of `W` reduces to `0` or to all of
`W ⧸ ϖ W`. Then the base change of `ρ` to a fraction field `K` of `O` is irreducible. -/
theorem _root_.Representation.isIrreducible_baseChange_of_isFractionRing [Module.Finite O W]
    [Module.IsTorsionFree O W] [Nontrivial W] (ρ : Representation O H W) {ϖ : O}
    (hϖ : Irreducible ϖ)
    (h : ∀ L : Submodule O W, (∀ g, ∀ x ∈ L, ρ g x ∈ L) →
      L ≤ Ideal.span {ϖ} • ⊤ ∨ L ⊔ Ideal.span {ϖ} • ⊤ = ⊤) :
    (Representation.baseChange K ρ).IsIrreducible := by
  have hJ : Ideal.span {ϖ} ≤ Ring.jacobson O := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hϖ.maximalIdeal_eq]
  have hK {r : O} (hr : r ≠ 0) : algebraMap O K r ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  -- The generic fibre is nontrivial, as `W` is torsion-free; hence so is its lattice of
  -- subrepresentations, by `Subrepresentation.instNontrivial`.
  have : Nontrivial (TensorProduct O K W) :=
    (Module.IsTorsionFree.mk_one_injective_of_isFractionRing K).nontrivial
  refine ⟨fun N ↦ ?_⟩
  -- The lattice of the `x` with `1 ⊗ x ∈ N`: it is `H`-stable and saturated.
  let L : Submodule O W :=
    (N.toSubmodule.restrictScalars O).comap (TensorProduct.mk O K W 1)
  have memL (x : W) : x ∈ L ↔ (1 : K) ⊗ₜ[O] x ∈ N.toSubmodule :=
    Submodule.mem_comap.trans (Submodule.restrictScalars_mem _ _ _)
  have hL : ∀ g, ∀ x ∈ L, ρ g x ∈ L := fun g x hx ↦ by
    rw [memL]
    simpa using N.apply_mem_toSubmodule g (v := (1 : K) ⊗ₜ[O] x) ((memL x).mp hx)
  have hsat (y : W) (hy : ϖ • y ∈ L) : y ∈ L := by
    have h1 : algebraMap O K ϖ • ((1 : K) ⊗ₜ[O] y) ∈
        N.toSubmodule := by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      exact (memL _).mp hy
    have := N.toSubmodule.smul_mem (algebraMap O K ϖ)⁻¹ h1
    rwa [inv_smul_smul₀ (hK hϖ.ne_zero)] at this
  have hN := (Submodule.localized'gi K (nonZeroDivisors O)
    (TensorProduct.mk O K W 1)).l_u_eq N.toSubmodule
  rcases h L hL with hle | htop
  · -- `L = ϖ L`, so `L = 0` by Nakayama, and then `N = 0`.
    have hL0 : L = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ L
      (IsNoetherian.noetherian L) (fun x hx ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.mp (hle hx)
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) (hsat y hx)) hJ
    have hL0' : (N.toSubmodule.restrictScalars O).comap (TensorProduct.mk O K W 1) = ⊥ :=
      hL0
    refine Or.inl (Subrepresentation.toSubmodule_injective ?_)
    rw [← hN, hL0', Submodule.localized'_bot, Subrepresentation.toSubmodule_bot]
  · -- `L + ϖ W = W`, so `L = W` by Nakayama, and then `N = ⊤` by the lattice
    -- correspondence.
    have hWL : (⊤ : Submodule O W) ≤ L :=
      Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ htop.ge
    have hLtop : (N.toSubmodule.restrictScalars O).comap (TensorProduct.mk O K W 1) = ⊤ :=
      top_le_iff.mp hWL
    refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
    rw [← hN, hLtop, Submodule.localized'_top, Subrepresentation.toSubmodule_top]

end GenericFibreIrreducible

end TauCeti

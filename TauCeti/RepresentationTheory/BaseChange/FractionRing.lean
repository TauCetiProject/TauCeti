/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Ideal.Operations

/-!
# Generic fibres of lattices over a discrete valuation ring

Let `O` be a discrete valuation ring with fraction field `K`. A torsion-free
`O`-module `W` embeds in its generic fibre `K ⊗_O W` under `x ↦ 1 ⊗ x`, and
every vector of the generic fibre has a nonzero multiple in the image of `W`,
so a subspace of `K ⊗_O W` is determined by the lattice it cuts out in `W`.

These two facts give a criterion for irreducibility after base change: if `ρ`
is a representation of a monoid `H` on a nonzero finitely generated
torsion-free `O`-module `W` such that every `H`-stable submodule of `W`
reduces modulo a uniformizer to `0` or to all of `W`, then the base change of
`ρ` to `K` is irreducible. This is the generic-fibre step in lifting simple
modules from the residue field of `O` to the fraction field of `O`.

## Main results

* `TauCeti.tensorProductMk_fractionRing_injective`: a torsion-free module
  embeds in its generic fibre.
* `TauCeti.eq_bot_of_comap_tensorProductMk_eq_bot`: a subspace of the generic
  fibre whose lattice in `W` is zero is itself zero.
* `Representation.isIrreducible_baseChange_fractionRing`: a lattice whose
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

section GenericFibre

variable {O W : Type*} [CommRing O] [IsDomain O] [AddCommGroup W] [Module O W]

/-- A torsion-free module embeds in its generic fibre: `x ↦ 1 ⊗ x` is injective. -/
theorem tensorProductMk_fractionRing_injective [Module.IsTorsionFree O W] :
    Function.Injective (TensorProduct.mk O (FractionRing O) W 1) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors O)
      (f := TensorProduct.mk O (FractionRing O) W 1)).mp hx
    rw [Submonoid.smul_def] at hs
    exact (smul_eq_zero.mp hs).resolve_left (nonZeroDivisors.coe_ne_zero s)

/-- Every vector of the generic fibre `K ⊗_O W` has a nonzero multiple in `1 ⊗ W`, so a subspace
of `K ⊗_O W` meeting `1 ⊗ W` only in `0` is zero. -/
theorem eq_bot_of_comap_tensorProductMk_eq_bot
    {N : Submodule (FractionRing O) (TensorProduct O (FractionRing O) W)}
    (hN : (N.restrictScalars O).comap (TensorProduct.mk O (FractionRing O) W 1) = ⊥) :
    N = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  obtain ⟨⟨x, s⟩, hxs⟩ :=
    IsLocalizedModule.surj (nonZeroDivisors O) (TensorProduct.mk O (FractionRing O) W 1) v
  rw [Submonoid.smul_def, ← algebraMap_smul (FractionRing O)] at hxs
  have hxN : (TensorProduct.mk O (FractionRing O) W 1) x ∈ N := by
    rw [← hxs]
    exact N.smul_mem _ hv
  have hx : x ∈ (N.restrictScalars O).comap (TensorProduct.mk O (FractionRing O) W 1) := by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
    exact hxN
  rw [hN, Submodule.mem_bot] at hx
  rw [hx, map_zero] at hxs
  exact (smul_eq_zero.mp hxs).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property)

end GenericFibre

section GenericFibreIrreducible

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {H : Type*}
  [Monoid H] {W : Type*} [AddCommGroup W] [Module O W]

/-- **A lattice with simple reduction has a simple generic fibre.** Let `ρ` be a representation of
`H` on a nonzero finitely generated torsion-free module `W` over a discrete valuation ring `O`
with uniformizer `ϖ`, such that every `H`-stable submodule of `W` reduces to `0` or to all of
`W ⧸ ϖ W`. Then the base change of `ρ` to the fraction field of `O` is irreducible. -/
theorem _root_.Representation.isIrreducible_baseChange_fractionRing [Module.Finite O W]
    [Module.IsTorsionFree O W] [Nontrivial W] (ρ : Representation O H W) {ϖ : O}
    (hϖ : Irreducible ϖ)
    (h : ∀ L : Submodule O W, (∀ g, ∀ x ∈ L, ρ g x ∈ L) →
      L ≤ Ideal.span {ϖ} • ⊤ ∨ L ⊔ Ideal.span {ϖ} • ⊤ = ⊤) :
    (Representation.baseChange (FractionRing O) ρ).IsIrreducible := by
  have hJ : Ideal.span {ϖ} ≤ Ring.jacobson O := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hϖ.maximalIdeal_eq]
  have hK {r : O} (hr : r ≠ 0) : algebraMap O (FractionRing O) r ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W)
  have : Nontrivial (Subrepresentation (Representation.baseChange (FractionRing O) ρ)) := by
    -- `1 ⊗ x₀` is a nonzero vector, as `W` is torsion-free.
    refine ⟨⊥, ⊤, fun h0 ↦ hx₀ (tensorProductMk_fractionRing_injective (O := O) ?_)⟩
    have hmem : (1 : FractionRing O) ⊗ₜ[O] x₀ ∈
        (⊤ : Subrepresentation (Representation.baseChange (FractionRing O) ρ)) :=
      Submodule.mem_top (R := FractionRing O)
    rw [← h0] at hmem
    rw [map_zero]
    exact (Submodule.mem_bot _).mp hmem
  refine ⟨fun N ↦ ?_⟩
  -- The lattice of the `x` with `1 ⊗ x ∈ N`: it is `H`-stable and saturated.
  let L : Submodule O W :=
    (N.toSubmodule.restrictScalars O).comap (TensorProduct.mk O (FractionRing O) W 1)
  have memL (x : W) : x ∈ L ↔ (1 : FractionRing O) ⊗ₜ[O] x ∈ N.toSubmodule :=
    Submodule.mem_comap.trans (Submodule.restrictScalars_mem _ _ _)
  have hL : ∀ g, ∀ x ∈ L, ρ g x ∈ L := fun g x hx ↦ by
    rw [memL]
    simpa using N.apply_mem_toSubmodule g (v := (1 : FractionRing O) ⊗ₜ[O] x) ((memL x).mp hx)
  have hsat (y : W) (hy : ϖ • y ∈ L) : y ∈ L := by
    have h1 : algebraMap O (FractionRing O) ϖ • ((1 : FractionRing O) ⊗ₜ[O] y) ∈
        N.toSubmodule := by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      exact (memL _).mp hy
    have := N.toSubmodule.smul_mem (algebraMap O (FractionRing O) ϖ)⁻¹ h1
    rwa [inv_smul_smul₀ (hK hϖ.ne_zero)] at this
  rcases h L hL with hle | htop
  · -- `L = ϖ L`, so `L = 0` by Nakayama, and then `N = 0`.
    have hL0 : L = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ L
      (IsNoetherian.noetherian L) (fun x hx ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.mp (hle hx)
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) (hsat y hx)) hJ
    exact Or.inl (Subrepresentation.toSubmodule_injective
      (eq_bot_of_comap_tensorProductMk_eq_bot hL0))
  · -- `L + ϖ W = W`, so `L = W` by Nakayama, and `1 ⊗ W` spans the generic fibre.
    have hWL : (⊤ : Submodule O W) ≤ L :=
      Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ htop.ge
    refine Or.inr (Subrepresentation.toSubmodule_injective
      (Submodule.eq_top_iff'.mpr fun v ↦ ?_))
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact N.toSubmodule.smul_mem a ((memL x).mp (hWL Submodule.mem_top))
    | add v w hv hw => exact N.toSubmodule.add_mem hv hw

end GenericFibreIrreducible

end TauCeti

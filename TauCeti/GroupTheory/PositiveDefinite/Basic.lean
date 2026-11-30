/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Order.Filter.Cofinite.Basic

/-!
# Restriction, limits and zero extension of positive-definite functions

A function `φ : G → 𝕜` on a group, valued in an `RCLike` field `𝕜`, is positive definite when
`∑ᵢ ∑ⱼ conj (cᵢ) cⱼ φ (gᵢ⁻¹ gⱼ) ≥ 0` for all finite families, that is, when the kernel
`(g, h) ↦ φ (g⁻¹ * h)` is positive semidefinite in the sense of Mathlib's `Matrix.PosSemidef`.
This file proves that positive-definite functions on discrete groups are stable under:

* restriction along a group homomorphism, in particular to a subgroup;
* pointwise limits along any nontrivial filter;
* extension by zero from a subgroup `H` to `G`.

Pointwise products are covered by Mathlib's Schur product theorem
`Matrix.PosSemidef.hadamard`, since the kernel of `φ * ψ` is the Hadamard product of the kernels.

Extension by zero carries vanishing at infinity along and gives the permanence of the Haagerup
property under increasing unions. For induction from finite-index subgroups, see
`TauCeti/GroupTheory/PositiveDefinite/Induced.lean`.

## Main declarations

* `Matrix.PosSemidef.comp_monoidHom`: restriction along a group homomorphism.
* `TauCeti.posSemidef_inv_mul_of_tendsto`: pointwise limits.
* `Matrix.PosSemidef.extend_subtype`: extension by zero from a subgroup.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §16.1.
* P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg and A. Valette, *Groups with the Haagerup
  property*, Progress in Mathematics 197, Birkhäuser (2001).
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder

namespace Matrix.PosSemidef

variable {𝕜 G K : Type*} [RCLike 𝕜] [Group G] [Group K]

/-- The restriction of a positive-definite function on `G` along a group homomorphism `f : K →* G`
is positive definite. In particular, the restriction to a subgroup is positive definite. -/
theorem comp_monoidHom {φ : G → 𝕜} (hφ : (of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (f : K →* G) : (of fun a b : K ↦ φ (f (a⁻¹ * b))).PosSemidef := by
  convert hφ.submatrix f using 1
  ext a b
  simp

/-- **Extension by zero.** The extension by zero of a positive-definite function on a subgroup
`H` is a positive-definite function on `G`. -/
theorem extend_subtype {H : Subgroup G} {φ : H → 𝕜}
    (hφ : (of fun a b : H ↦ φ (a⁻¹ * b)).PosSemidef) :
    (of fun g h : G ↦ Function.extend Subtype.val φ 0 (g⁻¹ * h)).PosSemidef := by
  classical
  -- The `H`-coordinate of `g` relative to the chosen representative of the coset `gH`.
  let c : G → H := fun g ↦
    ⟨(g : G ⧸ H).out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : G ⧸ H))⟩
  -- The kernel is the Hadamard product of the indicator of `gH = hH` with `φ (c g⁻¹ * c h)`.
  convert ((PosSemidef.diagonal (d := fun _ : G ⧸ H ↦ (1 : 𝕜)) fun _ ↦ zero_le_one).submatrix
    ((↑) : G → G ⧸ H)).hadamard (hφ.submatrix c) using 1
  ext g h
  simp only [of_apply, hadamard_apply, submatrix_apply, diagonal_apply]
  by_cases hgh : (g : G ⧸ H) = h
  · have hmem : g⁻¹ * h ∈ H := QuotientGroup.eq.mp hgh
    have hc : (c g)⁻¹ * c h = ⟨g⁻¹ * h, hmem⟩ := by
      ext
      simp [c, hgh, mul_assoc]
    rw [ite_eq_left hgh, one_mul, hc]
    exact Subtype.val_injective.extend_apply φ 0 ⟨g⁻¹ * h, hmem⟩
  · rw [ite_eq_right hgh, zero_mul, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦
      hgh (QuotientGroup.eq.mpr (ha ▸ a.property)), Pi.zero_apply]

end Matrix.PosSemidef

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G]

/-- A pointwise limit, along a nontrivial filter, of positive-definite functions on a group is
positive definite. -/
theorem posSemidef_inv_mul_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → G → 𝕜}
    {ψ : G → 𝕜} (hφ : ∀ i, (of fun g h : G ↦ φ i (g⁻¹ * h)).PosSemidef)
    (hψ : ∀ g, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g))) :
    (of fun g h : G ↦ ψ (g⁻¹ * h)).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun g ↦ tendsto_pi_nhds.mpr fun h ↦ hψ (g⁻¹ * h))
    (Eventually.of_forall hφ)

end TauCeti

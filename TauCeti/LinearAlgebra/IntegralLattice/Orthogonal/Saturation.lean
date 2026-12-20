/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Saturation
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

import TauCeti.Algebra.Module.Lattice

/-!
# Orthogonal complements and saturation of integral sublattices

For an integral lattice `L` and a submodule `S ≤ L`, the rational span of the orthogonal
complement `S^⊥` inside `L` equals the rational orthogonal complement of `ℚ ⊗ S`.
When `L` is nondegenerate:

* `L.restrict S^⊥` is nondegenerate if and only if `L.restrict S` is nondegenerate;
* the double orthogonal `S^⊥⊥` is the saturation of `S` in `L`, i.e., the set of vectors
  `w ∈ L` such that `k • w ∈ S` for some nonzero integer `k`.

For a nondegenerate restriction, the restricted integral pairing is injective.

## Main results

* `TauCeti.IntegralLattice.integralForm_restrict_injective`: the pairing embeds the restricted
  lattice into its dual.

* `TauCeti.IntegralLattice.range_restrictMap_orthogonal`: rational span of `S^⊥` equals `(ℚ ⊗ S)^⊥`.
* `TauCeti.IntegralLattice.isNondegenerate_restrict_orthogonal_iff`: `S^⊥` is nondegenerate iff
  `S` is nondegenerate.
* `TauCeti.IntegralLattice.disjoint_orthogonal_of_restrict_isNondegenerate`: a nondegenerate
  sublattice is disjoint from its orthogonal complement.
* `TauCeti.IntegralLattice.mem_orthogonal_orthogonal_iff`: `w ∈ S^⊥⊥ ↔ ∃ k ≠ 0, k • w ∈ S`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4–1.5.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The rational image of `S^⊥` equals the orthogonal complement of the rational image of `S`. -/
theorem range_restrictMap_orthogonal (L : IntegralLattice V) (S : Submodule ℤ L) :
    LinearMap.range (L.restrictMap (L.integralForm.orthogonal S)) =
      L.form.orthogonal (LinearMap.range (L.restrictMap S)) := by
  apply le_antisymm
  · rw [L.range_restrictMap, L.range_restrictMap, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span]
    rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.subtype_apply, Submodule.subtype_apply, ← L.integralForm_cast y x,
      hx y hy, Int.cast_zero]
  · intro v hv
    obtain ⟨k, hk, hkv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
      L.carrier Submodule.IsFullLattice.span_eq_top v
    have hkvR : (⟨(k : ℤ) • v, hkv⟩ : L) ∈ L.integralForm.orthogonal S := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro m hm
      apply Int.cast_injective (α := ℚ)
      have hcoe : ((⟨(k : ℤ) • v, hkv⟩ : L) : V) = (k : ℚ) • v :=
        (Int.cast_smul_eq_zsmul ℚ k v).symm
      rw [L.integralForm_cast, Int.cast_zero, hcoe, map_smul, smul_eq_mul]
      have hm_range : (m.val : V) ∈ LinearMap.range (L.restrictMap S) :=
        ⟨1 ⊗ₜ[ℤ] ⟨m, hm⟩, by simp [restrictMap_tmul]⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff.mp hv (m.val : V) hm_range, mul_zero]
    refine ⟨(k : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨⟨(k : ℤ) • v, hkv⟩, hkvR⟩, ?_⟩
    rw [restrictMap_tmul, Submodule.coe_mk, ← Int.cast_smul_eq_zsmul ℚ,
      inv_smul_smul₀ (Int.cast_ne_zero.mpr hk)]

/-- When `L` is nondegenerate, `S^⊥` has nondegenerate restriction if and only if `S` does. -/
theorem isNondegenerate_restrict_orthogonal_iff (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) :
    (L.restrict (L.integralForm.orthogonal S)).IsNondegenerate ↔
      (L.restrict S).IsNondegenerate := by
  have := L.finiteDimensional
  rw [← L.nondegenerate_form_restrict_range_restrictMap_iff (L.integralForm.orthogonal S),
    L.range_restrictMap_orthogonal S,
    L.form.restrict_orthogonal_nondegenerate_iff L.form_nondegenerate L.isSymm.isRefl,
    L.nondegenerate_form_restrict_range_restrictMap_iff S]

/-- A sublattice with nondegenerate restriction is disjoint from its orthogonal complement. -/
theorem disjoint_orthogonal_of_restrict_isNondegenerate (L : IntegralLattice V)
    (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate] :
    Disjoint S (L.integralForm.orthogonal S) := by
  apply LinearMap.BilinForm.restrict_separatingRight_iff_disjoint_orthogonal.mp
  intro x hx
  have hnd := (nondegenerate_integralForm_iff (L.restrict S)).mpr
    (L.restrict S).form_nondegenerate
  apply (L.restrictCarrierEquiv S).map_eq_zero_iff.mp
  apply hnd.2
  intro y
  obtain ⟨z, rfl⟩ := (L.restrictCarrierEquiv S).surjective y
  rw [integralForm_restrictCarrierEquiv]
  exact hx z

/-- In a nondegenerate lattice, the double orthogonal `S^⊥⊥` is the saturation of `S`: a vector
`w ∈ L` lies in `S^⊥⊥` if and only if some nonzero integer multiple of `w` lies in `S`. -/
theorem mem_orthogonal_orthogonal_iff (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) (w : L) :
    w ∈ L.integralForm.orthogonal (L.integralForm.orthogonal S) ↔
      ∃ k : ℤ, k ≠ 0 ∧ k • w ∈ S := by
  have := L.finiteDimensional
  constructor
  · intro hw
    have hw_orth : (w : V) ∈ L.form.orthogonal
        (LinearMap.range (L.restrictMap (L.integralForm.orthogonal S))) := by
      rw [L.range_restrictMap, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span]
      rintro _ ⟨r, hr, rfl⟩
      rw [Submodule.subtype_apply, ← L.integralForm_cast r w, hw r hr, Int.cast_zero]
    rw [L.range_restrictMap_orthogonal S,
      L.form.orthogonal_orthogonal L.form_nondegenerate L.isSymm.isRefl,
      LinearMap.mem_range] at hw_orth
    obtain ⟨b, hb⟩ := hw_orth
    obtain ⟨k, hk, m, hm⟩ := L.exists_ne_zero_smul_restrictMap_eq S b
    have hkw : k • w = m.val := Subtype.ext <| by
      rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℚ k (w : V), ← hb, hm]
    exact ⟨k, hk, hkw.symm ▸ m.property⟩
  · rintro ⟨k, hk, hkm⟩ r hr
    have hmul : k * L.integralForm r w = 0 := by
      rw [← smul_eq_mul, ← map_zsmul, L.isSymm_integralForm.eq, hr (k • w) hkm]
    exact (mul_eq_zero.mp hmul).resolve_left hk

/-- The double orthogonal of a sublattice is its saturation by nonzero integers. -/
theorem orthogonal_orthogonal_eq_saturation (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) :
    L.integralForm.orthogonal (L.integralForm.orthogonal S) =
      Submodule.saturation (nonZeroDivisors ℤ) S := by
  ext w
  simp only [mem_orthogonal_orthogonal_iff, Submodule.mem_saturation_iff,
    mem_nonZeroDivisors_iff_ne_zero]

/-- The restricted pairing is injective when the restricted lattice is nondegenerate. -/
theorem integralForm_restrict_injective
    {W : Type*} [AddCommGroup W] [Module ℚ W] (E' : IntegralLattice W) (S : Submodule ℤ E')
    [(E'.restrict S).IsNondegenerate] : Function.Injective (E'.integralForm.restrict S) := by
  intro x y hxy
  have hnd := (nondegenerate_integralForm_iff (E'.restrict S)).mpr
      (E'.restrict S).form_nondegenerate
  apply (E'.restrictCarrierEquiv S).injective; apply sub_eq_zero.mp; apply hnd.1; intro z
  obtain ⟨t, rfl⟩ := (E'.restrictCarrierEquiv S).surjective z
  rw [map_sub, LinearMap.sub_apply, integralForm_restrictCarrierEquiv,
      integralForm_restrictCarrierEquiv]
  exact sub_eq_zero.mpr (LinearMap.congr_fun hxy t)

end TauCeti.IntegralLattice

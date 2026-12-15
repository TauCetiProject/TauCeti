/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.Index
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Orthogonal complements and saturation of integral sublattices

For an integral lattice `L` and a submodule `S ≤ L`, the rational span of the orthogonal
complement `S^⊥` inside `L` equals the rational orthogonal complement of `ℚ ⊗ S`.
The quotient `L / S^⊥` is torsion-free, so for `M ≤ S^⊥` the torsion of `L / M` is computed
inside `S^⊥ / M`. When `L` is nondegenerate:

* `L.restrict S^⊥` is nondegenerate if and only if `L.restrict S` is nondegenerate;
* the double orthogonal `S^⊥⊥` is the saturation of `S` in `L`, i.e., the set of vectors
  `w ∈ L` such that `k • w ∈ S` for some nonzero integer `k`;
* the quotient `S^⊥⊥ / S` identifies with the torsion submodule `Tor(L / S)`;
* `disc(L.restrict S^⊥⊥) * #(S^⊥⊥ / S)² = disc(L.restrict S)`.

## Main results

* `TauCeti.IntegralLattice.range_restrictMap_orthogonal`: rational span of `S^⊥` equals `(ℚ ⊗ S)^⊥`.
* `TauCeti.IntegralLattice.isTorsionFree_quotient_orthogonal`: `L / S^⊥` is torsion-free.
* `TauCeti.IntegralLattice.torsionQuotientOrthogonalEquiv`: `Tor(L / M) ≃ₗ[ℤ] Tor(S^⊥ / M)`
  for `M ≤ S^⊥`.
* `TauCeti.IntegralLattice.isNondegenerate_restrict_orthogonal_iff`: `S^⊥` is nondegenerate iff
  `S` is nondegenerate.
* `TauCeti.IntegralLattice.disjoint_orthogonal_of_restrict_isNondegenerate`: a nondegenerate
  sublattice is disjoint from its orthogonal complement.
* `TauCeti.IntegralLattice.mem_orthogonal_orthogonal_iff`: `w ∈ S^⊥⊥ ↔ ∃ k ≠ 0, k • w ∈ S`.
* `TauCeti.IntegralLattice.natCard_orthogonal_orthogonal_quotient_eq_natCard_torsion`:
  `#(S^⊥⊥ / S) = #Tor(L / S)`.
* `TauCeti.IntegralLattice.discriminant_restrict_orthogonal_orthogonal_mul_sq`:
  `disc(S^⊥⊥) * #(S^⊥⊥ / S)² = disc(S)`.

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

/-- The quotient of an integral lattice by the orthogonal complement of any submodule is
torsion-free. -/
theorem isTorsionFree_quotient_orthogonal (L : IntegralLattice V) (S : Submodule ℤ L) :
    Module.IsTorsionFree ℤ (L ⧸ L.integralForm.orthogonal S) := by
  refine Submodule.isTorsionFree_quotient_iff.mpr fun k x hk hx ↦
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ ?_
  have h := LinearMap.BilinForm.mem_orthogonal_iff.mp hx y hy
  rw [map_zsmul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hk.ne_zero

/-- For submodules `S` and `M ≤ S^⊥`, the torsion submodule of `L / M` is
linearly equivalent to the torsion submodule of `S^⊥ / M`. -/
noncomputable def torsionQuotientOrthogonalEquiv (L : IntegralLattice V)
    (S M : Submodule ℤ L) (hM : M ≤ L.integralForm.orthogonal S) :
    Submodule.torsion ℤ (L ⧸ M) ≃ₗ[ℤ]
      Submodule.torsion ℤ
        (L.integralForm.orthogonal S ⧸
          M.submoduleOf (L.integralForm.orthogonal S)) := by
  letI := L.isTorsionFree_quotient_orthogonal S
  exact (L.integralForm.orthogonal S).torsionQuotientEquivOfIsTorsionFree M hM

/-- The inverse torsion equivalence sends a class in `S^⊥ / M` to the same class in `L / M`. -/
@[simp] theorem coe_torsionQuotientOrthogonalEquiv_symm_apply (L : IntegralLattice V)
    (S M : Submodule ℤ L) (hM : M ≤ L.integralForm.orthogonal S)
    (x : Submodule.torsion ℤ
      (L.integralForm.orthogonal S ⧸ M.submoduleOf (L.integralForm.orthogonal S))) :
    ((L.torsionQuotientOrthogonalEquiv S M hM).symm x : L ⧸ M) =
      (M.comap (L.integralForm.orthogonal S).subtype).mapQ M
        (L.integralForm.orthogonal S).subtype le_rfl
        (x : L.integralForm.orthogonal S ⧸ M.submoduleOf _) := by
  have := L.isTorsionFree_quotient_orthogonal S
  rw [torsionQuotientOrthogonalEquiv, Submodule.coe_torsionQuotientEquivOfIsTorsionFree_symm_apply]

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
  rw [Submodule.disjoint_def]
  intro w hwS hwO
  have hnd := (nondegenerate_integralForm_iff (L.restrict S)).mpr
    (L.restrict S).form_nondegenerate
  have hw0 : L.restrictCarrierEquiv S ⟨w, hwS⟩ = 0 := hnd.1 _ fun y ↦ by
    obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv S).surjective y
    rw [integralForm_restrictCarrierEquiv]
    exact (L.isSymm_integralForm.eq w y'.val).trans (hwO y'.val y'.property)
  exact Subtype.ext_iff.mp ((L.restrictCarrierEquiv S).map_eq_zero_iff.mp hw0)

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

/-- Under the inclusion `S^⊥⊥ → L`, the quotient `S^⊥⊥ / S` maps onto `Tor(L / S)`. -/
theorem range_mapQ_subtype_orthogonal_orthogonal (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) :
    LinearMap.range (Submodule.mapQ
        (S.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal S))) S
        (L.integralForm.orthogonal (L.integralForm.orthogonal S)).subtype
        (fun _ hz ↦ hz)) =
      Submodule.torsion ℤ (L ⧸ S) := by
  ext y
  induction y using Submodule.Quotient.induction_on with | H y =>
  rw [LinearMap.mem_range, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨x, hx⟩
    induction x using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨k, hk, hkm⟩ := (L.mem_orthogonal_orthogonal_iff S x.val).mp x.property
    -- `Submodule.submoduleOf` is definitionally `Submodule.comap _`, which `mapQ_apply` unfolds.
    have hx' : Submodule.Quotient.mk (x : L) = Submodule.Quotient.mk y := hx
    refine ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
    rw [← hx', Submonoid.smul_def, ← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hkm
  · rintro ⟨⟨k, hk⟩, hky⟩
    have hyk : k • y ∈ S := by
      rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul] at hky
      exact (Submodule.Quotient.mk_eq_zero _).mp hky
    have hy_sat : y ∈ L.integralForm.orthogonal (L.integralForm.orthogonal S) :=
      (L.mem_orthogonal_orthogonal_iff S y).mpr ⟨k, nonZeroDivisors.ne_zero hk, hyk⟩
    exact ⟨Submodule.Quotient.mk ⟨y, hy_sat⟩, rfl⟩

/-- The saturation index `[S^⊥⊥ : S]` equals `#Tor(L / S)`. -/
theorem natCard_orthogonal_orthogonal_quotient_eq_natCard_torsion (L : IntegralLattice V)
    [L.IsNondegenerate] (S : Submodule ℤ L) :
    Nat.card (L.integralForm.orthogonal (L.integralForm.orthogonal S) ⧸
        S.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal S))) =
      Nat.card (Submodule.torsion ℤ (L ⧸ S)) := by
  let satQ := Submodule.mapQ
    (S.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal S))) S
    (L.integralForm.orthogonal (L.integralForm.orthogonal S)).subtype (fun _ hz ↦ hz)
  have hsatQ_inj : Function.Injective satQ :=
    (Submodule.mapQ_injective_iff _ _
      (L.integralForm.orthogonal (L.integralForm.orthogonal S)).subtype
      (fun _ hz ↦ hz)).mpr le_rfl
  exact (Nat.card_congr (LinearEquiv.ofInjective satQ hsatQ_inj).toEquiv).trans
    (congrArg (fun T : Submodule ℤ (L ⧸ S) ↦ Nat.card T)
      (L.range_mapQ_subtype_orthogonal_orthogonal S))

/-- For any sublattice `N` of a nondegenerate lattice `L`,
`disc(L.restrict N^⊥⊥) * #(N^⊥⊥ / N)² = disc(L.restrict N)`. -/
theorem discriminant_restrict_orthogonal_orthogonal_mul_sq (L : IntegralLattice V)
    [L.IsNondegenerate] (N : Submodule ℤ L) :
    (L.restrict (L.integralForm.orthogonal (L.integralForm.orthogonal N))).discriminant *
        (Nat.card (L.integralForm.orthogonal (L.integralForm.orthogonal N) ⧸
          N.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal N)))) ^ 2 =
      (L.restrict N).discriminant :=
  L.discriminant_restrict_mul_natCard_quotient_sq
    (L.integralForm.le_orthogonal_orthogonal L.isSymm_integralForm.isRefl)
    fun _ hs ↦ (L.mem_orthogonal_orthogonal_iff N _).mp hs

end TauCeti.IntegralLattice

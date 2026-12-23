/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The integral matrices of the `GL₂` component groups

For a compact subgroup `U` of `GL₂(𝔸_f)` and `g ∈ GL₂(𝔸_f)`, the congruence group
`Γ_{g,U} = GL₂(ℚ)^+ ∩ gUg⁻¹` of the component through `g`
(`TauCeti.AdelicExamples.GL2.componentGroup`) meets `SL₂(ℤ)` in a subgroup of finite index of
`Γ_{g,U}` (`TauCeti.AdelicExamples.GL2.relIndex_range_mapGL_componentGroup_ne_zero`).

The argument is topological. The integral points `GL₂(Ô)` form an open subgroup of `GL₂(𝔸_f)`
(`IsDedekindDomain.FiniteAdeleRing.isOpenEmbedding_integralGL`), so they meet the compact group
`gUg⁻¹` in an open subgroup, of finite index in it. Pulling back along the diagonal embedding,
the elements of `Γ_{g,U}` with integral entries have finite index in `Γ_{g,U}`. A matrix in
`GL₂(ℚ)` of determinant `1` whose diagonal image is integral comes from `SL₂(ℤ)`
(`IsDedekindDomain.FiniteAdeleRing.mem_range_mapGL_of_det_eq_one`). The elements of `Γ_{g,U}`
have determinant `1`, so those with integral entries are the elements of `SL₂(ℤ)`.

## Main results

* `TauCeti.AdelicExamples.GL2.relIndex_range_mapGL_componentGroup_ne_zero`: `Γ_{g,U} ∩ SL₂(ℤ)` has
  finite index in `Γ_{g,U}`.
* `TauCeti.AdelicExamples.GL2.mem_range_mapGL_of_det_pos`: a rational matrix of positive determinant
  whose diagonal image lies in `GL₂(Ô)` comes from `SL₂(ℤ)`.
* `TauCeti.AdelicExamples.GL2.componentGroup_one_eq_map`: `Γ_{1,U}` as a subgroup of `SL₂(ℤ)`, for
  `U ⊆ GL₂(Ô)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13
  with the remarks after it, pp. 57-58.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped MatrixGroups Pointwise

namespace TauCeti

namespace AdelicExamples.GL2

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}

/-- **`Γ_{g,U} ∩ SL₂(ℤ)` has finite index in `Γ_{g,U}`** for compact `U`. -/
theorem relIndex_range_mapGL_componentGroup_ne_zero
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ).range.relIndex (componentGroup U g) ≠ 0 := by
  set φ := GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
  set V := MulAut.conj g • U
  set O := (integralGL ℚ (Fin 2) (R := ℤ)).range
  -- `GL₂(Ô)` has finite index in the compact group `gUg⁻¹`, since it is open.
  have hV : IsCompact (V : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
    Subgroup.isCompact_conj_smul g hU
  have hO : IsOpen (O : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
    (isOpenEmbedding_integralGL ℚ (Fin 2)).isOpen_range
  have h1 : O.relIndex V ≠ 0 := by
    have : CompactSpace V := isCompact_iff_compactSpace.mp hV
    have := Subgroup.quotient_finite_of_isOpen (O.subgroupOf V) (Subgroup.subgroupOf_isOpen V O hO)
    exact Subgroup.index_ne_zero_of_finite
  -- The diagonal image of `Γ_{g,U}` lies in `gUg⁻¹`.
  have h2 : (componentGroup U g).map φ ≤ V := by
    rintro _ ⟨γ, hγ, rfl⟩
    simpa [V, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def] using
      (mem_componentGroup_iff.mp hγ).2
  have h3 : (O.comap φ ⊓ componentGroup U g).relIndex (componentGroup U g) ≠ 0 := by
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right h2) h1
  -- An element of `Γ_{g,U}` with integral diagonal image comes from `SL₂(ℤ)`.
  refine mt (Subgroup.relIndex_eq_zero_of_le_left ?_) h3
  rintro γ ⟨hint, hγ⟩
  refine mem_range_mapGL_of_det_eq_one (det_eq_one_of_mem_componentGroup hU hγ) fun i j ↦ ?_
  simpa [φ] using (mem_range_integralGL_iff.mp (Subgroup.mem_comap.mp hint)).1 i j

/-- **`GL₂(ℚ)^+ ∩ GL₂(Ô) = SL₂(ℤ)`**: a rational matrix of positive determinant whose diagonal image
in `GL₂(𝔸_f)` lies in `GL₂(Ô)` comes from `SL₂(ℤ)`. -/
theorem mem_range_mapGL_of_det_pos {γ : GL (Fin 2) ℚ} (hγ : 0 < γ.det.val)
    (h : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈
      (integralGL ℚ (Fin 2) (R := ℤ)).range) :
    γ ∈ (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ).range := by
  have hU := isCompact_level0 (R := ℤ) ℚ ⊤
  rw [level0_top] at hU
  exact mem_range_mapGL_of_det_eq_one (det_eq_one_of_mem_componentGroup (g := 1) hU
    (mem_componentGroup_iff.mpr ⟨hγ, by simpa using h⟩)) (mem_range_integralGL_iff.mp h).1

/-- For `U ⊆ GL₂(Ô)`, the group `Γ_{1,U}` is the image in `GL₂(ℚ)` of the subgroup `Γ` of `SL₂(ℤ)`
of the matrices whose diagonal image lies in `U`. -/
theorem componentGroup_one_eq_map {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (hU : U ≤ (integralGL ℚ (Fin 2) (R := ℤ)).range) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ δ : SL(2, ℤ),
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) δ.toGL ∈ U ↔ δ ∈ Γ) :
    componentGroup U 1 = Γ.map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) := by
  ext γ
  rw [mem_componentGroup_iff, inv_one, one_mul, mul_one]
  constructor
  · rintro ⟨hγ, h⟩
    obtain ⟨δ, rfl⟩ := mem_range_mapGL_of_det_pos hγ (hU h)
    exact Subgroup.mem_map_of_mem _ ((hΓ δ).mp (map_mapGL_rat δ ▸ h))
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨by simp, map_mapGL_rat δ ▸ (hΓ δ).mpr hδ⟩

end AdelicExamples.GL2

end TauCeti

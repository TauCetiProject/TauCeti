/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Mahler
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactQuotient.Basic

/-!
# Mahler's compactness criterion for linearly reductive groups

Let `G` be a linearly reductive group over a number field `K`, for instance a reductive group, and
let `G → GLₙ` be a closed immersion. A subset `S` of `G(𝔸_K)` lies in `G(K) C` for some compact
subset `C` of `G(𝔸_K)` if and only if `|det y|` is bounded below by a positive constant for `y ∈ S`
and, for some neighbourhood `U` of `0` in `𝔸_Kⁿ`, no `y ∈ S` and no nonzero `ξ ∈ Kⁿ` have
`y⁻¹ ξ ∈ U` (`TauCeti.AdelicPoints.exists_isCompact_subset_range_diagonal_mul_iff`). This follows
from the criterion for `GLₙ`, because the map `G(K)\G(𝔸_K) → GLₙ(K)\GLₙ(𝔸_K)` is proper.

The determinant is a rational character of `G`, so `|det y| = 1` for `y` in the norm-one subgroup
`G(𝔸_K)¹` (`TauCeti.AdelicPoints.ideleNorm_det_onPoints_eq_one`), and the first condition can be
omitted for subsets of `G(𝔸_K)¹`
(`TauCeti.AdelicPoints.exists_isCompact_subset_range_diagonal_mul_iff_of_subset_normOne`).

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30.
* R. Godement, *Domaines fondamentaux des groupes arithmétiques*, Séminaire Bourbaki 257 (1963).
-/

public section

open IsDedekindDomain Matrix MvPolynomial NumberField Set Topology TauCeti.PointTopology
open scoped NNReal NumberField.AdeleRing Pointwise

namespace TauCeti.AdelicPoints

open GeneralLinear GlobalNumberFields

universe u v

variable {K : Type u} [Field K] [NumberField K] {H : Type v} [CommRing H] [HopfAlgebra K H]

/-- For a closed immersion `G → GLₙ`, the determinants of the elements of `G(𝔸_K)¹` have idele norm
`1`, since the determinant is a rational character of `GLₙ`. -/
theorem ideleNorm_det_onPoints_eq_one (e : ClosedImmersion K H) {y : AdelicPoints (𝓞 K) K H}
    (hy : y ∈ normOne K H) : ideleNorm (GeneralLinearGroup.det (e.onPoints 𝔸[K] y)) = 1 := by
  have h := mem_normOne_iff.1 (mapDomain_mem_normOne e.coord hy) (determinantGroupLike K e.dim)
  rwa [characterValue_determinantGroupLike, ← e.onPoints_eq] at h

section LinearlyReductive

variable (e : ClosedImmersion K H) (hH : Coalgebra.IsLinearlyReductive.{u, v, u} K H)

include hH

/-- **Mahler's compactness criterion for a linearly reductive group** `G` over a number field `K`,
with a closed immersion into `GLₙ`. A subset `S` of `G(𝔸_K)` lies in `G(K) C` for a compact set `C`
if and only if `|det y|` is bounded below by a positive constant for `y ∈ S`, and there is a
neighbourhood `U` of `0` in `𝔸_Kⁿ` such that `y⁻¹ ξ ∉ U` for all `y ∈ S` and all nonzero `ξ ∈ Kⁿ`.
-/
theorem exists_isCompact_subset_range_diagonal_mul_iff {S : Set (AdelicPoints (𝓞 K) K H)} :
    (∃ C : Set (AdelicPoints (𝓞 K) K H), IsCompact C ∧
      S ⊆ ((diagonal (𝓞 K) K H).range : Set (AdelicPoints (𝓞 K) K H)) * C) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ y ∈ S,
      c ≤ ((ideleNorm (GeneralLinearGroup.det (e.onPoints 𝔸[K] y)) : ℝ≥0) : ℝ)) ∧
      ∃ U ∈ 𝓝 (0 : Fin e.dim → 𝔸[K]), ∀ y ∈ S, ∀ ξ : Fin e.dim → K,
        (↑(e.onPoints 𝔸[K] y)⁻¹ : Matrix (Fin e.dim) (Fin e.dim) 𝔸[K]) *ᵥ
          (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0 := by
  have hmahler := GeneralLinearGroup.exists_isCompact_subset_range_map_mul_iff
    (S := e.onPoints 𝔸[K] '' S)
  simp only [forall_mem_image] at hmahler
  rw [← hmahler]
  refine ⟨fun ⟨C, hC, hS⟩ ↦ ⟨_, hC.image (e.isClosedEmbedding_onPoints 𝔸[K]).continuous, ?_⟩,
    fun ⟨C, hC, hS⟩ ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ := hS hy
    refine mem_mul.2 ⟨_, ⟨e.onPoints K γ, rfl⟩, _, mem_image_of_mem _ hk, ?_⟩
    rw [map_mul, diagonal_def, e.onPoints_mapValue, Algebra.toRingHom_ofId]
  · obtain ⟨C', hC', hsub⟩ := exists_isCompact_preimage_range_diagonal_mul_subset e.coord
      e.surjective hH
      ((pointsContinuousMulEquiv (k := K) (R := 𝔸[K]) e.dim).toHomeomorph.isCompact_preimage.2 hC)
    refine ⟨C', hC', fun y hy ↦ hsub ?_⟩
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, hγk⟩ := hS (mem_image_of_mem _ hy)
    refine mem_mul.2 ⟨_, ⟨(pointsMulEquiv e.dim).symm γ, rfl⟩, (pointsMulEquiv e.dim).symm k, ?_,
      (pointsMulEquiv e.dim).injective ?_⟩
    · rw [mem_preimage, ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass,
        pointsContinuousMulEquiv_apply, MulEquiv.apply_symm_apply]
      exact hk
    · rw [map_mul, diagonal_def, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply, Algebra.toRingHom_ofId, ← e.onPoints_eq]
      exact hγk

/-- **Mahler's compactness criterion for subsets of `G(𝔸_K)¹`**, for a linearly reductive group `G`
over a number field `K` with a closed immersion into `GLₙ`. A subset `S` of `G(𝔸_K)¹` lies in
`G(K) C` for a compact set `C` if and only if there is a neighbourhood `U` of `0` in `𝔸_Kⁿ` such
that `y⁻¹ ξ ∉ U` for all `y ∈ S` and all nonzero `ξ ∈ Kⁿ`. -/
theorem exists_isCompact_subset_range_diagonal_mul_iff_of_subset_normOne
    {S : Set (AdelicPoints (𝓞 K) K H)} (hS : S ⊆ normOne K H) :
    (∃ C : Set (AdelicPoints (𝓞 K) K H), IsCompact C ∧
      S ⊆ ((diagonal (𝓞 K) K H).range : Set (AdelicPoints (𝓞 K) K H)) * C) ↔
      ∃ U ∈ 𝓝 (0 : Fin e.dim → 𝔸[K]), ∀ y ∈ S, ∀ ξ : Fin e.dim → K,
        (↑(e.onPoints 𝔸[K] y)⁻¹ : Matrix (Fin e.dim) (Fin e.dim) 𝔸[K]) *ᵥ
          (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0 := by
  rw [exists_isCompact_subset_range_diagonal_mul_iff e hH]
  exact and_iff_right ⟨1, one_pos, fun y hy ↦ by
    rw [ideleNorm_det_onPoints_eq_one e (hS hy), Units.val_one, NNReal.coe_one]⟩

end LinearlyReductive

end TauCeti.AdelicPoints

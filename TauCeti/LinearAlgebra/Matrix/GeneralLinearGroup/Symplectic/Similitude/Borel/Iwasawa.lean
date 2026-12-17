/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Basic
public import TauCeti.RingTheory.Valuation.Pair
-- Non-public, used only in the proofs: the integers of the valuation of a valuation ring, primitive
-- frames over a valuation pair and the completion of a Lagrangian frame to a symplectic matrix.
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive
import TauCeti.LinearAlgebra.SymplecticGroup.LagrangianFrame

/-!
# The Iwasawa decomposition of the symplectic similitude group

Let `𝒪` be a valuation ring with field of fractions `K`, and `B` the Borel subgroup of
`G = GSp(l ⊕ l)` (`TauCeti.GSp.borel`). The **Iwasawa decomposition** is the equality
`G(K) = B(K) · G(𝒪)` (`TauCeti.GSp.borel_mul_range_map_algebraMap_eq_univ`). Here `G(𝒪)` can be
replaced by its subgroup of symplectic matrices, and `𝒪 ⊆ K` by any valuation pair `R ⊆ A`, such as
the integral adeles in the finite adeles (`TauCeti.GSp.exists_mem_borel_eq_mul_map`). No topology
and no discreteness is used.

The two factors are determined up to the intersection of `B(K)` with `G(𝒪)`, which is `B(𝒪)`
(`TauCeti.GSp.comap_borel`).

## Main results

* `TauCeti.GSp.exists_mem_borel_eq_mul_map`: for a valuation pair `R ⊆ A`, every similitude over `A`
  is the product of an element of the Borel subgroup and a symplectic matrix over `R`.
* `TauCeti.GSp.borel_mul_range_map_algebraMap_eq_univ`: `G(K) = B(K) · G(𝒪)`.

## Method

Let `X` be the left half of `g⁻¹`. It has a left inverse, so there is an invertible upper triangular
`c` for which `Y = X c` is a matrix over `R` with a left inverse over `R`
(`Subring.IsValuationPair.exists_blockTriangular_mul_eq_map`). Also `Xᵀ J X = 0`, hence
`Yᵀ J Y = 0`, and `Y` is the left half of a symplectic matrix `k` over `R`
(`Matrix.SymplecticGroup.exists_fromCols_mem_iff`). The left half of `g k` is `g X c`, that is `c`
above `0`, so `g k` lies in the Borel subgroup.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §3.3.2.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

namespace GSp

variable {l : Type*} [Fintype l] [LinearOrder l]

/-- **The Iwasawa decomposition of `GSp` over a valuation pair.** Let the subring `R` of `A` be a
valuation pair. Every similitude over `A` is the product of an element of the Borel subgroup and a
symplectic matrix over `R`. -/
theorem exists_mem_borel_eq_mul_map {A : Type*} [CommRing A] {R : Subring A}
    (hR : R.IsValuationPair) (g : GSp l A) :
    ∃ b ∈ borel l A, ∃ k : symplecticGroup l R,
      g = b * map l R.subtype (ofSymplecticGroup l R k) := by
  set G : Matrix (l ⊕ l) (l ⊕ l) A := ((g : GL (l ⊕ l) A) : Matrix (l ⊕ l) (l ⊕ l) A)
  set G' : Matrix (l ⊕ l) (l ⊕ l) A :=
    (((g⁻¹ : GSp l A) : GL (l ⊕ l) A) : Matrix (l ⊕ l) (l ⊕ l) A) with hG'
  -- The left half `X` of `g⁻¹` is isotropic, and the upper half of `g` is a left inverse of it.
  obtain ⟨X, X', hX⟩ : ∃ X X' : Matrix (l ⊕ l) l A, G' = fromCols X X' :=
    ⟨_, _, (fromCols_toCols G').symm⟩
  have hGX : G * X = fromRows 1 0 := by
    have h : G * G' = 1 := by simp [G, G']
    rw [hX, mul_fromCols, ← fromBlocks_one, ← fromCols_fromRows_eq_fromBlocks] at h
    exact (fromCols_inj h).1
  have hL : G.toRows₁ * X = 1 := by
    rw [← fromRows_toRows G, fromRows_mul] at hGX
    exact (fromRows_inj hGX).1
  have hXJ : Xᵀ * J l A * X = 0 := by
    obtain ⟨c, hc⟩ := mem_iff'.1 (g⁻¹ : GSp l A).property
    rw [← hG', hX, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols] at hc
    have h : ((c : A) • J l A).toBlocks₁₁ = 0 := by simp [J, fromBlocks_smul]
    simpa [h] using congrArg toBlocks₁₁ hc
  -- A triangular change of basis `c` turns `X` into a Lagrangian frame `Y` over `R`.
  obtain ⟨c, hc, Y, M, hMY, hXY⟩ := hR.exists_blockTriangular_mul_eq_map (id : l → l) hL
  rw [← R.coe_subtype] at hXY
  have hYJ : Yᵀ * J l R * Y = 0 := by
    refine Matrix.map_injective R.subtype_injective ?_
    have h : (Yᵀ * J l R * Y).map R.subtype =
        (c : Matrix l l A)ᵀ * (Xᵀ * J l A * X) * (c : Matrix l l A) := by
      rw [Matrix.map_mul, Matrix.map_mul, transpose_map, map_J, ← hXY, transpose_mul]
      simp only [Matrix.mul_assoc]
    simpa [hXJ] using h
  have hGY : G * Y.map R.subtype = fromRows (c : Matrix l l A) 0 := by
    rw [← hXY, ← Matrix.mul_assoc, hGX, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  -- Complete `Y` to a symplectic `k`. The left half of `g k` is `g Y`, that is `c` above `0`.
  obtain ⟨Z, hZ⟩ := SymplecticGroup.exists_fromCols_mem_iff.2 ⟨⟨M, hMY⟩, hYJ⟩
  set k : symplecticGroup l R := ⟨fromCols Y Z, hZ⟩
  refine ⟨g * map l R.subtype (ofSymplecticGroup l R k), mem_borel_iff.2 ?_, k⁻¹, by simp⟩
  have hk : (((g * map l R.subtype (ofSymplecticGroup l R k) : GSp l A) : GL (l ⊕ l) A) :
      Matrix (l ⊕ l) (l ⊕ l) A) = fromBlocks (c : Matrix l l A) (G * Z.map R.subtype).toRows₁ 0
        (G * Z.map R.subtype).toRows₂ := by
    have h : G * (fromCols Y Z).map R.subtype =
        fromCols (fromRows (c : Matrix l l A) 0) (G * Z.map R.subtype) := by
      rw [fromCols_map, mul_fromCols, hGY]
    rw [← fromCols_fromRows_eq_fromBlocks, fromRows_toRows, ← h]
    simp [G, k]
  rw [hk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁]
  exact ⟨hc, rfl⟩

/-- **The Iwasawa decomposition of `GSp`**: `G(K) = B(K) · G(𝒪)` for a valuation ring `𝒪` with
field of fractions `K`. -/
theorem borel_mul_range_map_algebraMap_eq_univ (l 𝒪 K : Type*) [Fintype l] [LinearOrder l]
    [CommRing 𝒪] [IsDomain 𝒪] [ValuationRing 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] :
    (borel l K : Set (GSp l K)) * ((map l (algebraMap 𝒪 K)).range : Set (GSp l K)) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨b, hb, k, rfl⟩ := exists_mem_borel_eq_mul_map
    (ValuationSubring.isValuationPair_toSubring (ValuationRing.valuation 𝒪 K).valuationSubring) g
  -- The inclusion of the integers of the valuation in `K` factors through `𝒪`.
  have h : (ValuationRing.valuation 𝒪 K).valuationSubring.toSubring.subtype =
      (algebraMap 𝒪 K).comp ((ValuationRing.equivInteger 𝒪 K).symm : _ →+* 𝒪) :=
    RingHom.ext fun x ↦ by
      simpa using ValuationRing.coe_equivInteger_apply 𝒪 K
        ((ValuationRing.equivInteger 𝒪 K).symm x)
  rw [h, map_comp]
  exact Set.mul_mem_mul hb ⟨_, rfl⟩

end GSp

end TauCeti

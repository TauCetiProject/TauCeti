/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Suslin
public import TauCeti.RingTheory.TwoSidedIdeal.Double
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The relative commutator formula

Let `R` be a commutative ring, `I` an ideal of `R` and `n` a finite index type with at least three
elements. The **relative commutator formula** says that the commutator of the elementary subgroup
`Eₙ(R)` with the congruence subgroup `GLₙ(R, I)` is the relative elementary subgroup:
`⁅Eₙ(R), GLₙ(R, I)⁆ = Eₙ(R, I)`.

The inclusion `⊇` is `⁅Eₙ(R), Eₙ(R, I)⁆ = Eₙ(R, I)`. The inclusion `⊆` goes through the
double `D = TwoSidedIdeal.double I`, the ring of pairs `(x, y)` in `R × R` with `x ≡ y` modulo
`I`, with its two projections `p₁, p₂ : D → R`. They agree modulo `I`, so `p₁(h) p₂(h)⁻¹` lies in
`Eₙ(R, I)` for every `h ∈ Eₙ(D)`
(`TauCeti.unitsMap_mul_inv_unitsMap_mem_relativeElementarySubgroupGL`). For `e ∈ Eₙ(R)` and
`g ∈ GLₙ(R, I)`, let `E ∈ Eₙ(D)` be the diagonal image of `e` and let `G ∈ GLₙ(D)` be the matrix
with entries `(gᵢⱼ, δᵢⱼ)`. Since `Eₙ(D)` is normal in `GLₙ(D)` by Suslin's normality theorem, the
commutator `⁅E, G⁆` lies in `Eₙ(D)`. Its projections are `⁅e, g⁆` and `1`, so `⁅e, g⁆ ∈ Eₙ(R, I)`.

## Main results

* `TauCeti.commutator_elementarySubgroup_congruenceSubgroupGL`: `⁅Eₙ(R), GLₙ(R, I)⁆ = Eₙ(R, I)`
  for `n ≥ 3`.
* `TauCeti.commutator_comap_toGL_elementarySubgroup_ker_map_quotientMk`: the same formula in
  `SLₙ(R)`, with the principal congruence subgroup `SLₙ(R, I)` in place of `GLₙ(R, I)`.

## References

* L. N. Vaserstein, *On normal subgroups of Chevalley groups over commutative rings*, Tôhoku Math.
  J. 38 (1986), 219–230, Theorem 1 and its proof by the double.
* A. A. Suslin, *On the structure of the special linear group over polynomial rings*, Izv. Akad.
  Nauk SSSR Ser. Mat. 41 (1977), 235–252, §1, Corollary 1.4.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- **The relative commutator formula.** In size at least three, the commutator of the elementary
subgroup `Eₙ(R)` with the congruence subgroup `GLₙ(R, I)` is the relative elementary subgroup
`Eₙ(R, I)`. -/
theorem commutator_elementarySubgroup_congruenceSubgroupGL {R : Type*} [CommRing R]
    {I : TwoSidedIdeal R} (hn : 3 ≤ Fintype.card n) :
    ⁅elementarySubgroup n R, congruenceSubgroupGL n I⁆ = relativeElementarySubgroupGL n I := by
  refine le_antisymm (Subgroup.commutator_le.2 fun e he g hg ↦ ?_) ?_
  · obtain ⟨G, hG₁, hG₂⟩ := exists_unitsMap_doubleFst_eq_and_unitsMap_doubleSnd_eq_one hg
    -- The diagonal image `E` of `e`, an elementary matrix over the double.
    set E := Units.map I.doubleDiag.mapMatrix.toMonoidHom e
    have hE : E ∈ elementarySubgroup n I.double :=
      I.doubleDiag.map_elementarySubgroup_le ⟨e, he, rfl⟩
    have hE₁ : Units.map I.doubleFst.mapMatrix.toMonoidHom E = e :=
      Units.ext <| Matrix.ext fun _ _ ↦ by simp [E]
    have hE₂ : Units.map I.doubleSnd.mapMatrix.toMonoidHom E = e :=
      Units.ext <| Matrix.ext fun _ _ ↦ by simp [E]
    -- `⁅E, G⁆` is elementary, as `Eₙ(D)` is normal.
    have := normal_elementarySubgroup (R := I.double) hn
    have hc : ⁅E, G⁆ ∈ elementarySubgroup n I.double :=
      Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator hE (Subgroup.mem_top G))
    have key := unitsMap_mul_inv_unitsMap_mem_relativeElementarySubgroupGL (I := I)
      (φ := I.doubleFst) (ψ := I.doubleSnd) (fun d ↦ by
        rw [TwoSidedIdeal.doubleFst_apply, TwoSidedIdeal.doubleSnd_apply]
        exact TwoSidedIdeal.mem_double_iff.1 d.property) hc
    simpa only [map_commutatorElement, hE₁, hE₂, hG₁, hG₂, commutatorElement_one_right, inv_one,
      mul_one] using key
  · rw [← commutator_elementarySubgroup_relativeElementarySubgroupGL hn]
    exact Subgroup.commutator_mono le_rfl relativeElementarySubgroupGL_le_congruenceSubgroupGL

/-- The matrices of `SLₙ(R)` lying in the relative elementary subgroup `Eₙ(R, I)` lie in the
principal congruence subgroup `SLₙ(R, I)`, the kernel of reduction modulo `I`. -/
theorem comap_toGL_relativeElementarySubgroupGL_le_ker_map_quotientMk {R : Type*} [CommRing R]
    {I : Ideal R} :
    (relativeElementarySubgroupGL n I.toTwoSided).comap SpecialLinearGroup.toGL ≤
      (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker := fun _ hg ↦
  SpecialLinearGroup.toGL_mem_ker_map_iff.1 <| congruenceSubgroupGL_toTwoSided n I ▸
    relativeElementarySubgroupGL_le_congruenceSubgroupGL (Subgroup.mem_comap.1 hg)

/-- **The relative commutator formula for special linear groups.** In size at least three, the
matrices of `SLₙ(R)` lying in the relative elementary subgroup `Eₙ(R, I)` form the commutator
subgroup of the elementary matrices with the principal congruence subgroup `SLₙ(R, I)`. -/
theorem commutator_comap_toGL_elementarySubgroup_ker_map_quotientMk {R : Type*} [CommRing R]
    {I : Ideal R} (hn : 3 ≤ Fintype.card n) :
    ⁅(elementarySubgroup n R).comap SpecialLinearGroup.toGL,
      (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker⁆ =
        (relativeElementarySubgroupGL n I.toTwoSided).comap SpecialLinearGroup.toGL := by
  -- Both sides have the same image in `GLₙ(R)`, since elementary matrices have determinant one.
  have h {H : Subgroup (GL n R)} (hH : H ≤ elementarySubgroup n R) :
      (H.comap SpecialLinearGroup.toGL).map SpecialLinearGroup.toGL = H :=
    Subgroup.map_comap_eq_self <|
      (hH.trans elementarySubgroup_le_ker_det).trans SpecialLinearGroup.range_toGL_eq_ker_det.ge
  have hI := h (relativeElementarySubgroupGL_le_elementarySubgroup (I := I.toTwoSided))
  refine Subgroup.map_injective SpecialLinearGroup.toGL_injective (le_antisymm ?_ ?_)
  · rw [Subgroup.map_commutator, h le_rfl, hI,
      ← commutator_elementarySubgroup_congruenceSubgroupGL hn, congruenceSubgroupGL_toTwoSided]
    exact Subgroup.commutator_mono le_rfl (Subgroup.map_le_iff_le_comap.2 fun g hg ↦
      SpecialLinearGroup.toGL_mem_ker_map_iff.2 hg)
  · calc
      _ = ⁅elementarySubgroup n R, relativeElementarySubgroupGL n I.toTwoSided⁆ := by
        rw [hI, commutator_elementarySubgroup_relativeElementarySubgroupGL hn]
      _ = (⁅(elementarySubgroup n R).comap SpecialLinearGroup.toGL,
            (relativeElementarySubgroupGL n I.toTwoSided).comap SpecialLinearGroup.toGL⁆).map
              SpecialLinearGroup.toGL := by
        rw [Subgroup.map_commutator, h le_rfl, hI]
      _ ≤ _ := Subgroup.map_mono <| Subgroup.commutator_mono le_rfl
        comap_toGL_relativeElementarySubgroupGL_le_ker_map_quotientMk

end TauCeti

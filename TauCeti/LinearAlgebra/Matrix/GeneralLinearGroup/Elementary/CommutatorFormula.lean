/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Suslin
public import TauCeti.RingTheory.TwoSidedIdeal.Double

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

/-- An invertible matrix congruent to the identity modulo `I` lifts to an invertible matrix over
the double of `R` along `I` whose two projections are the matrix and the identity, over any ring. -/
private theorem exists_unitsMap_doubleFst_eq_and_unitsMap_doubleSnd_eq_one {R : Type*} [Ring R]
    {I : TwoSidedIdeal R} {g : GL n R} (hg : g ∈ congruenceSubgroupGL n I) :
    ∃ G : GL n I.double, Units.map I.doubleFst.mapMatrix.toMonoidHom G = g ∧
      Units.map I.doubleSnd.mapMatrix.toMonoidHom G = 1 := by
  -- The lift of `h` has entries `(hᵢⱼ, δᵢⱼ)`; the lifts of `g` and `g⁻¹` are inverse to each other.
  let M (h : congruenceSubgroupGL n I) : Matrix n n I.double := of fun i j ↦
    ⟨((h : GL n R) i j, (1 : Matrix n n R) i j),
      TwoSidedIdeal.mem_double_iff.2 (mem_congruenceSubgroupGL_iff.1 h.property i j)⟩
  have h₁ (h) : I.doubleFst.mapMatrix (M h) = (h : GL n R) := by ext; simp [M]
  have h₂ (h) : I.doubleSnd.mapMatrix (M h) = 1 := by ext; simp [M]
  have hM (h) : M h * M h⁻¹ = 1 := by
    have e₁ : I.doubleFst.mapMatrix (M h * M h⁻¹) = I.doubleFst.mapMatrix 1 := by
      simp only [map_mul, h₁, map_one, InvMemClass.coe_inv, Units.mul_inv]
    have e₂ : I.doubleSnd.mapMatrix (M h * M h⁻¹) = I.doubleSnd.mapMatrix 1 := by
      simp only [map_mul, h₂, map_one, mul_one]
    ext i j
    · simpa only [RingHom.mapMatrix_apply, map_apply, TwoSidedIdeal.doubleFst_apply] using
        congr($e₁ i j)
    · simpa only [RingHom.mapMatrix_apply, map_apply, TwoSidedIdeal.doubleSnd_apply] using
        congr($e₂ i j)
  exact ⟨⟨M ⟨g, hg⟩, M ⟨g, hg⟩⁻¹, hM _, by simpa using hM ⟨g, hg⟩⁻¹⟩, Units.ext (h₁ _),
    Units.ext (h₂ _)⟩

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
    rwa [map_commutatorElement, map_commutatorElement, hE₁, hE₂, hG₁, hG₂,
      commutatorElement_one_right, inv_one, mul_one] at key
  · rw [← commutator_elementarySubgroup_relativeElementarySubgroupGL hn]
    exact Subgroup.commutator_mono le_rfl relativeElementarySubgroupGL_le_congruenceSubgroupGL

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Equivalence
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Stellar subdivision preserves the Euler characteristic

Starring a complex `K` with finitely many faces at a nonempty face `σ`, with a fresh vertex `v`,
does not change its Euler characteristic `∑ σ, (-1) ^ dim σ`
(`PreAbstractSimplicialComplex.eulerChar_stellarSubdivision`), and hence stellar equivalent
complexes have the same Euler characteristic
(`PreAbstractSimplicialComplex.StellarEquivalent.eulerChar_eq`). The simplex has Euler
characteristic `1` and the boundary of the simplex on `V` has `1 + (-1) ^ #V`
(`PreAbstractSimplicialComplex.eulerChar_simplex`,
`PreAbstractSimplicialComplex.eulerChar_simplexBoundary`).

The faces of `K` not containing `σ` are kept. The faces containing `σ` are `σ ∪ λ` with `λ`
disjoint from `σ` and `λ ∪ σ ∈ K`; they are replaced by the faces `insert v (α ∪ λ)` with
`α ⊊ σ`. For each such `λ`, the removed face contributes `(-1) ^ (#σ + #λ + 1)`, and the new faces
contribute `(-1) ^ #λ · ∑_{α ⊊ σ} (-1) ^ #α = -(-1) ^ (#σ + #λ)`, because the alternating count of
all subsets of the nonempty set `σ` vanishes. The count is purely combinatorial; it does not use
the realization.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Definition 2.22 (stellar
  subdivision) and Definition 3.18 (Euler characteristic as the alternating count of simplices).
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
  {v : ι}

/-- The faces of `K` containing the face `σ`, as an alternating sum over the finsets `λ` disjoint
from `σ` with `λ ∪ σ` a face of `K`, taken among the subsets of faces of `K`. -/
private theorem sum_faces_superset (hK : K.faces.Finite) :
    ∑ τ ∈ hK.toFinset with σ ⊆ τ, (-1 : ℤ) ^ (τ.card + 1) =
      ∑ l ∈ (hK.toFinset.biUnion powerset).filter (fun l => Disjoint l σ ∧ l ∪ σ ∈ hK.toFinset),
        (-1 : ℤ) ^ (l.card + σ.card + 1) := by
  refine Finset.sum_nbij' (fun τ => τ \ σ) (fun l => l ∪ σ) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨hτK, hστ⟩ := Finset.mem_filter.mp hτ
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ, hτK,
      Finset.mem_powerset.mpr Finset.sdiff_subset⟩, Finset.sdiff_disjoint, ?_⟩
    rwa [Finset.sdiff_union_of_subset hστ]
  · intro l hl
    obtain ⟨-, -, hlK⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hlK, Finset.subset_union_right⟩
  · intro τ hτ
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hτ).2
  · intro l hl
    exact Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hl).2.1
  · intro τ hτ
    rw [Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hτ).2]

/-- The finsets `ρ` not containing `σ` with `ρ ∪ σ ∈ K`, taken among the subsets of faces of `K`,
split as `ρ = λ ∪ α` with `λ` disjoint from `σ` and `α ⊊ σ`. -/
private theorem sum_cone_faces (hK : K.faces.Finite) :
    ∑ ρ ∈ (hK.toFinset.biUnion powerset).filter (fun ρ => ¬ σ ⊆ ρ ∧ ρ ∪ σ ∈ hK.toFinset),
        (-1 : ℤ) ^ ρ.card =
      ∑ p ∈ ((hK.toFinset.biUnion powerset).filter (fun l => Disjoint l σ ∧ l ∪ σ ∈ hK.toFinset)) ×ˢ
          σ.powerset.erase σ, (-1 : ℤ) ^ (p.1.card + p.2.card) := by
  refine Finset.sum_nbij' (fun ρ => (ρ \ σ, ρ ∩ σ)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    obtain ⟨hρP, hσρ, hρK⟩ := Finset.mem_filter.mp hρ
    obtain ⟨τ, hτ, hρτ⟩ := Finset.mem_biUnion.mp hρP
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ, hτ,
      Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hρτ))⟩,
      Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_self_eq_union]⟩, ?_⟩
    refine Finset.mem_erase.mpr ⟨fun h => hσρ ?_, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    rw [← h]
    exact Finset.inter_subset_left
  · rintro ⟨l, a⟩ hp
    obtain ⟨hl, ha⟩ := Finset.mem_product.mp hp
    obtain ⟨-, hdis, hlK⟩ := Finset.mem_filter.mp hl
    obtain ⟨haσ, haσ'⟩ := Finset.mem_erase.mp ha
    have haσ' : a ⊆ σ := Finset.mem_powerset.mp haσ'
    have hunion : l ∪ a ∪ σ = l ∪ σ := by
      rw [Finset.union_assoc, Finset.union_eq_right.mpr haσ']
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨l ∪ σ, hlK,
      Finset.mem_powerset.mpr (Finset.union_subset_union_right haσ')⟩, fun hσ => haσ ?_,
      by rwa [hunion]⟩
    refine Finset.Subset.antisymm haσ' fun x hx => ?_
    rcases Finset.mem_union.mp (hσ hx) with hxl | hxa
    · exact absurd hx (Finset.disjoint_left.mp hdis hxl)
    · exact hxa
  · intro ρ _
    exact Finset.sdiff_union_inter ρ σ
  · rintro ⟨l, a⟩ hp
    obtain ⟨hl, ha⟩ := Finset.mem_product.mp hp
    have hdis := (Finset.mem_filter.mp hl).2.1
    have haσ : a ⊆ σ := Finset.mem_powerset.mp (Finset.mem_erase.mp ha).2
    ext x
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxσ⟩
        · exact hx
        · exact absurd (haσ hx) hxσ
      · intro hx
        exact ⟨Or.inl hx, Finset.disjoint_left.mp hdis hx⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxσ⟩
        · exact absurd hxσ (Finset.disjoint_left.mp hdis hx)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, haσ hx⟩
  · intro ρ _
    simp only
    rw [Finset.card_sdiff_add_card_inter]

/-- A finite complex not using `v` has no face containing `v`, even among subsets of faces. -/
private theorem notMem_of_mem_biUnion_powerset (hK : K.faces.Finite) (hv : ({v} : Finset ι) ∉ K) :
    ∀ τ ∈ hK.toFinset.biUnion powerset, v ∉ τ := fun τ hτ hvτ => by
  obtain ⟨τ', hτ', hττ'⟩ := Finset.mem_biUnion.mp hτ
  exact notMem_of_singleton_notMem hv (hK.mem_toFinset.mp hτ') (Finset.mem_powerset.mp hττ' hvτ)

/-- The faces of a stellar subdivision of a finite complex at a fresh vertex, as a finset: the
faces not containing `σ`, and the cones `insert v ρ` over the subsets `ρ` of faces with `σ ⊄ ρ` and
`ρ ∪ σ` a face. -/
private theorem faces_stellarSubdivision_eq (hK : K.faces.Finite) (hv : ({v} : Finset ι) ∉ K) :
    (stellarSubdivision K σ v).faces = ↑(hK.toFinset.filter (fun τ => ¬ σ ⊆ τ) ∪
      ((hK.toFinset.biUnion powerset).filter
        (fun ρ => ¬ σ ⊆ ρ ∧ ρ ∪ σ ∈ hK.toFinset)).image (insert v)) := by
  have hvF := notMem_of_mem_biUnion_powerset hK hv
  ext τ
  rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_image, Set.Finite.mem_toFinset, mem_faces, mem_stellarSubdivision_iff]
  constructor
  · rintro (⟨-, hτK, hστ⟩ | ⟨hvτ, hστ, hτK⟩)
    · exact Or.inl ⟨hτK, hστ⟩
    · refine Or.inr ⟨τ.erase v, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨τ.erase v ∪ σ, hK.mem_toFinset.mpr hτK,
          Finset.mem_powerset.mpr Finset.subset_union_left⟩, hστ, hK.mem_toFinset.mpr hτK⟩,
        Finset.insert_erase hvτ⟩
  · rintro (⟨hτK, hστ⟩ | ⟨ρ, hρ, rfl⟩)
    · exact Or.inl ⟨hvF τ (Finset.mem_biUnion.mpr ⟨τ, hK.mem_toFinset.mpr hτK,
        Finset.mem_powerset_self τ⟩), hτK, hστ⟩
    · obtain ⟨hρP, hσρ, hρK⟩ := Finset.mem_filter.mp hρ
      refine Or.inr ⟨Finset.mem_insert_self v ρ, ?_, ?_⟩ <;>
        rw [Finset.erase_insert (hvF ρ hρP)]
      · exact hσρ
      · exact hK.mem_toFinset.mp hρK

/-- **Stellar subdivision preserves the Euler characteristic.** Starring a complex with finitely
many faces at a nonempty finset `σ`, with a vertex `v` not used by the complex, leaves
`eulerChar` unchanged. If `σ` is not a face, the subdivision is `K` itself. -/
theorem eulerChar_stellarSubdivision (hK : K.faces.Finite) (hσne : σ.Nonempty)
    (hv : ({v} : Finset ι) ∉ K) :
    (stellarSubdivision K σ v).eulerChar = K.eulerChar := by
  have hvF := notMem_of_mem_biUnion_powerset hK hv
  set P := hK.toFinset.biUnion powerset
  set B := P.filter (fun ρ => ¬ σ ⊆ ρ ∧ ρ ∪ σ ∈ hK.toFinset)
  set A := hK.toFinset.filter (fun τ => ¬ σ ⊆ τ)
  have hfaces : (stellarSubdivision K σ v).faces = ↑(A ∪ B.image (insert v)) :=
    faces_stellarSubdivision_eq hK hv
  have hdisj : Disjoint A (B.image (insert v)) := by
    refine Finset.disjoint_left.mpr fun τ hτA hτB => ?_
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hτB
    exact hvF _ (Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp hτA).1,
      Finset.mem_powerset_self _⟩) (Finset.mem_insert_self v ρ)
  have hinj : Set.InjOn (insert v) (B : Set (Finset ι)) := fun ρ hρ ρ' hρ' h => by
    rw [← Finset.erase_insert (hvF ρ (Finset.mem_filter.mp hρ).1),
      ← Finset.erase_insert (hvF ρ' (Finset.mem_filter.mp hρ').1), h]
  have hS : (stellarSubdivision K σ v).eulerChar =
      ∑ τ ∈ A, (-1 : ℤ) ^ (τ.card + 1) + ∑ ρ ∈ B, (-1 : ℤ) ^ ((insert v ρ).card + 1) := by
    rw [eulerChar_def, hfaces, finsum_mem_coe_finset, Finset.sum_union hdisj,
      Finset.sum_image hinj]
  have hKe : K.eulerChar = ∑ τ ∈ A, (-1 : ℤ) ^ (τ.card + 1) +
      ∑ τ ∈ hK.toFinset with σ ⊆ τ, (-1 : ℤ) ^ (τ.card + 1) := by
    rw [eulerChar_def, finsum_mem_eq_finite_toFinset_sum _ hK,
      ← Finset.sum_filter_add_sum_filter_not hK.toFinset (fun τ => σ ⊆ τ)]
    exact add_comm _ _
  rw [hS, hKe, sum_faces_superset hK]
  congr 1
  calc ∑ ρ ∈ B, (-1 : ℤ) ^ ((insert v ρ).card + 1)
      = ∑ ρ ∈ B, (-1 : ℤ) ^ ρ.card := by
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [Finset.card_insert_of_notMem (hvF ρ (Finset.mem_filter.mp hρ).1), pow_add, pow_add]
        norm_num
    _ = ∑ p ∈ (P.filter (fun l => Disjoint l σ ∧ l ∪ σ ∈ hK.toFinset)) ×ˢ σ.powerset.erase σ,
          (-1 : ℤ) ^ (p.1.card + p.2.card) := sum_cone_faces hK
    _ = ∑ l ∈ P.filter (fun l => Disjoint l σ ∧ l ∪ σ ∈ hK.toFinset),
          (-1 : ℤ) ^ (l.card + σ.card + 1) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp_rw [pow_add]
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_powerset_self σ),
          Finset.sum_powerset_neg_one_pow_card_of_nonempty hσne]
        ring

/-- A stellar move preserves the Euler characteristic. -/
theorem IsStellarMove.eulerChar_eq {L : PreAbstractSimplicialComplex ι} (h : IsStellarMove K L) :
    L.eulerChar = K.eulerChar := by
  obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp h
  by_cases hK : K.faces.Finite
  · exact eulerChar_stellarSubdivision hK (K.isRelLowerSet_faces hσ).1 hv
  · rw [eulerChar_eq_zero_of_infinite hK, eulerChar_eq_zero_of_infinite fun hL =>
      hK ((isStellarMove_stellarSubdivision hσ hv).finite_faces_iff.mpr hL)]

/-- **Stellar equivalent complexes have the same Euler characteristic.** -/
theorem StellarEquivalent.eulerChar_eq {L : PreAbstractSimplicialComplex ι}
    (h : StellarEquivalent K L) : K.eulerChar = L.eulerChar := by
  exact h.induction_on (P := fun A B => A.eulerChar = B.eulerChar)
    (fun _ _ hm => hm.eulerChar_eq.symm) (fun _ => rfl) (fun _ _ h => h.symm)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂)

omit [DecidableEq ι] in
/-- The simplex on a nonempty vertex set has Euler characteristic `1`. -/
theorem eulerChar_simplex {V : Finset ι} (hV : V.Nonempty) : (simplex V).eulerChar = 1 := by
  classical
  have hfaces : (simplex V).faces = ↑(V.powerset.erase ∅) := by
    ext τ
    rw [mem_faces, mem_simplex, Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset,
      ← Finset.ne_empty_iff_nonempty]
  rw [eulerChar_def, hfaces, finsum_mem_coe_finset,
    Finset.sum_erase_eq_sub (Finset.empty_mem_powerset V)]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hV]
  simp

omit [DecidableEq ι] in
/-- The boundary of the simplex on a nonempty vertex set `V` has Euler characteristic
`1 + (-1) ^ #V`: `2` for an even-dimensional sphere `∂Δ^(2k+1)`, `0` for an odd-dimensional one. -/
theorem eulerChar_simplexBoundary {V : Finset ι} (hV : V.Nonempty) :
    (simplexBoundary V).eulerChar = 1 + (-1) ^ V.card := by
  classical
  have hfaces : (simplexBoundary V).faces = ↑((V.powerset.erase ∅).erase V) := by
    ext τ
    rw [mem_faces, mem_simplexBoundary, Finset.mem_coe, Finset.mem_erase, Finset.mem_erase,
      Finset.mem_powerset, ← Finset.ne_empty_iff_nonempty, Finset.ssubset_iff_subset_ne]
    tauto
  have hVmem : V ∈ V.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨hV.ne_empty, Finset.mem_powerset_self V⟩
  rw [eulerChar_def, hfaces, finsum_mem_coe_finset, Finset.sum_erase_eq_sub hVmem,
    Finset.sum_erase_eq_sub (Finset.empty_mem_powerset V)]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hV]
  simp

end PreAbstractSimplicialComplex

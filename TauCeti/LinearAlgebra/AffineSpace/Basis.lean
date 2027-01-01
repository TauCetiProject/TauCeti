/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Affine equivalences between affine bases

Two affine bases indexed by the same type are related by an affine equivalence: there is an affine
equivalence sending the points of one basis to the corresponding points of the other
(`AffineBasis.exists_affineEquiv_apply_eq`), and every affine map that does so preserves
barycentric coordinates (`AffineBasis.coord_apply_of_forall_apply_eq`). This is how a statement
about barycentric coordinates relative to an arbitrary affine basis is reduced to one about a
fixed reference basis.

The file also computes the barycentric coordinates of a point after a homothety about the centroid
of an affine basis (`AffineBasis.coord_homothety_centroid`), which describes the homothetic images
of the simplex spanned by the basis, and those of a point of the segment between two points of the
basis (`AffineBasis.coord_lineMap`). Finally, it describes the affine span of some of the points
of an affine basis by the vanishing of the other barycentric coordinates
(`AffineBasis.mem_affineSpan_image_iff`), the coordinate description of the faces of the simplex
spanned by the basis.

Mathlib recovers a point from its barycentric coordinates when the index type is finite. For an
arbitrary index type, the same holds over every large enough finite set of indices
(`AffineBasis.exists_finset_forall_affineCombination_coord_eq_self`).

## Main statements

* `AffineBasis.coord_apply_of_forall_apply_eq`: an affine map sending the affine basis `b` to the
  affine basis `b₂` carries barycentric coordinates relative to `b` to those relative to `b₂`;
* `AffineBasis.exists_affineEquiv_apply_eq`: there is an affine equivalence sending `b` to `b₂`;
* `AffineBasis.coord_homothety_centroid`: the barycentric coordinates of the image of a point under
  a homothety about the centroid of an affine basis;
* `AffineBasis.coord_lineMap`: the barycentric coordinates of a point of the segment between two
  points of an affine basis;
* `AffineBasis.mem_affineSpan_image_iff`: a point lies in the affine span of the points `b i`,
  `i ∈ s`, iff its barycentric coordinates outside `s` vanish;
* `AffineBasis.exists_finset_forall_affineCombination_coord_eq_self` and
  `AffineBasis.exists_finset_forall_linear_combination_coord_eq_self`: over every large enough
  finite set of indices, the barycentric coordinates of a point sum to `1` and recombine to it.
-/

public section

namespace AffineBasis

section Ring

variable {ι k V P V₂ P₂ : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂] (b : AffineBasis ι k P)
  (b₂ : AffineBasis ι k P₂)

/-- An affine map sending each point `b i` of an affine basis to the point `b₂ i` of another affine
basis preserves barycentric coordinates. -/
theorem coord_apply_of_forall_apply_eq {f : P →ᵃ[k] P₂} (hf : ∀ i, f (b i) = b₂ i) (i : ι)
    (x : P) : b₂.coord i (f x) = b.coord i x := by
  classical
  refine AffineMap.congr_fun (AffineMap.ext_on b.tot ?_ : (b₂.coord i).comp f = b.coord i) x
  rintro - ⟨j, rfl⟩
  simp [hf, coord_apply]

/-- Two affine bases indexed by the same type are related by an affine equivalence sending each
point of the first basis to the corresponding point of the second. -/
theorem exists_affineEquiv_apply_eq : ∃ T : P ≃ᵃ[k] P₂, ∀ i, T (b i) = b₂ i := by
  obtain ⟨i₀⟩ := b.nonempty
  -- Translate `b i₀` to the origin, map the linear basis `b.basisOf i₀` to `b₂.basisOf i₀`, and
  -- translate the origin to `b₂ i₀`.
  let L : V ≃ₗ[k] V₂ := (b.basisOf i₀).equiv (b₂.basisOf i₀) (Equiv.refl _)
  refine ⟨((AffineEquiv.vaddConst k (b i₀)).symm.trans L.toAffineEquiv).trans
    (AffineEquiv.vaddConst k (b₂ i₀)), fun i => ?_⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · simp
  · have hL : L (b i -ᵥ b i₀) = b₂ i -ᵥ b₂ i₀ := by
      simpa using (b.basisOf i₀).equiv_apply ⟨i, hi⟩ (b₂.basisOf i₀) (Equiv.refl _)
    simp [hL]

/-- The barycentric coordinates relative to an affine basis `b` of a point of the segment between
two of its points: coordinate `i` of `lineMap (b j) (b l) t` is the point at `t` of the segment
between the `i`-th coordinates of `b j` and `b l`, each `1` or `0`. -/
theorem coord_lineMap [DecidableEq ι] (i j l : ι) (t : k) :
    b.coord i (AffineMap.lineMap (b j) (b l) t) =
      AffineMap.lineMap (if i = j then (1 : k) else 0) (if i = l then 1 else 0) t := by
  rw [(b.coord i).apply_lineMap, b.coord_apply, b.coord_apply]

/-- Over every large enough finite set of indices, the barycentric coordinates of a point `q` sum to
`1` and their affine combination is `q`. For a finite index type, see Mathlib's
`AffineBasis.sum_coord_apply_eq_one` and `AffineBasis.affineCombination_coord_eq_self`. -/
theorem exists_finset_forall_affineCombination_coord_eq_self (q : P) :
    ∃ t : Finset ι, ∀ u : Finset ι, t ⊆ u →
      ∑ i ∈ u, b.coord i q = 1 ∧ u.affineCombination k b (fun i ↦ b.coord i q) = q := by
  rcases subsingleton_or_nontrivial k with _ | _
  · have := Module.subsingleton k V
    have := (AddTorsor.subsingleton_iff V P).1 this
    exact ⟨∅, fun _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  obtain ⟨t, w, hw, hq⟩ := (mem_affineSpan_iff_eq_affineCombination k V).1
    (b.tot.symm ▸ AffineSubspace.mem_top k V q)
  have hcoord : (fun i ↦ b.coord i q) = Set.indicator (t : Set ι) w := by
    ext i
    by_cases hi : i ∈ t
    · simpa [hi, hq] using b.coord_apply_combination_of_mem hi hw
    · simpa [hi, hq] using b.coord_apply_combination_of_notMem hi hw
  refine ⟨t, fun u htu ↦ ?_⟩
  rw [hcoord, ← t.affineCombination_indicator_subset w b htu, Finset.sum_indicator_subset w htu]
  exact ⟨hw, hq.symm⟩

/-- A variant of `AffineBasis.exists_finset_forall_affineCombination_coord_eq_self` for an affine
basis of a module, with a linear combination. -/
theorem exists_finset_forall_linear_combination_coord_eq_self (b : AffineBasis ι k V) (v : V) :
    ∃ t : Finset ι, ∀ u : Finset ι, t ⊆ u →
      ∑ i ∈ u, b.coord i v = 1 ∧ ∑ i ∈ u, b.coord i v • b i = v := by
  obtain ⟨t, ht⟩ := b.exists_finset_forall_affineCombination_coord_eq_self v
  refine ⟨t, fun u htu ↦ ?_⟩
  obtain ⟨hsum, hcomb⟩ := ht u htu
  exact ⟨hsum, by rwa [u.affineCombination_eq_linear_combination _ _ hsum] at hcomb⟩

end Ring

section Nontrivial

variable {ι k V P : Type*} [Finite ι] [Ring k] [Nontrivial k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] (b : AffineBasis ι k P)

/-- A point lies in the affine span of the points `b i`, `i ∈ s`, of an affine basis `b` iff its
barycentric coordinates relative to `b` vanish outside `s`. -/
theorem mem_affineSpan_image_iff {s : Set ι} {x : P} :
    x ∈ affineSpan k (b '' s) ↔ ∀ i ∉ s, b.coord i x = 0 := by
  have := Fintype.ofFinite ι
  have hw := b.sum_coord_apply_eq_one x
  conv_lhs => rw [← b.affineCombination_coord_eq_self x]
  exact ⟨fun h i hi ↦ b.ind.eq_zero_of_affineCombination_mem_affineSpan hw h (Finset.mem_univ i) hi,
    fun h ↦ affineCombination_mem_affineSpan_image hw (fun i _ hi ↦ h i hi) b⟩

end Nontrivial

section Field

variable {ι k V P : Type*} [Fintype ι] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] (b : AffineBasis ι k P)

/-- The barycentric coordinates relative to an affine basis `b` of the image of a point `z` under
the homothety of ratio `t` about the centroid of `b`: the homothety moves each coordinate
`b.coord i z` towards the centroid's coordinate `1 / card ι` by the factor `t`. -/
theorem coord_homothety_centroid (t : k) (z : P) (i : ι) :
    b.coord i (AffineMap.homothety (Finset.univ.centroid k b) t z) =
      (1 - t) / Fintype.card ι + t * b.coord i z := by
  rw [AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap,
    b.coord_apply_centroid (Finset.mem_univ i), Finset.card_univ, AffineMap.lineMap_apply_ring']
  ring

end Field

end AffineBasis

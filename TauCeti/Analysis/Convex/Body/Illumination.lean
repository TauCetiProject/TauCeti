/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Module
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Illumination and covering by smaller homothets

A direction illuminates a point if the positive ray from that point enters the interior
of the set. Boltyanski's equivalence (`ConvexBody.isCoveredBySmallerHomothets_tfae`) turns
a covering problem into a choice of directions on the frontier. For a convex body with
nonempty interior, a positive number of smaller copies suffices exactly when at most that
many directions illuminate the body. One can even use a single ratio for all the copies.

The two uniformity steps have different origins. Compactness lets us shrink a cover by
translates of the interior a little. Convexity lets us shorten any illuminating step from a
point of the body, so compactness gives a common positive step for the entire body.

For a convex body with nonempty interior in a real normed space of dimension `d`, the
least cover size is attained and is at least `d + 1`. Equality holds if every frontier point
has a unique supporting hyperplane.
The link is `Set.mem_illuminatedRegion_iff_forall_support`. At a smooth point one only
needs to test the sign of a single supporting functional. The vertices of any simplex
containing zero in its interior therefore suffice as directions.

## References

* V. Boltyanski's equivalence, as stated in V. Boltyanski, H. Martini and P. S. Soltan,
  *Excursions into Combinatorial Geometry* (1997), Theorem 34.3.
* N. Aiger, S. Har-Peled and D. Zuzic, *Hadwiger's covering conjecture in three dimensions*,
  arXiv:2611.32334v2, Proposition 2.14, for the three-dimensional case.
* A. Glazyrin, *Covering by homothets and illuminating convex bodies*, arXiv:1905.10516v3,
  pp. 4–5, for the lower bound, the smooth case attributed to Levi, and the sign test
  at smooth points.
-/

public section

open Set Filter
open scoped Pointwise Topology

variable {E : Type*}

namespace Set

section Homothets

variable [AddCommGroup E] [Module ℝ E] {K : Set E} {m : ℕ}

/-- A cover of `K` by `m` homothetic images of itself with positive ratios less than one.
The centres need not belong to `K`. -/
def IsCoveredBySmallerHomothets (K : Set E) (m : ℕ) : Prop :=
  ∃ (c : Fin m → E) (t : Fin m → ℝ), (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧
    K ⊆ ⋃ i, AffineMap.homothety (c i) (t i) '' K

/-- The centres and ratios witnessing a cover by smaller homothets. -/
theorem isCoveredBySmallerHomothets_iff :
    K.IsCoveredBySmallerHomothets m ↔
      ∃ (c : Fin m → E) (t : Fin m → ℝ), (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧
        K ⊆ ⋃ i, AffineMap.homothety (c i) (t i) '' K := Iff.rfl

@[simp]
theorem isCoveredBySmallerHomothets_zero :
    K.IsCoveredBySmallerHomothets 0 ↔ K = ∅ := by
  simp [isCoveredBySmallerHomothets_iff]

@[simp]
theorem empty_isCoveredBySmallerHomothets (m : ℕ) :
    (∅ : Set E).IsCoveredBySmallerHomothets m :=
  ⟨0, fun _ ↦ 1 / 2, fun _ ↦ by norm_num, empty_subset _⟩

/-- Translates of a fixed positive dilate of ratio less than one are smaller homothets. -/
theorem IsCoveredBySmallerHomothets.of_subset_iUnion_vadd_smul {t : ℝ} (ht : t ∈ Ioo 0 1)
    {v : Fin m → E} (h : K ⊆ ⋃ i, v i +ᵥ t • K) : K.IsCoveredBySmallerHomothets m := by
  refine ⟨fun i ↦ (1 - t)⁻¹ • v i, fun _ ↦ t, fun _ ↦ ht, h.trans (iUnion_mono fun i ↦ ?_)⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_vadd_set.mp hx
  obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hy
  refine ⟨z, hz, ?_⟩
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  calc
    _ = (1 - t) • ((1 - t)⁻¹ • v i) + t • z := by module
    _ = _ := by rw [smul_inv_smul₀ (sub_pos.mpr ht.2).ne']

/-- The least number of smaller homothets covering `K`, with value zero if there is no
finite cover. -/
noncomputable def homothetyCoveringNumber (K : Set E) : ℕ :=
  sInf {m | K.IsCoveredBySmallerHomothets m}

/-- The covering number is the infimum of the admissible sizes. -/
theorem homothetyCoveringNumber_def (K : Set E) :
    K.homothetyCoveringNumber = sInf {m | K.IsCoveredBySmallerHomothets m} := (rfl)

/-- Any cover gives an upper bound for the covering number. -/
theorem IsCoveredBySmallerHomothets.homothetyCoveringNumber_le
    (h : K.IsCoveredBySmallerHomothets m) : K.homothetyCoveringNumber ≤ m := by
  rw [homothetyCoveringNumber_def]
  exact Nat.sInf_le h

@[simp]
theorem homothetyCoveringNumber_empty : (∅ : Set E).homothetyCoveringNumber = 0 :=
  Nat.eq_zero_of_le_zero
    (empty_isCoveredBySmallerHomothets 0).homothetyCoveringNumber_le

end Homothets

section Directions

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : Set E} {x u : E} {U : Finset E}

/-- The points whose positive ray in direction `u` meets the interior of `K`.
The starting point need not belong to `K`. -/
def illuminatedRegion (K : Set E) (u : E) : Set E :=
  {x | ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K}

/-- Membership is witnessed by one positive step into the interior. -/
theorem mem_illuminatedRegion_iff :
    x ∈ K.illuminatedRegion u ↔ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K := Iff.rfl

@[simp]
theorem illuminatedRegion_zero (K : Set E) : K.illuminatedRegion 0 = interior K := by
  ext x
  simp [mem_illuminatedRegion_iff, exists_gt]

@[simp]
theorem illuminatedRegion_empty (u : E) : (∅ : Set E).illuminatedRegion u = ∅ := by
  ext x
  simp [mem_illuminatedRegion_iff]

/-- A finite family illuminates `K` if it illuminates every frontier point of `K`. -/
def IsIlluminatedBy (K : Set E) (U : Finset E) : Prop :=
  frontier K ⊆ ⋃ u ∈ U, K.illuminatedRegion u

/-- The pointwise condition for illumination by a finite family. -/
theorem isIlluminatedBy_iff :
    K.IsIlluminatedBy U ↔ ∀ x ∈ frontier K, ∃ u ∈ U, x ∈ K.illuminatedRegion u := by
  simp only [IsIlluminatedBy, subset_def, mem_iUnion, exists_prop]

@[simp]
theorem isIlluminatedBy_empty : K.IsIlluminatedBy ∅ ↔ frontier K = ∅ := by
  simp [IsIlluminatedBy]

@[simp]
theorem empty_isIlluminatedBy (U : Finset E) : (∅ : Set E).IsIlluminatedBy U := by
  simp [IsIlluminatedBy]

/-- Any two nonzero supporting functionals at `x` are positive multiples of one another.
The condition holds vacuously when there are no such functionals. -/
def HasUniqueSupportAt (K : Set E) (x : E) : Prop :=
  ∀ f g : StrongDual ℝ E, f ≠ 0 → g ≠ 0 → (∀ y ∈ K, f y ≤ f x) → (∀ y ∈ K, g y ≤ g x) →
    ∃ c : ℝ, 0 < c ∧ g = c • f

/-- Uniqueness of support in terms of inequalities on the set. -/
theorem hasUniqueSupportAt_iff :
    K.HasUniqueSupportAt x ↔
      ∀ f g : StrongDual ℝ E, f ≠ 0 → g ≠ 0 → (∀ y ∈ K, f y ≤ f x) → (∀ y ∈ K, g y ≤ g x) →
        ∃ c : ℝ, 0 < c ∧ g = c • f := Iff.rfl

/-- An interior point is illuminated in every direction, including the zero direction. -/
theorem interior_subset_illuminatedRegion [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E]
    (K : Set E) (u : E) :
    interior K ⊆ K.illuminatedRegion u := fun _ hx ↦
  TauCeti.exists_pos_add_smul_mem_of_mem_interior (R := ℝ)
    (by rwa [interior_interior]) u

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Replace each smaller homothet in a cover by a translate of the interior containing it. -/
theorem IsCoveredBySmallerHomothets.exists_subset_iUnion_vadd_interior {m : ℕ}
    (h : K.IsCoveredBySmallerHomothets m) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    ∃ w : Fin m → E, K ⊆ ⋃ i, w i +ᵥ interior K := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨c, t, ht, hcov⟩ := h
  refine ⟨fun i ↦ (1 - t i) • (c i - p), hcov.trans (iUnion_mono fun i ↦ ?_)⟩
  rintro _ ⟨z, hz, rfl⟩
  refine mem_vadd_set.mpr ⟨_, hc.combo_self_interior_mem_interior hz hp (ht i).1.le
    (sub_pos.mpr (ht i).2) (add_sub_cancel _ _), ?_⟩
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, vadd_eq_add]
  module

/-- Any nonzero functional bounded above on `K` by its value at an illuminated point
is strictly negative on the illuminating direction. -/
theorem apply_neg_of_mem_illuminatedRegion (hx : x ∈ K.illuminatedRegion u)
    {f : StrongDual ℝ E} (hf : f ≠ 0) (h : ∀ y ∈ K, f y ≤ f x) : f u < 0 := by
  obtain ⟨s, hs, hxs⟩ := mem_illuminatedRegion_iff.mp hx
  have hsub : K ⊆ {y | -f x ≤ (-f) y} := fun y hy ↦ neg_le_neg (h y hy)
  have hlt := interior_mono hsub hxs
  rw [(-f).interior_setOfPred_le (neg_ne_zero.mpr hf), mem_ofPred_eq] at hlt
  apply neg_of_mul_neg_right _ hs.le
  simpa [map_add, map_smul] using hlt

/-- **Illumination criterion.** For a convex set with nonempty interior, a direction
illuminates `x` exactly when every nonzero functional bounded above on `K` by its value at
`x` is strictly negative in that direction. This also applies outside `K`. -/
theorem mem_illuminatedRegion_iff_forall_support (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (x u : E) :
    x ∈ K.illuminatedRegion u ↔
      ∀ f : StrongDual ℝ E, f ≠ 0 → (∀ y ∈ K, f y ≤ f x) → f u < 0 := by
  refine ⟨fun hx _ ↦ apply_neg_of_mem_illuminatedRegion hx, fun h ↦ ?_⟩
  by_contra hn
  -- The closed ray also misses the interior, since interior points are illuminated.
  let R := x +ᵥ (LinearMap.toSpanSingleton ℝ E u '' Ici (0 : ℝ))
  have hR : Convex ℝ R := ((convex_Ici _).linear_image _).vadd x
  have hray (t : ℝ) (ht : 0 ≤ t) : x + t • u ∈ R :=
    vadd_mem_vadd_set (mem_image_of_mem _ ht)
  have hx : x ∈ R := by simpa using hray 0 le_rfl
  have hd : Disjoint (interior K) R := by
    apply disjoint_right.mpr
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hmem
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht'
    · exact hn (interior_subset_illuminatedRegion _ _ (by simpa using hmem))
    · exact hn ⟨t, ht', hmem⟩
  obtain ⟨f, c, hf, hK, hR'⟩ :=
    geometric_hahn_banach_of_nonempty_interior hc hR hd hi ⟨x, hx⟩
  have hneg := h f hf fun y hy ↦ (hK y hy).trans (hR' x hx)
  obtain ⟨t, ht⟩ := exists_gt (max 0 ((c - f x) / f u))
  obtain ⟨ht₀, hlt⟩ := max_lt_iff.mp ht
  have hle := hR' _ (hray t ht₀.le)
  rw [map_add, map_smul, smul_eq_mul] at hle
  exact ((div_lt_iff_of_neg hneg).mp hlt).not_ge (sub_le_iff_le_add'.mpr hle)

/-- Every nonzero continuous linear functional is negative on at least one direction
illuminating a nonempty compact set, as seen at a maximizer. -/
theorem IsIlluminatedBy.exists_mem_apply_neg (h : K.IsIlluminatedBy U)
    (hK : IsCompact K) (hne : K.Nonempty) {f : StrongDual ℝ E} (hf : f ≠ 0) :
    ∃ u ∈ U, f u < 0 := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne f.continuous.continuousOn
  have hle : ∀ y ∈ K, f y ≤ f x := fun _ hy ↦ hmax hy
  have hfront : x ∈ frontier K := by
    refine ⟨subset_closure hx, fun hi ↦ ?_⟩
    have hzero := apply_neg_of_mem_illuminatedRegion
      (interior_subset_illuminatedRegion K 0 hi) hf hle
    simp at hzero
  obtain ⟨u, hu, hxu⟩ := isIlluminatedBy_iff.mp h x hfront
  exact ⟨u, hu, apply_neg_of_mem_illuminatedRegion hxu hf hle⟩

/-- At a point with unique support, testing one supporting functional suffices. -/
theorem HasUniqueSupportAt.mem_illuminatedRegion_iff (hs : K.HasUniqueSupportAt x)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) {f : StrongDual ℝ E} (hf : f ≠ 0)
    (hfx : ∀ y ∈ K, f y ≤ f x) : x ∈ K.illuminatedRegion u ↔ f u < 0 := by
  refine ⟨fun hx ↦ apply_neg_of_mem_illuminatedRegion hx hf hfx, fun hu ↦ ?_⟩
  refine (mem_illuminatedRegion_iff_forall_support hc hi x u).mpr fun g hg hgx ↦ ?_
  obtain ⟨c, hc, rfl⟩ := hs f g hf hg hfx hgx
  simpa using mul_neg_of_pos_of_neg hc hu

end Directions

end Set

/-- If translates of the interior of `K` cover a compact set, then the same translations
of a common contraction of `K` still cover it. No convexity is required. -/
theorem IsCompact.exists_subset_iUnion_vadd_smul_of_subset_iUnion_vadd_interior
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {S K : Set E} (hS : IsCompact S) {ι : Type*} {w : ι → E}
    (h : S ⊆ ⋃ i, w i +ᵥ interior K) :
    ∃ t ∈ Ioo (0 : ℝ) 1, S ⊆ ⋃ i, w i +ᵥ t • K := by
  have hev : ∀ᶠ r : ℝ in 𝓝 1, ∀ x ∈ S, ∃ i, r • (x - w i) ∈ interior K := by
    apply hS.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h hx)
    obtain ⟨y, hy, rfl⟩ := mem_vadd_set.mp hi
    have hc : Continuous (fun z : ℝ × E ↦ z.1 • (z.2 - w i)) := by fun_prop
    have hmem := ((isOpen_interior (s := K)).preimage hc).mem_nhds
      (x := ((1 : ℝ), w i +ᵥ y)) (by simpa [vadd_eq_add] using hy)
    filter_upwards [hmem] with z hz using ⟨i, hz⟩
  have hgt : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hcov⟩ := (hgt.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hr₀ := zero_lt_one.trans hr
  refine ⟨r⁻¹, ⟨inv_pos.mpr hr₀, inv_lt_one_of_one_lt₀ hr⟩, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov x hx
  refine mem_iUnion.mpr ⟨i, mem_vadd_set.mpr ⟨_, smul_mem_smul_set (interior_subset hi), ?_⟩⟩
  rw [vadd_eq_add, inv_smul_smul₀ hr₀.ne', add_sub_cancel]

namespace ConvexBody

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (K : ConvexBody E)

/-- If each point of the body is illuminated, one positive step size works simultaneously
at every point, with the choice of direction allowed to depend on the point. -/
theorem exists_pos_forall_exists_add_smul_mem_interior {ι : Type*} {u : ι → E}
    (h : ∀ x ∈ K, ∃ i, x ∈ (K : Set E).illuminatedRegion (u i)) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ K, ∃ i, x + s • u i ∈ interior (K : Set E) := by
  have := isCompact_iff_compactSpace.mp K.isCompact
  let V (s : Ioi (0 : ℝ)) : Set ↥(K : Set E) :=
    ⋃ i, {x | (x : E) + s.val • u i ∈ interior (K : Set E)}
  have hV : ∀ s, IsOpen (V s) := fun s ↦ isOpen_iUnion fun i ↦
    isOpen_interior.preimage (continuous_subtypeVal.add continuous_const)
  have hcov : univ ⊆ ⋃ s, V s := by
    rintro ⟨x, hx⟩ -
    obtain ⟨i, t, ht, hxt⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_iUnion.mpr ⟨i, hxt⟩⟩
  have hanti : Antitone V := by
    intro s t hst x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hx' := K.convex.add_smul_mem_interior x.property (mem_ofPred.mp hi)
      (t := s.val / t.val) ⟨div_pos s.property t.property, (div_le_one t.property).mpr hst⟩
    rwa [smul_smul, div_mul_cancel₀ _ (ne_of_gt t.property)] at hx'
  obtain ⟨s, hs⟩ := isCompact_univ.elim_directed_cover V hV hcov hanti.directed_le
  exact ⟨s, s.property, fun x hx ↦ mem_iUnion.mp (hs (mem_univ ⟨x, hx⟩))⟩

/-- **Boltyanski's equivalence.** For a convex body with nonempty interior and `m > 0`,
covering by `m` smaller homothets, by `m` translates of a common contraction, by `m` translates
of the interior, and illumination by at most `m` directions are equivalent. -/
theorem isCoveredBySmallerHomothets_tfae (hi : (interior (K : Set E)).Nonempty)
    {m : ℕ} (hm : 0 < m) :
    List.TFAE [IsCoveredBySmallerHomothets (K : Set E) m,
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v : Fin m → E, (K : Set E) ⊆ ⋃ i, v i +ᵥ t • (K : Set E),
      ∃ w : Fin m → E, (K : Set E) ⊆ ⋃ i, w i +ᵥ interior (K : Set E),
      ∃ U : Finset E, U.card ≤ m ∧ IsIlluminatedBy (K : Set E) U] := by
  classical
  tfae_have 1 → 3 := fun h ↦ h.exists_subset_iUnion_vadd_interior K.convex hi
  tfae_have 3 → 2 := by
    rintro ⟨w, hw⟩
    obtain ⟨t, ht, h⟩ :=
      K.isCompact.exists_subset_iUnion_vadd_smul_of_subset_iUnion_vadd_interior hw
    exact ⟨t, ht, w, h⟩
  tfae_have 2 → 1 := fun ⟨_, ht, _, hv⟩ ↦ .of_subset_iUnion_vadd_smul ht hv
  tfae_have 3 → 4 := by
    rintro ⟨w, hw⟩
    refine ⟨Finset.univ.image (fun i ↦ -w i), Finset.card_image_le.trans (by simp),
      isIlluminatedBy_iff.mpr fun x hx ↦ ?_⟩
    have ho : IsOpen (⋃ i, w i +ᵥ interior (K : Set E)) :=
      isOpen_iUnion fun i ↦ isOpenMap_add_left (w i) _ isOpen_interior
    obtain ⟨i, hi⟩ := mem_iUnion.mp (K.isCompact.closure_subset_of_isOpen ho hw hx.1)
    refine ⟨-w i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, 1, one_pos, ?_⟩
    simpa [one_smul, add_comm, vadd_eq_add] using mem_vadd_set_iff_neg_vadd_mem.mp hi
  tfae_have 4 → 3 := by
    rintro ⟨U, hU, h⟩
    -- Extend by zero to a list of length m, even if U is empty.
    obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr
      (show Fintype.card U ≤ Fintype.card (Fin m) by simpa using hU)
    let u : Fin m → E := Function.extend e Subtype.val 0
    have hu : ∀ x ∈ K, ∃ i, x ∈ (K : Set E).illuminatedRegion (u i) := by
      intro x hx
      by_cases hx' : x ∈ interior (K : Set E)
      · exact ⟨⟨0, hm⟩, interior_subset_illuminatedRegion _ _ hx'⟩
      obtain ⟨v, hv, hxv⟩ := isIlluminatedBy_iff.mp h x ⟨subset_closure hx, hx'⟩
      exact ⟨e ⟨v, hv⟩, by simpa [u, e.injective.extend_apply] using hxv⟩
    obtain ⟨s, _, hs⟩ := K.exists_pos_forall_exists_add_smul_mem_interior hu
    refine ⟨fun i ↦ -(s • u i), fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := hs x hx
    exact mem_iUnion.mpr ⟨i, mem_vadd_set_iff_neg_vadd_mem.mpr (by
      simpa [vadd_eq_add, add_comm] using hi)⟩
  tfae_finish

/-- The least size of a cover by smaller homothets is attained for every convex body
with nonempty interior. -/
theorem isCoveredBySmallerHomothets_homothetyCoveringNumber
    (hi : (interior (K : Set E)).Nonempty) :
    IsCoveredBySmallerHomothets (K : Set E) (homothetyCoveringNumber (K : Set E)) := by
  obtain ⟨U, hU⟩ := compact_covered_by_add_left_translates K.isCompact.closure
    (V := interior (K : Set E)) (by rwa [interior_interior])
  have h : IsIlluminatedBy (K : Set E) U := by
    refine isIlluminatedBy_iff.mpr fun x hx ↦ ?_
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hU hx.1)
    exact ⟨u, hu, 1, one_pos, by simpa [add_comm] using hxu⟩
  rw [homothetyCoveringNumber_def]
  refine Nat.sInf_mem (s := {m | IsCoveredBySmallerHomothets (K : Set E) m}) ?_
  have he := (K.isCoveredBySmallerHomothets_tfae hi (Nat.succ_pos U.card)).out 1 4
  exact ⟨U.card + 1, he.mpr ⟨U, Nat.le_succ _, h⟩⟩

/-- For a smooth body with nonempty interior, a family illuminates the body exactly
when every nonzero continuous linear functional is negative on some member. -/
theorem isIlluminatedBy_iff_forall_exists_apply_neg (hi : (interior (K : Set E)).Nonempty)
    (hs : ∀ x ∈ frontier (K : Set E), HasUniqueSupportAt (K : Set E) x) {U : Finset E} :
    IsIlluminatedBy (K : Set E) U ↔ ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ u ∈ U, f u < 0 := by
  refine ⟨fun h _ ↦ h.exists_mem_apply_neg K.isCompact K.nonempty,
    fun h ↦ isIlluminatedBy_iff.mpr fun x hx ↦ ?_⟩
  obtain ⟨f, hf, hfx⟩ := geometric_hahn_banach_of_nonempty_interior_point K.convex hx.2 hi
  obtain ⟨u, hu, hneg⟩ := h f hf
  exact ⟨u, hu, ((hs x hx).mem_illuminatedRegion_iff K.convex hi hf hfx).mpr hneg⟩

end ConvexBody

open Module

section Bounds

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty family illuminating a nonempty compact set has at least `dim E + 1` members.
The empty family is exceptional in the zero space, where the frontier is empty. -/
theorem Set.IsIlluminatedBy.finrank_add_one_le_card {K : Set E} {U : Finset E}
    (h : K.IsIlluminatedBy U) (hK : IsCompact K) (hne : K.Nonempty) (hU : U.Nonempty) :
    finrank ℝ E + 1 ≤ U.card := by
  rcases (finrank ℝ E).eq_zero_or_pos with hd | hd
  · rw [hd]
    exact Finset.card_pos.mpr hU
  have := Module.finite_of_finrank_pos hd
  -- Differences of illuminating directions span the space. Otherwise a nonzero
  -- functional is constant on U, although it must take both signs there.
  let u : U → E := Subtype.val
  have hspan : vectorSpan ℝ (range u) = ⊤ := by
    by_contra hlt
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hlt)
    have hf' : f.toContinuousLinearMap ≠ 0 := by simpa using hf
    obtain ⟨v, hv, hv'⟩ := h.exists_mem_apply_neg hK hne hf'
    obtain ⟨w, hw, hw'⟩ := h.exists_mem_apply_neg hK hne (neg_ne_zero.mpr hf')
    have he := LinearMap.mem_ker.mp (hker (vsub_mem_vectorSpan ℝ
      (mem_range_self (f := u) ⟨v, hv⟩) (mem_range_self (f := u) ⟨w, hw⟩)))
    rw [vsub_eq_sub, map_sub, sub_eq_zero] at he
    have hv₀ : f v < 0 := by simpa using hv'
    have hw₀ : 0 < f w := by simpa using hw'
    exact (hv₀.trans hw₀).ne he
  have : Nonempty U := hU.to_subtype
  have hcard := finrank_vectorSpan_range_add_one_le ℝ u
  rw [hspan, finrank_top] at hcard
  simpa using hcard

namespace ConvexBody

variable (K : ConvexBody E)

/-- Every convex body with nonempty interior requires at least `dim E + 1` smaller
homothets to cover it. -/
theorem finrank_add_one_le_homothetyCoveringNumber (hi : (interior (K : Set E)).Nonempty) :
    finrank ℝ E + 1 ≤ homothetyCoveringNumber (K : Set E) := by
  have h := K.isCoveredBySmallerHomothets_homothetyCoveringNumber hi
  have hm : 0 < homothetyCoveringNumber (K : Set E) := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, isCoveredBySmallerHomothets_zero] at h
    exact K.nonempty.ne_empty h
  obtain ⟨U, hU, hdir⟩ := ((K.isCoveredBySmallerHomothets_tfae hi hm).out 1 4).mp h
  cases subsingleton_or_nontrivial E with
  | inl hsub => rwa [Module.finrank_zero_of_subsingleton]
  | inr hnt =>
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨K.nonempty, K.isCompact.ne_univ⟩
    obtain ⟨u, hu, -⟩ := isIlluminatedBy_iff.mp hdir x hx
    exact (hdir.finrank_add_one_le_card K.isCompact K.nonempty ⟨u, hu⟩).trans hU

/-- **Levi's bound for smooth bodies.** When the supporting hyperplane at every
frontier point is unique, the covering number is exactly one more than the dimension. -/
theorem homothetyCoveringNumber_eq_of_hasUniqueSupportAt
    (hi : (interior (K : Set E)).Nonempty)
    (hs : ∀ x ∈ frontier (K : Set E), HasUniqueSupportAt (K : Set E) x) :
    homothetyCoveringNumber (K : Set E) = finrank ℝ E + 1 := by
  classical
  refine le_antisymm ?_ (K.finrank_add_one_le_homothetyCoveringNumber hi)
  obtain ⟨p, hp⟩ := hi
  have := K.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (mem_interior_iff_mem_nhds.mp hp)
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  obtain ⟨b, hb, -⟩ := exists_mem_interior_convexHull_affineBasis
    (x := (0 : E)) (s := univ) univ_mem
  let U := Finset.univ.image b
  have hU : IsIlluminatedBy (K : Set E) U := by
    refine (K.isIlluminatedBy_iff_forall_exists_apply_neg ⟨p, hp⟩ hs).mpr fun f hf ↦ ?_
    by_contra! hn
    -- A closed half-space through zero cannot contain the whole simplex.
    have hsub : convexHull ℝ (range b) ⊆ {y | 0 ≤ f y} := by
      refine convexHull_min ?_ (convex_halfSpace_ge f.toLinearMap.isLinear 0)
      rintro _ ⟨i, rfl⟩
      exact hn _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hzero := interior_mono hsub hb
    simp [f.interior_setOfPred_le hf] at hzero
  have he := (K.isCoveredBySmallerHomothets_tfae ⟨p, hp⟩ (Nat.succ_pos (finrank ℝ E))).out 1 4
  exact (he.mpr ⟨U, Finset.card_image_le.trans (by simp), hU⟩).homothetyCoveringNumber_le

end ConvexBody

end Bounds

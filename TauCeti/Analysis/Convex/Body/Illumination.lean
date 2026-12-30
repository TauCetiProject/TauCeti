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
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Module
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Convex.NormalCone.Basic
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.LinearAlgebra.AffineSpace.Span
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Algebra.Module.TranslateCover
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.Order.LocalExtr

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

For a convex body with nonempty interior in a Hausdorff real topological vector space
of dimension `d`, the least cover size is attained and is at least `d + 1`. Equality holds
if every frontier point has a unique supporting hyperplane.
The link is `Convex.mem_illuminatedRegion_iff_forall_support`. At a smooth point one only
needs to test the sign of a single supporting functional. The negatives of the basis vectors
together with the sum of the basis vectors suffice as directions.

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
open scoped Pointwise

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
theorem isCoveredBySmallerHomothets_empty (m : ℕ) :
    (∅ : Set E).IsCoveredBySmallerHomothets m :=
  ⟨0, fun _ ↦ 1 / 2, fun _ ↦ by norm_num, empty_subset _⟩

/-- A cover by smaller homothets can be padded to any larger size. -/
theorem IsCoveredBySmallerHomothets.mono {n : ℕ} (h : K.IsCoveredBySmallerHomothets m)
    (hmn : m ≤ n) : K.IsCoveredBySmallerHomothets n := by
  obtain ⟨c, t, ht, hcov⟩ := h
  let r : Fin n → Ioo (0 : ℝ) 1 := Function.extend (Fin.castLE hmn)
    (fun i ↦ ⟨t i, ht i⟩) (fun _ ↦ ⟨1 / 2, by norm_num⟩)
  refine ⟨Function.extend (Fin.castLE hmn) c 0, fun i ↦ r i, fun i ↦ (r i).property,
    hcov.trans (iUnion_mono' fun i ↦ ⟨Fin.castLE hmn i, ?_⟩)⟩
  simp [r, (Fin.castLE_injective hmn).extend_apply]

/-- A cover by `m` translates of a common contraction of `K` gives a cover by `m`
smaller homothets. -/
theorem IsCoveredBySmallerHomothets.of_subset_iUnion_vadd_smul {t : ℝ} (ht : t ∈ Ioo 0 1)
    {v : Fin m → E} (h : K ⊆ ⋃ i, v i +ᵥ t • K) : K.IsCoveredBySmallerHomothets m := by
  refine ⟨fun i ↦ (1 - t)⁻¹ • v i, fun _ ↦ t, fun _ ↦ ht, h.trans (iUnion_mono fun i ↦ ?_)⟩
  rw [← image_vadd, ← image_smul, image_image]
  refine (Set.image_congr fun z _ ↦ ?_).subset
  rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module,
    smul_inv_smul₀ (sub_pos.mpr ht.2).ne', vadd_eq_add]

/-- The least number of smaller homothets covering `K`, with value zero if there is no
finite cover. -/
noncomputable def homothetyCoveringNumber (K : Set E) : ℕ :=
  sInf {m | K.IsCoveredBySmallerHomothets m}

/-- The covering number is the infimum of the admissible sizes. -/
theorem homothetyCoveringNumber_def (K : Set E) :
    K.homothetyCoveringNumber = sInf {m | K.IsCoveredBySmallerHomothets m} := (rfl)

/-- If a finite cover exists, the covering number is the least admissible size. -/
theorem IsCoveredBySmallerHomothets.isLeast_homothetyCoveringNumber
    (h : K.IsCoveredBySmallerHomothets m) :
    IsLeast {n | K.IsCoveredBySmallerHomothets n} K.homothetyCoveringNumber := by
  rw [homothetyCoveringNumber_def]
  exact isLeast_csInf ⟨m, h⟩

/-- Any cover gives an upper bound for the covering number. -/
theorem IsCoveredBySmallerHomothets.homothetyCoveringNumber_le
    (h : K.IsCoveredBySmallerHomothets m) : K.homothetyCoveringNumber ≤ m :=
  h.isLeast_homothetyCoveringNumber.2 h

@[simp]
theorem homothetyCoveringNumber_empty : (∅ : Set E).homothetyCoveringNumber = 0 :=
  Nat.eq_zero_of_le_zero
    (isCoveredBySmallerHomothets_empty 0).homothetyCoveringNumber_le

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
  SetRel.IsCover {p : E × E | p.1 ∈ K.illuminatedRegion p.2} (frontier K) ↑U

/-- The pointwise condition for illumination by a finite family. -/
theorem isIlluminatedBy_iff :
    K.IsIlluminatedBy U ↔ ∀ x ∈ frontier K, ∃ u ∈ U, x ∈ K.illuminatedRegion u := by
  simp [IsIlluminatedBy, SetRel.isCover_iff_subset_iUnion_ball, subset_def]

/-- Enlarging an illuminating family preserves illumination. -/
theorem IsIlluminatedBy.mono {V : Finset E} (h : K.IsIlluminatedBy U) (hUV : U ⊆ V) :
    K.IsIlluminatedBy V :=
  SetRel.IsCover.mono (Finset.coe_subset.mpr hUV) h

@[simp]
theorem isIlluminatedBy_empty_right : K.IsIlluminatedBy ∅ ↔ frontier K = ∅ := by
  rw [IsIlluminatedBy, Finset.coe_empty, SetRel.isCover_empty_right]

@[simp]
theorem isIlluminatedBy_empty_left (U : Finset E) : (∅ : Set E).IsIlluminatedBy U := by
  rw [IsIlluminatedBy, frontier_empty]
  exact SetRel.IsCover.empty

/-- Any two nonzero supporting functionals at `x` are positive multiples of one another.
The condition holds vacuously when there are no such functionals. -/
def HasUniqueSupportAt (K : Set E) (x : E) : Prop :=
  ∀ f g : StrongDual ℝ E, f ≠ 0 → g ≠ 0 →
    f ∈ TauCeti.normalCone K x → g ∈ TauCeti.normalCone K x → SameRay ℝ g f

/-- Uniqueness of support in terms of inequalities on the set. -/
theorem hasUniqueSupportAt_iff :
    K.HasUniqueSupportAt x ↔
      ∀ f g : StrongDual ℝ E, f ≠ 0 → g ≠ 0 → (∀ y ∈ K, f y ≤ f x) → (∀ y ∈ K, g y ≤ g x) →
        ∃ c : ℝ, 0 < c ∧ g = c • f := by
  simp only [HasUniqueSupportAt, TauCeti.mem_normalCone_iff, map_sub, sub_nonpos]
  refine forall₄_congr fun f g hf hg ↦ ?_
  rw [exists_pos_right_iff_sameRay hg hf]

/-- An interior point is illuminated in every direction, including the zero direction. -/
theorem interior_subset_illuminatedRegion [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E]
    (K : Set E) (u : E) :
    interior K ⊆ K.illuminatedRegion u := fun _ hx ↦
  TauCeti.exists_pos_add_smul_mem_of_mem_interior (R := ℝ)
    (by rwa [interior_interior]) u

variable [IsTopologicalAddGroup E]

/-- For a convex set with nonempty interior, a cover by `m` smaller homothets gives a cover
by `m` translates of the interior. -/
theorem IsCoveredBySmallerHomothets.exists_subset_iUnion_vadd_interior
    [ContinuousConstSMul ℝ E] {m : ℕ}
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

variable [ContinuousSMul ℝ E]

omit [IsTopologicalAddGroup E] in
/-- Any nonzero functional bounded above on `K` by its value at an illuminated point
is strictly negative on the illuminating direction. -/
theorem apply_neg_of_mem_illuminatedRegion [ContinuousAdd E] (hx : x ∈ K.illuminatedRegion u)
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
theorem _root_.Convex.mem_illuminatedRegion_iff_forall_support (hc : Convex ℝ K)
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
  obtain ⟨t, ht₀, hlt⟩ := exists_pos_lt_mul (neg_pos.mpr hneg) (-(c - f x))
  rw [mul_neg, neg_lt_neg_iff] at hlt
  have hle := hR' _ (hray t ht₀.le)
  rw [map_add, map_smul, smul_eq_mul] at hle
  exact hlt.not_ge (sub_le_iff_le_add'.mpr hle)

omit [IsTopologicalAddGroup E] in
/-- Every nonzero continuous linear functional is negative on some member of any family
illuminating a nonempty compact set. -/
theorem IsIlluminatedBy.exists_mem_apply_neg [ContinuousAdd E] (h : K.IsIlluminatedBy U)
    (hK : IsCompact K) (hne : K.Nonempty) {f : StrongDual ℝ E} (hf : f ≠ 0) :
    ∃ u ∈ U, f u < 0 := by
  obtain ⟨x, hfront, hmax⟩ :=
    hK.exists_mem_frontier_isMaxOn_of_forall_mem_interior_not_isLocalMax hne
      f.continuous.continuousOn fun {x} _ ↦
        (TauCeti.closure_setOfPred_lt_eq_iff.mp (f.closure_setOfPred_lt hf (f x))).2 x rfl
  obtain ⟨u, hu, hxu⟩ := isIlluminatedBy_iff.mp h x hfront
  exact ⟨u, hu, apply_neg_of_mem_illuminatedRegion hxu hf fun _ hy ↦ hmax hy⟩

/-- At a point with unique support, testing one supporting functional suffices. -/
theorem HasUniqueSupportAt.mem_illuminatedRegion_iff (hs : K.HasUniqueSupportAt x)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) {f : StrongDual ℝ E} (hf : f ≠ 0)
    (hfx : ∀ y ∈ K, f y ≤ f x) : x ∈ K.illuminatedRegion u ↔ f u < 0 := by
  refine ⟨fun hx ↦ apply_neg_of_mem_illuminatedRegion hx hf hfx, fun hu ↦ ?_⟩
  refine (hc.mem_illuminatedRegion_iff_forall_support hi x u).mpr fun g hg hgx ↦ ?_
  obtain ⟨c, hc, rfl⟩ := hasUniqueSupportAt_iff.mp hs f g hf hg hfx hgx
  simpa using mul_neg_of_pos_of_neg hc hu

end Directions

end Set

namespace IsCompact

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {K : Set E}

/-- Every compact set with nonempty interior admits a cover by smaller homothets
of the least possible size. -/
theorem isCoveredBySmallerHomothets_homothetyCoveringNumber (hK : IsCompact K)
    (hi : (interior K).Nonempty) : K.IsCoveredBySmallerHomothets K.homothetyCoveringNumber := by
  -- The half-size copy has nonempty interior because doubling is continuous.
  have hd : Continuous (fun x : E ↦ (2 : ℝ) • x) := by
    simp_rw [two_smul]
    fun_prop
  have hsub := preimage_interior_subset_interior_preimage (t := K) hd
  simp only [preimage_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at hsub
  obtain ⟨U, hU⟩ := compact_covered_by_add_left_translates hK (hi.smul_set.mono hsub)
  have hcov : K ⊆ ⋃ i, -(U.equivFin.symm i : E) +ᵥ (2 : ℝ)⁻¹ • K := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hU hx)
    refine mem_iUnion.mpr ⟨U.equivFin ⟨u, hu⟩, mem_vadd_set_iff_neg_vadd_mem.mpr ?_⟩
    simpa [vadd_eq_add] using hxu
  exact (IsCoveredBySmallerHomothets.of_subset_iUnion_vadd_smul
    (by norm_num) hcov).isLeast_homothetyCoveringNumber.1

/-- A compact set with nonempty interior admits a cover of size `m` exactly when
its covering number is at most `m`. -/
theorem homothetyCoveringNumber_le_iff (hK : IsCompact K) (hi : (interior K).Nonempty) {m : ℕ} :
    K.homothetyCoveringNumber ≤ m ↔ K.IsCoveredBySmallerHomothets m :=
  ⟨(hK.isCoveredBySmallerHomothets_homothetyCoveringNumber hi).mono,
    fun h ↦ h.homothetyCoveringNumber_le⟩

end IsCompact

namespace ConvexBody

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] (K : ConvexBody E)

/-- The least size of a cover by smaller homothets is attained for every convex body
with nonempty interior. -/
theorem isCoveredBySmallerHomothets_homothetyCoveringNumber
    (hi : (interior (K : Set E)).Nonempty) :
    IsCoveredBySmallerHomothets (K : Set E) (homothetyCoveringNumber (K : Set E)) :=
  K.isCompact.isCoveredBySmallerHomothets_homothetyCoveringNumber hi

/-- If each point of the body is illuminated, one positive step size works simultaneously
at every point, with the choice of direction allowed to depend on the point. -/
theorem exists_pos_forall_exists_add_smul_mem_interior [ContinuousConstSMul ℝ E]
    {ι : Type*} {u : ι → E}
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

variable [ContinuousSMul ℝ E]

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
      K.isCompact.exists_subset_iUnion_vadd_smul_of_subset_iUnion_vadd_interior (𝕜 := ℝ) hw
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

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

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
    rw [← direction_affineSpan] at hker
    have he := f.apply_eq_of_direction_le_ker hker
      (mem_range_self (f := u) ⟨v, hv⟩) (mem_range_self (f := u) ⟨w, hw⟩)
    have hv₀ : f v < 0 := by simpa using hv'
    have hw₀ : 0 < f w := by simpa using hw'
    exact (hv₀.trans hw₀).ne he
  have : Nonempty U := hU.to_subtype
  have hcard := finrank_vectorSpan_range_add_one_le ℝ u
  rw [hspan, finrank_top] at hcard
  simpa using hcard

/-- Every convex body with nonempty interior requires at least `dim E + 1` smaller
homothets to cover it. -/
theorem ConvexBody.finrank_add_one_le_homothetyCoveringNumber (K : ConvexBody E)
    (hi : (interior (K : Set E)).Nonempty) :
    finrank ℝ E + 1 ≤ homothetyCoveringNumber (K : Set E) := by
  have h := K.isCoveredBySmallerHomothets_homothetyCoveringNumber hi
  have hm : 0 < homothetyCoveringNumber (K : Set E) := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, isCoveredBySmallerHomothets_zero] at h
    exact K.nonempty.ne_empty h
  obtain ⟨U, hU, hdir⟩ := ((K.isCoveredBySmallerHomothets_tfae hi hm).out 1 4).mp h
  rcases U.eq_empty_or_nonempty with rfl | hne
  · have hzero : IsIlluminatedBy (K : Set E) {0} := hdir.mono (Finset.empty_subset _)
    exact (hzero.finrank_add_one_le_card K.isCompact K.nonempty
      (Finset.singleton_nonempty _)).trans (by simpa using Nat.succ_le_of_lt hm)
  exact (hdir.finrank_add_one_le_card K.isCompact K.nonempty hne).trans hU

/-- **Levi's bound for smooth bodies.** When the supporting hyperplane at every
frontier point is unique, the covering number is exactly one more than the dimension. -/
theorem ConvexBody.homothetyCoveringNumber_eq_of_hasUniqueSupportAt (K : ConvexBody E)
    (hi : (interior (K : Set E)).Nonempty)
    (hs : ∀ x ∈ frontier (K : Set E), HasUniqueSupportAt (K : Set E) x) :
    homothetyCoveringNumber (K : Set E) = finrank ℝ E + 1 := by
  classical
  refine le_antisymm ?_ (K.finrank_add_one_le_homothetyCoveringNumber hi)
  apply (K.isCompact.homothetyCoveringNumber_le_iff hi).mpr
  apply ((K.isCoveredBySmallerHomothets_tfae hi (Nat.succ_pos (finrank ℝ E))).out 1 4).mpr
  obtain ⟨p, hp⟩ := hi
  have := K.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (mem_interior_iff_mem_nhds.mp hp)
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  let b := Module.finBasis ℝ E
  let U := insert (∑ i, b i) (Finset.univ.image fun i ↦ -b i)
  refine ⟨U, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    (Finset.card_image_le.trans (by simp))), ?_⟩
  refine (K.isIlluminatedBy_iff_forall_exists_apply_neg ⟨p, hp⟩ hs).mpr fun f hf ↦ ?_
  by_contra! hn
  -- Nonpositivity on the basis and nonnegativity on its sum force every value to vanish.
  have hle (i) (_ : i ∈ Finset.univ) : f (b i) ≤ 0 := by
    have hmem : -b i ∈ U := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simpa using hn _ hmem
  have hsum : 0 ≤ ∑ i, f (b i) := by
    rw [← map_sum]
    exact hn _ (Finset.mem_insert_self _ _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hle).mp ((Finset.sum_nonpos hle).antisymm hsum)
  exact hf (ContinuousLinearMap.coe_injective (b.ext fun i ↦ hzero i (Finset.mem_univ _)))

end Bounds

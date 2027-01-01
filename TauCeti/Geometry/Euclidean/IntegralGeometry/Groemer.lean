/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Body.HausdorffContinuous
public import TauCeti.Geometry.Euclidean.IntegralGeometry.ConvexRing
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Geometry.Euclidean.IntegralGeometry.Continuity

/-!
# Groemer's extension theorem

Let `φ` be a functional on the convex bodies (compact convex sets) of a real normed space, of finite
or infinite dimension, that is additive, that is, `φ (K ∪ M) + φ (K ∩ M) = φ K + φ M` whenever `K`,
`M` and `K ∪ M` are convex bodies, that is continuous on the nonempty convex bodies for the
Hausdorff metric, and that vanishes on `∅`. Then `φ` satisfies the inclusion–exclusion principle,
and hence extends uniquely to an additive functional on the convex ring, the finite unions of convex
bodies. The intrinsic volumes are examples.

The proof shows more: `φ` respects every linear relation between indicator functions of convex
bodies, that is, `∑ i, c i • 1_{K i} = 0` implies `∑ i, c i * φ (K i) = 0`. We adapt the argument of
Klain and Rota, inducting only on the number of bodies. If a half-space `H⁺` contains a body
`K a` in its interior, both the opposite half-space and the bounding hyperplane miss `K a`.
By induction the two sums over these traces agree, so hyperplane additivity lets us intersect
every `K i` with `H⁺` without changing the sum. As `K a` is an intersection of such half-spaces,
continuity allows one to intersect every `K i` with `K a`. Doing this for every `a` replaces
all bodies by their common intersection `Q`, and the sum becomes `(∑ i, c i) * φ Q`. If `Q` has
a point, the relation at that point says that `∑ i, c i = 0`.

## Main results

* `TauCeti.IsConvexValuation.sum_mul_eq_zero_of_sum_indicator_eq_zero`: a continuous valuation
  respects the linear relations between indicator functions of convex bodies.
* `TauCeti.IsConvexValuation.hasInclusionExclusion`: a continuous valuation satisfies the
  inclusion–exclusion principle.
* `TauCeti.groemer_extension`: Groemer's extension theorem.
* `TauCeti.hasInclusionExclusion_intrinsicVolume`: the intrinsic volumes satisfy the
  inclusion–exclusion principle.

## References

* H. Groemer, *On the extension of additive functionals on classes of convex sets*, Pacific J.
  Math. 75 (1978), 397–410.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 14.4.2,
  p. 620.
* D. A. Klain and G.-C. Rota, *Introduction to Geometric Probability*, Cambridge University Press,
  1997, for the method of proof.
-/

public section

open Filter Set
open scoped Topology Finset

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}

/-- The induction statement says that `φ` respects indicator relations indexed by `s`. -/
private def RelVanishes (φ : Set E → ℝ) (c : ι → ℝ) (s : Finset ι) : Prop :=
  ∀ K : ι → Set E, (∀ i ∈ s, IsCompact (K i) ∧ Convex ℝ (K i)) →
    (∀ x, ∑ i ∈ s, (K i).indicator (fun _ ↦ c i) x = 0) → ∑ i ∈ s, c i * φ (K i) = 0

/-- The half-spaces `{x | t ≤ f x}`, as pairs `(f, t)`, that contain the set `A` in their
interior. -/
private def interiorHalfSpaces (A : Set E) : Set (StrongDual ℝ E × ℝ) :=
  {p | ∀ x ∈ A, p.2 < p.1 x}

/-- The intersection of finitely many half-spaces that contain `A` in their interior. -/
private def halfSpaceInter {A : Set E} (F : Finset (interiorHalfSpaces A)) : Set E :=
  ⋂ p ∈ F, {x | p.val.2 ≤ p.val.1 x}

private theorem halfSpaceInter_insert [DecidableEq (StrongDual ℝ E × ℝ)] {A : Set E}
    (p : interiorHalfSpaces A) (F : Finset (interiorHalfSpaces A)) :
    halfSpaceInter (insert p F) = {x | p.val.2 ≤ p.val.1 x} ∩ halfSpaceInter F :=
  Finset.set_biInter_insert p F _

private theorem isClosed_halfSpaceInter {A : Set E} (F : Finset (interiorHalfSpaces A)) :
    IsClosed (halfSpaceInter F) :=
  isClosed_biInter fun p _ ↦ isClosed_le continuous_const p.val.1.continuous

private theorem convex_halfSpaceInter {A : Set E} (F : Finset (interiorHalfSpaces A)) :
    Convex ℝ (halfSpaceInter F) :=
  convex_iInter₂ fun p _ ↦ convex_halfSpace_ge p.val.1.isLinear _

private theorem subset_halfSpaceInter {A : Set E} (F : Finset (interiorHalfSpaces A)) :
    A ⊆ halfSpaceInter F :=
  subset_iInter₂ fun p _ x hx ↦ (p.property x hx).le

/-- For convex bodies `K` and `A`, the values of a continuous `φ` at the intersections of `K` with
finitely many half-spaces containing `A` in their interior converge to `φ (K ∩ A)`. -/
private theorem tendsto_apply_inter_halfSpaceInter (hcont : IsHausdorffContinuous φ) {K A : Set E}
    (hK : IsCompact K ∧ Convex ℝ K) (hA : IsCompact A ∧ Convex ℝ A) :
    Tendsto (fun F : Finset (interiorHalfSpaces A) ↦ φ (K ∩ halfSpaceInter F)) atTop
      (𝓝 (φ (K ∩ A))) := by
  have hInter : ⋂ F : Finset (interiorHalfSpaces A), K ∩ halfSpaceInter F = K ∩ A := by
    refine subset_antisymm (fun x hx ↦ ?_)
      (subset_iInter fun F ↦ inter_subset_inter_right _ (subset_halfSpaceInter F))
    rw [mem_iInter] at hx
    refine ⟨(hx ∅).1, by_contra fun hxA ↦ ?_⟩
    obtain ⟨f, u, hfx, hfA⟩ := geometric_hahn_banach_point_closed hA.2 hA.1.isClosed hxA
    have := mem_iInter₂.1 (hx {⟨(f, u), hfA⟩}).2 _ (Finset.mem_singleton_self _)
    exact this.not_gt hfx
  rw [← hInter]
  exact hcont.tendsto_iInter_of_antitone (fun F G hFG ↦ inter_subset_inter_right _
    (biInter_subset_biInter_left hFG)) (fun F ↦ hK.1.inter_right (isClosed_halfSpaceInter F))
      fun F ↦ hK.2.inter (convex_halfSpaceInter F)

/-- If one of the bodies in a relation is empty, the relation for the other bodies evaluates the
sum. -/
private theorem sum_eq_mul_apply_empty {c : ι → ℝ} {s : Finset ι}
    (hs : ∀ t ⊂ s, RelVanishes φ c t) {K : ι → Set E}
    (hK : ∀ i ∈ s, IsCompact (K i) ∧ Convex ℝ (K i))
    (hrel : ∀ x, ∑ i ∈ s, (K i).indicator (fun _ ↦ c i) x = 0) {a : ι} (ha : a ∈ s)
    (hae : K a = ∅) : ∑ i ∈ s, c i * φ (K i) = c a * φ ∅ := by
  classical
  have hsub := Finset.erase_subset a s
  rw [← Finset.add_sum_erase s _ ha, hae, add_eq_left]
  refine hs _ (Finset.erase_ssubset ha) K (fun i hi ↦ hK i (hsub hi)) fun z ↦ ?_
  simpa only [← Finset.add_sum_erase s _ ha, hae, indicator_empty, zero_add] using hrel z

/-- Intersecting all bodies with a half-space that contains one of them in its interior does not
change the sum. -/
private theorem sum_eq_sum_inter_halfSpace (hφ : IsConvexValuation φ)
    {c : ι → ℝ} {s : Finset ι}
    (hs : ∀ t ⊂ s, RelVanishes φ c t) {K : ι → Set E}
    (hK : ∀ i ∈ s, IsCompact (K i) ∧ Convex ℝ (K i))
    (hrel : ∀ x, ∑ i ∈ s, (K i).indicator (fun _ ↦ c i) x = 0) {a : ι} (ha : a ∈ s)
    {f : StrongDual ℝ E} {t : ℝ} (hf : ∀ x ∈ K a, t < f x) :
    ∑ i ∈ s, c i * φ (K i) = ∑ i ∈ s, c i * φ (K i ∩ {x | t ≤ f x}) := by
  have hL := sum_eq_mul_apply_empty hs (K := fun i ↦ K i ∩ {x | f x ≤ t}) (fun i hi ↦
    ⟨(hK i hi).1.inter_right (isClosed_le f.continuous continuous_const),
      (hK i hi).2.inter (convex_halfSpace_le f.isLinear t)⟩)
    (Finset.sum_indicator_inter_eq_zero hrel _) ha
    (eq_empty_of_forall_notMem fun x hx ↦ (hf x hx.1).not_ge hx.2)
  have hH := sum_eq_mul_apply_empty hs (K := fun i ↦ K i ∩ {x | f x = t}) (fun i hi ↦
    ⟨(hK i hi).1.inter_right (isClosed_eq f.continuous continuous_const),
      (hK i hi).2.inter (convex_hyperplane f.isLinear t)⟩)
    (Finset.sum_indicator_inter_eq_zero hrel _) ha
    (eq_empty_of_forall_notMem fun x hx ↦ (hf x hx.1).ne' hx.2)
  have hadd : ∑ i ∈ s, c i * (φ (K i ∩ {x | t ≤ f x}) + φ (K i ∩ {x | f x ≤ t})) =
      ∑ i ∈ s, c i * (φ (K i) + φ (K i ∩ {x | f x = t})) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hφ.apply_inter_halfSpace_add (hK i hi).1 (hK i hi).2]
  simp only [mul_add, Finset.sum_add_distrib, hH, hL] at hadd
  exact (add_right_cancel hadd).symm

/-- Intersecting all bodies with one of them does not change the sum. -/
private theorem sum_eq_sum_inter (hφ : IsConvexValuation φ) (hcont : IsHausdorffContinuous φ)
    {c : ι → ℝ} {s : Finset ι}
    (hs : ∀ t ⊂ s, RelVanishes φ c t) {K : ι → Set E}
    (hK : ∀ i ∈ s, IsCompact (K i) ∧ Convex ℝ (K i))
    (hrel : ∀ x, ∑ i ∈ s, (K i).indicator (fun _ ↦ c i) x = 0) {a : ι} (ha : a ∈ s) :
    ∑ i ∈ s, c i * φ (K i) = ∑ i ∈ s, c i * φ (K i ∩ K a) := by
  classical
  have hsum (F : Finset (interiorHalfSpaces (K a))) :
      ∑ i ∈ s, c i * φ (K i ∩ halfSpaceInter F) = ∑ i ∈ s, c i * φ (K i) := by
    induction F using Finset.induction_on with
    | empty => simp [halfSpaceInter]
    | insert p F _ ih =>
      rw [← ih, sum_eq_sum_inter_halfSpace hφ hs
        (fun i hi ↦ ⟨(hK i hi).1.inter_right (isClosed_halfSpaceInter F),
          (hK i hi).2.inter (convex_halfSpaceInter F)⟩)
        (Finset.sum_indicator_inter_eq_zero hrel _) ha
        fun x hx ↦ p.property x hx.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [halfSpaceInter_insert, inter_comm {x | p.val.2 ≤ p.val.1 x}, inter_assoc]
  have hlim := tendsto_finsetSum s fun i hi ↦
    (tendsto_apply_inter_halfSpaceInter hcont (hK i hi) (hK a ha)).const_mul (c i)
  simp only [hsum] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **A continuous valuation respects the linear relations between indicator functions of convex
bodies.** Let `φ` be additive and continuous on convex bodies, with `φ ∅ = 0`. If `K i`, `i ∈ s`,
are compact convex sets and `c i` real numbers with `∑ i ∈ s, c i • 1_{K i} = 0`, then
`∑ i ∈ s, c i * φ (K i) = 0`. -/
theorem IsConvexValuation.sum_mul_eq_zero_of_sum_indicator_eq_zero (hφ : IsConvexValuation φ)
    (hcont : IsHausdorffContinuous φ) (hφ0 : φ ∅ = 0) {s : Finset ι} {c : ι → ℝ} {K : ι → Set E}
    (hK : ∀ i ∈ s, IsCompact (K i) ∧ Convex ℝ (K i))
    (hrel : ∀ x, ∑ i ∈ s, (K i).indicator (fun _ ↦ c i) x = 0) :
    ∑ i ∈ s, c i * φ (K i) = 0 := by
  classical
  induction s using Finset.strongInduction generalizing K with
  | H s ihs =>
    -- cut with the members one after the other
    have hcut (t : Finset ι) (ht : t ⊆ s) :
        ∑ i ∈ s, c i * φ (K i) = ∑ i ∈ s, c i * φ (K i ∩ ⋂ j ∈ t, K j) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t _ ih =>
        have hts := (Finset.subset_insert a t).trans ht
        rw [ih hts, sum_eq_sum_inter hφ hcont ihs (K := fun i ↦ K i ∩ ⋂ j ∈ t, K j)
          (fun i hi ↦ ⟨(hK i hi).1.inter_right (isClosed_biInter fun j hj ↦
            (hK j (hts hj)).1.isClosed), (hK i hi).2.inter (convex_iInter₂ fun j hj ↦
              (hK j (hts hj)).2)⟩)
          (Finset.sum_indicator_inter_eq_zero hrel _) (ht (Finset.mem_insert_self a t))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.set_biInter_insert, ← inter_inter_distrib_right, inter_assoc]
    have hall : ∀ i ∈ s, K i ∩ ⋂ j ∈ s, K j = ⋂ j ∈ s, K j := fun i hi ↦
      inter_eq_right.2 (biInter_subset_of_mem hi)
    rw [hcut s subset_rfl, Finset.sum_congr rfl fun i hi ↦ by rw [hall i hi], ← Finset.sum_mul]
    rcases (⋂ j ∈ s, K j).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, hφ0, mul_zero]
    · have hc : ∑ i ∈ s, c i = 0 := by
        rw [← hrel x]
        exact Finset.sum_congr rfl fun i hi ↦
          (indicator_of_mem (mem_iInter₂.1 hx i hi) fun _ ↦ c i).symm
      rw [hc, zero_mul]

/-- **A continuous valuation satisfies the inclusion–exclusion principle.** If `φ` is additive and
continuous on the convex bodies of a real normed space and `φ ∅ = 0`, then
`φ (⋃₀ S)` is the inclusion–exclusion sum of `φ` over every finite set `S` of convex bodies with
convex union. -/
theorem IsConvexValuation.hasInclusionExclusion (hφ : IsConvexValuation φ)
    (hcont : IsHausdorffContinuous φ) (hφ0 : φ ∅ = 0) : HasInclusionExclusion φ := by
  classical
  refine hasInclusionExclusion_def.2 fun S hS hconv ↦ ?_
  have hcomp : IsCompact (⋃₀ (S : Set (Set E))) :=
    S.finite_toSet.isCompact_sUnion fun C hC ↦ (hS C hC).1
  -- the relation between the union, with index `none`, and the intersections of subfamilies
  have h := hφ.sum_mul_eq_zero_of_sum_indicator_eq_zero hcont hφ0
    (s := Finset.insertNone {t ∈ S.powerset | t.Nonempty})
    (c := fun o ↦ o.elim (-1) fun t ↦ (-1) ^ (#t + 1))
    (K := fun o ↦ o.elim (⋃₀ (S : Set (Set E))) fun t ↦ ⋂ C ∈ t, C) ?_ fun x ↦ ?_
  · simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some] at h
    rw [inclusionExclusion_def]
    simp only [id]
    linarith
  · rintro (_ | t) ht
    · exact ⟨hcomp, hconv⟩
    · exact isCompact_convex_biInter_of_mem (C := id) hS (Finset.some_mem_insertNone.1 ht)
  · have hU := Finset.indicator_biUnion_eq_sum_powerset S id (fun _ ↦ (1 : ℝ)) x
    simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some]
    rw [sUnion_eq_biUnion]
    simp only [id, zsmul_eq_mul, Finset.mem_coe] at hU ⊢
    have hneg (A : Set E) (r : ℝ) : A.indicator (fun _ ↦ r) x = r * A.indicator (fun _ ↦ 1) x := by
      simp [indicator_apply]
    rw [hneg _ (-1), hU]
    simp only [hneg _ ((-1) ^ _)]
    push_cast
    ring

/-- **Groemer's extension theorem.** Let `φ` be additive and continuous on the convex bodies of a
real normed space, of any dimension, with `φ ∅ = 0`. Then the inclusion–exclusion sum of `φ` over a
finite family of convex bodies depends only on the union of the family, and
`TauCeti.convexRingExtension φ`, defined by these sums, agrees with `φ` on convex bodies, is
additive on the convex ring, and is the only additive functional on the convex ring that agrees with
`φ` on convex bodies. -/
theorem groemer_extension (hφ : IsConvexValuation φ)
    (hcont : IsHausdorffContinuous φ) (hφ0 : φ ∅ = 0) :
    (∀ {ι : Type*} (s : Finset ι) (C : ι → Set E),
        (∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) →
        convexRingExtension φ (⋃ i ∈ s, C i) = inclusionExclusion φ s C) ∧
      (∀ K, IsCompact K → Convex ℝ K → convexRingExtension φ K = φ K) ∧
      (∀ K M, IsPolyconvex K → IsPolyconvex M →
        convexRingExtension φ (K ∪ M) + convexRingExtension φ (K ∩ M) =
          convexRingExtension φ K + convexRingExtension φ M) ∧
      ∀ ψ : Set E → ℝ,
        (∀ K M, IsPolyconvex K → IsPolyconvex M → ψ (K ∪ M) + ψ (K ∩ M) = ψ K + ψ M) →
        (∀ K, IsCompact K → Convex ℝ K → ψ K = φ K) →
        ∀ K, IsPolyconvex K → ψ K = convexRingExtension φ K := by
  have h := hφ.hasInclusionExclusion hcont hφ0
  exact ⟨fun {_} _ _ hC ↦ h.convexRingExtension_biUnion hC, fun _ ↦ h.convexRingExtension_eq,
    fun _ _ ↦ h.convexRingExtension_union_add_inter, fun _ hψ hψφ _ ↦
      h.eq_convexRingExtension hψ hψφ⟩

/-- The intrinsic volumes satisfy the inclusion–exclusion principle on convex bodies, so they have
additive extensions to the convex ring. -/
theorem hasInclusionExclusion_intrinsicVolume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (j : ℕ) :
    HasInclusionExclusion (intrinsicVolume (E := E) j) :=
  (isConvexValuation_intrinsicVolume j).hasInclusionExclusion
    (isHausdorffContinuous_intrinsicVolume j) (intrinsicVolume_empty j)

end TauCeti

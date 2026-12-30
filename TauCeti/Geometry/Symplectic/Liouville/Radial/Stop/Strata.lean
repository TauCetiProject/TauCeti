/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize.Prod
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Stop.Basic

/-!
# The three strata of a radial product stop

On the unit section of the diagonal dilation action, either one factor vanishes or both
directions are defined. In the latter case the log ratio of the radii records the remaining
real coordinate, and the mixed stratum is homeomorphic to the product of the two sets of
stopped unit directions and the real line. This gives the three terms of
Ganatra–Pardon–Shende, *Sectorial descent for wrapped Fukaya categories*, §1.2, (1.5),
including for stops with no unit directions.
-/

public section

open NormedSpace hiding exp
open Set Real

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A radial product stop consists of two axial stops and the mixed directions
parametrized by the two stopped unit directions and a real number. -/
theorem productStop_eq_union (s : Set E) (t : Set F) :
    productStop s t =
      (Metric.sphere 0 1 ∩ s) ×ˢ {0} ∪ {0} ×ˢ (Metric.sphere 0 1 ∩ t) ∪
        prodDirection '' ((Metric.sphere 0 1 ∩ s) ×ˢ (Metric.sphere 0 1 ∩ t) ×ˢ univ) := by
  rw [← productStop_empty_right, ← productStop_empty_left]
  refine Subset.antisymm ?_ (union_subset (union_subset
    (productStop_mono Subset.rfl (empty_subset _))
    (productStop_mono (empty_subset _) Subset.rfl)) ?_)
  · rintro ⟨x, y⟩ hp
    obtain ⟨h, hs, ht⟩ := mem_productStop.mp hp
    by_cases hx : x = 0
    · exact .inl (.inr (mem_productStop.mpr ⟨h, mem_relativeSkeleton.mpr (.inl hx), ht⟩))
    by_cases hy : y = 0
    · exact .inl (.inl (mem_productStop.mpr ⟨h, hs, mem_relativeSkeleton.mpr (.inl hy)⟩))
    refine .inr ⟨_, ?_, (prodDirection_normalize x y).trans
      (normalize_eq_self_of_norm_eq_one h)⟩
    exact ⟨⟨by simp [norm_normalize hx], (mem_relativeSkeleton.mp hs).resolve_left hx⟩,
      ⟨by simp [norm_normalize hy], (mem_relativeSkeleton.mp ht).resolve_left hy⟩, trivial⟩
  · rintro _ ⟨⟨x, y, r⟩, ⟨⟨hx, hs⟩, ⟨hy, ht⟩, -⟩, rfl⟩
    simp only [Metric.mem_sphere, dist_zero_right] at hx hy
    have hn : (x, exp r • y) ≠ 0 := fun e ↦
      (norm_ne_zero_iff.mp (by simp [hx]) : x ≠ 0) (congrArg Prod.fst e)
    have hm : (x, exp r • y) ∈ relativeSkeleton (productStop s t) := by
      rw [relativeSkeleton_productStop, mem_prod, smul_mem_relativeSkeleton_iff (exp_pos r),
        mem_relativeSkeleton_iff_of_norm_eq_one hx, mem_relativeSkeleton_iff_of_norm_eq_one hy]
      exact ⟨hs, ht⟩
    rw [prodDirection_def]
    exact (mem_relativeSkeleton.mp hm).resolve_left hn

/-- The mixed stratum of a radial product stop, where neither component vanishes. -/
def mixedStratum (s : Set E) (t : Set F) : Set (E × F) :=
  {p | p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

/-- The mixed stratum is the part of the product stop off both axes. -/
theorem mixedStratum_def (s : Set E) (t : Set F) :
    mixedStratum s t = {p | p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0} := by
  rw [mixedStratum]

/-- Membership in the mixed stratum excludes both axes from the product stop. -/
@[simp, grind =] theorem mem_mixedStratum {p : E × F} {s : Set E} {t : Set F} :
    p ∈ mixedStratum s t ↔ p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := Iff.rfl

/-- The mixed stratum is part of the product stop. -/
theorem mixedStratum_subset_productStop (s : Set E) (t : Set F) :
    mixedStratum s t ⊆ productStop s t :=
  fun _ hp ↦ (mem_mixedStratum.mp hp).1

/-- An empty left stop has no mixed directions. -/
@[simp] theorem mixedStratum_empty_left (t : Set F) : mixedStratum (∅ : Set E) t = ∅ := by
  ext p
  simp +contextual

/-- An empty right stop has no mixed directions. -/
@[simp] theorem mixedStratum_empty_right (s : Set E) : mixedStratum s (∅ : Set F) = ∅ := by
  ext p
  simp +contextual

/-- Exchanging the factors exchanges the stops of the mixed stratum. -/
@[simp] theorem preimage_swap_mixedStratum (s : Set E) (t : Set F) :
    Prod.swap ⁻¹' mixedStratum t s = mixedStratum s t := by
  ext p
  simp [Prod.norm_def, max_comm, and_comm]

/-- The mixed stratum is monotone in each factor. -/
@[gcongr] theorem mixedStratum_mono {s s' : Set E} {t t' : Set F} (hs : s ⊆ s') (ht : t ⊆ t') :
    mixedStratum s t ⊆ mixedStratum s' t' :=
  fun _ hp ↦ mem_mixedStratum.mpr ((mem_mixedStratum.mp hp).imp_left (productStop_mono hs ht @·))

/-- The mixed directions with stopped inputs are exactly the points of the mixed stratum. -/
theorem image_prodDirection_eq_mixedStratum (s : Set E) (t : Set F) :
    prodDirection '' ((Metric.sphere 0 1 ∩ s) ×ˢ (Metric.sphere 0 1 ∩ t) ×ˢ univ) =
      mixedStratum s t := by
  ext p
  rw [mem_mixedStratum]
  constructor
  · rintro ⟨⟨x, y, r⟩, h, rfl⟩
    refine ⟨productStop_eq_union s t ▸ .inr ⟨_, h, rfl⟩, ?_, ?_⟩
    · rw [Ne, ← normalize_eq_zero_iff, normalize_fst_prodDirection, normalize_eq_zero_iff]
      exact ne_zero_of_mem_unit_sphere ⟨x, h.1.1⟩
    · rw [Ne, ← normalize_eq_zero_iff, normalize_snd_prodDirection, normalize_eq_zero_iff]
      exact ne_zero_of_mem_unit_sphere ⟨y, h.2.1.1⟩
  · rintro ⟨h, hx, hy⟩
    rw [productStop_eq_union] at h
    exact h.resolve_left (by rintro (h | h); exacts [hy h.2, hx h.1])

/-- There are mixed directions exactly when both stops have unit directions. -/
theorem mixedStratum_nonempty_iff {s : Set E} {t : Set F} :
    (mixedStratum s t).Nonempty ↔
      (Metric.sphere 0 1 ∩ s).Nonempty ∧ (Metric.sphere 0 1 ∩ t).Nonempty := by
  simp only [← image_prodDirection_eq_mixedStratum, image_nonempty, prod_nonempty_iff,
    univ_nonempty, and_true]

/-- The mixed stratum of a radial product stop is homeomorphic to the product of the two sets
of stopped unit directions and the real line. -/
noncomputable def mixedStratumHomeomorph (s : Set E) (t : Set F) :
    ↥(Metric.sphere 0 1 ∩ s) × ↥(Metric.sphere 0 1 ∩ t) × ℝ ≃ₜ ↥(mixedStratum s t) where
  toFun q := ⟨prodDirection (q.1, q.2.1, q.2.2),
    (image_prodDirection_eq_mixedStratum s t).subset
      ⟨_, ⟨q.1.property, q.2.1.property, trivial⟩, rfl⟩⟩
  invFun p :=
    have hp := mem_mixedStratum.mp p.property
    have hs := mem_productStop.mp hp.1
    (⟨normalize p.val.1, by simp [norm_normalize hp.2.1],
        (mem_relativeSkeleton.mp hs.2.1).resolve_left hp.2.1⟩,
      ⟨normalize p.val.2, by simp [norm_normalize hp.2.2],
        (mem_relativeSkeleton.mp hs.2.2).resolve_left hp.2.2⟩,
      log (‖p.val.2‖ / ‖p.val.1‖))
  left_inv q := by
    have hx : ‖(q.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.property.1
    have hy : ‖(q.2.1 : F)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.1.property.1
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
    · simp [normalize_eq_self_of_norm_eq_one hx]
    · simp [normalize_eq_self_of_norm_eq_one hy]
    · simp [norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero),
        norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero), hx, hy]
  right_inv p := Subtype.ext <| (prodDirection_normalize _ _).trans
    (normalize_eq_self_of_norm_eq_one (mem_productStop.mp (mem_mixedStratum.mp p.property).1).1)
  continuous_toFun := by
    simp only [prodDirection_def]
    exact .subtype_mk (continuous_iff_continuousAt.mpr fun q ↦
      (Continuous.tendsto (by fun_prop) q).normalize fun e ↦
        ne_zero_of_mem_unit_sphere ⟨_, q.1.property.1⟩ (congrArg Prod.fst e)) _
  continuous_invFun := by
    have hp (p : ↥(mixedStratum s t)) := (mem_mixedStratum.mp p.property).2
    refine .prodMk (.subtype_mk (continuous_iff_continuousAt.mpr fun p ↦ ?_) _)
      (.prodMk (.subtype_mk (continuous_iff_continuousAt.mpr fun p ↦ ?_) _) ?_)
    · exact (Continuous.tendsto (by fun_prop) p).normalize (hp p).1
    · exact (Continuous.tendsto (by fun_prop) p).normalize (hp p).2
    · exact .log (.div (by fun_prop) (by fun_prop) fun p ↦ norm_ne_zero_iff.mpr (hp p).1)
        fun p ↦ div_ne_zero (norm_ne_zero_iff.mpr (hp p).2) (norm_ne_zero_iff.mpr (hp p).1)

variable {s : Set E} {t : Set F}

/-- The homeomorphism onto the mixed stratum is the mixed direction map. -/
@[simp] theorem coe_mixedStratumHomeomorph_apply
    (q : ↥(Metric.sphere 0 1 ∩ s) × ↥(Metric.sphere 0 1 ∩ t) × ℝ) :
    (mixedStratumHomeomorph s t q : E × F) = prodDirection (↑q.1, ↑q.2.1, q.2.2) := (rfl)

/-- The first coordinate of a mixed direction is the direction of its first component. -/
@[simp] theorem coe_mixedStratumHomeomorph_symm_apply_fst (p : ↥(mixedStratum s t)) :
    (((mixedStratumHomeomorph s t).symm p).1 : E) = normalize p.val.1 := (rfl)

/-- The second coordinate of a mixed direction is the direction of its second component. -/
@[simp] theorem coe_mixedStratumHomeomorph_symm_apply_snd_fst (p : ↥(mixedStratum s t)) :
    (((mixedStratumHomeomorph s t).symm p).2.1 : F) = normalize p.val.2 := (rfl)

/-- The real coordinate of a mixed direction is the log ratio of the radii. -/
@[simp] theorem mixedStratumHomeomorph_symm_apply_snd_snd (p : ↥(mixedStratum s t)) :
    ((mixedStratumHomeomorph s t).symm p).2.2 = log (‖p.val.2‖ / ‖p.val.1‖) := (rfl)

end TauCeti.Radial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
import Mathlib.Analysis.Normed.Module.Completion

/-!
# The Saks–Henstock lemma

Let `f : ℝ → E` have Henstock–Kurzweil integrals `F x = ∫_a^x f` for every `x ∈ [a, b]`, with
`a < b`. The Saks–Henstock lemma controls the Riemann sums of `f` over tagged prepartitions of
`(a, b]`, not only over tagged partitions: for every `ε > 0` there is a gauge `r` such that for
every Henstock tagged prepartition `π` subordinate to `r`, with intervals `Jⱼ = (cⱼ, dⱼ]` and tags
`tⱼ`,

* `‖∑ⱼ ((dⱼ - cⱼ) • f(tⱼ) - (F(dⱼ) - F(cⱼ)))‖ ≤ ε` (the weak form,
  `TauCeti.BoxIntegral.norm_sum_sub_le_of_hasHenstockIntervalIntegral`);
* for real `f`, `∑ⱼ |f(tⱼ) (dⱼ - cⱼ) - (F(dⱼ) - F(cⱼ))| ≤ ε` (the strong form,
  `TauCeti.BoxIntegral.sum_abs_sub_le_of_hasHenstockIntervalIntegral`);
* for real `f`, with a positive function `δ` in place of the gauge, the strong form for finite
  families of nonoverlapping intervals between points `xᵢ` and `yᵢ` of `[a, b]` with
  `|yᵢ - xᵢ| ≤ δ(xᵢ)`, attached at their endpoints `xᵢ`:
  `∑ᵢ |F(yᵢ) - F(xᵢ) - f(xᵢ) (yᵢ - xᵢ)| ≤ ε`
  (`TauCeti.BoxIntegral.exists_pos_sum_abs_sub_le_of_hasHenstockIntervalIntegral`).

The normed space `E` need not be complete. The estimates say that the Riemann sums of a
Henstock–Kurzweil integrable function are close to the increments of its primitive uniformly over
all fine tagged families of intervals, not only over partitions of `[a, b]`. They are used to show
that the primitive is differentiable almost everywhere with derivative `f`, and that a
Henstock–Kurzweil integrable function whose primitive has bounded variation is Lebesgue
integrable.

## References

* V. I. Bogachev, *Measure Theory*, vol. I, Springer, 2007, Lemma 5.7.9, p. 357.
* R. M. Dudley and R. Norvaiša, *Concrete Functional Calculus*, Springer, 2011, Lemma 2.59,
  p. 60.
-/

public section

universe u

open Set BoxIntegral Metric

namespace TauCeti.BoxIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f F : ℝ → E} {a b : ℝ}

/-- The weak form of the Saks–Henstock lemma in a complete space: Mathlib's estimate
`BoxIntegral.Integrable.dist_integralSum_sum_integral_le_of_memBaseSet`, with the box integral
over each subbox `(c, d]` identified with `F(d) - F(c)`. -/
private theorem norm_sum_sub_le_of_completeSpace [CompleteSpace E] (hab : a < b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r →
        ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
          (F (J.upper 0) - F (J.lower 0)))‖ ≤ ε := by
  have h := ((hasHenstockIntervalIntegral_iff_of_lt hab).1 (hF b ⟨hab.le, le_rfl⟩)).integrable
  refine ⟨h.convergenceR ε 0, fun π hH hr => ?_⟩
  have hle := h.dist_integralSum_sum_integral_le_of_memBaseSet hε
    ⟨hr, fun _ => hH, fun h => (Bool.false_ne_true h).elim,
      fun h => (Bool.false_ne_true h).elim⟩
  rw [dist_eq_norm, π.integralSum_volume_fin_one, ← Finset.sum_sub_distrib] at hle
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun J hJ => ?_)) hle
  rw [(hasIntegral_of_le_intervalBox hab hF (π.le_of_mem hJ)).integral_eq]

/-- **The Saks–Henstock lemma, weak form.** If `F x` is the integral of `f` on `[a, x]` for every
`x ∈ [a, b]`, `a < b`, then for every `ε > 0` there is a gauge such that every Henstock tagged
prepartition subordinate to it satisfies `‖∑ⱼ ((dⱼ - cⱼ) • f(tⱼ) - (F(dⱼ) - F(cⱼ)))‖ ≤ ε`, the
sum over its intervals `Jⱼ = (cⱼ, dⱼ]` with tags `tⱼ`. -/
theorem norm_sum_sub_le_of_hasHenstockIntervalIntegral (hab : a < b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r →
        ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
          (F (J.upper 0) - F (J.lower 0)))‖ ≤ ε := by
  -- apply the complete case in the completion of `E`, an isometric copy of `E`
  let e := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)
  obtain ⟨r, hr⟩ := norm_sum_sub_le_of_completeSpace (f := fun t ↦ e (f t))
    (F := fun x ↦ e (F x)) hab (fun x hx ↦ e.hasHenstockIntervalIntegral_comp_iff.2 (hF x hx)) hε
  refine ⟨r, fun π hH hs => ?_⟩
  rw [← e.norm_map]
  simpa only [map_sum, map_sub, map_smul] using hr π hH hs

/-- **The Saks–Henstock lemma.** If `F x` is the integral of `f : ℝ → ℝ` on `[a, x]` for every
`x ∈ [a, b]`, `a < b`, then for every `ε > 0` there is a gauge such that every Henstock tagged
prepartition subordinate to it satisfies `∑ⱼ |f(tⱼ) (dⱼ - cⱼ) - (F(dⱼ) - F(cⱼ))| ≤ ε`, the sum
over its intervals `Jⱼ = (cⱼ, dⱼ]` with tags `tⱼ`. -/
theorem sum_abs_sub_le_of_hasHenstockIntervalIntegral {f F : ℝ → ℝ} (hab : a < b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r →
        ∑ J ∈ π.boxes, |f (π.tag J 0) * (J.upper 0 - J.lower 0) -
          (F (J.upper 0) - F (J.lower 0))| ≤ ε := by
  obtain ⟨r, hr⟩ := norm_sum_sub_le_of_hasHenstockIntervalIntegral hab hF (half_pos hε)
  refine ⟨r, fun π hH hs => ?_⟩
  set t : Box (Fin 1) → ℝ := fun J =>
    f (π.tag J 0) * (J.upper 0 - J.lower 0) - (F (J.upper 0) - F (J.lower 0))
  -- The weak form on the intervals where the term is nonnegative, and on the others.
  have hsum (p : Box (Fin 1) → Prop) [DecidablePred p] :
      |∑ J ∈ π.boxes with p J, t J| ≤ ε / 2 := by
    have := hr (π.filter p) (fun J hJ => hH J (π.mem_filter.1 hJ).1)
      (fun J hJ => hs J (π.mem_filter.1 hJ).1)
    rw [Real.norm_eq_abs] at this
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr ?_ fun J _ => ?_)) this
    · ext J
      simp [TaggedPrepartition.mem_filter]
    · simp only [t, smul_eq_mul, TaggedPrepartition.filter_tag, mul_comm]
  rw [← Finset.sum_filter_add_sum_filter_not π.boxes fun J => 0 ≤ t J]
  have h₁ : ∑ J ∈ π.boxes with 0 ≤ t J, |t J| = ∑ J ∈ π.boxes with 0 ≤ t J, t J :=
    Finset.sum_congr rfl fun J hJ => abs_of_nonneg (Finset.mem_filter.1 hJ).2
  have h₂ : ∑ J ∈ π.boxes with ¬0 ≤ t J, |t J| = -∑ J ∈ π.boxes with ¬0 ≤ t J, t J := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun J hJ => abs_of_neg (not_le.1 (Finset.mem_filter.1 hJ).2)
  rw [h₁, h₂]
  linarith [le_abs_self (∑ J ∈ π.boxes with 0 ≤ t J, t J), hsum fun J => 0 ≤ t J,
    neg_le_abs (∑ J ∈ π.boxes with ¬0 ≤ t J, t J), hsum fun J => ¬0 ≤ t J]

/-- The Saks–Henstock term of a nondegenerate interval attached at its endpoint `x`: on the box
with endpoints `x` and `y` tagged at `x`, it is the defect `|F y - F x - f x * (y - x)|`, in
either orientation. -/
private theorem abs_sub_eq_of_intervalBox_inf_sup {f F : ℝ → ℝ} {x y : ℝ} (h : x ⊓ y < x ⊔ y) :
    |f x * ((intervalBox _ _ h).upper 0 - (intervalBox _ _ h).lower 0) -
        (F ((intervalBox _ _ h).upper 0) - F ((intervalBox _ _ h).lower 0))| =
      |F y - F x - f x * (y - x)| := by
  simp only [intervalBox_upper, intervalBox_lower]
  rcases le_total x y with hxy | hyx
  · rw [inf_eq_left.2 hxy, sup_eq_right.2 hxy, abs_sub_comm]
  · rw [inf_eq_right.2 hyx, sup_eq_left.2 hyx]
    congr 1
    ring

open scoped Classical in
/-- A finite family of nonoverlapping nondegenerate intervals with endpoints `xᵢ`, `yᵢ` in
`[a, b]` is the family of boxes `Jᵢ` of a tagged prepartition of `(a, b]`, with `Jᵢ` tagged at
`xᵢ`. -/
private theorem exists_taggedPrepartition_intervalBox {ι : Type*} (hab : a < b) (s : Finset ι)
    {x y : ι → ℝ} (hne : ∀ i ∈ s, x i ≠ y i) (hmem : ∀ i ∈ s, x i ∈ Icc a b ∧ y i ∈ Icc a b)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ uIoo (x i) (y i)) :
    ∃ π : TaggedPrepartition (intervalBox a b hab), ∃ J : s → Box (Fin 1),
      Function.Injective J ∧ π.boxes = s.attach.image J ∧
      ∀ i, J i = intervalBox _ _ (inf_lt_sup.2 (hne i i.property)) ∧ π.tag (J i) = fun _ ↦ x i := by
  classical
  let J (i : s) : Box (Fin 1) := intervalBox _ _ (inf_lt_sup.2 (hne i i.property))
  have hdisjJ {i j : s} (hij : i ≠ j) : Disjoint (J i : Set (Fin 1 → ℝ)) (J j) := by
    refine Set.disjoint_left.2 fun z hzi hzj ↦ ?_
    rw [Box.mem_coe, mem_intervalBox] at hzi hzj
    -- a point of both half-open intervals has a point of both open intervals just below it
    have hl := le_sup_left (a := x i ⊓ y i) (b := x j ⊓ y j)
    have hr := le_sup_right (a := x i ⊓ y i) (b := x j ⊓ y j)
    have hm : (x i ⊓ y i) ⊔ (x j ⊓ y j) < z 0 := sup_lt_iff.2 ⟨hzi.1, hzj.1⟩
    have hw : ((x i ⊓ y i) ⊔ (x j ⊓ y j) + z 0) / 2 ∈ uIoo (x i) (y i) ∩ uIoo (x j) (y j) := by
      simp only [uIoo, mem_inter_iff, mem_Ioo]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hzi.2, hzj.2]
    exact Set.disjoint_left.1 (hdisj i.property j.property (Subtype.coe_injective.ne hij))
      hw.1 hw.2
  have hinj : Function.Injective J := fun i j hij ↦ by_contra fun h ↦
    (J i).nonempty_coe.ne_empty (by simpa [hij] using hdisjJ h)
  let p : Prepartition (intervalBox a b hab) :=
    { boxes := s.attach.image J
      le_of_mem' := fun K hK ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ := hmem i i.property
        exact (intervalBox_le_intervalBox_iff hab _).2 ⟨le_inf hx₁ hy₁, sup_le hx₂ hy₂⟩
      pairwiseDisjoint := fun K hK K' hK' hKK' ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hK
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hK'
        exact hdisjJ fun h ↦ hKK' (congrArg J h) }
  -- the tag of a box `J i` is `x i`; boxes outside the family get the tag `a`
  let tag (K : Box (Fin 1)) : ℝ := if h : ∃ i, J i = K then x h.choose else a
  have htag (i : s) : tag (J i) = x i := by
    have h : ∃ j, J j = J i := ⟨i, rfl⟩
    simp only [tag, dite_eq_left h, hinj h.choose_spec]
  refine ⟨⟨p, fun K _ ↦ tag K, fun K ↦ ?_⟩, J, hinj, rfl, fun i ↦ ⟨rfl, funext fun _ ↦ htag i⟩⟩
  rw [mem_Icc_intervalBox]
  by_cases h : ∃ i, J i = K
  · obtain ⟨i, rfl⟩ := h
    rw [htag]
    exact (hmem i i.property).1
  · simp only [tag, dite_eq_right h]
    exact ⟨le_rfl, hab.le⟩

/-- **The Saks–Henstock lemma for intervals attached at an endpoint.** If `F x` is the integral of
`f : ℝ → ℝ` on `[a, x]` for every `x ∈ [a, b]`, then for every `ε > 0` there is a positive
function `δ` such that every finite family of nonoverlapping intervals with endpoints `xᵢ`, `yᵢ`
in `[a, b]` (in either order) and `|yᵢ - xᵢ| ≤ δ(xᵢ)` satisfies
`∑ᵢ |F(yᵢ) - F(xᵢ) - f(xᵢ) (yᵢ - xᵢ)| ≤ ε`. -/
theorem exists_pos_sum_abs_sub_le_of_hasHenstockIntervalIntegral {f F : ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ x, 0 < δ x) ∧ ∀ {ι : Type u} (s : Finset ι) (x y : ι → ℝ),
      (∀ i ∈ s, x i ∈ Icc a b ∧ y i ∈ Icc a b ∧ |y i - x i| ≤ δ (x i)) →
      (s : Set ι).PairwiseDisjoint (fun i ↦ uIoo (x i) (y i)) →
      ∑ i ∈ s, |F (y i) - F (x i) - f (x i) * (y i - x i)| ≤ ε := by
  classical
  rcases lt_or_ge a b with hab | hba
  swap
  · -- on a degenerate interval every term vanishes
    refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun {ι} s x y hs _ ↦ ?_⟩
    rw [Finset.sum_eq_zero fun i hi ↦ ?_]
    · exact hε.le
    obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, -⟩ := hs i hi
    have hxy : x i = y i := by linarith
    simp [hxy]
  obtain ⟨r, hr⟩ := sum_abs_sub_le_of_hasHenstockIntervalIntegral hab hF hε
  refine ⟨fun t ↦ r (fun _ ↦ t), fun t ↦ mem_Ioi.1 (r _).prop, fun {ι} s x y hs hdisj ↦ ?_⟩
  -- Discard the degenerate intervals, whose terms vanish; the others form a prepartition.
  set s' := s.filter fun i ↦ x i ≠ y i
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ x i ≠ y i) fun i _ h hxy ↦ h (by simp [hxy])]
  have hs' i (hi : i ∈ s') := hs i (Finset.mem_filter.1 hi).1
  obtain ⟨π, J, hinj, hboxes, hJ⟩ := exists_taggedPrepartition_intervalBox hab s'
    (fun i hi ↦ (Finset.mem_filter.1 hi).2) (fun i hi ↦ ⟨(hs' i hi).1, (hs' i hi).2.1⟩)
    (hdisj.subset (Finset.coe_subset.2 (Finset.filter_subset _ s)))
  have hπ {K : Box (Fin 1)} (hK : K ∈ π) : ∃ i, J i = K := by
    rw [← TaggedPrepartition.mem_toPrepartition, ← Prepartition.mem_boxes, hboxes] at hK
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨i, rfl⟩
  have hH : π.IsHenstock := fun K hK ↦ by
    obtain ⟨i, rfl⟩ := hπ hK
    rw [(hJ i).2, (hJ i).1, mem_Icc_intervalBox]
    exact ⟨inf_le_left, le_sup_left⟩
  have hsub : π.IsSubordinate r := fun K hK z hz ↦ by
    obtain ⟨i, rfl⟩ := hπ hK
    rw [(hJ i).1, mem_Icc_intervalBox] at hz
    rw [(hJ i).2]
    refine mem_closedBall.2 ((dist_pi_le_iff (mem_Ioi.1 (r _).prop).le).2 fun k ↦ ?_)
    rw [Subsingleton.elim k 0, Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hz).trans (hs' i i.property).2.2
  refine le_of_eq_of_le ?_ (hr π hH hsub)
  rw [hboxes, Finset.sum_image fun i _ j _ h ↦ hinj h, ← Finset.sum_attach s']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hJ i).2, (hJ i).1]
  exact (abs_sub_eq_of_intervalBox_inf_sup _).symm

end TauCeti.BoxIntegral

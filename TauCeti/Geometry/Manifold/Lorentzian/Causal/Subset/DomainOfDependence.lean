/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Subset.Curve

/-!
# Domains of dependence in a subset of a manifold

Let `𝔤` be a time-oriented Lorentzian field on a subset `D` of a manifold, and `S` any set of
points. The *future domain of dependence* `D⁺_D(S)` is the set of the points `p ∈ D` such that every
future causal curve in `D` that ends at `p` and is past-inextendible in `D` meets `S`. The past
domain of dependence is the future one for the opposite field, and the domain of dependence is their
union. All of them depend on `S` only through `S ∩ D`.

The future domain of dependence contains `S ∩ D`, is monotone in `S`, and is idempotent:
`D⁺_D(D⁺_D(S)) = D⁺_D(S)`. It is stable under going back along future causal curves in `D` that miss
`S`. Only the future-directed causal vectors of the field enter, so it does not change if the form
is multiplied by a positive function or the time field is replaced by one in the same time cones.

## Main definitions

In the namespace `TauCeti.Manifold.TimeOrientedLorentzianFieldOn`:

* `futureDomainOfDependenceIn`, `pastDomainOfDependenceIn` and `domainOfDependenceIn`.

## Main results

In the same namespace:

* `inter_subset_futureDomainOfDependenceIn` and `futureDomainOfDependenceIn_mono`.
* `futureDomainOfDependenceIn_idem`: `D⁺_D(D⁺_D(S)) = D⁺_D(S)`.
* `IsFutureCausalCurveIn.mem_futureDomainOfDependenceIn` and
  `IsFutureCausalCurveIn.mem_pastDomainOfDependenceIn`: going back, respectively forward, along
  curves that miss `S`.
* `futureDomainOfDependenceIn_eq_of_form_eq_smul`: conformal invariance, and independence of the
  time field.
* `mem_pastDomainOfDependenceIn_iff`: the past domain of dependence in terms of the future causal
  curves of the same field.

## References

* S. W. Hawking and G. F. R. Ellis, *The large scale structure of space-time*, Cambridge University
  Press, 1973, §6.5, for domains of dependence in a spacetime.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), Definition 3.1.
-/

public section

noncomputable section

open Set
open scoped Manifold Pointwise

namespace TauCeti.Manifold.TimeOrientedLorentzianFieldOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {D : Set M}
  {𝔤 𝔥 : TimeOrientedLorentzianFieldOn I D} {S S' : Set M} {p : M} {γ : ℝ → M} {J : Set ℝ}
  {a b : ℝ}

/-- The *future domain of dependence* `D⁺_D(S)` of a set `S` in `D`: the points `p ∈ D` such that
every future causal curve in `D` that ends at `p` and is past-inextendible in `D` meets `S`. -/
def futureDomainOfDependenceIn (𝔤 : TimeOrientedLorentzianFieldOn I D) (S : Set M) : Set M :=
  {p | p ∈ D ∧ ∀ (γ : ℝ → M) (J : Set ℝ) (b : ℝ), IsGreatest J b → γ b = p →
    𝔤.IsFutureCausalCurveIn γ J → 𝔤.IsPastInextendibleIn γ J → ∃ x ∈ J, γ x ∈ S}

/-- The *past domain of dependence* `D⁻_D(S)` of a set `S` in `D`: the future domain of dependence
for the opposite field. -/
def pastDomainOfDependenceIn (𝔤 : TimeOrientedLorentzianFieldOn I D) (S : Set M) : Set M :=
  (-𝔤).futureDomainOfDependenceIn S

/-- The *domain of dependence* of a set `S` in `D`: the union of the future and the past domain of
dependence. -/
def domainOfDependenceIn (𝔤 : TimeOrientedLorentzianFieldOn I D) (S : Set M) : Set M :=
  𝔤.futureDomainOfDependenceIn S ∪ 𝔤.pastDomainOfDependenceIn S

/-- Unfolding of the definition of the future domain of dependence. -/
theorem mem_futureDomainOfDependenceIn_iff :
    p ∈ 𝔤.futureDomainOfDependenceIn S ↔ p ∈ D ∧ ∀ (γ : ℝ → M) (J : Set ℝ) (b : ℝ),
      IsGreatest J b → γ b = p → 𝔤.IsFutureCausalCurveIn γ J → 𝔤.IsPastInextendibleIn γ J →
        ∃ x ∈ J, γ x ∈ S :=
  Iff.rfl

/-- The future domain of dependence for the opposite field is the past domain of dependence. -/
@[simp]
theorem futureDomainOfDependenceIn_neg :
    (-𝔤).futureDomainOfDependenceIn S = 𝔤.pastDomainOfDependenceIn S :=
  (rfl)

/-- The past domain of dependence for the opposite field is the future domain of dependence. -/
@[simp]
theorem pastDomainOfDependenceIn_neg :
    (-𝔤).pastDomainOfDependenceIn S = 𝔤.futureDomainOfDependenceIn S := by
  rw [← futureDomainOfDependenceIn_neg, neg_neg]

/-- A point lies in the domain of dependence iff it lies in the future or in the past one. -/
theorem mem_domainOfDependenceIn_iff :
    p ∈ 𝔤.domainOfDependenceIn S ↔
      p ∈ 𝔤.futureDomainOfDependenceIn S ∨ p ∈ 𝔤.pastDomainOfDependenceIn S :=
  Iff.rfl

/-- The domain of dependence is the same for the opposite field. -/
@[simp]
theorem domainOfDependenceIn_neg : (-𝔤).domainOfDependenceIn S = 𝔤.domainOfDependenceIn S := by
  ext p
  simp [mem_domainOfDependenceIn_iff, or_comm]

/-! ### Formal laws -/

/-- The future domain of dependence in `D` is a subset of `D`. -/
theorem futureDomainOfDependenceIn_subset : 𝔤.futureDomainOfDependenceIn S ⊆ D :=
  fun _ hp ↦ hp.1

/-- The past domain of dependence in `D` is a subset of `D`. -/
theorem pastDomainOfDependenceIn_subset : 𝔤.pastDomainOfDependenceIn S ⊆ D :=
  futureDomainOfDependenceIn_subset

/-- The domain of dependence in `D` is a subset of `D`. -/
theorem domainOfDependenceIn_subset : 𝔤.domainOfDependenceIn S ⊆ D :=
  union_subset futureDomainOfDependenceIn_subset pastDomainOfDependenceIn_subset

/-- The points of `S` in `D` lie in the future domain of dependence of `S`. -/
theorem inter_subset_futureDomainOfDependenceIn : S ∩ D ⊆ 𝔤.futureDomainOfDependenceIn S :=
  fun _ hp ↦ ⟨hp.2, fun _ _ b hb hγ _ _ ↦ ⟨b, hb.1, hγ ▸ hp.1⟩⟩

/-- The points of `S` in `D` lie in the past domain of dependence of `S`. -/
theorem inter_subset_pastDomainOfDependenceIn : S ∩ D ⊆ 𝔤.pastDomainOfDependenceIn S :=
  inter_subset_futureDomainOfDependenceIn

/-- The points of `S` in `D` lie in the domain of dependence of `S`. -/
theorem inter_subset_domainOfDependenceIn : S ∩ D ⊆ 𝔤.domainOfDependenceIn S :=
  inter_subset_futureDomainOfDependenceIn.trans subset_union_left

variable (𝔤) in
/-- **The future domain of dependence is monotone** in the set. -/
theorem futureDomainOfDependenceIn_mono : Monotone 𝔤.futureDomainOfDependenceIn :=
  fun _ _ h _ hp ↦ ⟨hp.1, fun γ J b hb hγ hc hi ↦
    (hp.2 γ J b hb hγ hc hi).imp fun _ hx ↦ ⟨hx.1, h hx.2⟩⟩

variable (𝔤) in
/-- The past domain of dependence is monotone in the set. -/
theorem pastDomainOfDependenceIn_mono : Monotone 𝔤.pastDomainOfDependenceIn :=
  (-𝔤).futureDomainOfDependenceIn_mono

variable (𝔤) in
/-- The domain of dependence is monotone in the set. -/
theorem domainOfDependenceIn_mono : Monotone 𝔤.domainOfDependenceIn := fun _ _ h ↦
  union_subset_union (𝔤.futureDomainOfDependenceIn_mono h) (𝔤.pastDomainOfDependenceIn_mono h)

/-- The future domain of dependence in `D` only depends on the points of the set in `D`. -/
@[simp]
theorem futureDomainOfDependenceIn_inter :
    𝔤.futureDomainOfDependenceIn (S ∩ D) = 𝔤.futureDomainOfDependenceIn S :=
  (𝔤.futureDomainOfDependenceIn_mono inter_subset_left).antisymm fun _ hp ↦
    ⟨hp.1, fun γ J b hb hγ hc hi ↦
      (hp.2 γ J b hb hγ hc hi).imp fun _ hx ↦ ⟨hx.1, hx.2, hc.mapsTo hx.1⟩⟩

/-- The past domain of dependence in `D` only depends on the points of the set in `D`. -/
@[simp]
theorem pastDomainOfDependenceIn_inter :
    𝔤.pastDomainOfDependenceIn (S ∩ D) = 𝔤.pastDomainOfDependenceIn S :=
  futureDomainOfDependenceIn_inter

/-- The domain of dependence in `D` only depends on the points of the set in `D`. -/
@[simp]
theorem domainOfDependenceIn_inter :
    𝔤.domainOfDependenceIn (S ∩ D) = 𝔤.domainOfDependenceIn S := by
  ext p
  simp [mem_domainOfDependenceIn_iff]

/-- The future domain of dependence of `D` in `D` is `D`. -/
@[simp]
theorem futureDomainOfDependenceIn_eq_self : 𝔤.futureDomainOfDependenceIn D = D :=
  futureDomainOfDependenceIn_subset.antisymm fun _ hp ↦
    inter_subset_futureDomainOfDependenceIn ⟨hp, hp⟩

/-- The past domain of dependence of `D` in `D` is `D`. -/
@[simp]
theorem pastDomainOfDependenceIn_eq_self : 𝔤.pastDomainOfDependenceIn D = D :=
  futureDomainOfDependenceIn_eq_self

/-- The domain of dependence of `D` in `D` is `D`. -/
@[simp]
theorem domainOfDependenceIn_eq_self : 𝔤.domainOfDependenceIn D = D :=
  domainOfDependenceIn_subset.antisymm fun _ hp ↦ inter_subset_domainOfDependenceIn ⟨hp, hp⟩

/-- **The future domain of dependence is idempotent**: `D⁺_D(D⁺_D(S)) = D⁺_D(S)`. -/
@[simp]
theorem futureDomainOfDependenceIn_idem :
    𝔤.futureDomainOfDependenceIn (𝔤.futureDomainOfDependenceIn S) =
      𝔤.futureDomainOfDependenceIn S := by
  refine Subset.antisymm (fun p hp ↦ ⟨hp.1, fun γ J b hb hγ hc hi ↦ ?_⟩) fun p hp ↦
    inter_subset_futureDomainOfDependenceIn ⟨hp, hp.1⟩
  obtain ⟨x, hx, hxS⟩ := hp.2 γ J b hb hγ hc hi
  obtain ⟨y, hy, hyS⟩ := hxS.2 γ (J ∩ Iic x) x ⟨⟨hx, self_mem_Iic⟩, fun _ h ↦ h.2⟩ rfl
    (hc.inter_Iic x) ((isPastInextendibleIn_inter_Iic_iff hx).2 hi)
  exact ⟨y, hy.1, hyS⟩

/-- The past domain of dependence is idempotent. -/
@[simp]
theorem pastDomainOfDependenceIn_idem :
    𝔤.pastDomainOfDependenceIn (𝔤.pastDomainOfDependenceIn S) = 𝔤.pastDomainOfDependenceIn S :=
  futureDomainOfDependenceIn_idem

/-- **Going back along a curve that misses `S`.** If a future causal curve in `D` on `[a, b]`
ends in the future domain of dependence of `S` and misses `S`, then it starts there. -/
theorem IsFutureCausalCurveIn.mem_futureDomainOfDependenceIn
    (h : 𝔤.IsFutureCausalCurveIn γ (Icc a b)) (hab : a ≤ b)
    (hb : γ b ∈ 𝔤.futureDomainOfDependenceIn S) (hS : ∀ x ∈ Icc a b, γ x ∉ S) :
    γ a ∈ 𝔤.futureDomainOfDependenceIn S := by
  refine ⟨h.mapsTo (left_mem_Icc.2 hab), fun δ J c hc hδ hcurve hinext ↦ ?_⟩
  have ha := isLeast_Icc hab
  -- Follow `δ` up to `γ a`, and then `γ` up to `γ b`.
  have hgreatest : IsGreatest (J ∪ (fun x ↦ x + (c - a)) '' Icc a b) (b + (c - a)) := by
    refine ⟨Or.inr ⟨b, right_mem_Icc.2 hab, rfl⟩, ?_⟩
    rintro x (hx | ⟨y, hy, rfl⟩)
    · linarith [hc.2 hx]
    · simpa using hy.2
  have hend : (if b + (c - a) ≤ c then δ (b + (c - a)) else γ (b + (c - a) + (a - c))) = γ b := by
    rw [add_assoc, sub_add_sub_cancel', sub_self, add_zero]
    refine ite_eq_right_iff.2 fun hbc ↦ ?_
    obtain rfl : a = b := le_antisymm hab (by linarith)
    simpa using hδ
  have hstart : (fun x ↦ x + (c - a)) '' Icc a b ⊆ Ici c := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_Ici.2 (by linarith [hy.1])
  obtain ⟨x, hx, hxS⟩ := hb.2 _ _ _ hgreatest hend (hcurve.if_le_add h hc ha hδ)
    (hinext.if_le hc hstart)
  by_cases hxc : x ≤ c
  · rw [ite_eq_left hxc] at hxS
    refine ⟨x, hx.resolve_right fun ⟨y, hy, hyx⟩ ↦ ?_, hxS⟩
    obtain rfl : x = c := le_antisymm hxc (hstart ⟨y, hy, hyx⟩)
    exact hS a (left_mem_Icc.2 hab) (hδ ▸ hxS)
  · obtain ⟨y, hy, rfl⟩ := hx.resolve_left fun hx ↦ hxc (hc.2 hx)
    rw [ite_eq_right hxc, add_assoc, sub_add_sub_cancel', sub_self, add_zero] at hxS
    exact (hS y hy hxS).elim

/-- **Going forward along a curve that misses `S`.** If a future causal curve in `D` on `[a, b]`
starts in the past domain of dependence of `S` and misses `S`, then it ends there. -/
theorem IsFutureCausalCurveIn.mem_pastDomainOfDependenceIn
    (h : 𝔤.IsFutureCausalCurveIn γ (Icc a b)) (hab : a ≤ b)
    (ha : γ a ∈ 𝔤.pastDomainOfDependenceIn S) (hS : ∀ x ∈ Icc a b, γ x ∉ S) :
    γ b ∈ 𝔤.pastDomainOfDependenceIn S := by
  have hneg := h.neg_comp_neg
  rw [neg_Icc] at hneg
  simpa using hneg.mem_futureDomainOfDependenceIn (S := S) (neg_le_neg hab) (by simpa using ha)
    fun x hx ↦ hS (-x) ⟨le_neg.2 hx.2, neg_le.2 hx.1⟩

/-! ### Dependence on the field -/

/-- **The future domain of dependence depends only on the future-directed causal vectors** of the
field. -/
theorem futureDomainOfDependenceIn_congr_field
    (h : ∀ x ∈ D, ∀ v : TangentSpace I x, 𝔤.IsFutureCausal v ↔ 𝔥.IsFutureCausal v) :
    𝔤.futureDomainOfDependenceIn S = 𝔥.futureDomainOfDependenceIn S := by
  ext p
  simp only [mem_futureDomainOfDependenceIn_iff, isFutureCausalCurveIn_congr_field h,
    isPastInextendibleIn_congr_field h]

/-- The past domain of dependence depends only on the future-directed causal vectors of the field.
-/
theorem pastDomainOfDependenceIn_congr_field
    (h : ∀ x ∈ D, ∀ v : TangentSpace I x, 𝔤.IsFutureCausal v ↔ 𝔥.IsFutureCausal v) :
    𝔤.pastDomainOfDependenceIn S = 𝔥.pastDomainOfDependenceIn S :=
  futureDomainOfDependenceIn_congr_field fun x hx v ↦ by
    rw [isFutureCausal_neg_iff, isFutureCausal_neg_iff, h x hx]

/-- The domain of dependence depends only on the future-directed causal vectors of the field. -/
theorem domainOfDependenceIn_congr_field
    (h : ∀ x ∈ D, ∀ v : TangentSpace I x, 𝔤.IsFutureCausal v ↔ 𝔥.IsFutureCausal v) :
    𝔤.domainOfDependenceIn S = 𝔥.domainOfDependenceIn S :=
  congrArg₂ (· ∪ ·) (futureDomainOfDependenceIn_congr_field h)
    (pastDomainOfDependenceIn_congr_field h)

/-- **Conformal invariance, and independence of the time field.** The future domain of dependence
does not change if the form is multiplied by a positive function and the time field is replaced by
one that pairs negatively with it. -/
theorem futureDomainOfDependenceIn_eq_of_form_eq_smul {c : D → ℝ} (hc : ∀ x, 0 < c x)
    (hform : ∀ x, 𝔥.form x = c x • 𝔤.form x)
    (hT : ∀ x, 𝔤.form x (𝔤.timeField x) (𝔥.timeField x) < 0) :
    𝔥.futureDomainOfDependenceIn S = 𝔤.futureDomainOfDependenceIn S :=
  futureDomainOfDependenceIn_congr_field fun _ hx _ ↦
    isFutureCausal_iff_of_form_eq_smul hx (hc _) (hform _) (hT _)

/-- Conformal invariance of the past domain of dependence, and its independence of the time field.
-/
theorem pastDomainOfDependenceIn_eq_of_form_eq_smul {c : D → ℝ} (hc : ∀ x, 0 < c x)
    (hform : ∀ x, 𝔥.form x = c x • 𝔤.form x)
    (hT : ∀ x, 𝔤.form x (𝔤.timeField x) (𝔥.timeField x) < 0) :
    𝔥.pastDomainOfDependenceIn S = 𝔤.pastDomainOfDependenceIn S :=
  pastDomainOfDependenceIn_congr_field fun _ hx _ ↦
    isFutureCausal_iff_of_form_eq_smul hx (hc _) (hform _) (hT _)

/-- Conformal invariance of the domain of dependence, and its independence of the time field. -/
theorem domainOfDependenceIn_eq_of_form_eq_smul {c : D → ℝ} (hc : ∀ x, 0 < c x)
    (hform : ∀ x, 𝔥.form x = c x • 𝔤.form x)
    (hT : ∀ x, 𝔤.form x (𝔤.timeField x) (𝔥.timeField x) < 0) :
    𝔥.domainOfDependenceIn S = 𝔤.domainOfDependenceIn S :=
  domainOfDependenceIn_congr_field fun _ hx _ ↦
    isFutureCausal_iff_of_form_eq_smul hx (hc _) (hform _) (hT _)

/-- **The past domain of dependence, by future causal curves.** A point `p ∈ D` lies in the past
domain of dependence of `S` iff every future causal curve in `D` that starts at `p`, and whose
reversal is past-inextendible in `D` for the opposite field, meets `S`. -/
theorem mem_pastDomainOfDependenceIn_iff :
    p ∈ 𝔤.pastDomainOfDependenceIn S ↔ p ∈ D ∧ ∀ (γ : ℝ → M) (J : Set ℝ) (a : ℝ),
      IsLeast J a → γ a = p → 𝔤.IsFutureCausalCurveIn γ J →
        (-𝔤).IsPastInextendibleIn (fun x ↦ γ (-x)) (-J) → ∃ x ∈ J, γ x ∈ S := by
  rw [← futureDomainOfDependenceIn_neg, mem_futureDomainOfDependenceIn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h γ J a ha hγ hc hi ↦ ?_, fun h γ J b hb hγ hc hi ↦ ?_⟩
  · obtain ⟨x, hx, hxS⟩ := h _ (-J) (-a)
      ⟨by simpa using ha.1, fun x hx ↦ le_neg.2 (ha.2 hx)⟩ (by simpa) hc.neg_comp_neg hi
    exact ⟨-x, hx, hxS⟩
  · obtain ⟨x, hx, hxS⟩ := h (fun x ↦ γ (-x)) (-J) (-b)
      ⟨by simpa using hb.1, fun x hx ↦ neg_le.2 (hb.2 hx)⟩ (by simpa)
      (by simpa using hc.neg_comp_neg) (by simpa using hi)
    exact ⟨-x, hx, hxS⟩

end TauCeti.Manifold.TimeOrientedLorentzianFieldOn

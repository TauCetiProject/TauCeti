/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Equivalence
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.IntervalCompression
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Gauge
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Global gauges of rough principal bundles

In dimension `d ≥ 3`, every `G^{2,d/2}_loc` bundle on a ball, or on the whole space, is trivial: it
has a global gauge. More generally this holds on every open set `X` with a `C²` diffeomorphism `χ`
onto a finite-dimensional vector space.

The transition maps are of critical regularity and need not be continuous, so this does not follow
from the triviality of topological bundles on contractible spaces. The proof patches local gauges in
the coordinates `χ`, with `ClosedSubgroup.RoughBundle.IsGaugeOn.exists_sup`.

* A coordinate box whose sides are short enough lies in one member of the cover, so there is a gauge
  over it. Here this is needed only within a fixed bounded box.
* A box which is long in the coordinate `j` is the union of a shorter one, `V`, and of a box `W₂` of
  short side `j`. A map which compresses the coordinate `j`, and fixes the others, sends `W₂` into
  its intersection with a slightly longer box than `V`, and fixes the points of `V`. So the gauges
  patch. In this way there are gauges over boxes that are long in more and more coordinates.
* The box `(-(m + 2), m + 2)^d` is sent by a compression of all the coordinates into
  `(-(m + 1), m + 1)^d`, with the points of `[-m, m]^d` fixed. So the gauges over these boxes patch
  to one over `X`.

## Main results

* `ClosedSubgroup.RoughBundle.isEquivalent_trivial_of_chart`: triviality on an open set
  diffeomorphic to a vector space.
* `ClosedSubgroup.RoughBundle.isEquivalent_trivial_of_ball`,
  `ClosedSubgroup.RoughBundle.isEquivalent_trivial_of_top`: triviality on balls and on `E`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace ClosedSubgroup.RoughBundle

universe w₁ w₂

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  {ι : Type*}

/-! ### Coordinate boxes -/

section Chart

variable [Finite ι]

/-- The open subset of the source of `χ` where the coordinate `χ x i` lies in `(l i, u i)`. -/
private def box (χ : OpenPartialHomeomorph E (ι → ℝ)) (l u : ι → ℝ) : Opens E :=
  ⟨χ.source ∩ χ ⁻¹' univ.pi fun i => Ioo (l i) (u i),
    χ.isOpen_inter_preimage (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)⟩

private theorem mem_box {χ : OpenPartialHomeomorph E (ι → ℝ)} {l u : ι → ℝ} {x : E} :
    x ∈ box χ l u ↔ x ∈ χ.source ∧ ∀ i, χ x i ∈ Ioo (l i) (u i) := by
  simp [box, ← SetLike.mem_coe]

/-- A box is covered by two boxes whose ranges in the coordinate `j` overlap. -/
private theorem box_le_sup [DecidableEq ι] {χ : OpenPartialHomeomorph E (ι → ℝ)} {l u : ι → ℝ}
    (j : ι) {a b : ℝ} (hab : a < b) :
    box χ l u ≤ box χ l (Function.update u j b) ⊔ box χ (Function.update l j a) u := by
  intro x hx
  have hx' := mem_box.1 hx
  rcases lt_or_ge (χ x j) b with hj | hj
  · refine Opens.mem_sup.2 (.inl (mem_box.2 ⟨hx'.1, fun i => ?_⟩))
    rcases eq_or_ne i j with rfl | hi
    · simpa using ⟨(hx'.2 i).1, hj⟩
    · simpa [hi] using hx'.2 i
  · refine Opens.mem_sup.2 (.inr (mem_box.2 ⟨hx'.1, fun i => ?_⟩))
    rcases eq_or_ne i j with rfl | hi
    · simpa using ⟨hab.trans_le hj, (hx'.2 i).2⟩
    · simpa [hi] using hx'.2 i

/-- The map which applies `φ i` to the coordinate `i` in the chart `χ`. -/
private def coordMap (χ : OpenPartialHomeomorph E (ι → ℝ)) (φ : ι → ℝ → ℝ) (x : E) : E :=
  χ.symm (Pi.map φ (χ x))

variable {χ : OpenPartialHomeomorph E (ι → ℝ)} {φ : ι → ℝ → ℝ}

private theorem coordMap_mem_box (ht : χ.target = univ) {l u : ι → ℝ} {x : E}
    (h : ∀ i, φ i (χ x i) ∈ Ioo (l i) (u i)) : coordMap χ φ x ∈ box χ l u :=
  mem_box.2 ⟨χ.map_target (ht ▸ mem_univ _), fun i => by
    rw [coordMap, χ.right_inv (ht ▸ mem_univ _)]
    exact h i⟩

omit [Finite ι] in
private theorem coordMap_eq_self {x : E} (hx : x ∈ χ.source) (h : ∀ i, φ i (χ x i) = χ x i) :
    coordMap χ φ x = x := by
  rw [coordMap, show Pi.map φ (χ x) = χ x from funext h, χ.left_inv hx]

end Chart

section Smooth

variable [NormedSpace ℝ E] [Fintype ι] {χ : OpenPartialHomeomorph E (ι → ℝ)} {φ : ι → ℝ → ℝ}

private theorem contDiffOn_coordMap (hχ : ContDiffOn ℝ 2 χ χ.source) (hχ' : ContDiff ℝ 2 χ.symm)
    (hφ : ∀ i, ContDiff ℝ 2 (φ i)) : ContDiffOn ℝ 2 (coordMap χ φ) χ.source :=
  have h : ContDiff ℝ 2 (Pi.map φ) := contDiff_pi.2 fun i =>
    (hφ i).comp (contDiff_apply ℝ (fun _ => ℝ) i)
  hχ'.comp_contDiffOn (h.comp_contDiffOn hχ)

private theorem det_fderiv_coordMap_ne_zero [FiniteDimensional ℝ E] (ht : χ.target = univ)
    (hχ : ContDiffOn ℝ 2 χ χ.source) (hχ' : ContDiff ℝ 2 χ.symm) (hφ : ∀ i t, deriv (φ i) t ≠ 0)
    {x : E} (hx : x ∈ χ.source) : (fderiv ℝ (coordMap χ φ) x).det ≠ 0 := by
  have hφd : DifferentiableAt ℝ (Pi.map φ) (χ x) := differentiableAt_pi.2 fun i =>
    (differentiableAt_of_deriv_ne_zero (hφ i (χ x i))).comp (χ x) (differentiableAt_apply i _)
  have hχd : DifferentiableAt ℝ χ x :=
    (hχ.differentiableOn two_ne_zero).differentiableAt (χ.open_source.mem_nhds hx)
  have hfd := ((hχ'.differentiable two_ne_zero _).hasFDerivAt.comp x
    (hφd.hasFDerivAt.comp x hχd.hasFDerivAt)).fderiv
  rw [show coordMap χ φ = χ.symm ∘ Pi.map φ ∘ χ from rfl, hfd]
  refine ((χ.symm.isInvertible_fderiv_of_contDiffOn (n := 2) hχ'.contDiffOn
    (by simpa using hχ) two_ne_zero (by simp [ht])).comp
      ((TauCeti.isInvertible_fderiv_piMap fun i => by
        rw [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
        exact hφ i _).comp
        (χ.isInvertible_fderiv_of_contDiffOn hχ hχ'.contDiffOn two_ne_zero hx))).det_ne_zero

end Smooth

/-! ### Gauges over boxes -/

variable [MeasurableSpace E] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {X : Opens E}
  {μ : Measure E} [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

section Box

variable {P : RoughBundle.{w₁} G X μ} {χ : OpenPartialHomeomorph E (ι → ℝ)}

/-- Within a bounded region of coordinates, there is a gauge over each box with short sides: it
lies in one member of the cover. -/
private theorem exists_pos_forall_isGaugeOn_box [Finite ι] (P : RoughBundle.{w₁} G X μ)
    (hs : χ.source = X) (ht : χ.target = univ) (L U : ι → ℝ) :
    ∃ δ > 0, ∀ l u : ι → ℝ, L ≤ l → u ≤ U →
      (∀ i, u i - l i ≤ δ) → ∃ T, P.IsGaugeOn (box χ l u) T := by
  have := Fintype.ofFinite ι
  have hcont : Continuous χ.symm := by
    simpa [continuousOn_univ, ht] using χ.continuousOn_symm
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := L) (b := U))
    (fun i => (P.cover i).isOpen.preimage hcont) fun y _ => mem_iUnion.2
      (P.exists_mem_cover (hs.subset (χ.map_target (ht ▸ mem_univ y))))
  refine ⟨δ, hδ, fun l u hl hu hlu => ?_⟩
  rcases (box χ l u : Set E).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [Opens.coe_eq_empty.1 he]
    exact ⟨0, P.isGaugeOn_bot 0⟩
  · have hx' := (mem_box.1 hx).2
    obtain ⟨a, ha⟩ := h (χ x)
      ⟨fun i => (hl i).trans (hx' i).1.le, fun i => (hx' i).2.le.trans (hu i)⟩
    refine ⟨_, (P.isGaugeOn_transition a).mono fun y hy => ?_⟩
    have hy' := mem_box.1 hy
    have hball : χ y ∈ Metric.ball (χ x) δ := (dist_pi_lt_iff hδ).2 fun i => by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hlu i, (hx' i).1, (hx' i).2, (hy'.2 i).1, (hy'.2 i).2]
    simpa [χ.left_inv hy'.1] using ha hball

variable [Fintype ι] [μ.IsAddHaarMeasure]

/-- Gauges over two boxes patch, if compressions of the coordinates send the second into the first
and fix the points of `V`. -/
private theorem exists_isGaugeOn_sup_box (hd : 3 ≤ finrank ℝ E) (hs : χ.source = X)
    (ht : χ.target = univ) (hχ : ContDiffOn ℝ 2 χ χ.source) (hχ' : ContDiff ℝ 2 χ.symm)
    {l₁ u₁ l₂ u₂ : ι → ℝ} (h₁ : ∃ T, P.IsGaugeOn (box χ l₁ u₁) T)
    (h₂ : ∃ T, P.IsGaugeOn (box χ l₂ u₂) T) {V : Opens E} (hV : V ≤ box χ l₁ u₁) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (hφ' : ∀ i t, deriv (φ i) t ≠ 0)
    (hmaps : ∀ i, MapsTo (φ i) (Ioo (l₂ i) (u₂ i)) (Ioo (l₁ i) (u₁ i) ∩ Ioo (l₂ i) (u₂ i)))
    (hid : ∀ x ∈ V, x ∈ box χ l₂ u₂ → ∀ i, φ i (χ x i) = χ x i) :
    ∃ T, P.IsGaugeOn (V ⊔ box χ l₂ u₂) T := by
  obtain ⟨T₁, h₁⟩ := h₁
  obtain ⟨T₂, h₂⟩ := h₂
  have hsub : (box χ l₂ u₂ : Set E) ⊆ χ.source := fun x hx => (mem_box.1 hx).1
  obtain ⟨T, hT, -⟩ := h₁.exists_sup h₂ hd hV (hsub.trans hs.subset)
    ((contDiffOn_coordMap hχ hχ' hφ).mono hsub)
    (fun x hx => det_fderiv_coordMap_ne_zero ht hχ hχ' hφ' (hsub hx))
    (fun x hx => ⟨coordMap_mem_box ht fun i => (hmaps i ((mem_box.1 hx).2 i)).1,
      coordMap_mem_box ht fun i => (hmaps i ((mem_box.1 hx).2 i)).2⟩)
    fun x hxV hx => coordMap_eq_self (hsub hx) (hid x hxV hx)
  exact ⟨T, hT⟩

/-- One step of the elongation of a box in the coordinate `j`. If there are gauges over the box
with upper end `u j - η`, and over the box with lower end `u j - 2 η`, then there is one over the
whole box. -/
private theorem exists_isGaugeOn_box_of_update [DecidableEq ι] (hd : 3 ≤ finrank ℝ E)
    (hs : χ.source = X) (ht : χ.target = univ) (hχ : ContDiffOn ℝ 2 χ χ.source)
    (hχ' : ContDiff ℝ 2 χ.symm) {l u : ι → ℝ} (j : ι) {η : ℝ} (hη : 0 < η)
    (hl : l j ≤ u j - 2 * η)
    (h₁ : ∃ T, P.IsGaugeOn (box χ l (Function.update u j (u j - η))) T)
    (h₂ : ∃ T, P.IsGaugeOn (box χ (Function.update l j (u j - 2 * η)) u) T) :
    ∃ T, P.IsGaugeOn (box χ l u) T := by
  obtain ⟨φ, hφ, hφ', hid, hmaps⟩ := TauCeti.exists_contDiff_deriv_pos_eqOn_Iic_mapsTo_Iio
    (b := u j - 3 / 2 * η) (b' := u j - η) (by linarith) (u j)
  have hmono := strictMono_of_deriv_pos hφ'
  have hcompress {t : ℝ} (ht : t ∈ Ioo (u j - 2 * η) (u j)) :
      u j - 2 * η < φ t ∧ φ t < u j - η :=
    ⟨(hid _ (mem_Iic.2 (by linarith))).symm.trans_lt (hmono ht.1), hmaps ht.2.le⟩
  -- `V` is the part of the box with coordinate `j` below `u j - 3 η / 2`.
  obtain ⟨T, hT⟩ := exists_isGaugeOn_sup_box hd hs ht hχ hχ' h₁ h₂
    (V := box χ l (Function.update u j (u j - 3 / 2 * η)))
    (φ := Function.update (fun _ => id) j φ)
    (fun x hx => mem_box.2 ⟨(mem_box.1 hx).1, fun i => by
      have := (mem_box.1 hx).2 i
      rcases eq_or_ne i j with rfl | hi
      · simp only [Function.update_self] at this ⊢
        exact ⟨this.1, by linarith [this.2]⟩
      · simpa [hi] using this⟩)
    (fun i => by
      rcases eq_or_ne i j with rfl | hi
      · simpa using contDiff_infty.1 hφ 2
      · simpa [hi] using contDiff_id)
    (fun i t => by
      rcases eq_or_ne i j with rfl | hi
      · simpa using (hφ' t).ne'
      · simp [hi])
    (fun i t hti => by
      rcases eq_or_ne i j with rfl | hi
      · simp only [Function.update_self] at hti ⊢
        have := hcompress hti
        exact ⟨⟨hl.trans_lt this.1, this.2⟩, this.1, by linarith [this.2]⟩
      · simpa [hi] using hti)
    fun x hxV _ i => by
      rcases eq_or_ne i j with rfl | hi
      · have h₁ := (mem_box.1 hxV).2 i
        simp only [Function.update_self] at h₁ ⊢
        exact hid _ h₁.2.le
      · simp [hi]
  exact ⟨T, hT.mono (box_le_sup j (by linarith))⟩

/-- There is a gauge over every coordinate box. -/
private theorem exists_isGaugeOn_box (hd : 3 ≤ finrank ℝ E) (P : RoughBundle.{w₁} G X μ)
    (hs : χ.source = X) (ht : χ.target = univ) (hχ : ContDiffOn ℝ 2 χ χ.source)
    (hχ' : ContDiff ℝ 2 χ.symm) (L U : ι → ℝ) : ∃ T, P.IsGaugeOn (box χ L U) T := by
  classical
  obtain ⟨δ, hδ, hsmall⟩ := P.exists_pos_forall_isGaugeOn_box hs ht L U
  -- Allow more and more coordinates in which the box is long.
  have key (s : Finset ι) : ∀ l u : ι → ℝ, L ≤ l → u ≤ U → (∀ i ∉ s, u i - l i ≤ δ) →
      ∃ T, P.IsGaugeOn (box χ l u) T := by
    induction s using Finset.induction_on with
    | empty => exact fun l u hl hu h => hsmall l u hl hu fun i => h i (Finset.notMem_empty i)
    | insert j s _ ih =>
      -- Elongate in the coordinate `j` by steps of `δ / 2`.
      have hstep (m : ℕ) : ∀ l u : ι → ℝ, L ≤ l → u ≤ U → (∀ i ∉ insert j s, u i - l i ≤ δ) →
          u j - l j ≤ δ + m * (δ / 2) → ∃ T, P.IsGaugeOn (box χ l u) T := by
        induction m with
        | zero =>
          intro l u hl hu h hj
          refine ih l u hl hu fun i hi => ?_
          rcases eq_or_ne i j with rfl | hij
          · simpa using hj
          · exact h i (by simp [hij, hi])
        | succ m ihm =>
          intro l u hl hu h hj
          rcases le_or_gt (u j - l j) δ with hle | hlt
          · refine ih l u hl hu fun i hi => ?_
            rcases eq_or_ne i j with rfl | hij
            · exact hle
            · exact h i (by simp [hij, hi])
          push_cast at hj
          refine exists_isGaugeOn_box_of_update hd hs ht hχ hχ' j (half_pos hδ) (by linarith)
            (ihm _ _ hl ?_ (fun i hi => ?_) ?_) (ih _ _ ?_ hu fun i hi => ?_)
          · exact update_le_iff.2 ⟨by linarith [hu j], fun i _ => hu i⟩
          · have hij : i ≠ j := fun hij => hi (by simp [hij])
            simpa [hij] using h i hi
          · simp only [Function.update_self]
            linarith
          · exact le_update_iff.2 ⟨by linarith [hl j], fun i _ => hl i⟩
          · rcases eq_or_ne i j with rfl | hij
            · simp only [Function.update_self]
              linarith
            · simpa [hij] using h i (by simp [hij, hi])
      intro l u hl hu h
      obtain ⟨m, hm⟩ := exists_nat_ge ((u j - l j - δ) / (δ / 2))
      exact hstep m l u hl hu h (by linarith [(div_le_iff₀ (half_pos hδ)).1 hm])
  exact key Finset.univ L U le_rfl le_rfl fun i hi => absurd (Finset.mem_univ i) hi

/-- There is a gauge over the source of a chart onto `ι → ℝ`. -/
private theorem exists_isGaugeOn_of_chart (hd : 3 ≤ finrank ℝ E) (P : RoughBundle.{w₁} G X μ)
    (hs : χ.source = X) (ht : χ.target = univ) (hχ : ContDiffOn ℝ 2 χ χ.source)
    (hχ' : ContDiff ℝ 2 χ.symm) : ∃ T, P.IsGaugeOn X T := by
  choose φ hφ hφ' hid hmaps using fun m : ℕ =>
    TauCeti.exists_contDiff_deriv_pos_eqOn_Icc_mapsTo_Ioo (a' := -(m + 1 : ℝ)) (a := -(m : ℝ))
      (b := (m : ℝ)) (b' := (m + 1 : ℝ)) (by linarith) (by linarith [m.cast_nonneg (α := ℝ)])
      (by linarith) (-(m + 1 + 1)) (m + 1 + 1)
  let V (m : ℕ) : Opens E := box χ (fun _ => -(m : ℝ)) fun _ => m
  let W (m : ℕ) : Opens E := box χ (fun _ => -(m + 1 : ℝ)) fun _ => m + 1
  have hsub (m : ℕ) : (W m : Set E) ⊆ χ.source := fun x hx => (mem_box.1 hx).1
  have hmem (m : ℕ) {x : E} (hx : x ∈ W (m + 1)) (i : ι) :
      φ m (χ x i) ∈ Ioo (-(m + 1 : ℝ)) (m + 1) := by
    have := (mem_box.1 hx).2 i
    push_cast at this
    exact hmaps m ⟨this.1.le, this.2.le⟩
  have hXV : X ≤ ⨆ m, V m := fun x hx => by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖χ x‖
    exact Opens.mem_iSup.2 ⟨m, mem_box.2 ⟨hs ▸ hx, fun i =>
      abs_lt.1 ((norm_le_pi_norm (χ x) i).trans_lt hm)⟩⟩
  obtain ⟨T, hT⟩ := exists_isGaugeOn_iSup_of_mapsTo (P := P) hd (V := V) (W := W)
    (Φ := fun m => coordMap χ fun _ => φ m)
    (fun k m hkm x hx => mem_box.2 ⟨(mem_box.1 hx).1, fun i => by
      have h : (k : ℝ) ≤ m := by exact_mod_cast hkm
      have := (mem_box.1 hx).2 i
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩)
    (fun m x hx => mem_box.2 ⟨(mem_box.1 hx).1, fun i => by
      have := (mem_box.1 hx).2 i
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩)
    (fun m => (hsub m).trans hs.subset) (fun m => P.exists_isGaugeOn_box hd hs ht hχ hχ' _ _)
    (fun m => (contDiffOn_coordMap hχ hχ' fun _ =>
      contDiff_infty.1 (hφ m) 2).mono (hsub _))
    (fun m x hx => det_fderiv_coordMap_ne_zero ht hχ hχ' (fun _ t => (hφ' m t).ne') (hsub _ hx))
    (fun m x hx => ⟨coordMap_mem_box ht (hmem m hx), coordMap_mem_box ht fun i => by
      have := hmem m hx i
      push_cast
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩)
    fun m x hxV _ => coordMap_eq_self (mem_box.1 hxV).1 fun i =>
      hid m _ (Ioo_subset_Icc_self ((mem_box.1 hxV).2 i))
  exact ⟨T, hT.mono hXV⟩

end Box

/-! ### Triviality -/

variable [μ.IsAddHaarMeasure]

/-- **Rough bundles on an open set diffeomorphic to a vector space are trivial.** In dimension
`d ≥ 3`, let `χ` be a `C²` diffeomorphism from `X` onto a finite-dimensional normed space `F`. Then
every `G^{2,d/2}_loc` bundle on `X` is equivalent to the trivial one. -/
theorem isEquivalent_trivial_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (P : RoughBundle.{w₁} G X μ) (hd : 3 ≤ finrank ℝ E)
    (χ : OpenPartialHomeomorph E F) (hs : χ.source = X) (ht : χ.target = univ)
    (hχ : ContDiffOn ℝ 2 χ X) (hχ' : ContDiff ℝ 2 χ.symm) :
    P.IsEquivalent (trivial.{w₂} G X μ) := by
  -- Compose `χ` with linear coordinates on `F`.
  let e := (finBasis ℝ F).equivFunL
  refine (isEquivalent_trivial_iff_exists_isGaugeOn hd).2 (P.exists_isGaugeOn_of_chart hd
    (χ := χ.trans e.toHomeomorph.toOpenPartialHomeomorph) ?_ ?_ ?_ ?_)
  · simpa using hs
  · simp [ht]
  · simpa [hs] using e.contDiff.comp_contDiffOn hχ
  · simpa using hχ'.comp e.symm.contDiff

/-- **Rough bundles on the whole space are trivial**, in dimension `d ≥ 3`. -/
theorem isEquivalent_trivial_of_top (P : RoughBundle.{w₁} G (⊤ : Opens E) μ)
    (hd : 3 ≤ finrank ℝ E) : P.IsEquivalent (trivial.{w₂} G ⊤ μ) :=
  P.isEquivalent_trivial_of_chart hd (.refl E) (by simp) (by simp)
    (by simpa using contDiff_id.contDiffOn) (by simpa using contDiff_id)

/-- **Rough bundles on a ball are trivial**, in dimension `d ≥ 3`. No bound on the transition maps
near the boundary of the ball is assumed. -/
theorem isEquivalent_trivial_of_ball {c : E} {r : ℝ}
    (P : RoughBundle.{w₁} G ⟨Metric.ball c r, Metric.isOpen_ball⟩ μ) (hd : 3 ≤ finrank ℝ E) :
    P.IsEquivalent (trivial.{w₂} G ⟨Metric.ball c r, Metric.isOpen_ball⟩ μ) := by
  rcases le_or_gt r 0 with hr | hr
  · refine (isEquivalent_trivial_iff_exists_isGaugeOn hd).2 ⟨0, (P.isGaugeOn_bot 0).mono ?_⟩
    exact fun x hx => by simp [Metric.ball_eq_empty.2 hr, ← SetLike.mem_coe] at hx
  · exact P.isEquivalent_trivial_of_chart hd (OpenPartialHomeomorph.univBall c r).symm
      (by simp [OpenPartialHomeomorph.univBall_target c hr]) (by simp)
      OpenPartialHomeomorph.contDiffOn_univBall_symm
      OpenPartialHomeomorph.contDiff_univBall

end ClosedSubgroup.RoughBundle

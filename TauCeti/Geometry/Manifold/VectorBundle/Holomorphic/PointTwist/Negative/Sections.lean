/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.Order
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Algebra.Order.Group.Multiset
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Images of iterated negative point twists

Multiplication by the canonical section sends a section of `E(-x)` to a section of `E`.
For analytic sections its image is the kernel of evaluation at `x`: division by a centred
coordinate lifts each section that vanishes at `x`. Iterating over a list gives an inclusion into
the original section space. Its image depends only on the multiset `D` of points and consists of
sections whose order at each point is at least its multiplicity. For `n • D` this bound is
`n * D.count z` at `z`, including identically zero germs. For the zero divisor the image is the whole
space of analytic sections, obtained as the range of the identity.

To apply this image calculation to the tensor-product bundle in the Serre duality argument, one
also needs a holomorphic isomorphism from the iterated point-twist core to `E ⊗ 𝒪(-D)` respecting
the inclusion. The line-bundle factor in that comparison is the signed-list `TauCeti.divisorCore`.

The inverse fibre maps come from `PointTwist.Negative.Basic`. The division argument uses the local
chart identities of `PointTwist.Negative.Order` and Mathlib's `AnalyticOnNhd.dslope`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.1.10.
-/

public noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E]

private theorem contMDiffAt_section_iff_contDiffAt_preferredChartReading
    {n : ℕ∞ω} {σ : ∀ y, E y} {x : X} :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) x ↔
      ContDiffAt ℂ n (preferredChartReading ℂ F σ x) (chartAt ℂ x x) :=
  (Bundle.contMDiffAt_section_iff x).trans contMDiffAt_iff_contDiffAt_comp_extChartAt_symm

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [VectorBundle ℂ F E]

/-- Division preserves analyticity at a point. Vanishing is required only when that point is
the twisting point. -/
theorem contMDiffAt_negPointTwistOfZero {x y : X} {σ : ∀ y, E y} (hσx : y = x → σ x = 0)
    (hσ : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (fun z ↦ TotalSpace.mk' F z (σ z)) y) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω
      (fun z ↦ TotalSpace.mk' F z (negPointTwistOfZero F x σ z)) y := by
  apply contMDiffAt_section_iff_contDiffAt_preferredChartReading.mpr
  have hs := contMDiffAt_section_iff_contDiffAt_preferredChartReading.mp hσ
  by_cases h : y = x
  · subst y
    obtain ⟨U, hU, ho, hx⟩ := eventually_nhds_iff.mp (hs.eventually (by simp))
    have ha : AnalyticOnNhd ℂ (preferredChartReading ℂ F σ x) U :=
      fun z hz ↦ (hU z hz).analyticAt
    have hd := ((ha.dslope (chartAt ℂ x x)).contDiffOn (n := ω) ho.uniqueDiffOn).contDiffAt
      (ho.mem_nhds hx)
    exact hd.congr_of_eventuallyEq
      (preferredChartReading_negPointTwistOfZero_eventuallyEq_dslope (hσx rfl))
  · exact hs.congr_of_eventuallyEq (preferredChartReading_negPointTwistOfZero_eventuallyEq_of_ne h)

/-- Dividing an analytic section vanishing at `x` by the local parameter preserves analyticity. -/
theorem contMDiff_negPointTwistOfZero {x : X} {σ : ∀ y, E y} (hσx : σ x = 0)
    (hσ : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (fun y ↦ TotalSpace.mk' F y (σ y))) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω
      (fun y ↦ TotalSpace.mk' F y (negPointTwistOfZero F x σ y)) :=
  fun y ↦ contMDiffAt_negPointTwistOfZero (fun _ ↦ hσx) (hσ y)

variable (F E) in
/-- The linear map on sections induced by inclusion of the negative point twist in `E`. -/
def negPointTwistInclusion {n : ℕ∞ω} (x : X) :
    Cₛ^n⟮𝓘(ℂ); F, (negPointTwistCore F E x).Fiber⟯ →ₗ[ℂ] Cₛ^n⟮𝓘(ℂ); F, E⟯ where
  toFun τ := ⟨fun y ↦ pointTwistDiv F E x y (τ y),
    contMDiff_negPointTwist_pointTwistDiv_section τ.contMDiff⟩
  map_add' s t := ContMDiffSection.ext fun z ↦ map_add (pointTwistDiv F E x z) (s z) (t z)
  map_smul' c s := ContMDiffSection.ext fun z ↦ map_smul (pointTwistDiv F E x z) c (s z)

/-- The inclusion applies the canonical fibre map at each point. -/
@[simp]
theorem negPointTwistInclusion_apply {n : ℕ∞ω} (x : X)
    (τ : Cₛ^n⟮𝓘(ℂ); F, (negPointTwistCore F E x).Fiber⟯) (y : X) :
    negPointTwistInclusion F E x τ y = pointTwistDiv F E x y (τ y) :=
  (rfl)

/-- A section is the image of `τ` exactly when it vanishes at `x` and divides back to `τ`. -/
theorem negPointTwistInclusion_eq_iff {n : ℕ∞ω} {x : X}
    {τ : Cₛ^n⟮𝓘(ℂ); F, (negPointTwistCore F E x).Fiber⟯} {s : Cₛ^n⟮𝓘(ℂ); F, E⟯} :
    negPointTwistInclusion F E x τ = s ↔ s x = 0 ∧ negPointTwistOfZero F x s = τ := by
  constructor
  · rintro rfl
    refine ⟨?_, negPointTwistOfZero_pointTwistDiv (τ := τ) (τ.contMDiff x).continuousAt⟩
    rw [negPointTwistInclusion_apply, pointTwistDiv_self]
    exact zero_apply _
  · rintro ⟨hx, he⟩
    refine ContMDiffSection.ext fun y ↦ ?_
    rw [negPointTwistInclusion_apply, ← he, pointTwistDiv_negPointTwistOfZero hx]

variable (F E) in
/-- Inclusion of a negative twist is injective on sections of every differentiability class. -/
theorem negPointTwistInclusion_injective {n : ℕ∞ω} (x : X) :
    Function.Injective (negPointTwistInclusion (n := n) F E x) := by
  intro σ τ h
  have hσ := (negPointTwistInclusion_eq_iff.mp h).2
  have hτ := (negPointTwistInclusion_eq_iff (τ := τ) |>.mp rfl).2
  exact ContMDiffSection.ext (congrFun (hσ.symm.trans hτ))

/-- An analytic section of `E` lies in the image of `E(-x)` exactly when it vanishes at `x`. -/
theorem mem_range_negPointTwistInclusion {x : X} {s : Cₛ^ω⟮𝓘(ℂ); F, E⟯} :
    s ∈ LinearMap.range (negPointTwistInclusion F E x) ↔ s x = 0 := by
  constructor
  · rintro ⟨τ, h⟩
    exact (negPointTwistInclusion_eq_iff.mp h).1
  · intro hs
    exact ⟨⟨negPointTwistOfZero F x s, contMDiff_negPointTwistOfZero hs s.contMDiff⟩,
      negPointTwistInclusion_eq_iff.mpr ⟨hs, rfl⟩⟩

/-- An analytic section comes from the negative point twist exactly when the order of its
preferred chart reading at the twisting point is at least one. -/
theorem mem_range_negPointTwistInclusion_iff_one_le_analyticOrderAt {x : X} {s : Cₛ^ω⟮𝓘(ℂ); F, E⟯} :
    s ∈ LinearMap.range (negPointTwistInclusion F E x) ↔
      1 ≤ analyticOrderAt (preferredChartReading ℂ F s x) (chartAt ℂ x x) := by
  have ha : AnalyticAt ℂ (preferredChartReading ℂ F s x) (chartAt ℂ x x) :=
    (contMDiffAt_section_iff_contDiffAt_preferredChartReading.mp (s.contMDiff x)).analyticAt
  rw [mem_range_negPointTwistInclusion, Order.one_le_iff_ne_zero, ha.analyticOrderAt_ne_zero,
    preferredChartReading_chartAt ℂ F _ (mem_chart_source ℂ x)]
  exact ((trivializationAt F E x).snd_apply_eq_zero_iff ℂ
    (v := TotalSpace.mk' F x (s x)) (mem_baseSet_trivializationAt F E x)).symm

/-- Inclusion raises the order of an analytic section in the preferred chart by one at the
twisting point and preserves it elsewhere. -/
theorem analyticOrderAt_preferredChartReading_negPointTwistInclusion [DecidableEq X]
    (x : X) (τ : Cₛ^ω⟮𝓘(ℂ); F, (negPointTwistCore F E x).Fiber⟯) (y : X) :
    analyticOrderAt (preferredChartReading ℂ F (negPointTwistInclusion F E x τ) y)
        (chartAt ℂ y y) =
      analyticOrderAt (preferredChartReading ℂ F τ y) (chartAt ℂ y y) + if x = y then 1 else 0 := by
  obtain ⟨hs, hτ⟩ := (negPointTwistInclusion_eq_iff (τ := τ)).mp rfl
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl]
    have ha : AnalyticAt ℂ (preferredChartReading ℂ F (negPointTwistInclusion F E x τ) x)
        (chartAt ℂ x x) :=
      (contMDiffAt_section_iff_contDiffAt_preferredChartReading.mp
        ((negPointTwistInclusion F E x τ).contMDiff x)).analyticAt
    rw [← analyticOrderAt_preferredChartReading_negPointTwistOfZero_add_one hs ha, hτ]
  · rw [ite_eq_right h, add_zero, ← analyticOrderAt_preferredChartReading_negPointTwistOfZero_of_ne
      (σ := ⇑(negPointTwistInclusion F E x τ)) (Ne.symm h), hτ]

variable (F E)

/-- Twist negatively at `x`, then at every point of the list from right to left. -/
@[expose] def iteratedNegPointTwistCore (x : X) : List X → VectorBundleCore ℂ X F (X × Bool)
  | [] => negPointTwistCore F E x
  | y :: l => negPointTwistCore F (iteratedNegPointTwistCore x l).Fiber y

/-- An empty list of further points leaves the twist at `x`. -/
@[simp]
theorem iteratedNegPointTwistCore_nil (x : X) :
    iteratedNegPointTwistCore F E x [] = negPointTwistCore F E x :=
  (rfl)

/-- Prepending `y` applies one more negative point twist. -/
theorem iteratedNegPointTwistCore_cons (x y : X) (l : List X) :
    iteratedNegPointTwistCore F E x (y :: l) =
      negPointTwistCore F (iteratedNegPointTwistCore F E x l).Fiber y :=
  (rfl)

/-- Over a `C^n` manifold, the iterated negative twist of a `C^n` vector bundle is `C^n`. -/
instance iteratedNegPointTwistCore.isContMDiff {n : ℕ∞ω} [IsManifold 𝓘(ℂ) n X]
    [ContMDiffVectorBundle n F E 𝓘(ℂ)] (x : X) (l : List X) :
    (iteratedNegPointTwistCore F E x l).IsContMDiff 𝓘(ℂ) n := by
  induction l with
  | nil => exact signedPointTwistCore.isContMDiff x false
  | cons y l ih =>
    exact signedPointTwistCore.isContMDiff (E := (iteratedNegPointTwistCore F E x l).Fiber)
      y false

/-- Compose the single-point inclusions, once for each occurrence of a point. -/
def iteratedNegPointTwistInclusion {n : ℕ∞ω} (x : X) : (l : List X) →
    Cₛ^n⟮𝓘(ℂ); F, (iteratedNegPointTwistCore F E x l).Fiber⟯ →ₗ[ℂ] Cₛ^n⟮𝓘(ℂ); F, E⟯
  | [] => negPointTwistInclusion F E x
  | y :: l => (iteratedNegPointTwistInclusion x l).comp
      (negPointTwistInclusion F (iteratedNegPointTwistCore F E x l).Fiber y)

/-- With no further twisting points, the inclusion is the one at the distinguished point. -/
@[simp] theorem iteratedNegPointTwistInclusion_nil {n : ℕ∞ω} (x : X) :
    iteratedNegPointTwistInclusion (n := n) F E x [] = negPointTwistInclusion (n := n) F E x :=
  (rfl)

/-- Adding a point composes its inclusion with that of the previous twists. -/
theorem iteratedNegPointTwistInclusion_cons {n : ℕ∞ω} (x y : X) (l : List X) :
    iteratedNegPointTwistInclusion (n := n) F E x (y :: l) =
      (iteratedNegPointTwistInclusion (n := n) F E x l).comp
        (negPointTwistInclusion F (iteratedNegPointTwistCore F E x l).Fiber y) :=
  (rfl)

/-- The successive point inclusions give an injection on sections. -/
theorem iteratedNegPointTwistInclusion_injective {n : ℕ∞ω} (x : X) (l : List X) :
    Function.Injective (iteratedNegPointTwistInclusion (n := n) F E x l) := by
  induction l with
  | nil =>
    rw [iteratedNegPointTwistInclusion_nil]
    exact negPointTwistInclusion_injective F E x
  | cons y l ih =>
    rw [iteratedNegPointTwistInclusion_cons]
    exact ih.comp (negPointTwistInclusion_injective F (iteratedNegPointTwistCore F E x l).Fiber y)

variable {F E}

/-- In each preferred chart, the iterated inclusion raises the order of an analytic section by
the multiplicity of the twisting point in the divisor. -/
theorem analyticOrderAt_preferredChartReading_iteratedNegPointTwistInclusion [DecidableEq X]
    (x : X) (l : List X) (τ : Cₛ^ω⟮𝓘(ℂ); F, (iteratedNegPointTwistCore F E x l).Fiber⟯)
    (z : X) :
    analyticOrderAt (preferredChartReading ℂ F (iteratedNegPointTwistInclusion F E x l τ) z)
        (chartAt ℂ z z) =
      analyticOrderAt (preferredChartReading ℂ F τ z) (chartAt ℂ z z) + (x :: l).count z := by
  induction l with
  | nil =>
    refine (analyticOrderAt_preferredChartReading_negPointTwistInclusion
      (F := F) (E := E) x τ z).trans ?_
    congr 1
    simp only [List.count_singleton, beq_iff_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  | cons y l ih =>
    -- The new source is the twist of the preceding core, by `iteratedNegPointTwistCore_cons`.
    let σ : Cₛ^ω⟮𝓘(ℂ); F,
        (negPointTwistCore F (iteratedNegPointTwistCore F E x l).Fiber y).Fiber⟯ := τ
    have hi := ih (negPointTwistInclusion F (iteratedNegPointTwistCore F E x l).Fiber y σ)
    rw [analyticOrderAt_preferredChartReading_negPointTwistInclusion] at hi
    refine hi.trans ?_
    change _ = analyticOrderAt (preferredChartReading ℂ F σ z) (chartAt ℂ z z) + _
    rw [(List.Perm.swap y x l).count_eq]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_assoc, add_left_comm, add_comm]

/-- The image of a nonempty sequence of point inclusions consists of the analytic sections whose
orders in the preferred charts dominate the multiplicities of the points. -/
theorem mem_range_iteratedNegPointTwistInclusion [DecidableEq X]
    {x : X} {l : List X} {s : Cₛ^ω⟮𝓘(ℂ); F, E⟯} :
    s ∈ LinearMap.range (iteratedNegPointTwistInclusion F E x l) ↔
      ∀ z, (x :: l).count z ≤ analyticOrderAt (preferredChartReading ℂ F s z) (chartAt ℂ z z) := by
  constructor
  · rintro ⟨τ, rfl⟩ z
    rw [analyticOrderAt_preferredChartReading_iteratedNegPointTwistInclusion]
    exact le_add_self
  · intro h
    induction l with
    | nil =>
      exact mem_range_negPointTwistInclusion_iff_one_le_analyticOrderAt.mpr (by simpa using h x)
    | cons y l ih =>
      have hsub := (List.sublist_cons_self y l).cons_cons x
      obtain ⟨τ, rfl⟩ := ih fun z ↦ (Nat.cast_le.mpr (hsub.count_le z)).trans (h z)
      have hy := h y
      rw [(List.Perm.swap y x l).count_eq, List.count_cons_self, Nat.cast_add,
        Nat.cast_one, add_comm _ 1,
        analyticOrderAt_preferredChartReading_iteratedNegPointTwistInclusion,
        ENat.add_le_add_iff_right (ENat.natCast_ne_top _)] at hy
      obtain ⟨υ, rfl⟩ := mem_range_negPointTwistInclusion_iff_one_le_analyticOrderAt.mpr hy
      exact ⟨υ, LinearMap.comp_apply _ _ _⟩

variable (F E)

private def negDivisorTwistSectionRangeList : List X → Submodule ℂ Cₛ^ω⟮𝓘(ℂ); F, E⟯
  | [] => LinearMap.range (LinearMap.id : Cₛ^ω⟮𝓘(ℂ); F, E⟯ →ₗ[ℂ] Cₛ^ω⟮𝓘(ℂ); F, E⟯)
  | x :: l => LinearMap.range (iteratedNegPointTwistInclusion F E x l)

private theorem mem_negDivisorTwistSectionRangeList [DecidableEq X] (l : List X)
    (s : Cₛ^ω⟮𝓘(ℂ); F, E⟯) : s ∈ negDivisorTwistSectionRangeList F E l ↔
      ∀ z, l.count z ≤ analyticOrderAt (preferredChartReading ℂ F s z) (chartAt ℂ z z) := by
  cases l with
  | nil => simp [negDivisorTwistSectionRangeList]
  | cons x l => exact mem_range_iteratedNegPointTwistInclusion

/-- The common image of the iterated point-twist inclusions over all lists representing an
effective divisor. For the zero divisor this is the image of the identity on analytic sections. -/
def negDivisorTwistSectionRange : Multiset X → Submodule ℂ Cₛ^ω⟮𝓘(ℂ); F, E⟯ :=
  Quotient.lift (negDivisorTwistSectionRangeList F E) fun l m (h : l.Perm m) ↦ by
    classical
    ext s
    simp only [mem_negDivisorTwistSectionRangeList, h.count_eq]

/-- For each nonempty list representing the divisor, this submodule is the range of the
inclusion from that list's point-twist core. -/
theorem negDivisorTwistSectionRange_coe_cons (x : X) (l : List X) :
    negDivisorTwistSectionRange F E (x :: l : List X) =
      LinearMap.range (iteratedNegPointTwistInclusion F E x l) :=
  (rfl)

/-- The zero divisor has the entire space of analytic sections as its image. -/
@[simp] theorem negDivisorTwistSectionRange_zero :
    negDivisorTwistSectionRange F E 0 = ⊤ :=
  LinearMap.range_id

/-- An analytic section belongs to the image of the iterated point-twist inclusions precisely
when the order of each preferred chart reading dominates that point's multiplicity in `D`. -/
@[simp]
theorem mem_negDivisorTwistSectionRange [DecidableEq X] {D : Multiset X} {s : Cₛ^ω⟮𝓘(ℂ); F, E⟯} :
    s ∈ negDivisorTwistSectionRange F E D ↔
      ∀ z, D.count z ≤ analyticOrderAt (preferredChartReading ℂ F s z) (chartAt ℂ z z) := by
  induction D using Quotient.inductionOn with
  | _ l =>
    simp only [Multiset.quot_mk_to_coe, Multiset.coe_count]
    exact mem_negDivisorTwistSectionRangeList F E l s

/-- Increasing the prescribed divisor decreases the subspace of analytic sections. -/
theorem negDivisorTwistSectionRange_antitone : Antitone (negDivisorTwistSectionRange F E) := by
  classical
  intro D D' h s hs
  rw [mem_negDivisorTwistSectionRange] at hs ⊢
  exact fun z ↦ (Nat.cast_le.mpr (Multiset.count_le_of_le z h)).trans (hs z)

/-- For a multiple of a divisor, the lower bound on each preferred-chart order is the same
multiple of the point's multiplicity. -/
theorem mem_negDivisorTwistSectionRange_nsmul [DecidableEq X] (n : ℕ) {D : Multiset X}
    {s : Cₛ^ω⟮𝓘(ℂ); F, E⟯} :
    s ∈ negDivisorTwistSectionRange F E (n • D) ↔
      ∀ z, (n : ℕ∞) * D.count z ≤
        analyticOrderAt (preferredChartReading ℂ F s z) (chartAt ℂ z z) := by
  simp only [mem_negDivisorTwistSectionRange, Multiset.count_nsmul, Nat.cast_mul]

end TauCeti

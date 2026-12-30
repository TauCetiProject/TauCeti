/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Immersed.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Group
import TauCeti.Geometry.Lie.Subgroup.Immersed.Arcwise
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Family
import Mathlib.Topology.Homotopy.Lifting

/-!
# The restricted holonomy group is a connected immersed Lie subgroup

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` and let `x₀` be a point of the
total space. This file proves that every element of the restricted holonomy group
`TauCeti.PrincipalBundle.restrictedHolonomyGroup A x₀` is joined to `1` by a `C¹` curve of `G` which
stays in this group
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiff_of_mem_restrictedHolonomyGroup`).
By the theorem on subgroups connected by arcs
(`TauCeti.Lie.isImmersedLieSubgroup_iff_forall_exists_contMDiff`), the restricted holonomy group of
a connection with finite-dimensional second-countable structure group is a connected immersed Lie
subgroup
(`TauCeti.PrincipalBundle.IsConnectionForm.isImmersedLieSubgroup_restrictedHolonomyGroup`). It need
not be closed.

## The proof

Let `K x` be the subgroup of the elements of the restricted holonomy group at `x` which are joined
to `1` by such a curve. Like the restricted holonomy group itself, `K` is conjugated by the right
action and does not change along horizontal lifts.

* **Small loops have holonomy in `K`.** In a small convex coordinate neighbourhood a loop shrinks to
  its base point along coordinate segments. The holonomies of the loops of this family form a `C¹`
  curve in the restricted holonomy group.
* **The total space modulo `K` is a covering of `B`.** Call `x` and `x · k` with `k ∈ K x`
  equivalent. By the first step, the transport of a class inside a small neighbourhood does not
  depend on the path, so it gives the sheets of a covering of `B`. Horizontal lifts project to
  continuous lifts to this covering.
* **Null-homotopic loops lift to loops.** So the horizontal lift through `x₀` of a null-homotopic
  loop ends at a point equivalent to `x₀`, that is, its holonomy lies in `K x₀`.

Kobayashi and Nomizu instead decompose a null-homotopic loop into small lassos; the covering
replaces the subdivision of the homotopy, and no regularity of the homotopy is needed. The base may
be any manifold, also with boundary or corners.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiff_of_mem_restrictedHolonomyGroup`:
  the restricted holonomy group is connected by `C¹` curves.
* `TauCeti.PrincipalBundle.IsConnectionForm.isImmersedLieSubgroup_restrictedHolonomyGroup`: it is a
  connected immersed Lie subgroup.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, Theorem 4.2, and Appendix 4.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.7.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold Pointwise
open TauCeti.ManifoldTotalSpace (contMDiffAt_fiberCoord fiberCoord proj)

namespace TauCeti

namespace PrincipalBundle

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

section Arcs

variable {G : Type*}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Resting curves -/

section RestCurve

variable (IB) in
/-- A `C²` curve which rests at `b` up to time `0` and at `b'` from time `1` on. -/
private structure IsRestCurve (σ : ℝ → B) (b b' : B) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) IB 2 σ
  left : ∀ t ≤ 0, σ t = b
  right : ∀ t, 1 ≤ t → σ t = b'

omit [IsManifold IB ∞ B] in
private theorem IsRestCurve.curveConcat {σ τ : ℝ → B} {b c d : B} (hσ : IsRestCurve IB σ b c)
    (hτ : IsRestCurve IB τ c d) : IsRestCurve IB (curveConcat σ τ) b d :=
  ⟨hσ.contMDiff.curveConcat hτ.contMDiff hσ.right hτ.left,
    fun _ ↦ curveConcat_eq_of_nonpos hσ.left, fun _ ↦ curveConcat_eq_of_one_le hτ.right⟩

omit [IsManifold IB ∞ B] in
private theorem IsRestCurve.reverse {σ : ℝ → B} {b c : B} (hσ : IsRestCurve IB σ b c) :
    IsRestCurve IB (σ ∘ fun t ↦ 1 - t) c b :=
  ⟨hσ.contMDiff.comp (contMDiff_iff_contDiff.2 (by fun_prop)),
    fun t ht ↦ hσ.right _ (by linarith), fun t ht ↦ hσ.left _ (by linarith)⟩

/-- A concatenation of curves stays where the two curves are. -/
private theorem curveConcat_mem {X : Type*} {σ τ : ℝ → X} {V : Set X} (hσ : ∀ t, σ t ∈ V)
    (hτ : ∀ t, τ t ∈ V) (t : ℝ) : curveConcat σ τ t ∈ V := by
  rcases le_or_gt t 2⁻¹ with h | h
  · rw [curveConcat_of_le h]
    exact hσ _
  · rw [curveConcat_of_lt h]
    exact hτ _

end RestCurve

/-! ### The part of the restricted holonomy group connected by arcs -/

/-- The elements of the restricted holonomy group joined to `1` by a `C¹` curve in this group. -/
private def arcHolonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x : ManifoldTotalSpace G P) : Subgroup G where
  carrier := {h | ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) IG 1 c ∧
    (∀ t, c t ∈ restrictedHolonomyGroup A x) ∧ c 0 = 1 ∧ c 1 = h}
  one_mem' := ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_mem _, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, hcK, hc₀, rfl⟩ ⟨d, hd, hdK, hd₀, rfl⟩
    have : ContMDiffMul IG 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
    exact ⟨fun t ↦ c t * d t, hc.mul hd, fun t ↦ mul_mem (hcK t) (hdK t), by simp [hc₀, hd₀], rfl⟩
  inv_mem' := by
    rintro _ ⟨c, hc, hcK, hc₀, rfl⟩
    have : LieGroup IG 1 G := LieGroup.of_le (n := ∞) (by simp)
    exact ⟨fun t ↦ (c t)⁻¹, hc.inv, fun t ↦ inv_mem (hcK t), by simp [hc₀], rfl⟩

private theorem mem_arcHolonomy {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x : ManifoldTotalSpace G P} {h : G} :
    h ∈ arcHolonomy A x ↔ ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) IG 1 c ∧
      (∀ t, c t ∈ restrictedHolonomyGroup A x) ∧ c 0 = 1 ∧ c 1 = h :=
  Iff.rfl

variable [PrincipalBundle G P] {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace IsConnectionForm

private theorem conj_mem_arcHolonomy (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P} (g : G)
    {h : G} (hh : h ∈ arcHolonomy A x) : g⁻¹ * h * g ∈ arcHolonomy A (op g • x) := by
  obtain ⟨c, hc, hcK, hc₀, rfl⟩ := hh
  have : ContMDiffMul IG 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  refine ⟨fun t ↦ g⁻¹ * c t * g, (contMDiff_const.mul hc).mul contMDiff_const, fun t ↦ ?_,
    by simp [hc₀], rfl⟩
  rw [hA.restrictedHolonomyGroup_op_smul, Subgroup.mem_smul_pointwise_iff_exists]
  exact ⟨c t, hcK t, by simp [MulAut.smul_def]⟩

/-- Moving the base point by an element of `arcHolonomy A x` does not change this subgroup. -/
private theorem arcHolonomy_op_smul_of_mem (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P}
    {k : G} (hk : k ∈ arcHolonomy A x) : arcHolonomy A (op k • x) = arcHolonomy A x := by
  have hk' : k ∈ arcHolonomy A (op k • x) := by simpa using hA.conj_mem_arcHolonomy k hk
  refine le_antisymm (fun h hh ↦ ?_) fun h hh ↦ ?_
  · have h₁ : k * h * k⁻¹ ∈ arcHolonomy A x := by
      simpa [smul_smul, ← op_mul] using hA.conj_mem_arcHolonomy k⁻¹ hh
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hk) h₁) hk
  · have h₁ := hA.conj_mem_arcHolonomy k hh
    simpa [mul_assoc] using mul_mem (mul_mem hk' h₁) (inv_mem hk')

variable [CompleteSpace EG]

private theorem arcHolonomy_horizontalLift (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P}
    {σ : ℝ → B} (hσ : ContMDiff 𝓘(ℝ, ℝ) IB 2 σ) (t : ℝ) :
    arcHolonomy A (horizontalLift A σ 0 x t) = arcHolonomy A x := by
  ext h
  rw [mem_arcHolonomy, mem_arcHolonomy, hA.restrictedHolonomyGroup_horizontalLift hσ]

/-! ### Small loops -/

/-- Let `Γ` be a `C²` family of loops at the base point `Γ u 0 = Γ u 1` of `x`, contained in the
base set of the trivialization at `b₀`, such that `Γ 0` is constant. Then the holonomy of `Γ 1` is
joined to `1` in the restricted holonomy group, by the holonomies of the loops of the family. -/
private theorem holonomy_mem_arcHolonomy_of_family (hA : IsConnectionForm A)
    {x : ManifoldTotalSpace G P} {b₀ : B} {Γ : ℝ → ℝ → B}
    (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ) IB 2 fun z : ℝ × ℝ ↦ Γ z.1 z.2)
    (hΓe : ∀ u t, Γ u t ∈ (trivializationAt G P b₀).baseSet) (h₀ : ∀ u, Γ u 0 = proj G P x)
    (h₁ : ∀ u, Γ u 1 = proj G P x) (hc : Γ 0 = fun _ ↦ proj G P x) :
    holonomy A (Γ 1) 0 1 x ∈ arcHolonomy A x := by
  have : ContMDiffMul IG 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle 1 G P IB IG := ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  have hΓu (u : ℝ) : ContMDiff 𝓘(ℝ, ℝ) IB 2 (Γ u) :=
    hΓ.comp (contDiff_prodMk_right (𝕜 := ℝ) (n := 2) (F := ℝ) u).contMDiff
  have hend : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 fun u ↦ horizontalLift A (Γ u) 0 x 1 := by
    have h := hA.contMDiffOn_horizontalLift_param (n := 1) le_rfl isOpen_univ
      (trivializationAt G P b₀) (hΓ.contMDiffOn.of_le (by norm_num)) (fun u _ t ↦ hΓe u t)
      (contMDiffOn_const (c := x)) fun u _ ↦ (h₀ u).symm
    rw [univ_prod_univ, contMDiffOn_univ] at h
    exact h.comp (contDiff_prodMk_left (𝕜 := ℝ) (n := 1) (E := ℝ) (1 : ℝ)).contMDiff
  have hx : proj G P x ∈ (trivializationAt G P b₀).baseSet := h₀ 0 ▸ hΓe 0 0
  have hproj (u : ℝ) : horizontalLift A (Γ u) 0 x 1 = op (holonomy A (Γ u) 0 1 x) • x :=
    horizontalLift_eq_op_holonomy_smul ((h₁ u).trans (h₀ u).symm)
  -- In the trivialization the holonomy is a quotient of fibre coordinates.
  have hhol (u : ℝ) : holonomy A (Γ u) 0 1 x =
      (fiberCoord G P b₀ x)⁻¹ * fiberCoord G P b₀ (horizontalLift A (Γ u) 0 x 1) := by
    rw [hproj, fiberCoord_op_smul hx, inv_mul_cancel_left]
  refine ⟨fun u ↦ holonomy A (Γ u) 0 1 x, ?_, fun u ↦ ?_, ?_, rfl⟩
  · simp only [hhol]
    refine contMDiff_const.mul fun u ↦ (contMDiffAt_fiberCoord ?_).comp u (hend u)
    have h : proj G P (horizontalLift A (Γ u) 0 x 1) ∈ (trivializationAt G P b₀).baseSet := by
      rwa [hproj, ManifoldTotalSpace.proj_smul]
    exact h
  · refine holonomy_mem_restrictedHolonomyGroup (hΓu u) (h₀ u) (h₁ u) ?_
    -- The loop `Γ u` is homotopic to the constant loop `Γ 0` through the loops of the family.
    exact (FundamentalGroup.ofCurve_eq_of_continuous_uncurry (Ψ := Γ) hΓ.continuous h₀ h₁
      (PathConnectedSpace.joined u 0)).trans
      (FundamentalGroup.ofCurve_eq_one_of_forall_mem_uIcc _ fun τ _ ↦ congrFun hc τ)
  · exact (congrArg (fun γ ↦ holonomy A γ 0 1 x) hc).trans hA.holonomy_const

/-- The holonomy of every resting loop in `V`, at every point over `V`, is joined to `1` in the
restricted holonomy group. -/
private def IsSmall (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (V : Set B) :
    Prop :=
  ∀ (x : ManifoldTotalSpace G P) (σ : ℝ → B), IsRestCurve IB σ (proj G P x) (proj G P x) →
    (∀ t, σ t ∈ V) → holonomy A σ 0 1 x ∈ arcHolonomy A x

/-- Every neighbourhood `W` of a point of the base contains an open neighbourhood `V` with `C²`
coordinates `φ` onto a convex set `C`, with inverse `ψ`. When the base has boundary or corners, `C`
need not be open. -/
private theorem exists_convex_coordinates {b : B} {W : Set B} (hW : W ∈ 𝓝 b) :
    ∃ V ⊆ W, IsOpen V ∧ b ∈ V ∧ ∃ (C : Set EB) (φ : B → EB) (ψ : EB → B), Convex ℝ C ∧
      MapsTo φ V C ∧ MapsTo ψ C V ∧ LeftInvOn ψ φ V ∧ ContMDiffOn IB 𝓘(ℝ, EB) 2 φ V ∧
      ContMDiffOn 𝓘(ℝ, EB) IB 2 ψ C := by
  set φ := extChartAt IB b
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.inter_mem (extChartAt_target_mem_nhdsWithin (I := IB) b)
      (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (I := IB) hW)))
  have hV {c : B} (hc : c ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ b) r) :
      φ c ∈ Metric.ball (φ b) r ∩ range IB :=
    ⟨hc.2, extChartAt_target_subset_range b (φ.map_source hc.1)⟩
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ b) r, fun c hc ↦ ?_,
    (continuousOn_extChartAt b).isOpen_inter_preimage (isOpen_extChartAt_source b)
      Metric.isOpen_ball, ⟨mem_extChartAt_source b, Metric.mem_ball_self hr⟩,
    Metric.ball (φ b) r ∩ range IB, φ, φ.symm, (convex_ball _ _).inter IB.convex_range,
    fun c hc ↦ hV hc, fun v hv ↦ ⟨φ.map_target (hrW hv).1, ?_⟩, fun c hc ↦ φ.left_inv hc.1,
    ((contMDiffOn_extChartAt (n := ∞) (x := b)).of_le (by norm_cast)).mono fun c hc ↦
      extChartAt_source IB b ▸ hc.1,
    ((contMDiffOn_extChartAt_symm (n := ∞) b).of_le (by norm_cast)).mono fun v hv ↦ (hrW hv).1⟩
  · have h := (hrW (hV hc)).2
    rwa [mem_preimage, φ.left_inv hc.1] at h
  · rw [mem_preimage, φ.right_inv (hrW hv).1]
    exact hv.1

/-- **Small neighbourhoods.** Every neighbourhood `W` of a point of the base contains an open
neighbourhood in which all resting loops have holonomy in `arcHolonomy`, and in which any two points
are joined by a resting curve. -/
private theorem exists_isSmall (hA : IsConnectionForm A) {b : B} {W : Set B} (hW : W ∈ 𝓝 b) :
    ∃ V ⊆ W, IsOpen V ∧ b ∈ V ∧ IsSmall A V ∧
      ∀ c ∈ V, ∀ d ∈ V, ∃ σ, IsRestCurve IB σ c d ∧ ∀ t, σ t ∈ V := by
  obtain ⟨V, hVW, hVo, hbV, C, φ, ψ, hC, hφ, hψ, hψφ, hφs, hψs⟩ :=
    exists_convex_coordinates (IB := IB) (Filter.inter_mem hW
      ((trivializationAt G P b).open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P b)))
  -- The coordinate segments between points of `C`.
  have hmem {v w : EB} (hv : v ∈ C) (hw : w ∈ C) (u : ℝ) :
      v + Real.smoothTransition u • (w - v) ∈ C :=
    hC.add_smul_sub_mem hv hw ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨V, fun c hc ↦ (hVW hc).1, hVo, hbV, fun x σ hσ hσV ↦ ?_, fun c hc d hd ↦ ?_⟩
  · -- Shrink the loop to its base point along the coordinate segments.
    set c := proj G P x
    have hc : c ∈ V := hσ.left 0 le_rfl ▸ hσV 0
    have hφσ : ContDiff ℝ 2 fun t ↦ φ (σ t) := (hφs.comp_contMDiff hσ.contMDiff hσV).contDiff
    have h := hA.holonomy_mem_arcHolonomy_of_family (x := x) (b₀ := b)
      (Γ := fun u t ↦ ψ (φ c + Real.smoothTransition u • (φ (σ t) - φ c)))
      (hψs.comp_contMDiff (contDiff_const.add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          ((hφσ.comp contDiff_snd).sub contDiff_const))).contMDiff
        fun z ↦ hmem (hφ hc) (hφ (hσV z.2)) z.1)
      (fun u t ↦ (hVW (hψ (hmem (hφ hc) (hφ (hσV t)) u))).2)
      (fun u ↦ by simp [hσ.left 0 le_rfl, hψφ hc, c])
      (fun u ↦ by simp [hσ.right 1 le_rfl, hψφ hc, c])
      (funext fun t ↦ by simp [hψφ hc, c])
    simpa [hψφ (hσV _)] using h
  · -- The coordinate segment from `c` to `d`.
    refine ⟨fun t ↦ ψ (φ c + Real.smoothTransition t • (φ d - φ c)),
      ⟨hψs.comp_contMDiff (contDiff_const.add
        (Real.smoothTransition.contDiff.smul contDiff_const)).contMDiff (hmem (hφ hc) (hφ hd)),
        fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun t ↦ hψ (hmem (hφ hc) (hφ hd) t)⟩
    · simp [Real.smoothTransition.zero_of_nonpos ht, hψφ hc]
    · simp [Real.smoothTransition.one_of_one_le ht, hψφ hd]

/-! ### The covering of the base by classes of points of the total space -/

/-- Two points of the total space are equivalent when they differ by an element of `arcHolonomy`. -/
private def arcSetoid (hA : IsConnectionForm A) : Setoid (ManifoldTotalSpace G P) where
  r x y := ∃ k ∈ arcHolonomy A x, y = op k • x
  iseqv :=
    { refl x := ⟨1, one_mem _, by simp⟩
      symm := by
        rintro x _ ⟨k, hk, rfl⟩
        exact ⟨k⁻¹, hA.arcHolonomy_op_smul_of_mem hk ▸ inv_mem hk, by simp [smul_smul]⟩
      trans := by
        rintro x _ _ ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
        rw [hA.arcHolonomy_op_smul_of_mem hk] at hl
        exact ⟨k * l, mul_mem hk hl, by rw [smul_smul, op_mul]⟩ }

/-- The total space modulo `arcHolonomy`. -/
private def ArcQuotient (hA : IsConnectionForm A) : Type _ := Quotient hA.arcSetoid

/-- The class of a point of the total space. -/
private def arcMk (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P) : hA.ArcQuotient :=
  Quotient.mk hA.arcSetoid x

omit [CompleteSpace EG] in
private theorem arcMk_eq_iff (hA : IsConnectionForm A) {x y : ManifoldTotalSpace G P} :
    hA.arcMk x = hA.arcMk y ↔ ∃ k ∈ arcHolonomy A x, y = op k • x :=
  Quotient.eq (r := hA.arcSetoid)

/-- The projection of the quotient to the base. -/
private def arcProj (hA : IsConnectionForm A) : hA.ArcQuotient → B :=
  Quotient.lift (proj G P) (by
    rintro x _ ⟨k, -, rfl⟩
    exact (ManifoldTotalSpace.proj_smul _ _).symm)

omit [CompleteSpace EG] in
private theorem arcProj_mk (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P) :
    hA.arcProj (hA.arcMk x) = proj G P x :=
  rfl

/-- Transport along a resting curve respects the classes. -/
private theorem arcMk_horizontalLift_congr (hA : IsConnectionForm A) {x y : ManifoldTotalSpace G P}
    (h : hA.arcMk x = hA.arcMk y) {σ : ℝ → B} (hσ : ContMDiff 𝓘(ℝ, ℝ) IB 2 σ) (t : ℝ) :
    hA.arcMk (horizontalLift A σ 0 x t) = hA.arcMk (horizontalLift A σ 0 y t) := by
  obtain ⟨k, hk, rfl⟩ := hA.arcMk_eq_iff.1 h
  exact hA.arcMk_eq_iff.2 ⟨k, by rwa [hA.arcHolonomy_horizontalLift hσ],
    congrFun (hA.horizontalLift_op_smul k) t⟩

/-- **Transport in a small set does not depend on the path**, up to equivalence. -/
private theorem arcMk_horizontalLift_eq_of_isSmall (hA : IsConnectionForm A) {V : Set B}
    (hV : IsSmall A V) {x : ManifoldTotalSpace G P} {c : B} {σ τ : ℝ → B}
    (hσ : IsRestCurve IB σ (proj G P x) c) (hτ : IsRestCurve IB τ (proj G P x) c)
    (hσV : ∀ t, σ t ∈ V) (hτV : ∀ t, τ t ∈ V) :
    hA.arcMk (horizontalLift A σ 0 x 1) = hA.arcMk (horizontalLift A τ 0 x 1) := by
  have h := hA.horizontalLift_eq_op_holonomy_curveConcat_smul (x₀ := x) hσ.contMDiff hτ.contMDiff
    (hσ.left 0 le_rfl) hσ.right (hτ.left 0 le_rfl) hτ.right
  refine (hA.arcMk_eq_iff.2 ⟨_, ?_, h⟩).symm
  rw [hA.arcHolonomy_horizontalLift hτ.contMDiff]
  exact hV x _ (hσ.curveConcat hτ.reverse) (curveConcat_mem hσV fun t ↦ hτV (1 - t))

/-- The topology of the quotient: a set is open when, with the class of `x`, it contains the classes
of the transports of `x` along all resting curves in some neighbourhood of the base point of `x`. -/
private instance (hA : IsConnectionForm A) : TopologicalSpace hA.ArcQuotient where
  IsOpen O := ∀ x, hA.arcMk x ∈ O → ∃ V ∈ 𝓝 (proj G P x), ∀ (σ : ℝ → B) (c : B),
    IsRestCurve IB σ (proj G P x) c → (∀ t, σ t ∈ V) → hA.arcMk (horizontalLift A σ 0 x 1) ∈ O
  isOpen_univ _ _ := ⟨univ, Filter.univ_mem, fun _ _ _ _ ↦ mem_univ _⟩
  isOpen_inter O O' hO hO' x hx := by
    obtain ⟨V, hV, h⟩ := hO x hx.1
    obtain ⟨V', hV', h'⟩ := hO' x hx.2
    exact ⟨V ∩ V', Filter.inter_mem hV hV', fun σ c hσ hσV ↦
      ⟨h σ c hσ fun t ↦ (hσV t).1, h' σ c hσ fun t ↦ (hσV t).2⟩⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨O, hO, hxO⟩ := hx
    obtain ⟨V, hV, h⟩ := hS O hO x hxO
    exact ⟨V, hV, fun σ c hσ hσV ↦ ⟨O, hO, h σ c hσ hσV⟩⟩

omit [CompleteSpace EG] in
private theorem isOpen_arcQuotient_iff (hA : IsConnectionForm A) {O : Set hA.ArcQuotient} :
    IsOpen O ↔ ∀ x, hA.arcMk x ∈ O → ∃ V ∈ 𝓝 (proj G P x), ∀ (σ : ℝ → B) (c : B),
      IsRestCurve IB σ (proj G P x) c → (∀ t, σ t ∈ V) →
        hA.arcMk (horizontalLift A σ 0 x 1) ∈ O :=
  Iff.rfl

/-- The sheet over `V` through the class of `x`: the classes of the transports of `x` in `V`. -/
private def arcSheet (hA : IsConnectionForm A) (V : Set B) (x : ManifoldTotalSpace G P) :
    Set hA.ArcQuotient :=
  {q | ∃ (σ : ℝ → B) (c : B), IsRestCurve IB σ (proj G P x) c ∧ (∀ t, σ t ∈ V) ∧
    q = hA.arcMk (horizontalLift A σ 0 x 1)}

private theorem proj_horizontalLift_one (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P}
    {c : B} {σ : ℝ → B} (hσ : IsRestCurve IB σ (proj G P x) c) :
    proj G P (horizontalLift A σ 0 x 1) = c :=
  (hA.proj_horizontalLift hσ.contMDiff (hσ.left 0 le_rfl).symm 1).trans (hσ.right 1 le_rfl)

/-- Transport along a concatenation of resting curves is the composite of the transports. -/
private theorem horizontalLift_curveConcat_one (hA : IsConnectionForm A)
    {x : ManifoldTotalSpace G P} {c d : B} {σ τ : ℝ → B} (hσ : IsRestCurve IB σ (proj G P x) c)
    (hτ : IsRestCurve IB τ c d) :
    horizontalLift A (curveConcat σ τ) 0 x 1 =
      horizontalLift A τ 0 (horizontalLift A σ 0 x 1) 1 :=
  hA.horizontalLift_curveConcat hσ.contMDiff hτ.contMDiff hσ.right hτ.left
    (hσ.left 0 le_rfl).symm

/-- The projection of the quotient is injective on a sheet over a small set. -/
private theorem injOn_arcSheet (hA : IsConnectionForm A) {V : Set B} (hV : IsSmall A V)
    (x : ManifoldTotalSpace G P) : (hA.arcSheet V x).InjOn hA.arcProj := by
  rintro _ ⟨σ, c, hσ, hσV, rfl⟩ _ ⟨τ, d, hτ, hτV, rfl⟩ h
  rw [hA.arcProj_mk, hA.arcProj_mk, hA.proj_horizontalLift_one hσ,
    hA.proj_horizontalLift_one hτ] at h
  subst h
  exact hA.arcMk_horizontalLift_eq_of_isSmall hV hσ hτ hσV hτV

/-- Transport in a small set to a fibre and back gives the class of the starting point. -/
private theorem arcMk_horizontalLift_reverse (hA : IsConnectionForm A) {V : Set B}
    (hV : IsSmall A V) {x : ManifoldTotalSpace G P} {c : B} {σ τ : ℝ → B}
    (hσ : IsRestCurve IB σ (proj G P x) c) (hτ : IsRestCurve IB τ (proj G P x) c)
    (hσV : ∀ t, σ t ∈ V) (hτV : ∀ t, τ t ∈ V) :
    hA.arcMk (horizontalLift A (τ ∘ fun t ↦ 1 - t) 0 (horizontalLift A σ 0 x 1) 1) =
      hA.arcMk x := by
  have hconst : IsRestCurve IB (fun _ ↦ proj G P x) (proj G P x) (proj G P x) :=
    ⟨contMDiff_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  rw [← hA.horizontalLift_curveConcat_one hσ hτ.reverse, hA.arcMk_horizontalLift_eq_of_isSmall hV
    (hσ.curveConcat hτ.reverse) hconst (curveConcat_mem hσV fun t ↦ hτV (1 - t))
    fun _ ↦ hσ.left 0 le_rfl ▸ hσV 0, hA.horizontalLift_const]

/-- An open part of a sheet is open. -/
private theorem isOpen_preimage_inter_arcSheet (hA : IsConnectionForm A) {V W : Set B}
    (hWV : W ⊆ V) (hW : IsOpen W) (x : ManifoldTotalSpace G P) :
    IsOpen (hA.arcProj ⁻¹' W ∩ hA.arcSheet V x) := by
  refine hA.isOpen_arcQuotient_iff.2 fun y hy ↦ ⟨W, hW.mem_nhds hy.1, fun τ d hτ hτW ↦ ⟨?_, ?_⟩⟩
  · rw [mem_preimage, hA.arcProj_mk, hA.proj_horizontalLift_one hτ, ← hτ.right 1 le_rfl]
    exact hτW 1
  · obtain ⟨σ, c, hσ, hσV, hq⟩ := hy.2
    have hc : proj G P y = c := by
      have h := congrArg hA.arcProj hq
      rwa [hA.arcProj_mk, hA.arcProj_mk, hA.proj_horizontalLift_one hσ] at h
    subst hc
    refine ⟨curveConcat σ τ, d, hσ.curveConcat hτ, curveConcat_mem hσV fun t ↦ hWV (hτW t), ?_⟩
    rw [hA.horizontalLift_curveConcat_one hσ hτ]
    exact hA.arcMk_horizontalLift_congr hq hτ.contMDiff 1

/-- A subset of a small set is open when its part of a sheet is open. -/
private theorem isOpen_of_isOpen_preimage_inter_arcSheet (hA : IsConnectionForm A) {V W : Set B}
    (hWV : W ⊆ V) {x : ManifoldTotalSpace G P} (hx : (hA.arcSheet V x).SurjOn hA.arcProj V)
    (hW : IsOpen (hA.arcProj ⁻¹' W ∩ hA.arcSheet V x)) : IsOpen W := by
  refine isOpen_iff_mem_nhds.2 fun c hc ↦ ?_
  obtain ⟨q, hq, rfl⟩ := hx (hWV hc)
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  obtain ⟨V', hV', h⟩ := hA.isOpen_arcQuotient_iff.1 hW y ⟨hc, hq⟩
  obtain ⟨U, hUV', hU, hyU, -, hjoin⟩ := hA.exists_isSmall hV'
  refine Filter.mem_of_superset (hU.mem_nhds hyU) fun d hd ↦ ?_
  obtain ⟨σ, hσ, hσU⟩ := hjoin _ hyU d hd
  have h' := (h σ d hσ fun t ↦ hUV' (hσU t)).1
  rwa [mem_preimage, hA.arcProj_mk, hA.proj_horizontalLift_one hσ] at h'

/-- Two sheets over a small set through points of one fibre are disjoint, unless the points are
equivalent: transport back to this fibre. -/
private theorem arcMk_eq_of_mem_arcSheet (hA : IsConnectionForm A) {V : Set B} (hV : IsSmall A V)
    {x y : ManifoldTotalSpace G P} (hxy : proj G P x = proj G P y) {q : hA.ArcQuotient}
    (hqx : q ∈ hA.arcSheet V x) (hqy : q ∈ hA.arcSheet V y) : hA.arcMk x = hA.arcMk y := by
  obtain ⟨σ, c, hσ, hσV, rfl⟩ := hqx
  obtain ⟨τ, d, hτ, hτV, hq⟩ := hqy
  have hcd : d = c := by
    have h := congrArg hA.arcProj hq
    rwa [hA.arcProj_mk, hA.arcProj_mk, hA.proj_horizontalLift_one hσ,
      hA.proj_horizontalLift_one hτ, eq_comm] at h
  subst hcd
  have h := hA.arcMk_horizontalLift_congr hq hτ.reverse.contMDiff 1
  rwa [hA.arcMk_horizontalLift_reverse hV hσ (hxy ▸ hτ) hσV hτV,
    hA.arcMk_horizontalLift_reverse hV hτ hτ hτV hτV] at h

/-- **The quotient is a covering of the base.** -/
private theorem isCoveringMap_arcProj (hA : IsConnectionForm A) : IsCoveringMap hA.arcProj := by
  intro b
  obtain ⟨V, -, hVo, hbV, hV, hjoin⟩ := hA.exists_isSmall (b := b) Filter.univ_mem
  -- The sheets over `V` are indexed by the classes over `b`.
  let ι := {q : hA.ArcQuotient // hA.arcProj q = b}
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : Nonempty ι := (ManifoldTotalSpace.proj_surjective (F := G) (E := P) b).elim
    fun x hx ↦ ⟨⟨hA.arcMk x, hx⟩⟩
  have : Nonempty (B → hA.ArcQuotient) := ⟨fun _ ↦ (Classical.arbitrary ι).val⟩
  have hrep (i : ι) : ∃ x, hA.arcMk x = i.val := Quotient.exists_rep i.val
  choose x hx using hrep
  have hxb (i : ι) : proj G P (x i) = b := by rw [← hA.arcProj_mk, hx, i.property]
  have hsurj (i : ι) : (hA.arcSheet V (x i)).SurjOn hA.arcProj V := fun c hc ↦ by
    obtain ⟨σ, hσ, hσV⟩ := hjoin _ (hxb i ▸ hbV) c hc
    exact ⟨_, ⟨σ, c, hσ, hσV, rfl⟩, hA.proj_horizontalLift_one hσ⟩
  refine (IsEvenlyCovered.of_trivialization (t := hVo.trivializationDiscrete
    (fun i : ι ↦ hA.arcSheet V (x i)) V (fun i W hWV ↦
      ⟨fun hW ↦ hA.isOpen_preimage_inter_arcSheet hWV hW (x i),
        hA.isOpen_of_isOpen_preimage_inter_arcSheet hWV (hsurj i)⟩)
    (fun i ↦ hA.injOn_arcSheet hV (x i)) hsurj (fun i j hij ↦ disjoint_left.2 fun q hi hj ↦ hij ?_)
      fun q hq ↦ ?_) hbV).to_isEvenlyCovered_preimage
  · have h := hA.arcMk_eq_of_mem_arcSheet hV ((hxb i).trans (hxb j).symm) hi hj
    rw [hx, hx] at h
    exact Subtype.ext h
  · -- Every class over `V` is in the sheet through its transport to the fibre over `b`.
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨σ, hσ, hσV⟩ := hjoin (proj G P y) hq b hbV
    let i : ι := ⟨hA.arcMk (horizontalLift A σ 0 y 1), hA.proj_horizontalLift_one hσ⟩
    refine mem_iUnion.2 ⟨i, σ ∘ fun t ↦ 1 - t, proj G P y, hxb i ▸ hσ.reverse,
      fun t ↦ hσV (1 - t), ?_⟩
    rw [hA.arcMk_horizontalLift_congr (hx i) hσ.reverse.contMDiff 1]
    exact (hA.arcMk_horizontalLift_reverse hV hσ hσ hσV hσV).symm

/-- Horizontal lifts of `C²` curves project to continuous curves in the quotient. -/
private theorem continuous_arcMk_horizontalLift (hA : IsConnectionForm A)
    {x : ManifoldTotalSpace G P} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hx : proj G P x = γ 0) : Continuous fun t ↦ hA.arcMk (horizontalLift A γ 0 x t) := by
  refine continuous_def.2 fun O hO ↦ isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
  obtain ⟨V, hV, h⟩ := hA.isOpen_arcQuotient_iff.1 hO _ hs
  rw [hA.proj_horizontalLift hγ hx] at hV h
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hγ.continuous.continuousAt.preimage_mem_nhds hV)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds s hr) fun t ht ↦ ?_
  have hσ : IsRestCurve IB (γ ∘ fun τ ↦ s + Real.smoothTransition τ * (t - s)) (γ s) (γ t) :=
    ⟨hγ.comp_smoothTransition s t, fun _ ↦ comp_smoothTransition_of_nonpos γ s t,
      fun _ ↦ comp_smoothTransition_of_one_le γ s t⟩
  have h' := h _ _ hσ fun τ ↦ hrV (by
    simpa using (convex_ball s r).add_smul_sub_mem (Metric.mem_ball_self hr) ht
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩)
  rwa [hA.horizontalLift_comp_smoothTransition hγ, hA.horizontalLift_horizontalLift hx] at h'

/-! ### The restricted holonomy group is connected by arcs -/

/-- **The restricted holonomy group is connected by `C¹` curves.** For a connection form with
complete group model, every element of the restricted holonomy group at `x₀` is joined to `1` by a
`C¹` curve of `G` with values in the restricted holonomy group. The base may be any manifold. -/
theorem exists_contMDiff_of_mem_restrictedHolonomyGroup (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {h : G} (hh : h ∈ restrictedHolonomyGroup A x₀) :
    ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) IG 1 c ∧ (∀ t, c t ∈ restrictedHolonomyGroup A x₀) ∧
      c 0 = 1 ∧ c 1 = h := by
  suffices h ∈ arcHolonomy A x₀ from this
  obtain ⟨γ, s, t, hγ, hs, ht, hcl, rfl⟩ :=
    mem_restrictedHolonomySet.1 ((hA.mem_restrictedHolonomyGroup).1 hh)
  -- Run the loop over `[0, 1]`, and lift it to the covering of the base by the classes.
  have hφ : ContDiff ℝ 2 fun τ : ℝ ↦ s + τ * (t - s) := by fun_prop
  have hγφ : ContMDiff 𝓘(ℝ, ℝ) IB 2 (γ ∘ fun τ ↦ s + τ * (t - s)) := hγ.comp hφ.contMDiff
  have hhol : holonomy A (γ ∘ fun τ ↦ s + τ * (t - s)) 0 1 x₀ = holonomy A γ s t x₀ := by
    rw [hA.holonomy_comp hγ (hφ.differentiable (by simp))]
    simp
  have hφ₀ : (γ ∘ fun τ ↦ s + τ * (t - s)) 0 = proj G P x₀ := by simpa using hs
  have hφ₁ : (γ ∘ fun τ ↦ s + τ * (t - s)) 1 = proj G P x₀ := by simpa using ht
  let p : Path (proj G P x₀) (proj G P x₀) :=
    Path.ofLine (f := fun τ ↦ γ (s + τ * (t - s))) hγφ.continuous.continuousOn hφ₀ hφ₁
  have hp : Path.Homotopic.Quotient.mk p = .refl _ := by
    rw [FundamentalGroup.ofCurve_eq_fromPath, _root_.FundamentalGroup.one_def] at hcl
    exact congrArg _root_.FundamentalGroup.toPath hcl
  let q : hA.arcProj ⁻¹' {proj G P x₀} := ⟨hA.arcMk x₀, rfl⟩
  have hmon := congrArg (fun c ↦ hA.isCoveringMap_arcProj.monodromy c q) hp
  -- The lift of the null-homotopic loop is a loop.
  have h₁ := hA.isCoveringMap_arcProj.monodromy_eq_apply_one (γ := p) (e := q)
    (Γ := ⟨fun τ : unitInterval ↦
      hA.arcMk (horizontalLift A (γ ∘ fun τ ↦ s + τ * (t - s)) 0 x₀ τ),
      (hA.continuous_arcMk_horizontalLift hγφ hφ₀.symm).comp continuous_subtypeVal⟩)
    (funext fun τ ↦ hA.proj_horizontalLift hγφ hφ₀.symm τ)
    (congrArg hA.arcMk (horizontalLift_self _ _ _ _))
  have h₂ := hA.isCoveringMap_arcProj.monodromy_eq_apply_one (γ := .refl (proj G P x₀)) (e := q)
    (Γ := .const unitInterval (hA.arcMk x₀)) rfl rfl
  have h : hA.arcMk x₀ = hA.arcMk (horizontalLift A (γ ∘ fun τ ↦ s + τ * (t - s)) 0 x₀ 1) :=
    h₂.symm.trans ((congrArg Subtype.val hmon).symm.trans h₁)
  obtain ⟨k, hk, hk'⟩ := hA.arcMk_eq_iff.1 h
  rwa [← hhol, holonomy_eq_of_horizontalLift_eq hk']

end IsConnectionForm

end Arcs

/-! ### The immersed Lie subgroup -/

section Lie

variable {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [SecondCountableTopology G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The restricted holonomy group is a Lie subgroup.** For a connection on a principal bundle with
finite-dimensional second-countable structure group `G`, the restricted holonomy group is a
connected immersed Lie subgroup of `G`. It need not be closed. The base may be any manifold. -/
theorem IsConnectionForm.isImmersedLieSubgroup_restrictedHolonomyGroup [IG.Boundaryless]
    (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Lie.IsImmersedLieSubgroup (I := IG) (restrictedHolonomyGroup A x₀) :=
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  (Lie.isImmersedLieSubgroup_iff_forall_exists_contMDiff (n := 1) le_rfl).2 fun _ hh ↦
    hA.exists_contMDiff_of_mem_restrictedHolonomyGroup hh

end Lie

end PrincipalBundle

end TauCeti

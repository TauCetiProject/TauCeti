/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Analysis.Holder.OpenSet.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Holder.OpenSet.Comp.Left
import TauCeti.Analysis.Holder.OpenSet.FDeriv

/-!
# Hölder spaces of sections of a vector bundle

Let `V → M` be a real vector bundle with normed model fibre `F` over a manifold `M` modelled on a
real normed space `E`, and let `A` be a finite bundle atlas: finitely many relatively compact open
sets `A.dom i` covering `M`, each inside a manifold chart and a bundle chart. In chart `i` a section
`s` of `V` is read as the function `A.coord i s : E → F` on the open set `A.image i`. This file
constructs the Banach space `C^{k,α}(V)` of sections whose readings in every chart lie in the
Hölder space `C^{k,α}(A.image i, F)` of `TauCeti.CkHolderSpaceOn`: their derivatives through order
`k` are bounded on `A.image i`, and their `k`-th derivative is `α`-Hölder there. Its norm is the
maximum over the charts of the `C^{k,α}(A.image i)` norms of the readings. These are the Hölder
norms on sections of a vector bundle over a compact manifold, the carriers of the Schauder theory
of elliptic operators on bundles.

An element is a tuple `w` of chart components, `w i ∈ C^{k,α}(A.image i, F)`, that are the
readings of a single section `s`: `w i y = A.coord i s y` for every `y ∈ A.image i`. Such tuples
are exactly those whose components are related on every overlap of two charts by the chart
transition and the coordinate change of the bundle
(`TauCeti.FiniteBundleAtlas.mem_holderSections_iff_forall_eqOn`), by gluing
(`TauCeti.FiniteBundleAtlas.exists_continuous_coord_eqOn`). Each of these relations is a closed
condition, since the components are continuous functions and evaluation is continuous on
`C^{k,α}(A.image i, F)`. So the tuples of readings of sections form a closed subspace of the finite
product of Hölder spaces (`TauCeti.FiniteBundleAtlas.isClosed_holderSections`), which is complete
when `F` is.

A section is determined by its readings, so every element of `C^{k,α}(V)` has a unique underlying
section (`TauCeti.HolderSection.toSection`), which is continuous, and differentiable when `k ≥ 1`
(`TauCeti.HolderSection.mdifferentiableAt_toSection`). Conversely a section lies in
`C^{k,α}(V)` exactly when its readings in all charts are `C^{k,α}`
(`TauCeti.FiniteBundleAtlas.MemHolderSection`).

## Main definitions

* `TauCeti.FiniteBundleAtlas.holderSections A k α`: the tuples of `C^{k,α}` chart components of
  sections, a submodule of `∀ i, CkHolderSpaceOn k α (A.image i) F`.
* `TauCeti.HolderSection A k α`: the Hölder space `C^{k,α}(V)`, with the maximum of the
  chartwise `C^{k,α}` norms.
* `TauCeti.HolderSection.toSection`: the underlying section, as an injective linear map.
* `TauCeti.FiniteBundleAtlas.MemHolderSection A k α s`: the readings of a section `s` in all
  charts of `A` are `C^{k,α}`.
* `TauCeti.HolderSection.ofSection`: the element of `C^{k,α}(V)` defined by such a section.

## Main results

* `TauCeti.FiniteBundleAtlas.mem_holderSections_iff_forall_eqOn`: the cocycle description of the
  tuples of readings of sections.
* `TauCeti.FiniteBundleAtlas.isClosed_holderSections` and
  `TauCeti.HolderSection.instCompleteSpace`: completeness.
* `TauCeti.HolderSection.coord_toSection`: the readings of the underlying section are the
  components, and `TauCeti.HolderSection.continuous_toSection`: the underlying section is
  continuous.
* `TauCeti.HolderSection.mdifferentiableAt_toSection`: for `k ≥ 1` the underlying section is
  differentiable.
* `TauCeti.HolderSection.norm_coord_toSection_le`: the readings are bounded by the norm.
* `TauCeti.HolderSection.continuous_totalSpace_toSection`: `(w, x) ↦ toSection w x` is jointly
  continuous into the total space.
* `TauCeti.HolderSection.continuous_coord_toSection` and
  `TauCeti.HolderSection.continuous_fderiv_coord_toSection`: the readings at a point, and their
  derivatives there, depend continuously on the element.
* `TauCeti.HolderSection.continuous_of_continuous_coord_chart`: a linear map from a Banach space
  into `C^{k,α}(V)` is continuous when its pointwise readings are, by the closed graph theorem.
* `TauCeti.FiniteBundleAtlas.memHolderSection_iff_exists_toSection_eq`: the sections with
  `C^{k,α}` readings are exactly the underlying sections of the elements of `C^{k,α}(V)`.
* `TauCeti.FiniteBundleAtlas.MemHolderSection.of_coord_eq_clm_apply`: a section whose readings are
  fixed linear maps applied to those of a section of class `C^{k,α}`, possibly of another bundle,
  is of class `C^{k,α}`, and `TauCeti.HolderSection.norm_le_mul_norm_of_coord_eq_clm_apply`: its
  norm is bounded accordingly.
* `TauCeti.HolderSection.norm_eq_of_coord_eq_linearIsometryEquiv_apply`: the norm is preserved when
  the readings are related by linear isometry equivalences and the charts of the second atlas have
  the same images as the charts of the first under a surjection of the index sets.
* `TauCeti.FiniteBundleAtlas.MemHolderSection.contMDiff`: sections of class `C^{k,α}` are `Cᵏ`.
* `TauCeti.FiniteBundleAtlas.memHolderSection_of_subsingleton`: over a manifold of dimension
  zero every section is of class `C^{k,α}`.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9, for spaces of
  sections of a vector bundle defined chartwise from spaces of vector-valued functions.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped Manifold NNReal Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  (A : FiniteBundleAtlas E M F V) (k : ℕ) (α : ℝ≥0)

namespace FiniteBundleAtlas

/-- A section has `C^{k,α}` readings: in every chart of `A` its reading agrees on the chart image
with an element of `C^{k,α}(A.image i, F)`. -/
def MemHolderSection (s : ∀ x, V x) : Prop :=
  ∀ i, ∃ f : CkHolderSpaceOn k α (A.image i) F, ∀ y : A.image i, f y = A.coord i s y

variable {A k α}

theorem memHolderSection_iff {s : ∀ x, V x} :
    A.MemHolderSection k α s ↔
      ∀ i, ∃ f : CkHolderSpaceOn k α (A.image i) F, ∀ y : A.image i, f y = A.coord i s y :=
  Iff.rfl

/-- If `w` consists of the readings of `s`, then the extension by zero of each component agrees
with the reading of `s` on the image of the chart. -/
theorem eqOn_extend_coord {w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F} {s : ∀ x, V x}
    (hs : ∀ i, ∀ y : A.image i, w i y = A.coord i s y) (i : Fin A.n) :
    EqOn (w i).extend (A.coord i s) (A.image i) := fun y hy ↦
  ((w i).extend_apply ⟨y, hy⟩).trans (hs i ⟨y, hy⟩)

/-- **Constant changes of the model fibre.** Let the charts of a finite bundle atlas `B` of a bundle
`V'` have images inside those of the charts `σ i` of `A`, and let the reading of a section `t` of
`V'` in chart `i` be a fixed continuous linear map applied to the reading of a section `s` of `V`.
If `s` has `C^{k,α}` readings, so does `t`. -/
theorem MemHolderSection.of_coord_eq_clm_apply {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
    [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] {B : FiniteBundleAtlas E M F' V'}
    {s : ∀ x, V x} {t : ∀ x, V' x} (σ : Fin B.n → Fin A.n) (hσ : ∀ i, B.image i ≤ A.image (σ i))
    (L : Fin B.n → F →L[ℝ] F')
    (h : ∀ i, ∀ y ∈ B.image i, B.coord i t y = L i (A.coord (σ i) s y))
    (hs : A.MemHolderSection k α s) : B.MemHolderSection k α t := fun i ↦ by
  obtain ⟨f, hf⟩ := hs (σ i)
  exact ⟨CkHolderSpaceOn.compLeftL (L i) (CkHolderSpaceOn.restrictL (hσ i) f), fun y ↦ by
    rw [CkHolderSpaceOn.compLeftL_apply, CkHolderSpaceOn.restrictL_apply, hf, h i y y.property]⟩

end FiniteBundleAtlas

variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]

namespace FiniteBundleAtlas

/-- The tuples of `C^{k,α}` chart components of sections: a tuple `w` belongs to it when some
section `s` has, in every chart `i`, reading `A.coord i s` equal to `w i` on `A.image i`. -/
def holderSections : Submodule ℝ (∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) where
  carrier := {w | ∃ s : ∀ x, V x, ∀ i, ∀ y : A.image i, w i y = A.coord i s y}
  add_mem' := by
    rintro w w' ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, fun i y ↦ by
      rw [Pi.add_apply, CkHolderSpaceOn.coe_add, Pi.add_apply, hs, ht,
          A.coord_add i s t y.property]⟩
  zero_mem' := ⟨0, fun i y ↦ by
    rw [Pi.zero_apply, CkHolderSpaceOn.coe_zero, Pi.zero_apply,
      A.coord_eq_zero (s := 0) y.property rfl]⟩
  smul_mem' := by
    rintro c w ⟨s, hs⟩
    exact ⟨c • s, fun i y ↦ by
      rw [Pi.smul_apply, CkHolderSpaceOn.coe_smul, Pi.smul_apply, hs,
          A.coord_smul i c s y.property]⟩

variable {A k α}

theorem mem_holderSections_iff {w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F} :
    w ∈ A.holderSections k α ↔ ∃ s : ∀ x, V x, ∀ i, ∀ y : A.image i, w i y = A.coord i s y :=
  Iff.rfl

/-- **The cocycle description.** A tuple of `C^{k,α}` chart components consists of the readings of
a section exactly when, on the overlap of every two charts `i` and `i'`, the component in chart
`i'` is the coordinate change of the bundle applied to the component in chart `i` at the
transition point. -/
theorem mem_holderSections_iff_forall_eqOn
    {w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F} :
    w ∈ A.holderSections k α ↔ ∀ i i', EqOn (w i').extend
      (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y)
        ((w i).extend (A.transition i i' y))) (A.overlap i i') := by
  constructor
  · rintro ⟨s, hs⟩ i i' y hy
    dsimp only
    rw [eqOn_extend_coord hs i' (A.overlap_subset_image i i' hy), A.coord_eq_coordChange s hy,
      eqOn_extend_coord hs i (A.overlap_subset_image i' i (A.transition_mem_overlap hy))]
  · intro h
    obtain ⟨t, -, ht⟩ := A.exists_continuous_coord_eqOn
      (fun i ↦ (w i).contDiffOn_extend.continuousOn) h
    exact ⟨t, fun i y ↦ by rw [← CkHolderSpaceOn.extend_apply, ht i y.property]⟩

variable (A k α)

/-- The tuples of `C^{k,α}` chart components of sections form a closed subspace of the product of
the Hölder spaces of the chart images. -/
theorem isClosed_holderSections :
    IsClosed (A.holderSections k α : Set (∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F)) := by
  have hset : (A.holderSections k α : Set (∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F)) =
      ⋂ i, ⋂ i', ⋂ y ∈ A.overlap i i', {w | (w i').extend y =
        (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y)
          ((w i).extend (A.transition i i' y))} := by
    ext w
    simp only [SetLike.mem_coe, mem_holderSections_iff_forall_eqOn, mem_iInter, EqOn,
      mem_ofPred_eq]
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun i' ↦ isClosed_biInter fun y _ ↦
    isClosed_eq ((CkHolderSpaceOn.continuous_extend_apply _).comp (continuous_apply i')) ?_
  exact ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y)).continuous.comp
    ((CkHolderSpaceOn.continuous_extend_apply _).comp (continuous_apply i))

end FiniteBundleAtlas

/-- The Hölder space `C^{k,α}(V)` of sections of `V` with respect to the finite bundle atlas `A`:
the tuples of `C^{k,α}` chart components of sections, with the maximum of the chartwise
`C^{k,α}` norms. -/
abbrev HolderSection : Type _ :=
  A.holderSections k α

namespace HolderSection

/-- **Completeness.** The Hölder space of sections of a vector bundle with Banach model fibre is a
Banach space. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (HolderSection A k α) :=
  (A.isClosed_holderSections k α).completeSpace_coe

variable {A k α}

/-- The norm of `C^{k,α}(V)` is the norm of the tuple of chart components, the maximum of their
`C^{k,α}` norms. -/
theorem norm_def (w : HolderSection A k α) :
    ‖w‖ = ‖(w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F)‖ :=
  (Submodule.norm_coe w).symm

/-- Each chart component has norm at most the norm of the section. -/
theorem norm_component_le (w : HolderSection A k α) (i : Fin A.n) :
    ‖(w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i‖ ≤ ‖w‖ :=
  norm_le_pi_norm _ i

/-- A bound on the norms of all chart components bounds the norm of the section. -/
theorem norm_le_of_forall_norm_component_le (w : HolderSection A k α) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖(w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i‖ ≤ C) : ‖w‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC |>.2 h

/-- The readings of the section chosen for an element of `C^{k,α}(V)` are its chart components. -/
private theorem coord_choose (w : HolderSection A k α) {i : Fin A.n} {y : E} (hy : y ∈ A.image i) :
    A.coord i w.property.choose y = (w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i ⟨y, hy⟩
        :=
  (w.property.choose_spec i ⟨y, hy⟩).symm

/-- The section of an element of `C^{k,α}(V)`: the unique section whose readings are its chart
components (`TauCeti.HolderSection.coord_toSection`). -/
def toSection : HolderSection A k α →ₗ[ℝ] ∀ x, V x where
  toFun w := w.property.choose
  map_add' w w' := A.eq_of_forall_eqOn_coord fun i y hy ↦ by
    rw [A.coord_add i _ _ hy, coord_choose _ hy, coord_choose _ hy, coord_choose _ hy]
    simp
  map_smul' c w := A.eq_of_forall_eqOn_coord fun i y hy ↦ by
    rw [RingHom.id_apply, A.coord_smul i _ _ hy, coord_choose _ hy, coord_choose _ hy]
    simp

/-- **The readings of the underlying section are the chart components.** -/
@[simp]
theorem coord_toSection (w : HolderSection A k α) (i : Fin A.n) (y : A.image i) :
    A.coord i (toSection w) y = (w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i y :=
  (w.property.choose_spec i y).symm

/-- The underlying section is the only section whose readings are the chart components. -/
theorem toSection_eq_iff {w : HolderSection A k α} {s : ∀ x, V x} :
    toSection w = s ↔
      ∀ i, ∀ y : A.image i, (w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i y =
        A.coord i s y := by
  refine ⟨fun h i y ↦ by rw [← h, coord_toSection], fun h ↦ ?_⟩
  exact A.eq_of_forall_eqOn_coord fun i y hy ↦ by rw [coord_toSection w i ⟨y, hy⟩, h i ⟨y, hy⟩]

/-- **Uniqueness.** An element of `C^{k,α}(V)` is determined by its underlying section. -/
theorem toSection_injective : Function.Injective (toSection : HolderSection A k α → ∀ x, V x) :=
  fun w w' h ↦ Subtype.ext <| funext fun i ↦ CkHolderSpaceOn.ext fun y ↦ by
    rw [← coord_toSection, ← coord_toSection, h]

/-- Two elements of `C^{k,α}(V)` are equal when their underlying sections are. -/
@[ext]
theorem ext {w w' : HolderSection A k α} (h : toSection w = toSection w') : w = w' :=
  toSection_injective h

/-- The underlying section of an element of `C^{k,α}(V)` is continuous. -/
theorem continuous_toSection (w : HolderSection A k α) :
    Continuous fun x ↦ TotalSpace.mk' F x (toSection w x) := by
  obtain ⟨t, ht, htw⟩ := A.exists_continuous_coord_eqOn
    (fun i ↦
      ((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i).contDiffOn_extend.continuousOn)
    (A.mem_holderSections_iff_forall_eqOn.1 w.property)
  obtain rfl : t = toSection w := A.eq_of_forall_eqOn_coord fun i y hy ↦ by
    rw [htw i hy, coord_toSection w i ⟨y, hy⟩, ← CkHolderSpaceOn.extend_apply]
  exact ht

/-- The underlying section of an element of `C^{k+1,α}(V)` is differentiable. -/
theorem mdifferentiableAt_toSection [IsManifold 𝓘(ℝ, E) 1 M]
    [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] (w : HolderSection A (k + 1) α) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (toSection w x)) x :=
  (FiniteBundleAtlas.contMDiff_of_forall_contDiffOn_coord (n := 1) (A := A) (fun i ↦
    ((((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i).contDiffOn
      fun y ↦ coord_toSection w i y).of_le (by norm_cast; omega))) x)
    |>.mdifferentiableAt one_ne_zero

/-- The readings of the underlying section are bounded by the norm of the section. -/
theorem norm_coord_toSection_le (w : HolderSection A k α) (i : Fin A.n) (y : A.image i) :
    ‖A.coord i (toSection w) y‖ ≤ ‖w‖ := by
  rw [coord_toSection]
  exact (CkHolderSpaceOn.norm_apply_le _ y).trans (norm_component_le w i)

/-- **Constant changes of the model fibre, norms.** Let the charts of a finite bundle atlas `B` of a
bundle `V'` have images inside those of the charts `σ i` of `A`, and let the reading of `v` in chart
`i` be a fixed continuous linear map of norm at most `C` applied to the reading of `w`. Then
`‖v‖ ≤ C ‖w‖`. -/
theorem norm_le_mul_norm_of_coord_eq_clm_apply {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
    [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
    [FiberBundle F' V'] [VectorBundle ℝ F' V'] {B : FiniteBundleAtlas E M F' V'}
    {w : HolderSection A k α} {v : HolderSection B k α} (σ : Fin B.n → Fin A.n)
    (hσ : ∀ i, B.image i ≤ A.image (σ i)) (L : Fin B.n → F →L[ℝ] F') {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ i v, ‖L i v‖ ≤ C * ‖v‖)
    (h : ∀ i, ∀ y ∈ B.image i, B.coord i (toSection v) y = L i (A.coord (σ i) (toSection w) y)) :
    ‖v‖ ≤ C * ‖w‖ := by
  refine norm_le_of_forall_norm_component_le v (by positivity) fun i ↦ ?_
  have he : (v : ∀ i : Fin B.n, CkHolderSpaceOn k α (B.image i) F') i =
      CkHolderSpaceOn.compLeftL (L i) (CkHolderSpaceOn.restrictL (hσ i)
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) (σ i))) :=
    CkHolderSpaceOn.ext fun y ↦ by
      rw [CkHolderSpaceOn.compLeftL_apply, CkHolderSpaceOn.restrictL_apply, ← coord_toSection,
        ← coord_toSection, h i y y.property]
  rw [he]
  refine ((CkHolderSpaceOn.compLeftL (L i)).le_of_opNorm_le
    (CkHolderSpaceOn.norm_compLeftL_le _) _).trans ?_
  gcongr
  · exact ContinuousLinearMap.opNorm_le_bound _ hC (hL i)
  · exact ((CkHolderSpaceOn.restrictL (hσ i)).le_of_opNorm_le
      (CkHolderSpaceOn.norm_restrictL_le_one _) _).trans
        ((one_mul _).trans_le (norm_component_le w (σ i)))

/-- **Constant isometries of the model fibre, norms.** Let the charts `i` of a finite bundle atlas
`B` of a bundle `V'` have the same images as the charts `σ i` of `A`, for a surjection `σ`, and let
the reading of `v` in chart `i` be a fixed linear isometry equivalence applied to the reading of
`w`. Then `‖v‖ = ‖w‖`. -/
theorem norm_eq_of_coord_eq_linearIsometryEquiv_apply {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
    [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
    [FiberBundle F' V'] [VectorBundle ℝ F' V'] {B : FiniteBundleAtlas E M F' V'}
    {w : HolderSection A k α} {v : HolderSection B k α} {σ : Fin B.n → Fin A.n}
    (hσs : Function.Surjective σ) (hσ : ∀ i, B.image i = A.image (σ i)) (L : Fin B.n → F ≃ₗᵢ[ℝ] F')
    (h : ∀ i, ∀ y ∈ B.image i, B.coord i (toSection v) y = L i (A.coord (σ i) (toSection w) y)) :
    ‖v‖ = ‖w‖ := by
  refine le_antisymm ((norm_le_mul_norm_of_coord_eq_clm_apply σ (fun i ↦ (hσ i).le)
    (fun i ↦ (L i : F →L[ℝ] F')) zero_le_one (fun i u ↦ by simp) h).trans_eq (one_mul _)) ?_
  obtain ⟨τ, hτ⟩ := hσs.hasRightInverse
  refine (norm_le_mul_norm_of_coord_eq_clm_apply τ (fun i ↦ by rw [hσ, hτ i])
    (fun i ↦ ((L (τ i)).symm : F' →L[ℝ] F)) zero_le_one (fun i u ↦ by simp)
    fun i y hy ↦ ?_).trans_eq (one_mul _)
  rw [h _ y (by rwa [hσ, hτ i]), hτ i]
  simp

/-- **Joint continuity.** The value `toSection w x` depends jointly continuously on the element `w`
of `C^{k,α}(V)` and the point `x`: in a chart, the readings of `w` and `w₀` differ by at most
`‖w - w₀‖`. -/
theorem continuous_totalSpace_toSection :
    Continuous fun p : HolderSection A k α × M ↦ TotalSpace.mk' F p.2 (toSection p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨w₀, x₀⟩ ↦ ?_
  obtain ⟨i, hi⟩ := A.exists_mem_dom x₀
  have hs : TotalSpace.mk' F x₀ (toSection w₀ x₀) ∈ (A.triv i).source :=
    (A.triv i).mem_source.2 (A.dom_subset_baseSet i hi)
  refine ((A.triv i).tendsto_nhds_iff hs).2 ⟨continuous_snd.continuousAt, ?_⟩
  -- The reading of `w` differs from that of `w₀` by at most `‖w - w₀‖`, uniformly in the point.
  have h₀ := (((A.triv i).tendsto_nhds_iff hs).1 (continuous_toSection w₀).continuousAt).2.comp
    (continuous_snd (X := HolderSection A k α).tendsto (w₀, x₀))
  have h₁ : Tendsto (fun p : HolderSection A k α × M ↦ ‖p.1 - w₀‖) (𝓝 (w₀, x₀)) (𝓝 0) := by
    have h := (continuous_fst (X := HolderSection A k α) (Y := M)).tendsto (w₀, x₀)
    simpa using (h.sub_const w₀).norm
  refine h₀.congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h₁)
  filter_upwards [continuous_snd.continuousAt.eventually ((A.isOpen_dom i).mem_nhds hi)] with p hp
  have hy := A.mem_image.2 ⟨p.2, hp, rfl⟩
  have h := norm_coord_toSection_le (p.1 - w₀) i ⟨_, hy⟩
  rwa [map_sub, A.coord_sub i _ _ hy, A.coord_chart _ hp, A.coord_chart _ hp, ← dist_eq_norm,
    dist_comm] at h

/-- The reading of the underlying section of an element of `C^{k,α}(V)` at a point of the image of
a chart depends continuously on the element. -/
theorem continuous_coord_toSection {i : Fin A.n} {y : E} (hy : y ∈ A.image i) :
    Continuous fun w : HolderSection A k α ↦ A.coord i (toSection w) y := by
  refine ((CkHolderSpaceOn.continuous_extend_apply y).comp
    ((continuous_apply i).comp continuous_subtypeVal)).congr fun w ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, coord_toSection w i ⟨y, hy⟩,
    ← CkHolderSpaceOn.extend_apply]

/-- The derivative of the reading of the underlying section of an element of `C^{k+1,α}(V)` at a
point of the image of a chart depends continuously on the element. -/
theorem continuous_fderiv_coord_toSection {i : Fin A.n} {y : E} (hy : y ∈ A.image i) :
    Continuous fun w : HolderSection A (k + 1) α ↦ fderiv ℝ (A.coord i (toSection w)) y := by
  refine ((CkHolderSpaceOn.continuous_extend_apply y).comp
    ((CkHolderSpaceOn.fderivL k α (A.image i) F).continuous.comp
      ((continuous_apply i).comp continuous_subtypeVal))).congr fun w ↦ ?_
  rw [Function.comp_apply, CkHolderSpaceOn.extend_apply_of_mem _ hy]
  exact CkHolderSpaceOn.fderivL_apply_eq_fderiv _ (coord_toSection w i) ⟨y, hy⟩

/-- **Continuity from pointwise readings.** When the model fibre is complete, a linear map from a
Banach space into `C^{k,α}(V)` is continuous as soon as the reading of the underlying section at the
image of each point of each chart domain depends continuously on the argument: by the closed graph
theorem, since these readings determine the section. -/
theorem continuous_of_continuous_coord_chart {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [CompleteSpace F] (L : X →ₗ[ℝ] HolderSection A k α)
    (h : ∀ i x, x ∈ A.dom i → Continuous fun u ↦ A.coord i (toSection (L u)) (A.chart i x)) :
    Continuous L :=
  L.continuous_of_seq_closed_graph fun _ w v hu hv ↦ ext <| funext fun x ↦
    let ⟨i, hx⟩ := A.exists_mem_dom x
    A.eq_of_coord_chart_eq hx <| tendsto_nhds_unique
      (((continuous_coord_toSection (A.mem_image.2 ⟨x, hx, rfl⟩)).tendsto v).comp hv)
      (((h i x hx).tendsto w).comp hu)

/-- The element of `C^{k,α}(V)` defined by a section whose readings are `C^{k,α}`. -/
def ofSection (s : ∀ x, V x) (hs : A.MemHolderSection k α s) : HolderSection A k α :=
  ⟨fun i ↦ (hs i).choose, s, fun i ↦ (hs i).choose_spec⟩

/-- The chart components of `ofSection s` are the readings of `s`. -/
@[simp]
theorem ofSection_apply (s : ∀ x, V x) (hs : A.MemHolderSection k α s) (i : Fin A.n)
    (y : A.image i) :
    (ofSection s hs : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i y = A.coord i s y :=
  (hs i).choose_spec y

@[simp]
theorem toSection_ofSection (s : ∀ x, V x) (hs : A.MemHolderSection k α s) :
    toSection (ofSection s hs) = s :=
  toSection_eq_iff.2 (ofSection_apply s hs)

@[simp]
theorem ofSection_toSection (w : HolderSection A k α) (hs : A.MemHolderSection k α (toSection w)) :
    ofSection (toSection w) hs = w :=
  toSection_injective (toSection_ofSection _ hs)

end HolderSection

namespace FiniteBundleAtlas

variable {A k α}

/-- The underlying section of an element of `C^{k,α}(V)` has `C^{k,α}` readings. -/
theorem memHolderSection_toSection (w : HolderSection A k α) :
    A.MemHolderSection k α (HolderSection.toSection w) :=
  fun i ↦ ⟨(w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i,
    fun y ↦ (HolderSection.coord_toSection w i y).symm⟩

/-- **The sections of class `C^{k,α}`.** A section has `C^{k,α}` readings exactly when it is the
underlying section of an element of `C^{k,α}(V)`. -/
theorem memHolderSection_iff_exists_toSection_eq {s : ∀ x, V x} :
    A.MemHolderSection k α s ↔ ∃ w : HolderSection A k α, HolderSection.toSection w = s :=
  ⟨fun hs ↦ ⟨HolderSection.ofSection s hs, HolderSection.toSection_ofSection s hs⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ memHolderSection_toSection w⟩

/-- The zero section is of class `C^{k,α}`. -/
theorem MemHolderSection.zero : A.MemHolderSection k α (0 : ∀ x, V x) :=
  memHolderSection_iff_exists_toSection_eq.2 ⟨0, map_zero _⟩

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- **Sections over a manifold of dimension zero.** If the model space has at most one point,
every section is of class `C^{k,α}`: its readings are constant on the chart images. -/
theorem memHolderSection_of_subsingleton [Subsingleton E] (s : ∀ x, V x) :
    A.MemHolderSection k α s := fun i ↦ by
  set g := A.coord i s
  have hg : ContDiffOn ℝ k g (A.image i) :=
    (contDiffOn_const (c := g 0)).congr fun y _ ↦ congrArg g (Subsingleton.elim y 0)
  refine ⟨CkHolderSpaceOn.ofContDiffOn g hg
    (fun m _ ↦ ⟨‖iteratedFDeriv ℝ m g 0‖, fun y ↦ by rw [Subsingleton.elim (y : E) 0]⟩)
    ⟨0, fun y z ↦ by rw [Subtype.ext (Subsingleton.elim (y : E) z), edist_self]; exact zero_le⟩,
    fun y ↦ CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ y⟩

/-- A sum of sections of class `C^{k,α}` is of class `C^{k,α}`. -/
theorem MemHolderSection.add {s t : ∀ x, V x} (hs : A.MemHolderSection k α s)
    (ht : A.MemHolderSection k α t) : A.MemHolderSection k α (s + t) := by
  obtain ⟨w, rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 hs
  obtain ⟨w', rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 ht
  exact memHolderSection_iff_exists_toSection_eq.2 ⟨w + w', map_add _ w w'⟩

/-- A scalar multiple of a section of class `C^{k,α}` is of class `C^{k,α}`. -/
theorem MemHolderSection.smul (c : ℝ) {s : ∀ x, V x} (hs : A.MemHolderSection k α s) :
    A.MemHolderSection k α (c • s) := by
  obtain ⟨w, rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 hs
  exact memHolderSection_iff_exists_toSection_eq.2 ⟨c • w, map_smul _ c w⟩

/-- Sections of class `C^{k,α}` are continuous. -/
theorem MemHolderSection.continuous {s : ∀ x, V x} (hs : A.MemHolderSection k α s) :
    Continuous fun x ↦ TotalSpace.mk' F x (s x) := by
  obtain ⟨w, rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 hs
  exact HolderSection.continuous_toSection w

/-- Sections of class `C^{k,α}` are `Cᵏ`. -/
theorem MemHolderSection.contMDiff [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]
    {s : ∀ x, V x} (hs : A.MemHolderSection k α s) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x (s x) :=
  contMDiff_of_forall_contDiffOn_coord (A := A) fun i ↦
    let ⟨f, hf⟩ := memHolderSection_iff.1 hs i
    f.contDiffOn fun y ↦ (hf y).symm

end FiniteBundleAtlas

end TauCeti

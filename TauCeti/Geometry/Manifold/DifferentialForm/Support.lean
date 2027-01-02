/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Chart
public import TauCeti.Geometry.Manifold.Boundary.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Topological support of rough differential forms

This file establishes how the topological support of a rough differential form behaves under
scalar multiplication, pullback, exterior differentiation and finite decompositions.
Pullback along a continuous open map with invertible derivative carries the support to its
preimage.
A form supported in the source of an open partial homeomorphism `e` and agreeing there with the
pullback of `φ` along a map that coincides with `e` on that source has its support carried by `e`
into that of `φ`, and compact when the support of `φ` is compact and lies in the target of `e`.
Locality of the exterior derivative
preserves support and compact support without any regularity assumption. A rough form is a dependent
function whose fibre at `x` is
`TangentSpace I x [⋀^Fin k]→L[ℝ] F`, so Mathlib's `tsupport` is used with the model-space codomain
`E [⋀^Fin k]→L[ℝ] F` supplied explicitly.

Weights summing to one on the support of a form give a finite form decomposition.
Extension by zero in a chart preserves compact support when the form is supported inside that
chart; on its target the extension has the same germ within the model range.

The restriction of a rough form to a set `s`, extended by zero (`TauCeti.RoughForm.indicator`), has
support in both the support of the form and the closure of `s`, and pulls back along any map to
the restriction of the pulled back form to the preimage of `s`
(`TauCeti.RoughForm.mpullback_indicator`). A form is the sum of its restrictions to the pieces of a
finite partition (`TauCeti.RoughForm.sum_indicator_eq_self`).
-/

public section

noncomputable section

open Filter Set Function
open scoped Manifold Topology

namespace TauCeti

variable {E H X E' H' Y F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {k : ℕ}

namespace RoughForm

section SMul

variable [ContinuousConstSMul ℝ F]

-- Mathlib's `tsupport_smul_subset_right` at the codomain `E [⋀^Fin k]→L[ℝ] F` times out at `whnf`
-- matching the fibrewise scalar action on `TangentSpace I x [⋀^Fin k]→L[ℝ] F`, so this is proved
-- directly.
/-- Scalar multiplication does not enlarge the support of a rough form. -/
theorem tsupport_smul_subset (c : ℝ) (φ : RoughForm I X F k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (c • φ) ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ := by
  refine closure_minimal ?_ (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ)
  intro x hx
  by_contra hxsupport
  have hφ : φ x = 0 := by
    by_contra h
    exact hxsupport (subset_tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ h)
  apply hx
  ext v
  simp [hφ]
  rfl

/-- Multiplication by a nonzero constant preserves the support of a rough form. -/
theorem tsupport_smul (c : ℝ) (φ : RoughForm I X F k) (hc : c ≠ 0) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (c • φ) =
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ := by
  simp only [_root_.tsupport]
  congr 1
  ext x
  -- Reduce set membership and the fibrewise scalar action; function-support lemmas expect
  -- a fixed codomain, whereas the form is a dependent section.
  change c • φ x ≠ 0 ↔ φ x ≠ 0
  apply not_congr
  constructor
  · intro h
    ext v
    exact (isUnit_iff_ne_zero.mpr hc).smul_eq_zero.mp
      (congrArg (fun L : TangentSpace I x [⋀^Fin k]→L[ℝ] F ↦ L v) h)
  · intro h
    ext v
    simp [h]

/-- Transporting a rough form along an equality of degrees preserves its support. -/
theorem tsupport_cast [IsTopologicalAddGroup F] {m n : ℕ} (h : m = n) (φ : RoughForm I X F m) :
    _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] F)
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I X F q) h φ) =
      _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] F) φ := by
  subst h
  rfl

end SMul

/-- A point lies in the support of a rough form, taken with the model-space codomain
`E [⋀^Fin k]→L[ℝ] F`, exactly when the form is nonzero in the tangent fibre there. -/
theorem mem_support_iff {φ : RoughForm I X F k} {x : X} :
    x ∈ support (M := E [⋀^Fin k]→L[ℝ] F) φ ↔ φ x ≠ 0 :=
  Iff.rfl

/-- The zero form has compact topological support. -/
theorem isCompact_tsupport_zero :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (0 : RoughForm I X F k)) := by
  -- Identify the dependent zero section with a fixed-codomain zero function so that
  -- the function `tsupport_zero` simplification applies.
  change IsCompact (_root_.tsupport (0 : X → E [⋀^Fin k]→L[ℝ] F))
  simp

/-- The sum of two forms with compact topological support has compact topological support. -/
theorem isCompact_tsupport_add [ContinuousAdd F] {φ ψ : RoughForm I X F k}
    (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ))
    (hψ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ψ)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (φ + ψ)) :=
  -- The dependent tangent fibres are definitionally the model space `E`, so the form is a
  -- function with the fixed codomain from which `HasCompactSupport.add` infers its argument.
  HasCompactSupport.add (f := (show X → E [⋀^Fin k]→L[ℝ] F from φ)) hφ hψ

/-- The topological support of a pullback is contained in the preimage of the original support. -/
theorem tsupport_mpullback_subset_preimage [ContinuousAdd F] [ContinuousConstSMul ℝ F]
    {f : X → Y} (hf : Continuous f)
    (φ : RoughForm I' Y F k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (mpullback I I' f φ) ⊆
      f ⁻¹' _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ := by
  refine closure_minimal ?_
    ((_root_.isClosed_tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ).preimage hf)
  intro x hx
  apply subset_tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ
  intro hφ
  exact hx (mpullback_apply_eq_zero hφ)

/-- Pullback by a proper map preserves compact topological support. -/
theorem isCompact_tsupport_mpullback [ContinuousAdd F] [ContinuousConstSMul ℝ F]
    {f : X → Y} (hf : IsProperMap f)
    {φ : RoughForm I' Y F k}
    (hφ : IsCompact (_root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (mpullback I I' f φ)) :=
  (hf.isCompact_preimage hφ).of_isClosed_subset
    (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) _)
    (tsupport_mpullback_subset_preimage hf.continuous φ)

/-- Along a continuous open map whose manifold derivative is invertible at every point, for
instance a homeomorphism or an open embedding, the topological support of a pullback is the
preimage of the support of the form. -/
theorem tsupport_mpullback_eq_preimage [ContinuousAdd F] [ContinuousConstSMul ℝ F]
    (φ : RoughForm I' Y F k) {f : X → Y} (hf : Continuous f)
    (hfo : IsOpenMap f) (hd : ∀ x, (mfderiv I I' f x).IsInvertible) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (mpullback I I' f φ) =
      f ⁻¹' _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ := by
  refine (tsupport_mpullback_subset_preimage hf φ).antisymm ?_
  -- An open continuous map pulls closures back to closures, so it suffices to compare supports.
  refine (hfo.preimage_closure_eq_closure_preimage hf _).trans_subset (closure_mono fun x hx ↦ ?_)
  intro h₀
  apply hx
  obtain ⟨e, he⟩ := hd x
  ext v
  have h := (mpullback_apply f φ x (fun i ↦ e.symm (v i))).symm.trans
    (congrArg (fun ω ↦ ω (fun i ↦ e.symm (v i))) h₀)
  simp only [← he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
  -- Both sides evaluate the zero form of the dependent fibre, which is `0` by definition; the
  -- fibre types obstruct rewriting with `FunLike.coe_zero`.
  exact h.trans rfl

section Indicator

/-- The restriction of a rough form to a set `s`, extended by zero: it agrees with `ω` at the
points of `s` and vanishes at the others. -/
def indicator (s : Set X) (ω : RoughForm I X F k) : RoughForm I X F k :=
  (s.indicator (ω : X → E [⋀^Fin k]→L[ℝ] F) : X → E [⋀^Fin k]→L[ℝ] F)

/-- The restriction of `ω` to `s` is the indicator function of `s` applied to the underlying
function of `ω`. -/
theorem indicator_def (s : Set X) (ω : RoughForm I X F k) :
    ω.indicator s = (s.indicator (ω : X → E [⋀^Fin k]→L[ℝ] F) : X → E [⋀^Fin k]→L[ℝ] F) :=
  (rfl)

/-- The restriction of `ω` to `s` takes the value `ω x` at the points `x` of `s` and `0` at the
others. -/
theorem indicator_apply (s : Set X) (ω : RoughForm I X F k) (x : X) [Decidable (x ∈ s)] :
    ω.indicator s x = if x ∈ s then ω x else 0 :=
  Set.indicator_apply (M := E [⋀^Fin k]→L[ℝ] F) s ω x

@[simp]
theorem indicator_apply_of_mem {s : Set X} (ω : RoughForm I X F k) {x : X} (hx : x ∈ s) :
    ω.indicator s x = ω x :=
  Set.indicator_of_mem (M := E [⋀^Fin k]→L[ℝ] F) hx ω

@[simp]
theorem indicator_apply_of_notMem {s : Set X} (ω : RoughForm I X F k) {x : X} (hx : x ∉ s) :
    ω.indicator s x = 0 :=
  Set.indicator_of_notMem (M := E [⋀^Fin k]→L[ℝ] F) hx ω

@[simp]
theorem indicator_univ (ω : RoughForm I X F k) : ω.indicator univ = ω :=
  Set.indicator_univ (M := E [⋀^Fin k]→L[ℝ] F) ω

@[simp]
theorem indicator_empty (ω : RoughForm I X F k) : ω.indicator ∅ = 0 :=
  Set.indicator_empty (M := E [⋀^Fin k]→L[ℝ] F) ω

@[simp]
theorem indicator_zero (s : Set X) : (0 : RoughForm I X F k).indicator s = 0 :=
  Set.indicator_zero (E [⋀^Fin k]→L[ℝ] F) s

@[simp]
theorem indicator_add [ContinuousAdd F] (s : Set X) (ω η : RoughForm I X F k) :
    (ω + η).indicator s = ω.indicator s + η.indicator s :=
  Set.indicator_add (M := E [⋀^Fin k]→L[ℝ] F) s ω η

/-- **A form is the sum of its restrictions to a finite partition.** If `X` is the union of finitely
many pairwise disjoint sets `U i`, a rough form on `X` is the sum of its restrictions to the `U i`,
extended by zero. -/
theorem sum_indicator_eq_self [ContinuousAdd F] {ι : Type*} [Fintype ι] {U : ι → Set X}
    (hU : Pairwise (Disjoint on U)) (hX : ⋃ i, U i = univ) (φ : RoughForm I X F k) :
    ∑ i, φ.indicator (U i) = φ := by
  -- `RoughForm.indicator` is `Set.indicator` for functions into the model fibre, to which every
  -- tangent space fibre unfolds; Mathlib's lemma applies to such nondependent functions.
  have h := Finset.indicator_biUnion (β := E [⋀^Fin k]→L[ℝ] F) Finset.univ U (f := φ)
    fun _ _ _ _ hij ↦ hU hij
  rw [show ⋃ i ∈ Finset.univ, U i = univ by simpa using hX] at h
  simp only [indicator_def]
  funext x
  exact (Finset.sum_apply (M := fun _ ↦ E [⋀^Fin k]→L[ℝ] F) x _ _).trans
    ((congrFun h x).symm.trans (congrFun (Set.indicator_univ (M := E [⋀^Fin k]→L[ℝ] F) φ) x))

@[simp]
theorem indicator_smul [ContinuousConstSMul ℝ F] (s : Set X) (c : ℝ) (ω : RoughForm I X F k) :
    (c • ω).indicator s = c • ω.indicator s :=
  -- `Set.indicator_const_smul` needs `SMulZeroClass`, which the model fibre only has when `F` has
  -- continuous addition; scaling by `c` fixes `0`, which is all the indicator needs.
  Set.indicator_comp_of_zero (M := E [⋀^Fin k]→L[ℝ] F) (g := (c • ·)) (by ext; simp)

/-- The support of the restriction of `ω` to `s` is the part of the support of `ω` in `s`. -/
@[simp]
theorem support_indicator (s : Set X) (ω : RoughForm I X F k) :
    Function.support (M := E [⋀^Fin k]→L[ℝ] F) (ω.indicator s) =
      s ∩ Function.support (M := E [⋀^Fin k]→L[ℝ] F) ω :=
  Set.support_indicator (M := E [⋀^Fin k]→L[ℝ] F)

/-- The support of a restriction is contained in the support of the form. -/
theorem tsupport_indicator_subset (s : Set X) (ω : RoughForm I X F k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (ω.indicator s) ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ω :=
  closure_mono ((support_indicator s ω).trans_subset inter_subset_right)

/-- The support of a restriction to `s` is contained in the closure of `s`. -/
theorem tsupport_indicator_subset_closure (s : Set X) (ω : RoughForm I X F k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (ω.indicator s) ⊆ closure s :=
  closure_mono (Set.support_indicator_subset (M := E [⋀^Fin k]→L[ℝ] F))

/-- Pulling back the restriction of a form to `s` gives the restriction of the pulled back form to
the preimage of `s`. -/
theorem mpullback_indicator [ContinuousAdd F] [ContinuousConstSMul ℝ F]
    (f : X → Y) (s : Set Y) (ω : RoughForm I' Y F k) :
    mpullback I I' f (ω.indicator s) = (mpullback I I' f ω).indicator (f ⁻¹' s) := by
  funext x
  by_cases hx : f x ∈ s
  · rw [indicator_apply_of_mem _ (mem_preimage.mpr hx)]
    exact mpullback_apply_congr (indicator_apply_of_mem ω hx)
  · rw [indicator_apply_of_notMem _ fun h ↦ hx (mem_preimage.mp h)]
    exact mpullback_apply_eq_zero (indicator_apply_of_notMem ω hx)

end Indicator

end RoughForm

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {E H X E' H' Y F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul ℝ F]
  {k : ℕ} (e : OpenPartialHomeomorph X Y) {f : X → Y}

/-- Let `e` be an open partial homeomorphism agreeing with a map `f` on its source. A form `ψ`
supported in the source of `e` that agrees there with `f^*φ` has its support carried by `e` into
the support of `φ`. -/
theorem mapsTo_tsupport_of_eq_mpullback (hfe : EqOn f e e.source) {φ : RoughForm I' Y F k}
    {ψ : RoughForm I X F k} (hψ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ψ ⊆ e.source)
    (hψφ : ∀ x ∈ e.source, ψ x = mpullback I I' f φ x) :
    MapsTo e (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ψ)
      (_root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ) := fun x hx ↦ by
  refine closure_mono ?_ ((e.continuousAt (hψ hx)).continuousWithinAt.mem_closure_image hx)
  rintro _ ⟨z, hz, rfl⟩ hφz
  have hzs := hψ (subset_tsupport (α := E [⋀^Fin k]→L[ℝ] F) ψ hz)
  have hφz' : φ (f z) = 0 := by rw [hfe hzs]; exact hφz
  exact hz ((hψφ z hzs).trans (mpullback_apply_eq_zero hφz'))

/-- Let `e` be an open partial homeomorphism agreeing with a map `f` on its source, and let `φ` be
a form with compact support in the target of `e`. A form `ψ` supported in the source of `e` that
agrees there with `f^*φ` has compact support: a closed subset of the image of the support of `φ`
under the inverse of `e`. -/
theorem isCompact_tsupport_of_eq_mpullback (hfe : EqOn f e e.source) {φ : RoughForm I' Y F k}
    {ψ : RoughForm I X F k} (hφ : IsCompact (_root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ))
    (hφt : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ ⊆ e.target)
    (hψ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ψ ⊆ e.source)
    (hψφ : ∀ x ∈ e.source, ψ x = mpullback I I' f φ x) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ψ) :=
  (hφ.image_of_continuousOn (e.continuousOn_symm.mono hφt)).of_isClosed_subset
    (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) _)
    fun x hx ↦ ⟨e x, e.mapsTo_tsupport_of_eq_mpullback hfe hψ hψφ hx, e.left_inv (hψ hx)⟩

/-- Let `e` be an open partial homeomorphism agreeing with a map `f` on its source, and let `φ` be
a form with compact support in the target of `e`. On a Hausdorff space, a form `ψ` vanishing off the
source of `e` and agreeing there with `f^*φ`, such as `f^*φ` extended by zero off the source, is
supported in the source of `e`. -/
theorem tsupport_subset_source_of_eq_mpullback [T2Space X] (hfe : EqOn f e e.source)
    {φ : RoughForm I' Y F k} {ψ : RoughForm I X F k}
    (hφ : IsCompact (_root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ))
    (hφt : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ ⊆ e.target)
    (hψ0 : ∀ x ∉ e.source, ψ x = 0) (hψφ : ∀ x ∈ e.source, ψ x = mpullback I I' f φ x) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ψ ⊆ e.source := by
  -- `ψ` vanishes off the source and `f^*φ` vanishes off the preimage of the support of `φ`, so
  -- the support of `ψ` lies in the image of the support of `φ` under the inverse of `e`. That set
  -- is compact, hence closed, and lies in the source.
  have hK := hφ.image_of_continuousOn (e.continuousOn_symm.mono hφt)
  refine (closure_minimal (fun x hx ↦ ?_) hK.isClosed).trans
    (image_subset_iff.mpr fun q hq ↦ e.map_target (hφt hq))
  have hxs : x ∈ e.source := by_contra fun h ↦ hx (hψ0 x h)
  have hfx : f x ∈ _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ := by_contra fun h ↦
    hx ((hψφ x hxs).trans (mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport h)))
  exact ⟨f x, hfx, by rw [hfe hxs, e.left_inv hxs]⟩

end OpenPartialHomeomorph

namespace TauCeti.RoughForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Locality of the actual exterior derivative prevents enlargement of a form's support.
No regularity assumption is needed. -/
theorem tsupport_mextDeriv_subset (φ : RoughForm I M F k) :
    _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) (TauCeti.mextDeriv φ) ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ := by
  -- Expose support as a closure: its dependent form fibres do not match function-support lemmas.
  change closure {x | TauCeti.mextDeriv φ x ≠ 0} ⊆ _
  apply closure_minimal _ (_root_.isClosed_tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)
  intro x hx
  by_contra hnot
  have hz : ∀ᶠ y in 𝓝 x, φ y = (0 : RoughForm I M F k) y := by
    have hn := (_root_.isClosed_tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ).isOpen_compl
    filter_upwards [hn.mem_nhds hnot] with y hy
    exact _root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin _]→L[ℝ] F) hy
  have heq := mextDeriv_congr_of_eventuallyEq hz
  rw [mextDeriv_zero] at heq
  exact hx heq

/-- Compact support is preserved by the actual exterior derivative, without a regularity
assumption. -/
theorem isCompact_tsupport_mextDeriv {φ : RoughForm I M F k}
    (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] F) (TauCeti.mextDeriv φ)) :=
  hφ.of_isClosed_subset (_root_.isClosed_tsupport (α := E [⋀^Fin _]→L[ℝ] F) _)
    (φ.tsupport_mextDeriv_subset)

variable {ι : Type*}

/-- Weights summing to one on the support give an actual finite form decomposition. -/
theorem eq_sum_fun_smul [Fintype ι] (φ : RoughForm I M F k) (ρ : ι → M → ℝ)
    (hρ : ∀ x ∈ (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ), ∑ i, ρ i x = 1) :
    φ = (fun x ↦ ∑ i, ρ i x • φ x) := by
  funext x
  by_cases hx : x ∈ (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)
  · rw [← Finset.sum_smul, hρ x hx, one_smul]
  · have hz : φ x = 0 :=
      _root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin _]→L[ℝ] F) hx
    simp [hz]

end TauCeti.RoughForm

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The coordinate extension of a form supported inside a chart has support inside the compact
coordinate image of the original support. -/
theorem RoughForm.tsupport_indicator_inChartAt_subset (φ : RoughForm I M F k) (α : M)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source) :
    _root_.tsupport ((extChartAt I α).target.indicator (φ.inChartAt α)) ⊆
      (extChartAt I α) '' (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) := by
  classical
  have hK := hc.image_of_continuousOn ((continuousOn_extChartAt α).mono hs)
  apply closure_minimal _ hK.isClosed
  intro z hz
  have ht : z ∈ (extChartAt I α).target := by
    by_contra ht
    exact hz (indicator_of_notMem ht _)
  refine ⟨(extChartAt I α).symm z, ?_, (extChartAt I α).right_inv ht⟩
  apply _root_.subset_tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ
  intro hzero
  apply hz
  rw [indicator_of_mem ht]
  ext v
  rw [RoughForm.inChartAt_apply, hzero]
  rfl

/-- The zero extension of a compact chart-supported form has no support outside the target. -/
theorem RoughForm.notMem_tsupport_indicator_inChartAt (φ : RoughForm I M F k) (α : M)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source)
    {z : E} (hz : z ∉ (extChartAt I α).target) :
    z ∉ _root_.tsupport ((extChartAt I α).target.indicator (φ.inChartAt α)) := by
  intro ht
  obtain ⟨x, hx, rfl⟩ := φ.tsupport_indicator_inChartAt_subset α hc hs ht
  exact hz ((extChartAt I α).map_source (hs hx))

/-- Compact support survives extension by zero from a chart containing the form's support. -/
theorem RoughForm.hasCompactSupport_indicator_inChartAt (φ : RoughForm I M F k) (α : M)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ)) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source) :
    HasCompactSupport ((extChartAt I α).target.indicator (φ.inChartAt α)) :=
  (hc.image_of_continuousOn ((continuousOn_extChartAt α).mono hs)).of_isClosed_subset
    (_root_.isClosed_tsupport _) (φ.tsupport_indicator_inChartAt_subset α hc hs)

/-- On the target, extension by zero has the same germ within the model range as the original
coordinate form. -/
theorem RoughForm.indicator_inChartAt_eventuallyEq (φ : RoughForm I M F k) (α : M)
    {z : E} (hz : z ∈ (extChartAt I α).target) :
    (extChartAt I α).target.indicator (φ.inChartAt α) =ᶠ[𝓝[range I] z] φ.inChartAt α := by
  classical
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hz] with y hy
  exact indicator_of_mem hy _

/-- The zero extension of a compact chart-supported form whose support avoids the boundary
is supported inside the interior of the coordinate target. -/
theorem RoughForm.tsupport_indicator_inChartAt_subset_interior [IsManifold I 1 M]
    (φ : RoughForm I M F k) (α : M) (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ))
    (hs : (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) ⊆ (extChartAt I α).source)
    (hd : Disjoint (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) φ) (I.boundary M)) :
    _root_.tsupport ((extChartAt I α).target.indicator (φ.inChartAt α)) ⊆
      interior (extChartAt I α).target := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := φ.tsupport_indicator_inChartAt_subset α hc hs hy
  apply mem_interior_iff_mem_nhds.mpr
  exact ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint (k := 1)
    one_ne_zero α (hs hx)
    ((I.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      (fun hb ↦ Set.disjoint_left.mp hd hx hb))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.BoundaryInterpolation
public import TauCeti.Geometry.Symplectic.Annulus.Strip.Normalization
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Data.Set.InjOnUnion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Instances.AddCircle.Annulus

/-!
# Lifts of diffeomorphisms of the closed annulus

A diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` preserving orientation and each boundary
circle lifts to a map of the strip `S = ℝ × [0, 1]`. The predicate `TauCeti.IsStripDiffeomorph`
collects the conditions on a map of the plane which restricts to such a lift: it commutes with the
deck translations `(x, y) ↦ (x + k, y)`, maps `S` bijectively onto itself and each boundary line
into itself, and has invertible differential at the points of `S`. Off `S`, the map is only
required to commute with the deck translations and to be differentiable at the boundary lines of
`S`, so the predicate is suited to families of maps of the plane which are only controlled on the
strip.

## Main definitions

* `TauCeti.heightConj`: the conjugate of a map of the plane by an affine change of the height.
* `TauCeti.IsStripDiffeomorph`: the maps of the plane which restrict to bijections of the strip
  with invertible differentials at its points, commuting with the deck translations and
  preserving each boundary line. No `C^n` regularity is required; a `C^n` map, `1 ≤ n`, with
  this property restricts to a lift of a `C^n` diffeomorphism of the closed annulus preserving
  each boundary circle.

## Main results

* `TauCeti.IsStripDiffeomorph.comp`: these maps are closed under composition.
* `TauCeti.IsStripDiffeomorph.congr`: the predicate depends only on the restriction to the strip,
  among maps commuting with the deck translations and differentiable at the points of the strip.
* `TauCeti.IsStripDiffeomorph.symm`: the inverse of a homeomorphism of the plane with this property
  has it too.
* `TauCeti.pos_of_apply_add_of_det_fderivWithin_pos`: a map of the strip with positive Jacobian,
  preserving the line `y = 0`, is increasing along that line.
* `TauCeti.IsStripDiffeomorph.det_fderiv_pos`: a `C¹` map with this property has positive
  Jacobian determinant on the strip.
* `TauCeti.isStripDiffeomorph_stripBoundaryInterpolation`: the boundary interpolation of two
  circle lifts with positive derivative is such a map.
* `TauCeti.isStripDiffeomorph_heightConj`: so is, after an affine change of the height, a
  bijection of the plane with invertible differentials, commuting with the deck translations and
  preserving the height off a band `a < y < a + c`.
* `TauCeti.IsStripDiffeomorph.exists_diffeomorph_eqOn`: such a map equal to the identity near the
  boundary lines extends by the identity to a diffeomorphism of the plane.
-/

public section

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {f g : ℝ × ℝ → ℝ × ℝ}

/-- A map of the plane commuting with the deck translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`,
mapping the strip `ℝ × [0, 1]` bijectively onto itself and each of its boundary lines into itself,
with invertible differential at every point of the strip. The predicate asks for no `C^n`
regularity, which is a separate hypothesis: if `f` is moreover `C^n`, `1 ≤ n`, it restricts to a
lift of a `C^n` diffeomorphism of the closed annulus preserving each boundary circle. -/
structure IsStripDiffeomorph (f : ℝ × ℝ → ℝ × ℝ) : Prop extends IsStripImmersion f where
  surjOn : SurjOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)
  snd_mk_zero : ∀ x : ℝ, (f (x, 0)).2 = 0
  snd_mk_one : ∀ x : ℝ, (f (x, 1)).2 = 1

/-- A map satisfying `TauCeti.IsStripDiffeomorph` maps the strip bijectively onto itself. -/
theorem IsStripDiffeomorph.bijOn (hf : IsStripDiffeomorph f) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  ⟨hf.mapsTo, hf.injOn, hf.surjOn⟩

/-- Maps satisfying `TauCeti.IsStripDiffeomorph` are closed under composition. -/
theorem IsStripDiffeomorph.comp (hf : IsStripDiffeomorph f) (hg : IsStripDiffeomorph g) :
    IsStripDiffeomorph (f ∘ g) where
  toIsStripImmersion := hf.toIsStripImmersion.comp hg.toIsStripImmersion
  surjOn := hf.surjOn.comp hg.surjOn
  snd_mk_zero x := by
    rw [comp_apply, ← Prod.mk.eta (p := g (x, 0)), hg.snd_mk_zero, hf.snd_mk_zero]
  snd_mk_one x := by
    rw [comp_apply, ← Prod.mk.eta (p := g (x, 1)), hg.snd_mk_one, hf.snd_mk_one]

/-- Among maps commuting with the deck translations and differentiable at the points of the strip,
`TauCeti.IsStripDiffeomorph` depends only on the restriction to the strip. -/
theorem IsStripDiffeomorph.congr (hf : IsStripDiffeomorph f)
    (hgd : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, DifferentiableAt ℝ g p)
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0))
    (h : EqOn g f (univ ×ˢ Icc 0 1)) : IsStripDiffeomorph g where
  add_int := hg
  mapsTo := hf.mapsTo.congr h.symm
  injOn := hf.injOn.congr h.symm
  isInvertible p hp := by
    have hS := (uniqueDiffOn_univ (E := ℝ)).prod uniqueDiffOn_Icc_zero_one p hp
    rw [← (hgd p hp).fderivWithin hS, fderivWithin_congr h (h hp),
      (differentiableAt_of_isInvertible_fderiv (hf.isInvertible p hp)).fderivWithin hS]
    exact hf.isInvertible p hp
  surjOn := hf.surjOn.congr h.symm
  snd_mk_zero x := by rw [h ⟨mem_univ x, left_mem_Icc.2 zero_le_one⟩, hf.snd_mk_zero]
  snd_mk_one x := by rw [h ⟨mem_univ x, right_mem_Icc.2 zero_le_one⟩, hf.snd_mk_one]

/-- The inverse of a homeomorphism of the plane satisfying `TauCeti.IsStripDiffeomorph` satisfies
`TauCeti.IsStripDiffeomorph`. -/
theorem IsStripDiffeomorph.symm {e : ℝ × ℝ ≃ₜ ℝ × ℝ} (he : IsStripDiffeomorph e) :
    IsStripDiffeomorph e.symm := by
  have hmaps : MapsTo e.symm (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := he.surjOn hp
    simpa using hq
  -- By the deck translation, `e` maps each boundary line onto itself.
  have hline {y : ℝ} (hy : ∀ x, (e (x, y)).2 = y) (x : ℝ) : (e.symm (x, y)).2 = y := by
    obtain ⟨q, hq, hqx⟩ := (image_setOf_snd_eq_of_apply_add (F := e) one_ne_zero
      (fun ⟨a, b⟩ ↦ by simpa [Prod.ext_iff] using he.add_int (a, b) 1) (by fun_prop) hy).ge
      (show ((x, y) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = y} from rfl)
    rw [← hqx, e.symm_apply_apply]
    exact hq
  refine ⟨⟨fun p k ↦ ?_, hmaps, e.symm.injective.injOn, fun p hp ↦ ?_⟩, fun p hp ↦ ?_,
    hline he.snd_mk_zero, hline he.snd_mk_one⟩
  · rw [e.symm_apply_eq, he.add_int, e.apply_symm_apply]
  · -- The inverse function theorem, with the inverse `e.symm` already given.
    obtain ⟨L, hL⟩ := he.isInvertible _ (hmaps hp)
    have hd := (differentiableAt_of_isInvertible_fderiv (he.isInvertible _ (hmaps hp))).hasFDerivAt
    rw [← hL] at hd
    rw [(hd.of_local_left_inverse e.symm.continuous.continuousAt
      (.of_forall e.apply_symm_apply)).fderiv]
    exact ⟨L.symm, rfl⟩
  · exact ⟨e p, he.mapsTo hp, e.symm_apply_apply p⟩

/-- Let `F` map the strip into itself and the line `y = 0` into itself, with positive Jacobian
determinant within the strip at every point of the strip (so `F` is differentiable on the strip).
Then `F` is increasing along the line `y = 0`: if `F (x + 1, 0)` and `F (x, 0)` differ by `(d, 0)`
for every `x`, then `d > 0`. -/
theorem pos_of_apply_add_of_det_fderivWithin_pos {F : ℝ × ℝ → ℝ × ℝ}
    (hFS : MapsTo F (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (h₀ : ∀ x : ℝ, (F (x, 0)).2 = 0)
    (hdet : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderivWithin ℝ F (univ ×ˢ Icc 0 1) p).det) {d : ℝ}
    (hd : ∀ x : ℝ, F ((x, 0) + (1, 0)) = F (x, 0) + (d, 0)) : 0 < d := by
  -- Where `F` is not differentiable, its derivative is `0` by convention, with determinant `0`.
  have hF : DifferentiableOn ℝ F (univ ×ˢ Icc 0 1) := fun p hp ↦ by
    by_contra h
    have hp := hdet p hp
    simp [fderivWithin_zero_of_not_differentiableWithinAt h, ContinuousLinearMap.det] at hp
  have hmem (x : ℝ) : ((x, 0) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by simp
  have hderiv (x : ℝ) : ∃ a, 0 < a ∧ HasDerivAt (fun x ↦ (F (x, 0)).1) a x := by
    have hx := (hF _ (hmem x)).hasFDerivWithinAt
    set A := fderivWithin ℝ F (univ ×ˢ Icc 0 1) (x, 0) with hA
    have hline : HasDerivAt (fun x ↦ F (x, 0)) (A (1, 0)) x :=
      hx.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0)) (.of_forall hmem)
    -- The line `y = 0` is invariant, so the differential preserves the horizontal direction.
    have h10 : (A (1, 0)).2 = 0 := by
      have h : HasDerivAt (fun x ↦ (F (x, 0)).2) (A (1, 0)).2 x := hline.snd
      simp only [h₀] at h
      exact h.unique (hasDerivAt_const x 0)
    -- The strip lies above the line `y = 0`, so the inward normal does not point downwards.
    have h01 : 0 ≤ (A (0, 1)).2 := by
      have hmin : IsLocalMinOn (fun p ↦ (F p).2) (univ ×ˢ Icc 0 1) (x, 0) :=
        IsMinOn.isLocalMinOn fun p hp ↦ by simpa [h₀] using (hFS hp).2.1
      refine hmin.hasFDerivWithinAt_nonneg hx.snd (mem_posTangentConeAt_of_segment_subset ?_)
      exact (convex_univ.prod (convex_Icc 0 1)).segment_subset (hmem x) (by simp)
    have hpos := hdet _ (hmem x)
    rw [← hA, ContinuousLinearMap.det, LinearMap.det_finTwoProd] at hpos
    simp only [ContinuousLinearMap.coe_coe, h10, zero_mul, sub_zero] at hpos
    exact ⟨_, pos_of_mul_pos_left hpos h01, hline.fst⟩
  choose a ha hFa using hderiv
  have h := strictMono_of_deriv_pos (fun x ↦ (hFa x).deriv.symm ▸ ha x) (zero_lt_one (α := ℝ))
  have h1 := congrArg Prod.fst (hd 0)
  simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.fst_add] at h1
  linarith

/-- **Lifts preserve orientation.** A `C¹` map of the plane satisfying `TauCeti.IsStripDiffeomorph`
has positive Jacobian determinant on the strip. Indeed the determinant vanishes nowhere on the
connected strip, and if it were negative, the composite with the reflection `(x, y) ↦ (-x, y)` would
contradict `TauCeti.pos_of_apply_add_of_det_fderivWithin_pos`. -/
theorem IsStripDiffeomorph.det_fderiv_pos (hf : IsStripDiffeomorph f) (hc : ContDiff ℝ 1 f)
    {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) : 0 < (fderiv ℝ f p).det := by
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hc' : ContinuousOn (fun q ↦ (fderiv ℝ f q).det) (univ ×ˢ Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (hc.continuous_fderiv one_ne_zero)).continuousOn
  have hne {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) : (fderiv ℝ f q).det ≠ 0 :=
    ((ContinuousLinearMap.isInvertible_iff_isUnit_det _).1 (hf.isInvertible q hq)).ne_zero
  -- The determinant vanishes nowhere on the connected strip, so it has constant sign there.
  by_contra! hp0
  have hneg {q : ℝ × ℝ} (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) : (fderiv ℝ f q).det < 0 := by
    by_contra! hq0
    obtain ⟨r, hr, hr0⟩ := (isPreconnected_univ.prod isPreconnected_Icc).intermediate_value hp hq
      hc' ⟨hp0, hq0⟩
    exact hne hr hr0
  -- Then the composite of `f` with the reflection `R (x, y) = (-x, y)` has positive determinant,
  -- but carries the deck translation to its inverse.
  let R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ ℝ)
  have hR (q : ℝ × ℝ) : R q = (-q.1, q.2) := by simp [R]
  have hRS : R ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 := by ext q; simp [hR]
  have hRm : MapsTo R (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) := fun q hq ↦ by simpa [hR] using hq
  have hdetR : (R : ℝ × ℝ →L[ℝ] ℝ × ℝ).det = -1 := by
    rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
    simp [hR]
  have h := pos_of_apply_add_of_det_fderivWithin_pos (F := f ∘ R) (d := -1) (hf.mapsTo.comp hRm)
    (fun x ↦ by simpa [hR] using hf.snd_mk_zero (-x)) (fun q hq ↦ ?_) fun x ↦ ?_
  · norm_num at h
  · have h' := R.comp_right_fderivWithin (f := f) (s := univ ×ˢ Icc 0 1) (x := q)
      (by rw [hRS]; exact hS q hq)
    rw [hRS, (hc.differentiable one_ne_zero _).fderivWithin (hS _ (hRm hq))] at h'
    rw [h', ContinuousLinearMap.det_comp, hdetR]
    linarith [hneg (hRm hq)]
  · have h' := hf.add_int (-x - 1, 0) 1
    simp only [hR, comp_apply, Int.cast_one, Prod.mk_add_mk, add_zero] at h' ⊢
    rw [show -x - 1 + 1 = -x by ring] at h'
    rw [show -(x + 1) = -x - 1 by ring, h', add_assoc]
    norm_num

/-- **Extension by the identity.** Let `f` be a map of the plane, `C^n` on the strip `ℝ × [0, 1]`,
`1 ≤ n`, restricting to a lift of a diffeomorphism of the closed annulus, and equal to the identity
on the collars `y ≤ δ` and `y ≥ 1 - δ` of the strip. Then the map equal to `f` on the strip and to
the identity off the open strip is a `C^n` diffeomorphism of the plane commuting with the deck
translations. -/
theorem IsStripDiffeomorph.exists_diffeomorph_eqOn {n : ℕ∞} (hn : 1 ≤ n) (hf : IsStripDiffeomorph f)
    (hfc : ContDiffOn ℝ n f (univ ×ˢ Icc 0 1)) {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → f p = p) :
    ∃ g : (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ), EqOn g f (univ ×ˢ Icc 0 1) ∧
      (∀ p : ℝ × ℝ, p.2 ∉ Ioo 0 1 → g p = p) ∧
      ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0) := by
  classical
  set S := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  set g : ℝ × ℝ → ℝ × ℝ := S.piecewise f id
  have hgS : EqOn g f S := piecewise_eqOn S f id
  have hgSc : EqOn g id Sᶜ := piecewise_eqOn_compl S f id
  -- Every point has a neighbourhood on which `g` is `f` or the identity.
  have hin (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (0 : ℝ) 1) : g =ᶠ[𝓝 p] f := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hp] with q hq
    exact hgS ⟨mem_univ _, Ioo_subset_Icc_self hq⟩
  have hout (p : ℝ × ℝ) (hp : p.2 ∉ Ioo (0 : ℝ) 1) : g =ᶠ[𝓝 p] id := by
    have hp' : p.2 < δ ∨ 1 - δ < p.2 := by
      by_contra! h
      exact hp ⟨by linarith, by linarith⟩
    filter_upwards [((isOpen_Iio.preimage continuous_snd).union
      (isOpen_Ioi.preimage continuous_snd)).mem_nhds hp'] with q hq
    by_cases hqS : q ∈ S
    · exact (hgS hqS).trans (hcol q hqS (hq.imp le_of_lt le_of_lt))
    · exact hgSc hqS
  have hgc : ContDiff ℝ n g := contDiff_iff_contDiffAt.2 fun p ↦ by
    by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
    · refine (hfc.contDiffAt ?_).congr_of_eventuallyEq (hin p hp)
      exact prod_mem_nhds Filter.univ_mem (Icc_mem_nhds hp.1 hp.2)
    · exact contDiffAt_id.congr_of_eventuallyEq (hout p hp)
  have hginv (p : ℝ × ℝ) : (fderiv ℝ g p).IsInvertible := by
    by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
    · rw [(hin p hp).fderiv_eq]
      exact hf.isInvertible p ⟨mem_univ _, Ioo_subset_Icc_self hp⟩
    · rw [(hout p hp).fderiv_eq, fderiv_id]
      exact ⟨.refl ℝ _, rfl⟩
  have hbij : Bijective g := by
    have h := hf.bijOn.congr hgS.symm
    refine bijective_id.bijective_of_eqOn_compl hgSc Subset.rfl h.injOn ?_ ?_ <;> rw [image_id]
    exacts [h.mapsTo, h.surjOn.trans (image_subset_range g S)]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n g := fun p ↦
    isLocalDiffeomorphAt_of_fderiv_eq hgc.contDiffOn isOpen_univ (mem_univ p)
      (by exact_mod_cast hn) (hginv p).choose_spec
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_⟩
  rw [hloc.coe_diffeomorphOfBijective hbij]
  refine ⟨hgS, fun p hp ↦ (hout p hp).self_of_nhds, fun p k ↦ ?_⟩
  by_cases hp : p ∈ S
  · rw [hgS hp, hgS (show p + ((k : ℝ), 0) ∈ S by simpa [S] using hp), hf.add_int]
  · rw [hgSc hp, hgSc (show p + ((k : ℝ), 0) ∈ Sᶜ by simpa [S] using hp), id, id]

/-- The boundary interpolation `B_t`, `t ∈ [0, 1]`, of two circle lifts with positive derivatives
everywhere satisfies `TauCeti.IsStripDiffeomorph`. -/
theorem isStripDiffeomorph_stripBoundaryInterpolation {b₀ b₁ : CircleDeg1Lift}
    (h₀ : ∀ x, 0 < deriv b₀ x) (h₁ : ∀ x, 0 < deriv b₁ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsStripDiffeomorph (stripBoundaryInterpolation b₀ b₁ t) := by
  have hb₀ : Differentiable ℝ b₀ := fun x ↦ differentiableAt_of_deriv_ne_zero (h₀ x).ne'
  have hb₁ : Differentiable ℝ b₁ := fun x ↦ differentiableAt_of_deriv_ne_zero (h₁ x).ne'
  have hbij := bijOn_stripBoundaryInterpolation b₀ b₁ hb₀.continuous hb₁.continuous
    (strictMono_of_deriv_pos h₀) (strictMono_of_deriv_pos h₁) ht
  refine ⟨⟨fun p k ↦ ?_, hbij.mapsTo, hbij.injOn, fun p hp ↦ ?_⟩, hbij.surjOn, by simp, by simp⟩
  · rw [← stripBoundaryInterpolation_mk_add_int, Prod.add_def, add_zero]
  · have hd : DifferentiableAt ℝ (stripBoundaryInterpolation b₀ b₁ t) p := by
      refine .prodMk (f₁ := fun q ↦ (stripBoundaryInterpolation b₀ b₁ t q).1)
        (f₂ := fun q ↦ (stripBoundaryInterpolation b₀ b₁ t q).2) ?_ ?_ <;>
      · simp only [stripBoundaryInterpolation_fst, stripBoundaryInterpolation_snd]
        fun_prop
    set L := fderiv ℝ (stripBoundaryInterpolation b₀ b₁ t) p
    have hs := stripBoundaryInterpolationSlope_pos b₀ b₁ h₀ h₁ ht hp.2 p.1
    -- The differential preserves the height, and is multiplication by the slope on `ℝ × {0}`.
    have hsnd (v : ℝ × ℝ) : (L v).2 = v.2 := by
      have h := (hd.hasFDerivAt.snd.congr_of_eventuallyEq (f₁ := Prod.snd)
        (.of_forall fun q ↦ by simp)).unique hasFDerivAt_snd
      exact congr($h v)
    have hfst : (L (1, 0)).1 = stripBoundaryInterpolationSlope b₀ b₁ t p.2 p.1 := by
      have h := (hd.hasFDerivAt.fst.comp_hasDerivAt p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)))
      exact h.unique (hasDerivAt_stripBoundaryInterpolation_fst b₀ b₁ (hb₀ _) (hb₁ _) t p.2)
    rw [ContinuousLinearMap.isInvertible_iff_of_snd_comp_eq (ContinuousLinearMap.ext hsnd),
      ContinuousLinearMap.isInvertible_iff_ne_zero]
    intro h0
    have h1 := congr($h0 1)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_fst'] at h1
    exact hs.ne' (hfst ▸ h1)

/-! ### Changing the height -/

/-- The conjugate `A⁻¹ ∘ F ∘ A` of a map `F` of the plane by the affine change of height
`A (x, y) = (x, a + c y)`, which carries the strip `ℝ × [0, 1]` to `ℝ × [a, a + c]` when
`0 < c`. -/
def heightConj (a c : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((F (p.1, a + c * p.2)).1, c⁻¹ * ((F (p.1, a + c * p.2)).2 - a))

/-- The defining formula of the conjugate. -/
theorem heightConj_apply (a c : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    heightConj a c F p = ((F (p.1, a + c * p.2)).1, c⁻¹ * ((F (p.1, a + c * p.2)).2 - a)) :=
  (rfl)

/-- Conjugating by the identity change of height does nothing. -/
@[simp]
theorem heightConj_zero_one (F : ℝ × ℝ → ℝ × ℝ) : heightConj 0 1 F = F := by
  ext p <;> simp [heightConj_apply]

/-- The conjugate of the identity is the identity. -/
@[simp]
theorem heightConj_id (a : ℝ) {c : ℝ} (hc : c ≠ 0) : heightConj a c id = id := by
  ext p <;> simp [heightConj_apply, hc]

/-- The conjugate is jointly as smooth as the parameters and the family of maps. -/
theorem _root_.ContDiff.heightConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {a c : E → ℝ} {F : E → ℝ × ℝ → ℝ × ℝ} (ha : ContDiff ℝ n a)
    (hc : ContDiff ℝ n c) (hc0 : ∀ t, c t ≠ 0)
    (hF : ContDiff ℝ n fun q : E × ℝ × ℝ ↦ F q.1 q.2) :
    ContDiff ℝ n fun q : E × ℝ × ℝ ↦ heightConj (a q.1) (c q.1) (F q.1) q.2 := by
  have h : ContDiff ℝ n fun q : E × ℝ × ℝ ↦ F q.1 (q.2.1, a q.1 + c q.1 * q.2.2) :=
    hF.comp (g := fun q : E × ℝ × ℝ ↦ F q.1 q.2)
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        ((ha.comp contDiff_fst).add ((hc.comp contDiff_fst).mul contDiff_snd.snd))))
  exact h.fst.prodMk (((hc.comp contDiff_fst).inv fun q ↦ hc0 q.1).mul
    (h.snd.sub (ha.comp contDiff_fst)))

/-- Let `F` be a bijection of the plane with invertible differentials (so `F` is differentiable),
commuting with the deck translations and preserving the height off the band `a < y < a + c`.
Then its conjugate by `(x, y) ↦ (x, a + c y)` satisfies `TauCeti.IsStripDiffeomorph`. -/
theorem isStripDiffeomorph_heightConj {F : ℝ × ℝ → ℝ × ℝ}
    (hdeck : ∀ (p : ℝ × ℝ) (k : ℤ), F (p + ((k : ℝ), 0)) = F p + ((k : ℝ), 0))
    (hbij : Bijective F) (hinv : ∀ p, (fderiv ℝ F p).IsInvertible) {a c : ℝ} (hc : 0 < c)
    (hout : ∀ p : ℝ × ℝ, p.2 ∉ Ioo a (a + c) → (F p).2 = p.2) :
    IsStripDiffeomorph (heightConj a c F) := by
  have hF : Differentiable ℝ F := fun p ↦ differentiableAt_of_isInvertible_fderiv (hinv p)
  have hc' := hc.ne'
  have hFc := hF.continuous
  have hIoo := snd_apply_mem_iff_of_apply_add one_ne_zero
    (fun q ↦ by simpa [Prod.ext_iff, Prod.add_def] using hdeck q 1) (fun _ ↦ by fun_prop) hbij.1
    hout
  have hIcc (p : ℝ × ℝ) : (F p).2 ∈ Icc a (a + c) ↔ p.2 ∈ Icc a (a + c) := by
    by_cases hp : p.2 ∈ Ioo a (a + c)
    · exact iff_of_true (Ioo_subset_Icc_self ((hIoo p).2 hp)) (Ioo_subset_Icc_self hp)
    · rw [hout p hp]
  have hband (y : ℝ) : a + c * y ∈ Icc a (a + c) ↔ y ∈ Icc (0 : ℝ) 1 := by
    simp [mul_nonneg_iff_of_pos_left hc, mul_le_iff_le_one_right hc]
  have hsnd (p : ℝ × ℝ) : a + c * (heightConj a c F p).2 = (F (p.1, a + c * p.2)).2 := by
    simp [heightConj, hc']
  refine ⟨⟨fun p k ↦ ?_, fun p hp ↦ ⟨mem_univ _, ?_⟩, fun p _ q _ h ↦ ?_, fun p _ ↦ ?_⟩,
    fun q hq ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := hdeck (p.1, a + c * p.2) k
    simp only [Prod.mk_add_mk, add_zero] at h
    simp [heightConj, h]
  · rw [← hband, hsnd, hIcc, hband]
    exact hp.2
  · have h' : F (p.1, a + c * p.2) = F (q.1, a + c * q.2) :=
      Prod.ext (by simpa [heightConj] using congrArg Prod.fst h)
        (by rw [← hsnd, ← hsnd, h])
    simpa [Prod.ext_iff, hc'] using hbij.1 h'
  · -- The conjugating map is a linear equivalence `e` followed by a translation.
    let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc'))
    have he : heightConj a c F = fun p ↦ e.symm (F (e p + (0, a)) - (0, a)) := by
      funext p
      rw [eq_comm, e.symm_apply_eq]
      ext <;> simp [heightConj, e, add_comm, Units.smul_def, hc']
    have h : HasFDerivAt (fun p ↦ e.symm (F (e p + (0, a)) - (0, a))) _ p :=
      e.symm.hasFDerivAt.comp p
        (((hF _).hasFDerivAt.comp p (e.hasFDerivAt.add_const (0, a))).sub_const (0, a))
    rw [he, h.fderiv]
    simpa using hinv _
  · obtain ⟨p, hp⟩ := hbij.2 (q.1, a + c * q.2)
    have hpq : a + c * ((p.2 - a) / c) = p.2 := by field_simp; ring
    refine ⟨(p.1, (p.2 - a) / c), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← hband, hpq, ← hIcc, hp, hband]
      exact hq.2
    · simp [heightConj, hpq, hp, hc']
  · simp [heightConj, hout]
  · simp [heightConj, hout, hc']

end TauCeti

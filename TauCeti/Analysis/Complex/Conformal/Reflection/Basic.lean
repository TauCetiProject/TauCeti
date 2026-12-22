/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.Piecewise
-- Non-public: the removable-singularity theorem and the nontriviality of the filter along the
-- upper half-plane are used only in proofs.
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.FDeriv.Semilinear
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Data.Set.Function

/-!
# Conjugation and holomorphic domains

This file records the elementary conjugation API used by the Schwarz reflection principle.
Mathlib already proves the pointwise fact
`DifferentiableAt.conj_conj`: if `f` is complex differentiable at `conj z`, then
`z ↦ conj (f (conj z))` is complex differentiable at `z`.  The lemmas here package the
corresponding within-set statement for reflected images, which is the form needed before the
real-axis Schwarz reflection principle.  For sets closed under conjugation,
`continuousOn_conj_conj_of_symmetric` and `differentiableOn_conj_conj_of_symmetric` record the
same invariance on the set itself.

It also names the standard real-axis Schwarz-reflection extension
`z ↦ if 0 ≤ z.im then f z else conj (f (conj z))`, together with the pointwise API for the
upper and lower half-planes and the conjugation symmetry forced by real boundary values. A
conjugation-invariant set whose closed upper part is preconnected and meets the real axis is
preconnected (`TauCeti.isPreconnected_of_isPreconnected_inter_im_nonneg_of_symmetric`).
The closed upper branch is intentionally exposed through the pointwise simplifier
`schwarzReflection_of_im_nonneg`, with subset-level wrappers for branch agreement and
differentiability transfer.  The continuity lemmas record the topological gluing input for
the later Morera-based reflection theorem: the reflected branch is continuous on reflected
sets, and the explicit Schwarz-reflection extension is continuous across the real axis when
the boundary values are real, and at a single real point where the function is continuous with
a real value (`TauCeti.continuousAt_schwarzReflection_of_im_eq_zero`).

`starSchwarzReflection` is the same extension for functions valued in any additive monoid with a
`star` operation, whose fixed points play the role of the real values: it is `ξ z` on the closed
upper half-plane and `star (ξ (conj z))` below it, and it agrees with `schwarzReflection` for
scalar functions. It is the reflection used by the weak Schwarz reflection principle. It is
continuous across the real axis when the values there are fixed by `star`, as is every reflection
twisted by a continuous map fixing the values on the axis (`ContinuousOn.ite_conj`); this gives
the scalar continuity lemma as a special case, and a bound `O((z - z₀)ⁿ)` within the closed upper
half-plane at a point `z₀` of it passes to the reflection on a full neighbourhood of `z₀`, as it
does for every reflection twisted by a continuous linear map (`TauCeti.isBigO_ite_conj_sub_pow`).

The last section turns conjugation symmetry into a statement about limits at a real point: a
holomorphic function on a punctured disc about a real point which commutes with conjugation has a
two-sided limit there as soon as it has one along the upper half-plane.  Symmetry transports the
bound to the lower half-plane and continuity to the real axis, after which the singularity is
removable.  This is how a one-sided asymptotic at a boundary point of the upper half-plane becomes
a residue of the continued function.
-/

public section

namespace TauCeti

open Complex Filter Set
open scoped ComplexConjugate

variable {f : ℂ → ℂ} {S : Set ℂ}

/--
The explicit real-axis Schwarz-reflection extension of a function from the closed upper
half-plane to the plane.

On `0 ≤ z.im` this is `f z`; on the lower half-plane it is `conj (f (conj z))`.
-/
noncomputable def schwarzReflection (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else (starRingEnd ℂ) (f ((starRingEnd ℂ) z))

/-- The Schwarz-reflection extension is the explicit upper/lower half-plane witness. -/
theorem schwarzReflection_def (f : ℂ → ℂ) (z : ℂ) :
    schwarzReflection f z =
      if 0 ≤ z.im then f z else (starRingEnd ℂ) (f ((starRingEnd ℂ) z)) := by
  rw [schwarzReflection]

/-- On the closed upper half-plane, Schwarz reflection agrees with the original function. -/
@[simp]
lemma schwarzReflection_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    schwarzReflection f z = f z := by
  simp [schwarzReflection, hz]

/-- On the lower half-plane, Schwarz reflection is `z ↦ conj (f (conj z))`. -/
@[simp]
lemma schwarzReflection_of_im_neg {z : ℂ} (hz : z.im < 0) :
    schwarzReflection f z = (starRingEnd ℂ) (f ((starRingEnd ℂ) z)) := by
  simp [schwarzReflection, not_le.mpr hz]

/-- On the real axis, Schwarz reflection agrees with the original function. -/
lemma schwarzReflection_of_im_zero {z : ℂ} (hz : z.im = 0) :
    schwarzReflection f z = f z := by
  exact schwarzReflection_of_im_nonneg (f := f) (z := z) hz.ge

/-- On any subset of the closed upper half-plane, Schwarz reflection agrees with the original
function. -/
lemma eqOn_schwarzReflection_of_subset_im_nonneg (hS : S ⊆ {z : ℂ | 0 ≤ z.im}) :
    Set.EqOn (schwarzReflection f) f S :=
  fun _ hz => schwarzReflection_of_im_nonneg (f := f) (hS hz)

/-- On any subset of the lower half-plane, Schwarz reflection agrees with the reflected
branch. -/
lemma eqOn_schwarzReflection_of_subset_im_neg (hS : S ⊆ {z : ℂ | z.im < 0}) :
    Set.EqOn (schwarzReflection f) (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) S :=
  fun _ hz => schwarzReflection_of_im_neg (f := f) (hS hz)

/-- Conjugating a point in the upper half-plane evaluates the reflected lower branch. -/
lemma schwarzReflection_conj_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    schwarzReflection f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z) := by
  have hneg : ((starRingEnd ℂ) z).im < 0 := by
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_im]
    exact neg_neg_of_pos hz
  simpa [starRingEnd_self_apply] using
    schwarzReflection_of_im_neg (f := f) (z := (starRingEnd ℂ) z) hneg

/-- Conjugating the lower-half-plane value recovers the original function at `conj z`. -/
lemma conj_schwarzReflection_of_im_neg {z : ℂ} (hz : z.im < 0) :
    (starRingEnd ℂ) (schwarzReflection f z) = f ((starRingEnd ℂ) z) := by
  rw [schwarzReflection_of_im_neg (f := f) hz, starRingEnd_self_apply]

/--
At a real-axis point where `f` has a real value, `f` commutes with conjugation:
`f z = conj (f (conj z))`.
-/
private lemma apply_eq_conj_apply_conj_of_im_zero_of_apply_im_zero
    {z : ℂ} (hz : z.im = 0) (hreal : (f z).im = 0) :
    f z = (starRingEnd ℂ) (f ((starRingEnd ℂ) z)) := by
  have hzconj : (starRingEnd ℂ) z = z := by
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_eq_iff_im]
    exact hz
  rw [hzconj]
  exact (Complex.conj_eq_iff_im.mpr hreal).symm

/--
The Schwarz-reflection extension is conjugation-symmetric when the original function has real
value at the real-axis point under consideration.
-/
lemma schwarzReflection_conj (z : ℂ) (hreal : z.im = 0 → ((f z).im = 0)) :
    schwarzReflection f ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (schwarzReflection f z) := by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · rw [schwarzReflection_of_im_neg (f := f) hneg]
    have hnonneg : 0 ≤ ((starRingEnd ℂ) z).im := by
      rw [starRingEnd_apply, Complex.star_def, Complex.conj_im]
      exact neg_nonneg.mpr hneg.le
    rw [schwarzReflection_of_im_nonneg (f := f) hnonneg]
    simp
  · rw [schwarzReflection_of_im_zero (f := f) hzero]
    have hconj_im : ((starRingEnd ℂ) z).im = 0 := by
      rw [starRingEnd_apply, Complex.star_def, Complex.conj_im, hzero, neg_zero]
    rw [schwarzReflection_of_im_zero (f := f) hconj_im,
      apply_eq_conj_apply_conj_of_im_zero_of_apply_im_zero (f := f) hzero (hreal hzero),
      starRingEnd_self_apply]
  · rw [schwarzReflection_conj_of_im_pos (f := f) hpos]
    rw [schwarzReflection_of_im_nonneg (f := f) hpos.le]

/--
On a domain where the original function is real-valued on the real axis, the Schwarz-reflection
extension is conjugation-symmetric at each point of the domain.
-/
lemma schwarzReflection_conj_of_real_on_axis {Ω : Set ℂ}
    (hreal : ∀ z ∈ Ω, z.im = 0 → (f z).im = 0) {z : ℂ} (hz : z ∈ Ω) :
    schwarzReflection f ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (schwarzReflection f z) :=
  schwarzReflection_conj (f := f) z fun hz0 => hreal z hz hz0

/--
On a domain where the original function is real-valued on the real axis, the Schwarz-reflection
extension is conjugation-symmetric on that domain.
-/
lemma eqOn_schwarzReflection_conj_of_real_on_axis {Ω : Set ℂ}
    (hreal : ∀ z ∈ Ω, z.im = 0 → (f z).im = 0) :
    Set.EqOn (fun z => schwarzReflection f ((starRingEnd ℂ) z))
      (fun z => (starRingEnd ℂ) (schwarzReflection f z)) Ω := fun _ hz =>
  schwarzReflection_conj_of_real_on_axis (f := f) hreal hz

/--
For a domain closed under conjugation, conjugation carries the upper half-plane part of the
domain to its lower half-plane part.
-/
lemma image_conj_inter_im_pos_of_symmetric {Ω : Set ℂ} (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) :
    (starRingEnd ℂ) '' (Ω ∩ {z | 0 < z.im}) = Ω ∩ {z | z.im < 0} := by
  rw [hΩ.image_inter_eq_preimage_of_involutive starRingEnd_self_apply]
  ext z
  simp

/--
For a domain closed under conjugation, conjugation carries the lower half-plane part of the
domain to its upper half-plane part.
-/
lemma image_conj_inter_im_neg_of_symmetric {Ω : Set ℂ} (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) :
    (starRingEnd ℂ) '' (Ω ∩ {z | z.im < 0}) = Ω ∩ {z | 0 < z.im} := by
  rw [hΩ.image_inter_eq_preimage_of_involutive starRingEnd_self_apply]
  ext z
  simp

/--
Conjugating both source and target preserves continuity on reflected sets.
-/
lemma continuousOn_conj_conj (hf : ContinuousOn f S) :
    ContinuousOn (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)))
      ((starRingEnd ℂ) '' S) := by
  have hmaps : MapsTo (starRingEnd ℂ) ((starRingEnd ℂ) '' S) S := by
    rintro w ⟨x, hx, rfl⟩
    rwa [starRingEnd_self_apply]
  simpa only [Function.comp_def, starRingEnd_apply, Pi.star_def] using
    (hf.comp Complex.continuous_conj.continuousOn hmaps).star

/--
Conjugating both source and target preserves continuity on reflected sets, in both directions.
-/
@[simp]
lemma continuousOn_conj_conj_iff :
    ContinuousOn (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)))
        ((starRingEnd ℂ) '' S) ↔
      ContinuousOn f S := by
  constructor
  · intro h
    have htwice :=
      continuousOn_conj_conj
        (S := (starRingEnd ℂ) '' S)
        (f := fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) h
    simpa [Function.Involutive.image_eq_preimage_symm
      (starRingEnd_self_apply : Function.Involutive (starRingEnd ℂ)), Set.preimage_preimage,
      Function.comp_def] using htwice
  · exact continuousOn_conj_conj

/-- If a set `Ω` is closed under conjugation and `f` is continuous on `Ω`, then the reflected
function `z ↦ conj (f (conj z))` is also continuous on `Ω`. -/
lemma continuousOn_conj_conj_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hf : ContinuousOn f Ω) :
    ContinuousOn (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) Ω :=
  hΩ.image_eq_of_involutive starRingEnd_self_apply ▸ continuousOn_conj_conj hf

/--
On any subset of the closed upper half-plane, the explicit Schwarz-reflection extension is
continuous whenever the original function is.
-/
lemma continuousOn_schwarzReflection_of_subset_im_nonneg
    (hS : S ⊆ {z : ℂ | 0 ≤ z.im}) (hf : ContinuousOn f S) :
    ContinuousOn (schwarzReflection f) S :=
  hf.congr fun _ hz => eqOn_schwarzReflection_of_subset_im_nonneg (f := f) hS hz

/--
If a domain is closed under conjugation and `f` is continuous on its upper half-plane
part, then the reflected branch `z ↦ conj (f (conj z))` is continuous on the lower
half-plane part.
-/
lemma continuousOn_conj_conj_inter_im_neg_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hf : ContinuousOn f (Ω ∩ {z | 0 < z.im})) :
    ContinuousOn (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)))
      (Ω ∩ {z | z.im < 0}) := by
  simpa [image_conj_inter_im_pos_of_symmetric hΩ] using
    continuousOn_conj_conj (S := Ω ∩ {z | 0 < z.im}) (f := f) hf

/--
On the lower half-plane part of a domain closed under conjugation, the explicit Schwarz
reflection extension is continuous whenever the original function is continuous on the
upper half-plane part.
-/
lemma continuousOn_schwarzReflection_inter_im_neg_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hf : ContinuousOn f (Ω ∩ {z | 0 < z.im})) :
    ContinuousOn (schwarzReflection f) (Ω ∩ {z | z.im < 0}) := by
  intro z hz
  exact ((continuousOn_conj_conj_inter_im_neg_of_symmetric
    (f := f) hΩ hf) z hz).congr
      (fun w hw => schwarzReflection_of_im_neg (f := f) hw.2)
      (schwarzReflection_of_im_neg (f := f) hz.2)

/--
For a domain closed under conjugation, conjugation carries the closed upper half-plane part of
the domain to its closed lower half-plane part.
-/
lemma image_conj_inter_im_nonneg_of_symmetric {Ω : Set ℂ} (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) :
    (starRingEnd ℂ) '' (Ω ∩ {z | 0 ≤ z.im}) = Ω ∩ {z | z.im ≤ 0} := by
  rw [hΩ.image_inter_eq_preimage_of_involutive starRingEnd_self_apply]
  ext z
  simp

/-- A conjugation-invariant set whose closed upper part is preconnected and meets the real axis is
preconnected: it is the union of its closed upper part and the conjugate of that part, the closed
lower part, and the two share the real point. -/
lemma isPreconnected_of_isPreconnected_inter_im_nonneg_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im})) {x : ℂ}
    (hx : x ∈ Ω) (hx0 : x.im = 0) :
    IsPreconnected Ω := by
  have hU : Ω = Ω ∩ {z | 0 ≤ z.im} ∪ (starRingEnd ℂ) '' (Ω ∩ {z | 0 ≤ z.im}) := by
    rw [image_conj_inter_im_nonneg_of_symmetric hΩ, ← inter_union_distrib_left]
    exact (inter_eq_left.2 fun z _ ↦ le_total 0 z.im).symm
  rw [hU]
  exact hΩc.union x ⟨hx, hx0.ge⟩ ⟨x, ⟨hx, hx0.ge⟩, conj_eq_iff_im.2 hx0⟩
    (hΩc.image _ Complex.continuous_conj.continuousOn)

/-- The closed upper part of a conjugation-invariant open set `Ω`, if preconnected, lies in a
preconnected open subset of `Ω`: `Ω` itself when the upper part meets the real axis
(`TauCeti.isPreconnected_of_isPreconnected_inter_im_nonneg_of_symmetric`), and otherwise the upper
part, which is then the open set `Ω ∩ {0 < im}`. This is the domain on which a reflected function
is studied. -/
lemma exists_isPreconnected_isOpen_superset_inter_im_nonneg_of_symmetric {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω)
    (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im})) :
    ∃ W ⊆ Ω, IsOpen W ∧ IsPreconnected W ∧ Ω ∩ {z | 0 ≤ z.im} ⊆ W := by
  by_cases hr : ∃ x ∈ Ω ∩ {z | 0 ≤ z.im}, x.im = 0
  · obtain ⟨x, hx, hx0⟩ := hr
    exact ⟨Ω, subset_rfl, hΩo,
      isPreconnected_of_isPreconnected_inter_im_nonneg_of_symmetric hΩ hΩc hx.1 hx0,
      inter_subset_left⟩
  · have hU : Ω ∩ {z | 0 ≤ z.im} = Ω ∩ {z | 0 < z.im} :=
      Subset.antisymm (fun z hz ↦ ⟨hz.1, hz.2.out.lt_of_ne fun h ↦ hr ⟨z, hz, h.symm⟩⟩)
        fun z hz ↦ ⟨hz.1, hz.2.out.le⟩
    exact ⟨Ω ∩ {z | 0 < z.im}, inter_subset_left,
      hΩo.inter (isOpen_lt continuous_const Complex.continuous_im), hU ▸ hΩc, hU.subset⟩

/--
Antiholomorphic-composition prerequisite for Schwarz reflection.

If `f` is holomorphic on `S`, then `z ↦ conj (f (conj z))` is holomorphic on the reflected
set `conj '' S`.
-/
lemma differentiableOn_conj_conj (hf : DifferentiableOn ℂ f S) :
    DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)))
      ((starRingEnd ℂ) '' S) := by
  intro z hz
  have hzS : (starRingEnd ℂ) z ∈ S :=
    (Set.mem_image_iff_of_inverse
      (Function.Involutive.leftInverse (starRingEnd_self_apply : Function.Involutive
        (starRingEnd ℂ)))
      (Function.Involutive.rightInverse (starRingEnd_self_apply : Function.Involutive
        (starRingEnd ℂ)))).mp hz
  have hmaps : MapsTo (starL ℂ).toContinuousLinearMap ((starRingEnd ℂ) '' S) S := by
    rintro w ⟨v, hv, rfl⟩
    simpa using hv
  simpa [Function.comp_def] using
    DifferentiableWithinAt.comp_semilinear₂
      (starL ℂ).toContinuousLinearMap (starL ℂ).toContinuousLinearMap
      (x := z) (hf ((starRingEnd ℂ) z) hzS) hmaps

/--
On any subset of the closed upper half-plane, the explicit Schwarz-reflection extension is
holomorphic whenever the original function is.
-/
lemma differentiableOn_schwarzReflection_of_subset_im_nonneg
    (hS : S ⊆ {z : ℂ | 0 ≤ z.im}) (hf : DifferentiableOn ℂ f S) :
    DifferentiableOn ℂ (schwarzReflection f) S :=
  hf.congr fun _ hz => eqOn_schwarzReflection_of_subset_im_nonneg (f := f) hS hz

/--
Conjugating both source and target preserves holomorphicity on domains, in both directions.
-/
@[simp]
lemma differentiableOn_conj_conj_iff :
    DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)))
        ((starRingEnd ℂ) '' S) ↔
      DifferentiableOn ℂ f S := by
  constructor
  · intro h
    have htwice :=
      differentiableOn_conj_conj
        (S := (starRingEnd ℂ) '' S)
        (f := fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) h
    simpa [Function.Involutive.image_eq_preimage_symm
      (starRingEnd_self_apply : Function.Involutive (starRingEnd ℂ)), Set.preimage_preimage,
      Function.comp_def] using htwice
  · exact differentiableOn_conj_conj

/-- If a set `Ω` is closed under conjugation and `f` is holomorphic on `Ω`, then the reflected
function `z ↦ conj (f (conj z))` is also holomorphic on `Ω`. -/
lemma differentiableOn_conj_conj_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) Ω :=
  hΩ.image_eq_of_involutive starRingEnd_self_apply ▸ differentiableOn_conj_conj hf

/--
If a domain is closed under conjugation and `f` is holomorphic on its upper half-plane
part, then the reflected branch `z ↦ conj (f (conj z))` is holomorphic on the lower
half-plane part.
-/
lemma differentiableOn_conj_conj_inter_im_neg_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hf : DifferentiableOn ℂ f (Ω ∩ {z | 0 < z.im})) :
    DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)))
      (Ω ∩ {z | z.im < 0}) := by
  simpa [image_conj_inter_im_pos_of_symmetric hΩ] using
    differentiableOn_conj_conj (S := Ω ∩ {z | 0 < z.im}) (f := f) hf

/--
On the lower half-plane part of a domain closed under conjugation, the explicit Schwarz
reflection extension is holomorphic whenever the original function is holomorphic on the
upper half-plane part.
-/
lemma differentiableOn_schwarzReflection_inter_im_neg_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hf : DifferentiableOn ℂ f (Ω ∩ {z | 0 < z.im})) :
    DifferentiableOn ℂ (schwarzReflection f) (Ω ∩ {z | z.im < 0}) := by
  intro z hz
  exact ((differentiableOn_conj_conj_inter_im_neg_of_symmetric
    (f := f) hΩ hf) z hz).congr
      (fun w hw => schwarzReflection_of_im_neg (f := f) hw.2)
      (schwarzReflection_of_im_neg (f := f) hz.2)

/-- Away from the real axis, the Schwarz-reflection extension is holomorphic on a
conjugation-symmetric domain whenever the original function is holomorphic on its upper
half-plane part. -/
lemma differentiableOn_schwarzReflection_inter_im_ne_zero_of_symmetric {Ω : Set ℂ}
    (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω) (hf : DifferentiableOn ℂ f (Ω ∩ {z | 0 < z.im})) :
    DifferentiableOn ℂ (schwarzReflection f) (Ω ∩ {z | z.im ≠ 0}) := by
  have hupper : DifferentiableOn ℂ (schwarzReflection f) (Ω ∩ {z | 0 < z.im}) :=
    differentiableOn_schwarzReflection_of_subset_im_nonneg (f := f)
      (fun _ hz => by simpa using hz.2.le) hf
  have hlower := differentiableOn_schwarzReflection_inter_im_neg_of_symmetric
    (f := f) hΩ hf
  intro z hz
  rcases lt_or_gt_of_ne hz.2 with hzneg | hzpos
  · apply (differentiableWithinAt_congr_set ?_).mp (hlower z ⟨hz.1, hzneg⟩)
    filter_upwards [
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hzneg] with w hw
    constructor
    · rintro ⟨hwΩ, _⟩
      exact ⟨hwΩ, ne_of_lt hw⟩
    · rintro ⟨hwΩ, _⟩
      exact ⟨hwΩ, hw⟩
  · apply (differentiableWithinAt_congr_set ?_).mp (hupper z ⟨hz.1, hzpos⟩)
    filter_upwards [
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzpos] with w hw
    constructor
    · rintro ⟨hwΩ, _⟩
      exact ⟨hwΩ, ne_of_gt hw⟩
    · rintro ⟨hwΩ, _⟩
      exact ⟨hwΩ, hw⟩

/-- At a point in the open upper half-plane, the Schwarz-reflection extension has the same
derivative as the original function. -/
lemma hasDerivAt_schwarzReflection_of_im_pos {z f' : ℂ} (hz : 0 < z.im) (hf : HasDerivAt f f' z) :
    HasDerivAt (schwarzReflection f) f' z :=
  hf.congr_of_eventuallyEq
    (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun _ hw => schwarzReflection_of_im_nonneg (f := f) hw.le)

/-- At a point in the open lower half-plane, the derivative of the Schwarz-reflection
extension is the conjugate of the derivative of `f` at the conjugate point. -/
lemma hasDerivAt_schwarzReflection_of_im_neg {z f' : ℂ} (hz : z.im < 0)
    (hf : HasDerivAt f f' ((starRingEnd ℂ) z)) :
    HasDerivAt (schwarzReflection f) ((starRingEnd ℂ) f') z := by
  have hreflected : HasDerivAt
      (fun w : ℂ => (starRingEnd ℂ) (f ((starRingEnd ℂ) w)))
      ((starRingEnd ℂ) f') z := by
    simpa [Function.comp_def] using hf.conj_conj
  exact hreflected.congr_of_eventuallyEq
    (mem_of_superset ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)
      fun w hw => schwarzReflection_of_im_neg (f := f) hw)

/-- On the open upper half-plane, the derivative of the Schwarz-reflection extension agrees
with the derivative of the original function. -/
@[simp] lemma deriv_schwarzReflection_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    deriv (schwarzReflection f) z = deriv f z := by
  exact Filter.EventuallyEq.deriv_eq <|
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun w hw => schwarzReflection_of_im_nonneg (f := f) hw.le

/-- On the open lower half-plane, the derivative of the Schwarz-reflection extension is the
conjugate of the derivative of the original function at the conjugate point. -/
@[simp] lemma deriv_schwarzReflection_of_im_neg {z : ℂ} (hz : z.im < 0) :
    deriv (schwarzReflection f) z =
      (starRingEnd ℂ) (deriv f ((starRingEnd ℂ) z)) := by
  calc
    deriv (schwarzReflection f) z =
        deriv (fun w : ℂ => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) z :=
      Filter.EventuallyEq.deriv_eq <|
        mem_of_superset ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)
          fun w hw => schwarzReflection_of_im_neg (f := f) hw
    _ = (starRingEnd ℂ) (deriv f ((starRingEnd ℂ) z)) := by
      simpa only [Function.comp_def] using congrFun deriv_conj_conj z

/-! ### Reflection of vector-valued functions -/

/-- **Continuity of a twisted reflection.** Let `Ω` contain the conjugate of each of its points
below the real axis, and let `L` be continuous. A map continuous up to the real axis on
`Ω ∩ {0 ≤ im}` whose values on the axis are fixed by `L` has a continuous reflection, equal to
`f` on the closed upper half-plane and to `L (f (conj z))` below it. -/
theorem _root_.ContinuousOn.ite_conj {F : Type*} [TopologicalSpace F] {Ω : Set ℂ}
    (hΩ : ∀ z ∈ Ω, z.im < 0 → conj z ∈ Ω) {L : F → F} (hL : Continuous L) {f : ℂ → F}
    (hf : ContinuousOn f (Ω ∩ {z | 0 ≤ z.im})) (hfL : ∀ x : ℝ, (x : ℂ) ∈ Ω → L (f x) = f x) :
    ContinuousOn (fun z ↦ if 0 ≤ z.im then f z else L (f (conj z))) Ω := by
  have hlower : ContinuousOn (fun z ↦ L (f (conj z))) (Ω ∩ {z | z.im ≤ 0}) := by
    refine hL.comp_continuousOn (hf.comp Complex.continuous_conj.continuousOn fun z hz ↦ ⟨?_,
      by simpa using hz.2⟩)
    rcases hz.2.out.lt_or_eq with hz' | hz'
    · exact hΩ z hz.1 hz'
    · simpa [Complex.conj_eq_iff_im.2 hz'] using hz.1
  refine ContinuousOn.if (fun z hz ↦ ?_) ?_ ?_
  · rw [mem_inter_iff, Complex.frontier_setOfPred_le_im, mem_ofPred_eq] at hz
    have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz.2)
    rw [Complex.conj_eq_iff_im.2 hz.2, eq_comm, hzx]
    exact hfL z.re (hzx ▸ hz.1)
  · rwa [(isClosed_le continuous_const Complex.continuous_im).closure_eq]
  · simp only [not_le]
    rwa [Complex.closure_setOfPred_im_lt]

open Asymptotics Topology in
/-- **Vanishing order transfers to a twisted reflection.** At a point `z₀` of the closed upper
half-plane, a bound `ξ = O((z - z₀)ⁿ)` within the closed upper half-plane gives the same bound in a
full neighbourhood of `z₀` for the reflection twisted by a continuous linear map `L`, equal to `ξ`
on the closed upper half-plane and to `L (ξ (conj z))` below it. -/
theorem isBigO_ite_conj_sub_pow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) {ξ : ℂ → F} {z₀ : ℂ} (hz₀ : 0 ≤ z₀.im) {n : ℕ}
    (h : ξ =O[𝓝[{z | 0 ≤ z.im}] z₀] fun z ↦ (z - z₀) ^ n) :
    (fun z ↦ if 0 ≤ z.im then ξ z else L (ξ (conj z))) =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n := by
  have hup : (fun z ↦ if 0 ≤ z.im then ξ z else L (ξ (conj z))) =O[𝓝[{z | 0 ≤ z.im}] z₀]
      fun z ↦ (z - z₀) ^ n :=
    h.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (ite_eq_left hz.out).symm) EventuallyEq.rfl
  rcases hz₀.lt_or_eq with hpos | hzero
  · rwa [nhdsWithin_eq_nhds.2 (mem_of_superset
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos)
      fun w hw ↦ mem_ofPred.2 hw.out.le)] at hup
  · have hc : conj z₀ = z₀ := Complex.conj_eq_iff_im.2 hzero.symm
    have ht : Tendsto (starRingEnd ℂ) (𝓝[{z | z.im < 0}] z₀) (𝓝[{z | 0 ≤ z.im}] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ ?_⟩
      · have := (Complex.continuous_conj.tendsto z₀).mono_left
          (nhdsWithin_le_nhds (s := {z : ℂ | z.im < 0}))
        rwa [hc] at this
      · simpa using hz.out.le
    have hlow : (fun z ↦ if 0 ≤ z.im then ξ z else L (ξ (conj z))) =O[𝓝[{z | z.im < 0}] z₀]
        fun z ↦ (z - z₀) ^ n := by
      refine (((L.isBigO_comp _ _).trans (h.comp_tendsto ht)).trans
        (isBigO_of_le _ fun z ↦ ?_)).congr'
        (eventually_nhdsWithin_of_forall fun z hz ↦ (ite_eq_right (not_le.2 hz.out)).symm)
        EventuallyEq.rfl
      have hz : conj z - z₀ = conj (z - z₀) := by rw [map_sub, hc]
      simp only [Function.comp_apply]
      rw [hz, ← map_pow, Complex.norm_conj]
    have hU : {z : ℂ | 0 ≤ z.im} ∪ {z | z.im < 0} = univ := by
      ext z; simp [le_or_gt]
    have := hup.sup hlow
    rwa [← nhdsWithin_union, hU, nhdsWithin_univ] at this

section StarSchwarzReflection

variable {F : Type*} [Star F] {ξ : ℂ → F}

/-- Schwarz reflection across the real axis with respect to the real structure `star` of the
coefficients: `ξ z` on the closed upper half-plane and `star (ξ (conj z))` below it. -/
noncomputable def starSchwarzReflection (ξ : ℂ → F) (z : ℂ) : F :=
  if 0 ≤ z.im then ξ z else star (ξ (conj z))

/-- The reflection is the explicit upper/lower half-plane witness. -/
theorem starSchwarzReflection_def (ξ : ℂ → F) (z : ℂ) :
    starSchwarzReflection ξ z = if 0 ≤ z.im then ξ z else star (ξ (conj z)) := by
  rw [starSchwarzReflection]

@[simp]
theorem starSchwarzReflection_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    starSchwarzReflection ξ z = ξ z := ite_eq_left_iff.2 fun h ↦ (h hz).elim

@[simp]
theorem starSchwarzReflection_of_im_neg {z : ℂ} (hz : z.im < 0) :
    starSchwarzReflection ξ z = star (ξ (conj z)) := ite_eq_right_iff.2 fun h ↦ (hz.not_ge h).elim

/-- For scalar functions the reflection is the classical Schwarz reflection. -/
theorem starSchwarzReflection_eq_schwarzReflection (f : ℂ → ℂ) :
    starSchwarzReflection f = schwarzReflection f := by
  ext z
  rw [schwarzReflection_def, starSchwarzReflection, Complex.star_def]

/-- On a subset of the closed upper half-plane, the reflection agrees with the original map. -/
theorem eqOn_starSchwarzReflection_of_subset_im_nonneg {S : Set ℂ}
    (hS : S ⊆ {z : ℂ | 0 ≤ z.im}) : Set.EqOn (starSchwarzReflection ξ) ξ S :=
  fun _ hz ↦ starSchwarzReflection_of_im_nonneg (hS hz)

/-- The reflection commutes with multiplication by a scalar fixed by `star`, such as a real
scalar. -/
theorem starSchwarzReflection_const_smul {R : Type*} [Star R] [TrivialStar R] [SMul R F]
    [StarModule R F] (c : R) (ξ : ℂ → F) :
    starSchwarzReflection (fun z ↦ c • ξ z) = fun z ↦ c • starSchwarzReflection ξ z := by
  ext z
  by_cases hz : 0 ≤ z.im
  · simp only [starSchwarzReflection_of_im_nonneg hz]
  · simp only [starSchwarzReflection_of_im_neg (not_le.1 hz), star_smul, star_trivial]

/-- **Continuity of the reflection.** On a conjugation-invariant set, a map continuous up to the
real axis and real there, in the sense that its values are fixed by `star`, has a continuous
reflection. -/
theorem continuousOn_starSchwarzReflection_of_symmetric [TopologicalSpace F] [ContinuousStar F]
    {Ω : Set ℂ} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hξ : ContinuousOn ξ (Ω ∩ {z | 0 ≤ z.im}))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ Ω → star (ξ x) = ξ x) :
    ContinuousOn (starSchwarzReflection ξ) Ω :=
  (ContinuousOn.ite_conj (fun _ hz _ ↦ hΩ hz) continuous_star hξ hreal).congr fun z _ ↦
    starSchwarzReflection_def ξ z

/--
If a domain `Ω` is closed under conjugation, `f` is continuous on its closed upper half-plane
part, and `f` takes real values at the real-axis points of `Ω`, then the explicit
Schwarz-reflection extension is continuous on `Ω`.
-/
lemma continuousOn_schwarzReflection_of_symmetric {Ω : Set ℂ} (hΩ : Set.MapsTo (starRingEnd ℂ) Ω Ω)
    (hf : ContinuousOn f (Ω ∩ {z : ℂ | 0 ≤ z.im})) (hreal : ∀ z ∈ Ω, z.im = 0 → (f z).im = 0) :
    ContinuousOn (schwarzReflection f) Ω := by
  rw [← starSchwarzReflection_eq_schwarzReflection]
  refine continuousOn_starSchwarzReflection_of_symmetric hΩ hf fun x hx ↦ ?_
  rw [Complex.star_def]
  exact Complex.conj_eq_iff_im.2 (hreal x hx (Complex.ofReal_im x))

/--
If `f` is continuous on the closed upper half-plane and takes real values on the real axis,
then its explicit Schwarz-reflection extension is continuous on the plane.
-/
lemma continuous_schwarzReflection (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hreal : ∀ z : ℂ, z.im = 0 → (f z).im = 0) :
    Continuous (schwarzReflection f) := by
  rw [← continuousOn_univ]
  refine continuousOn_schwarzReflection_of_symmetric (Ω := Set.univ)
    (Set.mapsTo_univ _ _) ?_ (fun z _ => hreal z)
  rwa [Set.univ_inter]

/--
At a point `z` of the real axis where `f` is continuous and takes a real value, the explicit
Schwarz-reflection extension is continuous.
-/
lemma continuousAt_schwarzReflection_of_im_eq_zero {z : ℂ} (hz : z.im = 0) (hf : ContinuousAt f z)
    (hreal : (f z).im = 0) : ContinuousAt (schwarzReflection f) z := by
  have hzc : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.2 hz
  have hlower : ContinuousAt (fun w ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) z :=
    Complex.continuous_conj.continuousAt.comp
      (hf.comp_of_eq Complex.continuous_conj.continuousAt hzc)
  rw [← continuousWithinAt_univ, ← union_compl_self {w : ℂ | 0 ≤ w.im}]
  refine (hf.continuousWithinAt.congr (fun w hw ↦ schwarzReflection_of_im_nonneg hw)
    (schwarzReflection_of_im_zero hz)).union (hlower.continuousWithinAt.congr
      (fun w hw ↦ schwarzReflection_of_im_neg (not_le.1 hw)) ?_)
  rw [schwarzReflection_of_im_zero hz, hzc, Complex.conj_eq_iff_im.2 hreal]

@[simp]
theorem starSchwarzReflection_zero {F : Type*} [AddMonoid F] [StarAddMonoid F] :
    starSchwarzReflection (0 : ℂ → F) = 0 := by
  ext z
  simp [starSchwarzReflection]

/-- Off the real axis the reflection is conjugation-symmetric. -/
theorem starSchwarzReflection_conj {F : Type*} [InvolutiveStar F] {ξ : ℂ → F} {z : ℂ}
    (hz : z.im ≠ 0) :
    starSchwarzReflection ξ (conj z) = star (starSchwarzReflection ξ z) := by
  rcases hz.lt_or_gt with hz | hz
  · rw [starSchwarzReflection_of_im_nonneg (by simpa using hz.le),
      starSchwarzReflection_of_im_neg hz, star_star]
  · rw [starSchwarzReflection_of_im_neg (by simpa using hz),
      starSchwarzReflection_of_im_nonneg hz.le, conj_conj]

open Asymptotics Topology in
/-- **Vanishing order transfers to the reflection.** At a point `z₀` of the closed upper
half-plane, a bound `ξ = O((z - z₀)ⁿ)` within the closed upper half-plane gives the same bound for
the reflection in a full neighbourhood of `z₀`. -/
theorem isBigO_starSchwarzReflection_sub_pow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [StarAddMonoid F] [StarModule ℝ F] [ContinuousStar F] {ξ : ℂ → F} {z₀ : ℂ} (hz₀ : 0 ≤ z₀.im)
    {n : ℕ} (h : ξ =O[𝓝[{z | 0 ≤ z.im}] z₀] fun z ↦ (z - z₀) ^ n) :
    starSchwarzReflection ξ =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n :=
  (isBigO_ite_conj_sub_pow (starL' ℝ : F ≃L[ℝ] F).toContinuousLinearMap hz₀ h).congr_left
    fun z ↦ (starSchwarzReflection_def ξ z).symm

/-- **Check.** The reflection of the identity, which is real on the real axis, is the identity. -/
theorem starSchwarzReflection_id : starSchwarzReflection (id : ℂ → ℂ) = id := by
  ext1 z
  by_cases hz : 0 ≤ z.im
  · simp [starSchwarzReflection_of_im_nonneg hz]
  · simp [starSchwarzReflection_of_im_neg (not_le.1 hz)]

end StarSchwarzReflection

section RealPoint

open Topology

/-- Local boundedness at a real point of a function that is holomorphic on a punctured disc around
`x`, commutes with complex conjugation there, and tends to `c` as `z → x` from the open upper
half-plane: some punctured neighbourhood of `x` on which `‖g z‖ ≤ ‖c‖ + 1`.  This bound is what
`tendsto_nhdsNE_of_tendsto_nhdsWithin_im_pos` uses to remove the singularity at `x`. -/
private theorem exists_norm_le_of_tendsto_nhdsWithin_im_pos
    {g : ℂ → ℂ} {x : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      g ((starRingEnd ℂ) z) = (starRingEnd ℂ) (g z))
    (hlim : Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 c)) :
    ∃ δ > 0, ∀ z : ℂ, dist z (x : ℂ) < δ → z ≠ (x : ℂ) → ‖g z‖ ≤ ‖c‖ + 1 := by
  have hopen : IsOpen (Metric.ball (x : ℂ) r \ {(x : ℂ)}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim 1 one_pos
  set δ := min δ₀ r
  have hδpos : 0 < δ := lt_min hδ₀ hr
  -- Above the axis the bound is the hypothesis; below it, conjugation symmetry; on the axis,
  -- continuity along a vertical approach from above.
  have hup : ∀ z : ℂ, dist z (x : ℂ) < δ → 0 < z.im → ‖g z‖ ≤ ‖c‖ + 1 := by
    intro z hz hzim
    have h1 : ‖g z - c‖ ≤ 1 := by
      simpa [dist_eq_norm] using (hδ hzim (lt_of_lt_of_le hz (min_le_left _ _))).le
    calc ‖g z‖ = ‖c + (g z - c)‖ := by congr 1; ring
      _ ≤ ‖c‖ + ‖g z - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + 1 := by linarith
  have hbound : ∀ z : ℂ, dist z (x : ℂ) < δ → z ≠ (x : ℂ) → ‖g z‖ ≤ ‖c‖ + 1 := by
    intro z hz hzx
    rcases lt_trichotomy z.im 0 with him | him | him
    · have hc : dist ((starRingEnd ℂ) z) (x : ℂ) < δ := by
        rw [← Complex.conj_ofReal x, Complex.dist_conj_conj]; exact hz
      have hzmem : z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)} :=
        ⟨Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_right _ _)), hzx⟩
      simpa [hconj z hzmem] using hup _ hc (by simpa using him)
    · have hzmem : z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)} :=
        ⟨Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_right _ _)), hzx⟩
      have hcont : ContinuousAt g z :=
        (hg.differentiableAt (hopen.mem_nhds hzmem)).continuousAt
      have hpath : Tendsto (fun t : ℝ => g (z + (t : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (g z)) := by
        have hcz : Continuous fun t : ℝ => z + (t : ℂ) * Complex.I := by fun_prop
        exact hcont.tendsto.comp (by simpa using (hcz.tendsto 0).mono_left nhdsWithin_le_nhds)
      refine le_of_tendsto hpath.norm ?_
      have hpos : 0 < δ - dist z (x : ℂ) := by linarith
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)] with t ht ht2
      refine hup _ ?_ (by simpa [him] using ht)
      have hstep : dist (z + (t : ℂ) * Complex.I) z = |t| := by simp [dist_eq_norm]
      calc dist (z + (t : ℂ) * Complex.I) (x : ℂ)
          ≤ dist (z + (t : ℂ) * Complex.I) z + dist z (x : ℂ) := dist_triangle _ _ _
        _ < δ := by rw [hstep, abs_of_pos ht]; linarith [Set.mem_Iio.mp ht2]
    · exact hup z hz him
  exact ⟨δ, hδpos, hbound⟩

/-- **A conjugation-symmetric holomorphic function has a two-sided limit at a real point as soon
as it has one from above.**  If `g` is holomorphic on a punctured disc about a real point `x`,
commutes with conjugation, and tends to `c` along the open upper half-plane, then it tends to `c`
along the whole punctured neighbourhood of `x`.  In particular `c` is then real. -/
theorem tendsto_nhdsNE_of_tendsto_nhdsWithin_im_pos {g : ℂ → ℂ} {x : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.ball (x : ℂ) r \ {(x : ℂ)}))
    (hconj : ∀ z ∈ Metric.ball (x : ℂ) r \ {(x : ℂ)},
      g ((starRingEnd ℂ) z) = (starRingEnd ℂ) (g z))
    (hlim : Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 c)) :
    Tendsto g (𝓝[≠] (x : ℂ)) (𝓝 c) := by
  have hopen : IsOpen (Metric.ball (x : ℂ) r \ {(x : ℂ)}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨δ, hδpos, hbound⟩ := exists_norm_le_of_tendsto_nhdsWithin_im_pos hr hg hconj hlim
  have hdiff : ∀ᶠ z in 𝓝[≠] (x : ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) hr),
      self_mem_nhdsWithin] with z hz hzx
    exact hg.differentiableAt (hopen.mem_nhds ⟨hz, hzx⟩)
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (x : ℂ)) fun z => ‖g z - g (x : ℂ)‖ := by
    refine ⟨‖c‖ + 1 + ‖g (x : ℂ)‖, ?_⟩
    rw [eventually_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) hδpos),
      self_mem_nhdsWithin] with z hz hzx
    calc ‖g z - g (x : ℂ)‖ ≤ ‖g z‖ + ‖g (x : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖c‖ + 1 + ‖g (x : ℂ)‖ := by
          have := hbound z (Metric.mem_ball.mp hz) hzx
          linarith
  have hten := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    hdiff hbdd
  -- The filter along the upper half-plane at a real point is nontrivial, so limits along it are
  -- unique; this instance is what identifies the removable limit with `c`.
  have : (𝓝[{z : ℂ | 0 < z.im}] ((x : ℝ) : ℂ)).NeBot := by
    simpa using Real.nhdsWithin_upperHalfPlaneSet_neBot x
  have hmono : 𝓝[{z : ℂ | 0 < z.im}] ((x : ℝ) : ℂ) ≤ 𝓝[≠] ((x : ℝ) : ℂ) :=
    nhdsWithin_mono _ fun z (hz : 0 < z.im) => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      simp at hz
  rw [← tendsto_nhds_unique (hten.mono_left hmono) hlim]
  exact hten

end RealPoint

end TauCeti

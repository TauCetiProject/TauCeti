/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.CalibratedFrame
public import TauCeti.Topology.Grassmannian.Oriented.AlternatingMap
import TauCeti.Geometry.Manifold.Instances.Stiefel.CalibratedFrame

/-!
# Equality planes of a form on the oriented Grassmannian

Let `φ` be a real alternating `k`-form on a real inner product space `E`. Its value on a
positively oriented orthonormal frame of an oriented `k`-plane does not depend on the frame, since
two such frames have the same wedge
(`TauCeti.OrientedGrassmannian.ofStiefel_eq_ofStiefel_iff_ιMulti_eq`).
The **equality locus** of `φ` (`ContinuousAlternatingMap.equalityLocus`) is the set of oriented
`k`-planes on which this value is one. For a form of comass at most one, one is the largest value
of `φ` on orthonormal frames, and these are the oriented planes on which `φ` restricts to the volume
form, Harvey and Lawson's contact set: the possible oriented tangent planes of the submanifolds
calibrated by a calibration whose value at a point is `φ`. Its positively oriented orthonormal
frames are the frames calibrated by `φ`.

The equality locus is closed in the oriented Grassmannian, and compact when `E` is
finite-dimensional. A zero form has empty equality locus, and on a finite-dimensional space a form
of comass one in positive degree has a nonempty one. In positive degree, reversing the sign of the
form reverses the orientations of its equality planes. On a finite-dimensional space the unit
decomposable form `⟪e₁ ∧ ⋯ ∧ e_k, ·⟫` of an orthonormal frame `e` has exactly one equality plane,
the span of `e` with the orientation of `e`.

## Main definitions

* `ContinuousAlternatingMap.equalityLocus φ`: the oriented planes on which `φ` takes the value
  one on positively oriented orthonormal frames.

## Main results

* `ContinuousAlternatingMap.ofStiefel_mem_equalityLocus_iff`: the oriented span of an orthonormal
  frame `v` is an equality plane of `φ` exactly when `φ v = 1`.
* `ContinuousAlternatingMap.equalityLocus_eq_preimage_orientedValue`: in positive degree, the
  equality planes are the oriented planes on which the value of `φ` is one.
* `ContinuousAlternatingMap.isClosed_equalityLocus` and
  `ContinuousAlternatingMap.isCompact_equalityLocus`: the equality locus is closed, and compact in
  finite dimension.
* `ContinuousAlternatingMap.equalityLocus_neg`: in positive degree the equality planes of `-φ` are
  those of `φ` with the reversed orientation.
* `ContinuousAlternatingMap.equalityLocus_alternatingFormEquiv_ιMulti`: the equality locus of a
  unit decomposable form is its oriented supporting plane.

## References

* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. 148 (1982), §II.3, the contact
  set (3.3).
* D. Joyce, *Lectures on special Lagrangian geometry*, Definition 2.1.
-/

public section

open TauCeti TauCeti.OrientedGrassmannian exteriorPower
open scoped Pointwise

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
  {φ : E [⋀^Fin k]→L[ℝ] ℝ} {p : OrientedGrassmannian E k}

/-- The **equality locus** of a real alternating `k`-form `φ`: the oriented `k`-planes on which
`φ` takes the value one on some positively oriented orthonormal frame (in positive degree,
equivalently on every one). For a form of comass at most one these are its equality planes, on
which it restricts to the volume form. -/
def equalityLocus (φ : E [⋀^Fin k]→L[ℝ] ℝ) : Set (OrientedGrassmannian E k) :=
  {p | ∃ v : stiefel E k, φ v = 1 ∧ ofStiefel v = p}

theorem mem_equalityLocus_iff :
    p ∈ φ.equalityLocus ↔ ∃ v : stiefel E k, φ v = 1 ∧ ofStiefel v = p :=
  Iff.rfl

/-- The oriented span of an orthonormal frame `v` is an equality plane of `φ` exactly when
`φ v = 1`. -/
@[simp]
theorem ofStiefel_mem_equalityLocus_iff {v : stiefel E k} :
    ofStiefel v ∈ φ.equalityLocus ↔ φ v = 1 :=
  ⟨fun ⟨_, hw, h⟩ ↦ φ.apply_eq_apply_of_ofStiefel_eq h ▸ hw, fun h ↦ ⟨v, h, rfl⟩⟩

/-- The oriented span of an orthonormal frame is an equality plane of `φ` exactly when the frame
is calibrated by `φ`. -/
theorem ofStiefel_mem_equalityLocus_iff_isCalibratedFrame {v : stiefel E k} :
    ofStiefel v ∈ φ.equalityLocus ↔ φ.IsCalibratedFrame v := by
  rw [ofStiefel_mem_equalityLocus_iff, isCalibratedFrame_iff,
    and_iff_right (mem_stiefel_iff.1 v.property)]

/-- In positive degree, the equality locus is the set of oriented planes on which the value of
the form is one. -/
theorem equalityLocus_eq_preimage_orientedValue [NeZero k] (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    φ.equalityLocus = φ.orientedValue ⁻¹' {1} := by
  ext p
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  simp

/-- The equality locus is the image of the orthonormal frames on which the form is one. -/
theorem equalityLocus_eq_image (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    φ.equalityLocus = ofStiefel '' {v | φ v = 1} := by
  ext p
  simp [mem_equalityLocus_iff]

/-- The equality locus of a form is closed in the oriented Grassmannian. -/
theorem isClosed_equalityLocus (φ : E [⋀^Fin k]→L[ℝ] ℝ) : IsClosed φ.equalityLocus := by
  have h : ofStiefel ⁻¹' φ.equalityLocus = {v : stiefel E k | φ v = 1} := by
    ext v
    simp
  rw [OrientedGrassmannian.isClosed_iff, h]
  exact isClosed_eq (φ.cont.comp continuous_subtypeVal) continuous_const

/-- The equality locus of a form on a finite-dimensional space is compact. -/
theorem isCompact_equalityLocus [FiniteDimensional ℝ E] (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    IsCompact φ.equalityLocus := by
  rw [equalityLocus_eq_image]
  exact (isClosed_eq (φ.cont.comp continuous_subtypeVal) continuous_const).isCompact.image
    continuous_ofStiefel

/-- The zero form has no equality planes. -/
@[simp]
theorem equalityLocus_zero : (0 : E [⋀^Fin k]→L[ℝ] ℝ).equalityLocus = ∅ := by
  ext p
  simp [mem_equalityLocus_iff]

/-- On a finite-dimensional space a form of comass one in positive degree has an equality
plane. -/
theorem nonempty_equalityLocus [FiniteDimensional ℝ E] (hφ : ‖φ‖ = 1) (hk : k ≠ 0) :
    φ.equalityLocus.Nonempty := by
  obtain ⟨v, hv⟩ := φ.exists_isCalibratedFrame_of_norm_eq_one hφ hk
  exact ⟨ofStiefel ⟨v, mem_stiefel_iff.2 hv.orthonormal⟩, ⟨_, hv.apply_eq_one, rfl⟩⟩

/-- Reversing the orientation of an equality plane of `φ` gives an equality plane of `-φ`. -/
theorem neg_mem_equalityLocus_neg [NeZero k] (hp : p ∈ φ.equalityLocus) :
    -p ∈ (-φ).equalityLocus := by
  obtain ⟨v, hv, rfl⟩ := hp
  let i : Fin k := ⟨0, Nat.pos_of_neZero k⟩
  have hw : (-φ).IsCalibratedFrame (Function.update (v : Fin k → E) i (-(v : Fin k → E) i)) :=
    (isCalibratedFrame_neg_iff_update_neg i).1 (by
      rw [neg_neg]
      exact ⟨mem_stiefel_iff.1 v.property, hv⟩)
  exact ⟨⟨_, update_neg_mem_stiefel v i⟩, hw.apply_eq_one, ofStiefel_update_neg v i⟩

/-- The equality planes of `-φ` are those of `φ` with the reversed orientation. -/
@[simp]
theorem equalityLocus_neg [NeZero k] (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    (-φ).equalityLocus = -φ.equalityLocus := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ by simpa using neg_mem_equalityLocus_neg hp⟩
  simpa using neg_mem_equalityLocus_neg hp

/-- The equality locus of the unit decomposable form `⟪e₁ ∧ ⋯ ∧ e_k, ·⟫` of an orthonormal frame
`e` is the single oriented plane spanned by `e`. -/
theorem equalityLocus_alternatingFormEquiv_ιMulti [FiniteDimensional ℝ E] (e : stiefel E k) :
    (alternatingFormEquiv E k (ιMulti ℝ k e)).equalityLocus = {ofStiefel e} := by
  have he := mem_stiefel_iff.1 e.property
  ext p
  refine ⟨fun ⟨v, hv, hvp⟩ ↦ ?_, ?_⟩
  · obtain ⟨A, hA, hvA⟩ := (isCalibratedFrame_alternatingFormEquiv_ιMulti_iff he).1
      ⟨mem_stiefel_iff.1 v.property, hv⟩
    rw [Set.mem_singleton_iff, ← hvp]
    exact ofStiefel_eq_ofStiefel_iff.2 ⟨A, hA, hvA⟩
  · rintro rfl
    rw [ofStiefel_mem_equalityLocus_iff_isCalibratedFrame,
      isCalibratedFrame_alternatingFormEquiv_ιMulti_iff he]
    exact ⟨1, one_mem _, by ext j; simp [Matrix.one_apply]⟩

end ContinuousAlternatingMap

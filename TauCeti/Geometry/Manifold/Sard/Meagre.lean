/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Open
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Sard.Fredholm

/-!
# Meagreness of critical values on manifolds

The critical values of a smooth map between finite-dimensional real manifolds without boundary
form a meagre set, provided the source is Lindelöf. The dimensions need not be equal. More
locally, it suffices that the map be smooth at the points of a Lindelöf set of critical points.
Consequently an everywhere rank-deficient smooth or real analytic map between finite-dimensional
manifolds without boundary has meagre image (and on an empty source the range is empty without
requiring finite dimension of the target).

The theorem is the finite-dimensional, smooth case of the Sard--Smale theorem on Banach
manifolds (`TauCeti.isMeagre_image_of_not_isRegularPoint_of_isFredholm`): every operator between
finite-dimensional spaces is Fredholm (`ContinuousLinearMap.isFredholm_of_finiteDimensional`),
and a smooth map meets the regularity bound for every index. No decomposition of analytic zero
sets is needed.

## References

* S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore
di Pisa (3) 18 (1964), 449–474, §2, Lemma 1 (the real analytic case).
* S. Smale, *An infinite dimensional version of Sard's theorem*, American Journal of
Mathematics 87 (1965), 861–866; the input is
`TauCeti.isMeagre_image_of_not_isRegularPoint_of_isFredholm`.
-/

public section

open Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N}

section FiniteDimensionalTarget

variable [FiniteDimensional ℝ E']

variable [J.Boundaryless]

/-- **Sard's theorem, in Baire category form.** The image of a Lindelöf set of critical points
at which a map is smooth is meagre. Both manifolds are finite-dimensional and without boundary;
their dimensions may differ. Smoothness is required in the ambient manifold at points of `s`,
not merely within `s`. -/
theorem isMeagre_image_of_not_isRegularPoint {s : Set M} [LindelofSpace s]
    (hf : ∀ x ∈ s, ContMDiffAt I J ∞ f x) (hs : ∀ x ∈ s, ¬ IsRegularPoint I J f x) :
    IsMeagre (f '' s) :=
  isMeagre_image_of_not_isRegularPoint_of_isFredholm hf
    (fun x _ ↦ (mfderiv I J f x).isFredholm_of_finiteDimensional)
    (fun _ _ ↦ by exact_mod_cast le_top) hs

/-- The critical values of a smooth map from a Lindelöf finite-dimensional manifold without
boundary form a meagre set. -/
theorem _root_.ContMDiff.isMeagre_image_criticalPoints [LindelofSpace M] {n : ℕ∞ω}
    (hf : ContMDiff I J n f) (hn : ∞ ≤ n) :
    IsMeagre (f '' {x | ¬ IsRegularPoint I J f x}) := by
  have hf_smooth := hf.of_le hn
  have : LindelofSpace {x | ¬ IsRegularPoint I J f x} :=
    isLindelof_iff_lindelofSpace.1
      (isOpen_setOf_isRegularPoint hf_smooth (by simp)).isClosed_compl.isLindelof
  exact isMeagre_image_of_not_isRegularPoint (fun x _ ↦ hf_smooth.contMDiffAt) (fun _ hx ↦ hx)

end FiniteDimensionalTarget

/-- An everywhere rank-deficient smooth or real analytic map between finite-dimensional
manifolds without boundary with Lindelöf source has meagre image; when `M` is nonempty, `hrank`
forces `finrank ℝ E'` to be positive and hence `E'` to be finite-dimensional, while for empty `M`
the range is empty. The rank is the dimension of the range of its native manifold derivative. For
an analytic map, the regularity hypothesis `∞ ≤ ω` is automatic. -/
theorem _root_.ContMDiff.isMeagre_range_of_finrank_mfderiv_lt [J.Boundaryless] [LindelofSpace M]
    {n : ℕ∞ω} (hf : ContMDiff I J n f) (hn : ∞ ≤ n)
    (hrank : ∀ x, finrank ℝ (mfderiv I J f x).range < finrank ℝ E') :
    IsMeagre (range f) := by
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
  · rw [range_eq_empty]
    exact .empty
  have : FiniteDimensional ℝ E' := .of_finrank_pos ((Nat.zero_le _).trans_lt (hrank x₀))
  have hcrit (x : M) : ¬ IsRegularPoint I J f x := by
    intro hx
    have h := hrank x
    rw [LinearMap.range_eq_top.2 (isRegularPoint_iff.1 hx), finrank_top,
      finrank_tangentSpace] at h
    exact (lt_irrefl _ h)
  have h := hf.isMeagre_image_criticalPoints hn
  have heq : {x | ¬ IsRegularPoint I J f x} = univ := eq_univ_of_forall hcrit
  simpa only [heq, image_univ] using h

end TauCeti

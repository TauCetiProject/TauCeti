/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.Topology.Algebra.Indicator

/-!
# Star projections from the continuous functional calculus

If a function `f` takes star projections as values on the spectrum of `a`, for instance a real
function taking only the values `0` and `1` there, then `cfc f a` is a star projection, for any
scalar semiring and predicate carrying a continuous functional calculus. When `f` is continuous on
the spectrum and `a` satisfies the predicate this follows from multiplicativity of the functional
calculus; otherwise `cfc f a` is the junk value `0`. In particular the spectral projector
`cfc (Ω.indicator 1) a` is a star projection for every set `Ω` of scalars and every `a`.

When `a` is self-adjoint and invertible, `0` is not in its spectrum, so the spectral projectors
`P₊ = cfc ((Ioi 0).indicator 1) a` and `P₋ = cfc ((Iio 0).indicator 1) a` onto the positive and
negative parts of the spectrum are complementary, `P₊ + P₋ = 1`.

In a complete normed algebra with an isometric functional calculus, such as a C⋆-algebra, the
spectral projector `cfc (Ω.indicator 1) a` depends continuously on the self-adjoint element `a`
wherever the spectrum of `a` avoids the frontier of `Ω`.

## Main results

* `TauCeti.isStarProjection_cfc` — `cfc f a` is a star projection when the values of `f` on the
  spectrum of `a` are star projections;
* `TauCeti.isStarProjection_cfc_indicator` — the spectral projector `cfc (Ω.indicator 1) a` is a
  star projection;
* `TauCeti.cfc_indicator_one_mul_cfc` — the product of the spectral projector for `Ω` and `cfc f a`
  is `cfc (Ω.indicator f) a`;
* `TauCeti.cfc_indicator_mul_cfc_indicator` — the product of the spectral projectors for two
  sets is the spectral projector for their intersection;
* `TauCeti.cfc_indicator_compl_inv_mul_cfc` gives an inverse of a function of an operator off
  a spectral set containing the zeros of the function.
* `IsUnit.continuousOn_indicator_spectrum` — at an invertible element, the indicator of a set
  whose frontier is contained in `{0}` is continuous on the spectrum;
* `TauCeti.cfc_indicator_Ioi_add_cfc_indicator_Iio` — for invertible self-adjoint `a`, the
  positive and negative spectral projectors add up to `1`;
* `TauCeti.cfc_indicator_neg` — the spectral projector of `-a` for `Ω` is that of `a` for `-Ω`;
* `IsSelfAdjoint.continuousWithinAt_cfc_indicator` — the spectral projector depends continuously
  on the self-adjoint element when the frontier of the set avoids the spectrum.
-/

public section

namespace TauCeti

section Semiring

variable {R A : Type*} {p : A → Prop} [CommSemiring R] [StarRing R] [MetricSpace R]
  [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A]
  [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- If `f t` is a star projection at every point `t` of the spectrum of `a`, then `cfc f a` is a
star projection. Over `ℝ` the hypothesis says that `f t` is idempotent, that is, `0` or `1`. -/
theorem isStarProjection_cfc {f : R → R} {a : A}
    (hf : ∀ t ∈ spectrum R a, IsStarProjection (f t)) : IsStarProjection (cfc f a) := by
  refine ⟨?_, (cfc_star f a).symm.trans (cfc_congr fun t ht ↦ (hf t ht).isSelfAdjoint)⟩
  by_cases h : p a ∧ ContinuousOn f (spectrum R a)
  · rw [IsIdempotentElem, ← cfc_mul f f a h.2 h.2]
    exact cfc_congr fun t ht ↦ (hf t ht).isIdempotentElem
  · rw [cfc_apply_of_not_and a h]
    exact .zero

/-- The spectral projector `cfc (Ω.indicator 1) a` is a star projection for every set `Ω` of
scalars. (When `a` does not satisfy the predicate of the functional calculus, or the indicator is
not continuous on its spectrum, it is the junk value `0`.) -/
theorem isStarProjection_cfc_indicator (a : A) (Ω : Set R) :
    IsStarProjection (cfc (Ω.indicator (1 : R → R)) a) :=
  isStarProjection_cfc fun t _ ↦ by
    by_cases ht : t ∈ Ω <;> simp [ht, IsStarProjection.zero, IsStarProjection.one]

/-- The product of the spectral projector for `Ω` and `cfc f a` is the functional calculus of `f`
cut off outside `Ω`, when `f` and the indicator of `Ω` are continuous on the spectrum. -/
theorem cfc_indicator_one_mul_cfc (a : A) {Ω : Set R} {f : R → R}
    (hΩ : ContinuousOn (Ω.indicator (1 : R → R)) (spectrum R a))
    (hf : ContinuousOn f (spectrum R a)) :
    cfc (Ω.indicator (1 : R → R)) a * cfc f a = cfc (Ω.indicator f) a := by
  rw [← cfc_mul _ _ a hΩ hf]
  congr 1
  ext x
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- The product of the spectral projectors for `Ω` and `Ω'` is the spectral projector for
`Ω ∩ Ω'`, when both indicators are continuous on the spectrum. -/
theorem cfc_indicator_mul_cfc_indicator (a : A) {Ω Ω' : Set R}
    (hf : ContinuousOn (Ω.indicator (1 : R → R)) (spectrum R a))
    (hf' : ContinuousOn (Ω'.indicator (1 : R → R)) (spectrum R a)) :
    cfc (Ω.indicator (1 : R → R)) a * cfc (Ω'.indicator (1 : R → R)) a =
      cfc ((Ω ∩ Ω').indicator (1 : R → R)) a := by
  rw [cfc_indicator_one_mul_cfc a hf hf', Set.indicator_indicator]

end Semiring

/-- **Inverse off a spectral set.** Let `a` satisfy the predicate `p` of the functional
calculus. If `Ω` contains the zeros of `f` on the spectrum and its indicator and `f` are continuous
there, the reciprocal of `f` cut off to the complement of `Ω` gives a left inverse of `cfc f a` up
to the spectral projection of `Ω`. -/
theorem cfc_indicator_compl_inv_mul_cfc {R A : Type*} {p : A → Prop}
    [Field R] [StarRing R] [MetricSpace R] [IsTopologicalRing R] [ContinuousInv₀ R]
    [ContinuousStar R]
    [Ring A] [StarRing A] [TopologicalSpace A] [Algebra R A] [ContinuousFunctionalCalculus R A p]
    (a : A) (f : R → R) {Ω : Set R} (hz : ∀ x ∈ spectrum R a, f x = 0 → x ∈ Ω)
    (hΩ : ContinuousOn (Ω.indicator (1 : R → R)) (spectrum R a))
    (hf : ContinuousOn f (spectrum R a) := by cfc_cont_tac) (ha : p a := by cfc_tac) :
    cfc (Ωᶜ.indicator fun x ↦ (f x)⁻¹) a * cfc f a = 1 - cfc (Ω.indicator (1 : R → R)) a := by
  have hc : ContinuousOn (Ωᶜ.indicator (1 : R → R)) (spectrum R a) := by
    rw [Set.indicator_compl]
    exact continuousOn_const.sub hΩ
  have hg : ContinuousOn (Ωᶜ.indicator fun x ↦ (f x)⁻¹) (spectrum R a) :=
    hc.continuousOn_indicator_of_continuousOn_indicator_one fun x hx ↦
      (hf x hx.2).inv₀ (mt (hz x hx.2) hx.1)
  rw [← cfc_mul _ _ a hg hf, ← cfc_const_one R a ha, ← cfc_sub _ _ a continuousOn_const hΩ]
  apply cfc_congr
  intro x hx
  by_cases h : x ∈ Ω
  · simp [h]
  · simp [h, mt (hz x hx) h]

variable {A : Type*} [Ring A] [StarRing A] [TopologicalSpace A] [Algebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

open Set

omit [StarRing A] [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- At an invertible element, the indicator of a set whose frontier is contained in `{0}`, such as
a half-line ending at `0`, is continuous on the spectrum, since the spectrum avoids `0`. -/
theorem _root_.IsUnit.continuousOn_indicator_spectrum {a : A} (ha : IsUnit a) {Ω : Set ℝ}
    (hΩ : frontier Ω ⊆ {0}) : ContinuousOn (Ω.indicator (1 : ℝ → ℝ)) (spectrum ℝ a) := by
  classical
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
  exact absurd (mem_singleton_iff.mp (hΩ hx.2) ▸ hx.1) (spectrum.zero_notMem ℝ ha)

/-- For an invertible self-adjoint `a`, the spectral projectors onto the positive and the negative
parts of the spectrum add up to `1`. -/
theorem cfc_indicator_Ioi_add_cfc_indicator_Iio {a : A} (ha : IsUnit a)
    (ha' : IsSelfAdjoint a := by cfc_tac) :
    cfc ((Ioi (0 : ℝ)).indicator 1) a + cfc ((Iio (0 : ℝ)).indicator 1) a = 1 := by
  rw [← cfc_add (hf := ha.continuousOn_indicator_spectrum frontier_Ioi.subset)
    (hg := ha.continuousOn_indicator_spectrum frontier_Iio.subset), ← cfc_const_one ℝ a]
  refine cfc_congr fun x hx ↦ ?_
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hx (spectrum.zero_notMem ℝ ha)) with hx | hx <;>
    simp [hx, hx.not_gt]

open scoped Pointwise in
/-- The spectral projector of `-a` for `Ω` is the spectral projector of `a` for `-Ω`. -/
theorem cfc_indicator_neg [T2Space A] (a : A) {Ω : Set ℝ}
    (hf : ContinuousOn (Ω.indicator (1 : ℝ → ℝ)) (spectrum ℝ (-a))) :
    cfc (Ω.indicator (1 : ℝ → ℝ)) (-a) = cfc ((-Ω).indicator (1 : ℝ → ℝ)) a := by
  have hcomp : (fun x ↦ Ω.indicator (1 : ℝ → ℝ) (-x)) = (-Ω).indicator 1 := by
    ext x
    by_cases hx : -x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem (Set.mem_neg.2 hx), Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt Set.mem_neg.1 hx)]
  by_cases ha : IsSelfAdjoint a
  · rw [← hcomp, cfc_comp_neg _ _ (by rwa [image_neg_eq_neg, spectrum.neg_eq])]
  · rw [cfc_apply_of_not_predicate _ ha,
      cfc_apply_of_not_predicate _ fun h ↦ ha (by simpa using h.neg)]

end TauCeti

section Continuity

open Filter Set Topology

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [ContinuousStar A] [CompleteSpace A]

/-- The spectral projector for a set `Ω` depends continuously on the self-adjoint element at an
element whose spectrum avoids the frontier of `Ω`. -/
theorem IsSelfAdjoint.continuousWithinAt_cfc_indicator {a : A} (ha : IsSelfAdjoint a)
    {Ω : Set ℝ} (hΩ : Disjoint (frontier Ω) (spectrum ℝ a)) :
    ContinuousWithinAt (cfc (Ω.indicator (1 : ℝ → ℝ))) {b | IsSelfAdjoint b} a := by
  set t := {b : A | IsSelfAdjoint b ∧ spectrum ℝ b ⊆ (frontier Ω)ᶜ}
  have hcont : ContinuousOn (cfc (Ω.indicator (1 : ℝ → ℝ))) t :=
    ContinuousOn.cfc_of_mem_nhdsSet (a := id) _
      (isClosed_frontier.isOpen_compl.mem_nhdsSet.2 (iUnion₂_subset fun b hb ↦ hb.2))
      continuousOn_id (fun b hb ↦ hb.1)
      (continuousOn_const.continuousOn_indicator_of_disjoint_frontier disjoint_compl_right)
  refine (hcont.continuousWithinAt ⟨ha, hΩ.subset_compl_left⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (spectrum.eventually_disjoint_of_isClosed isClosed_frontier hΩ)]
    with b hb hb'
  exact ⟨hb, hb'.subset_compl_left⟩

end Continuity

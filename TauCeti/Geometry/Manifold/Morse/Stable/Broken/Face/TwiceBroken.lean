/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Chart

/-!
# The trajectory space near a twice-broken trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between them. For critical points `x`
and `y`, let `L(x, y)` be the compactified space of trajectories from `x` to `y`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) and `∂L(x, y)` its boundary, the
trajectories that break (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`).

This file reads `L(x, y)` on three levels near a corner, a trajectory `a ⋆ r ⋆ b` broken exactly
twice, at critical points `z₁` and `z₂`, into unbroken trajectories `a` from `x` to `z₁`, `r` from
`z₁` to `z₂` and `b` from `z₂` to `y`. It holds in every index difference. Fix levels `a₁`, `a₂`,
`a₃`, one strictly inside each of the intervals `(f z₁, f x)`, `(f z₂, f z₁)` and `(f y, f z₂)`,
and read a trajectory `w` by its points `ℓ w a₁`, `ℓ w a₂`, `ℓ w a₃` on them
(`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint`).

* Near the corner a trajectory is of one of four kinds
  (`IsMorseSmale.exists_isOpen_injOn_morseLevelPoint_corner`): unbroken, with `ℓ w a₁` on a
  trajectory from `x` to `y`; broken exactly at `z₁`, with `ℓ w a₁` on a trajectory from `x` to
  `z₁` and `ℓ w a₂` on one from `z₁` to `y`; broken exactly at `z₂`, with `ℓ w a₁` on a trajectory
  from `x` to `z₂` and `ℓ w a₃` on one from `z₂` to `y`; or broken at both, with its three points
  on trajectories from `x` to `z₁`, from `z₁` to `z₂` and from `z₂` to `y`.
* On that neighbourhood the three points determine the trajectory: the reading
  `w ↦ (ℓ w a₁, ℓ w a₂, ℓ w a₃)` is injective there
  (`IsMorseSmale.eq_of_morseLevelPoint_eq_corner`).

The first statement is the once-broken one (`IsMorseSmale.exists_isOpen_forall_morseLevelPoint_mem`)
applied twice. The corner lies on the faces of `z₁` and `z₂` only, as `a ⋆ (r ⋆ b)` and as
`(a ⋆ r) ⋆ b`, because the first break of a broken trajectory is unique
(`TauCeti.IsAdaptedPseudoGradient.eq_of_morseBrokenTrajectorySpaceComp_eq`). So outside a closed set
avoiding the corner, made of the faces of the other critical points and of the parts of the two
faces away from `(a, r ⋆ b)` and from `(a ⋆ r, b)`, a broken trajectory is `a' ⋆ u'` with `a'`
unbroken and `u'` near the once-broken `r ⋆ b` in `L(z₁, y)`, or `v' ⋆ b'` with `b'` unbroken and
`v'` near the once-broken `a ⋆ r` in `L(x, z₂)`; the once-broken statement for `u'` and `v'` gives
the four kinds. The second statement holds because a broken trajectory contains the whole orbit of
each of its regular points, so a point on a trajectory from `q₁` to `q₂` determines the broken
trajectory on every level between `f q₂` and `f q₁`
(`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_eq_of_morseLevelPoint_eq`).

This reading is the input of a chart of `L(x, y)` at the corner: in Morse boxes at `z₁` and `z₂`
the three points give the two gluing parameters and the transverse coordinates of the two-box
corner model
`IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_isOpen_injOn_morseLevelPoint_corner`: near a trajectory broken exactly twice, every
  trajectory is of one of the four kinds above, and the reading on three levels is injective.
* `eq_of_morseLevelPoint_eq_corner`: a trajectory of one of the four kinds is determined by its
  points on the three levels.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1, the
  compactified trajectory spaces are manifolds with corners).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

variable {hX : IsAdaptedPseudoGradient f X}

namespace IsMorseSmale

variable (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {x z₁ z₂ y : criticalPoints 𝓘(ℝ, E) f}

/-! ### The faces through a corner -/

include hdense in
/-- **A corner lies only on the faces of its two breaks.** A trajectory `a ⋆ (r ⋆ b)` broken at
`z₁` and `z₂` into unbroken trajectories `a`, `r` and `b` is a concatenation at `z` only for
`z = z₁` and `z = z₂`. -/
private theorem eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq_corner
    {z : criticalPoints 𝓘(ℝ, E) f} {a : hX.morseBrokenTrajectorySpace c x z₁}
    {r : hX.morseBrokenTrajectorySpace c z₁ z₂} {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y)
    {q : hX.morseBrokenTrajectorySpace c x z × hX.morseBrokenTrajectorySpace c z y}
    (hq : hX.morseBrokenTrajectorySpaceComp hc x z y q =
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))) :
    z = z₁ ∨ z = z₂ := by
  obtain ⟨a', u'⟩ := q
  by_cases ha' : a' ∈ hX.morseBrokenTrajectorySpaceBoundary c x z
  · -- If `a'` is broken, it breaks first at `z₁`, and `r' ⋆ u'` is `r ⋆ b`.
    right
    obtain ⟨z', a'', r', ha'', rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha'
    rw [hX.morseBrokenTrajectorySpaceComp_assoc hc] at hq
    obtain rfl := (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha'' ha hq).symm
    have hru := (Prod.mk.inj ((hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _) hq)).2
    by_cases hr' : r' ∈ hX.morseBrokenTrajectorySpaceBoundary c z₁ z
    · -- If `r'` were broken too, it would break first at `z₂`, and `b` would be broken.
      exfalso
      obtain ⟨z'', r'', s, hr'', rfl⟩ :=
        hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc
          hr'
      rw [hX.morseBrokenTrajectorySpaceComp_assoc hc] at hru
      obtain rfl := (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense hr'' hr hru).symm
      have hsb := (Prod.mk.inj ((hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _) hru)).2
      refine hb ?_
      rw [← hsb]
      exact hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense _ _ _
        _
    · exact hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense hr' hr hru
  · exact Or.inl (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha' ha hq)

/-! ### Reading a corner on three levels -/

include hf hc hdense in
/-- **Three levels determine a trajectory near a corner.** Let `a₁`, `a₂` and `a₃` be levels
strictly between `f z₁` and `f x`, between `f z₂` and `f z₁`, and between `f y` and `f z₂`. Two
points of `L(x, y)` with the same points on these three levels are equal, provided the first one is
unbroken with its point on `a₁` on a trajectory from `x` to `y`, or broken at `z₁` with its points
on `a₁` and `a₂` on trajectories from `x` to `z₁` and from `z₁` to `y`, or broken at `z₂` with its
points on `a₁` and `a₃` on trajectories from `x` to `z₂` and from `z₂` to `y`, or broken at both
with its points on `a₁`, `a₂` and `a₃` on trajectories from `x` to `z₁`, from `z₁` to `z₂` and from
`z₂` to `y`. -/
theorem eq_of_morseLevelPoint_eq_corner {w w' : hX.morseBrokenTrajectorySpace c x y}
    {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ Ioo (f z₁) (f x)) (ha₂ : a₂ ∈ Ioo (f z₂) (f z₁))
    (ha₃ : a₃ ∈ Ioo (f y) (f z₂))
    (h₁ : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ =
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' a₁)
    (h₂ : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ =
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' a₂)
    (h₃ : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃ =
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' a₃)
    (hw : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
        hX.flow.unstableSet x ∩ hX.flow.stableSet y ∨
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
          hX.flow.unstableSet x ∩ hX.flow.stableSet z₁ ∧
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
          hX.flow.unstableSet z₁ ∩ hX.flow.stableSet y ∨
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
          hX.flow.unstableSet x ∩ hX.flow.stableSet z₂ ∧
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃ ∈
          hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y ∨
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
          hX.flow.unstableSet x ∩ hX.flow.stableSet z₁ ∧
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
          hX.flow.unstableSet z₁ ∩ hX.flow.stableSet z₂ ∧
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃ ∈
          hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y) :
    w = w' := by
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y)
  have hwr := (mem_morseBrokenTrajectorySpace.1 w.property).2
  have hwr' := (mem_morseBrokenTrajectorySpace.1 w'.property).2
  have hne {q₁ q₂ : criticalPoints 𝓘(ℝ, E) f} (h : f q₂ < f q₁) : (q₁ : M) ≠ q₂ :=
    fun h' ↦ h.ne' (congrArg f h')
  -- A level point on a trajectory from `q₁` to `q₂` determines the points on the levels between.
  have key {q₁ q₂ : criticalPoints 𝓘(ℝ, E) f} {s t : ℝ} (hs : s ∈ Ioo (f y) (f x))
      (heq : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w s =
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' s)
      (hm : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w s ∈
        hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂) (ht : t ∈ Ioo (f q₂) (f q₁)) :
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w t =
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' t :=
    hX.morseLevelPoint_eq_of_morseLevelPoint_eq hf hd hwr hwr' (Ioo_subset_Icc_self hs) heq
      (hne (ht.1.trans ht.2)) hm ht
  have hs₁ : a₁ ∈ Ioo (f y) (f x) :=
    ⟨ha₃.1.trans (ha₃.2.trans (ha₂.1.trans (ha₂.2.trans ha₁.1))), ha₁.2⟩
  have hs₂ : a₂ ∈ Ioo (f y) (f x) :=
    ⟨ha₃.1.trans (ha₃.2.trans ha₂.1), ha₂.2.trans (ha₁.1.trans ha₁.2)⟩
  have hs₃ : a₃ ∈ Ioo (f y) (f x) :=
    ⟨ha₃.1, ha₃.2.trans (ha₂.1.trans (ha₂.2.trans (ha₁.1.trans ha₁.2)))⟩
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [← hX.morseLevelPoint_apply_level hf hd hwr i, ← hX.morseLevelPoint_apply_level hf hd hwr' i]
  have hi : (c ⁻¹' Ioo (f y) (f x)).domRestrict c i ∈ Ioo (f y) (f x) := i.property
  have hi₁ : (c ⁻¹' Ioo (f y) (f x)).domRestrict c i ≠ f z₁ := hc i z₁
  have hi₂ : (c ⁻¹' Ioo (f y) (f x)).domRestrict c i ≠ f z₂ := hc i z₂
  rcases hw with hm | ⟨hm₁, hm₂⟩ | ⟨hm₁, hm₃⟩ | ⟨hm₁, hm₂, hm₃⟩
  · exact key hs₁ h₁ hm hi
  · rcases hi₁.lt_or_gt with hlt | hgt
    · exact key hs₂ h₂ hm₂ ⟨hi.1, hlt⟩
    · exact key hs₁ h₁ hm₁ ⟨hgt, hi.2⟩
  · rcases hi₂.lt_or_gt with hlt | hgt
    · exact key hs₃ h₃ hm₃ ⟨hi.1, hlt⟩
    · exact key hs₁ h₁ hm₁ ⟨hgt, hi.2⟩
  · rcases hi₂.lt_or_gt with hlt | hgt
    · exact key hs₃ h₃ hm₃ ⟨hi.1, hlt⟩
    · rcases hi₁.lt_or_gt with hlt' | hgt'
      · exact key hs₂ h₂ hm₂ ⟨hgt, hlt'⟩
      · exact key hs₁ h₁ hm₁ ⟨hgt', hi.2⟩

include hc hdense in
/-- **A corner lies on its two faces only at its two factorizations.** The trajectory
`a ⋆ (r ⋆ b)`, broken at `z₁` and `z₂` into unbroken trajectories `a`, `r` and `b`, lies neither on
the face of another critical point, nor on the face of `z₁` outside `(L(x, z₁) ∖ ∂) × O₁`, nor on
the face of `z₂` outside `O₂ × (L(z₂, y) ∖ ∂)`, for any sets `O₁ ∋ r ⋆ b` and `O₂ ∋ a ⋆ r`. -/
private theorem morseBrokenTrajectorySpaceComp_notMem_corner
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y)
    {O₁ : Set (hX.morseBrokenTrajectorySpace c z₁ y)}
    (hrb : hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b) ∈ O₁)
    {O₂ : Set (hX.morseBrokenTrajectorySpace c x z₂)}
    (har : hX.morseBrokenTrajectorySpaceComp hc x z₁ z₂ (a, r) ∈ O₂) :
    hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∉
      (⋃ z ∈ ({z₁, z₂}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)),
        range (hX.morseBrokenTrajectorySpaceComp hc x z y)) ∪
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z₁)ᶜ ×ˢ O₁)ᶜ ∪
      hX.morseBrokenTrajectorySpaceComp hc x z₂ y ''
        (O₂ ×ˢ (hX.morseBrokenTrajectorySpaceBoundary c z₂ y)ᶜ)ᶜ := by
  rintro ((hK₀ | ⟨q, hq, hqw⟩) | ⟨q, hq, hqw⟩)
  · obtain ⟨z, hz, q, hq⟩ := mem_iUnion₂.1 hK₀
    rcases eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq_corner hc hdense ha hr hb hq with
      rfl | rfl <;> simp at hz
  · obtain rfl := hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _ hqw
    exact hq ⟨ha, hrb⟩
  · rw [← hX.morseBrokenTrajectorySpaceComp_assoc hc] at hqw
    obtain rfl := hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _ hqw
    exact hq ⟨har, hb⟩

include hf hc hdense in
/-- **Near a corner, a broken trajectory lies near one of the two faces through it.** Let
`a ⋆ (r ⋆ b)` be a trajectory broken at `z₁` and `z₂` into unbroken trajectories `a`, `r` and `b`,
and let `O₁` and `O₂` be open neighbourhoods of `r ⋆ b` in `L(z₁, y)` and of `a ⋆ r` in `L(x, z₂)`.
Some open neighbourhood of `a ⋆ (r ⋆ b)` meets the boundary only in the concatenations `a' ⋆ u'`
with `a'` unbroken and `u' ∈ O₁`, and `v' ⋆ b'` with `v' ∈ O₂` and `b'` unbroken. -/
private theorem exists_isOpen_forall_mem_image_corner (h : hX.IsMorseSmale) [Countable ι]
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y)
    {O₁ : Set (hX.morseBrokenTrajectorySpace c z₁ y)} (hO₁ : IsOpen O₁)
    (hrb : hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b) ∈ O₁)
    {O₂ : Set (hX.morseBrokenTrajectorySpace c x z₂)} (hO₂ : IsOpen O₂)
    (har : hX.morseBrokenTrajectorySpaceComp hc x z₁ z₂ (a, r) ∈ O₂) :
    ∃ O : Set (hX.morseBrokenTrajectorySpace c x y), IsOpen O ∧
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∈ O ∧
      ∀ w ∈ O, w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y →
        w ∈ hX.morseBrokenTrajectorySpaceComp hc x z₁ y ''
          ((hX.morseBrokenTrajectorySpaceBoundary c x z₁)ᶜ ×ˢ O₁) ∨
        w ∈ hX.morseBrokenTrajectorySpaceComp hc x z₂ y ''
          (O₂ ×ˢ (hX.morseBrokenTrajectorySpaceBoundary c z₂ y)ᶜ) := by
  have := hf.finite_criticalPoints.to_subtype
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z₁
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc z₁ y
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z₂
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc z₂ y
  have hU₁ := (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x z₁).isOpen_compl
  have hU₂ := (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense z₂ y).isOpen_compl
  -- The closed set of the boundary points away from the corner.
  set K : Set (hX.morseBrokenTrajectorySpace c x y) :=
    (⋃ z ∈ ({z₁, z₂}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)),
      range (hX.morseBrokenTrajectorySpaceComp hc x z y)) ∪
    hX.morseBrokenTrajectorySpaceComp hc x z₁ y ''
      ((hX.morseBrokenTrajectorySpaceBoundary c x z₁)ᶜ ×ˢ O₁)ᶜ ∪
    hX.morseBrokenTrajectorySpaceComp hc x z₂ y ''
      (O₂ ×ˢ (hX.morseBrokenTrajectorySpaceBoundary c z₂ y)ᶜ)ᶜ
  have hK : IsClosed K :=
    (((Set.toFinite _).isClosed_biUnion fun z _ ↦
      h.isClosed_range_morseBrokenTrajectorySpaceComp hc hf x z y).union
      ((hU₁.prod hO₁).isClosed_compl.isCompact.image (map_continuous _)).isClosed).union
      ((hO₂.prod hU₂).isClosed_compl.isCompact.image (map_continuous _)).isClosed
  refine ⟨Kᶜ, hK.isOpen_compl,
    morseBrokenTrajectorySpaceComp_notMem_corner hc hdense ha hr hb hrb har, fun w hwK hw ↦ ?_⟩
  -- Off `K`, a boundary point lies on the face of `z₁` or `z₂`, in the prescribed part.
  obtain ⟨z, q, rfl⟩ :=
    mem_iUnion.1 (hX.morseBrokenTrajectorySpaceBoundary_subset_iUnion_range hc x y hw)
  by_cases hz₁ : z = z₁
  · subst hz₁
    exact Or.inl ⟨q, not_not.1 fun hq ↦ hwK (Or.inl (Or.inr ⟨q, hq, rfl⟩)), rfl⟩
  by_cases hz₂ : z = z₂
  · subst hz₂
    exact Or.inr ⟨q, not_not.1 fun hq ↦ hwK (Or.inr ⟨q, hq, rfl⟩), rfl⟩
  refine absurd (Or.inl (Or.inl ?_)) hwK
  exact mem_iUnion₂.2 ⟨z, by simp [hz₁, hz₂], q, rfl⟩

include hf hc hdense in
/-- **Near a corner, every trajectory is of one of four kinds.** Some open neighbourhood of a
trajectory `a ⋆ (r ⋆ b)` broken at `z₁` and `z₂` into unbroken trajectories consists of unbroken
trajectories, trajectories broken exactly at `z₁`, exactly at `z₂`, and at both, with their points
on the levels `a₁`, `a₂` and `a₃` on the corresponding trajectories between critical points. -/
private theorem exists_isOpen_forall_morseLevelPoint_mem_corner (h : hX.IsMorseSmale) [Countable ι]
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y) {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ∈ Ioo (f z₁) (f x)) (ha₂ : a₂ ∈ Ioo (f z₂) (f z₁)) (ha₃ : a₃ ∈ Ioo (f y) (f z₂)) :
    ∃ O : Set (hX.morseBrokenTrajectorySpace c x y), IsOpen O ∧
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∈ O ∧
      ∀ w ∈ O,
        (w ∉ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet y) ∨
        (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet z₁ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
            hX.flow.unstableSet z₁ ∩ hX.flow.stableSet y) ∨
        (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet z₂ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃ ∈
            hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y) ∨
        (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet z₁ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
            hX.flow.unstableSet z₁ ∩ hX.flow.stableSet z₂ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃ ∈
            hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y) := by
  obtain ⟨O₁, hO₁, hrb, hO₁w⟩ :=
    h.exists_isOpen_forall_morseLevelPoint_mem hf hc hdense hr hb ha₂ ha₃
  obtain ⟨O₂, hO₂, har, hO₂w⟩ :=
    h.exists_isOpen_forall_morseLevelPoint_mem hf hc hdense ha hr ha₁ ha₂
  obtain ⟨O, hO, hwO, hOw⟩ :=
    h.exists_isOpen_forall_mem_image_corner hf hc hdense ha hr hb hO₁ hrb hO₂ har
  have hd {p q : criticalPoints 𝓘(ℝ, E) f} := hdense q p
  refine ⟨O, hO, hwO, fun w hw ↦ ?_⟩
  by_cases hw' : w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y
  · rcases hOw w hw hw' with ⟨⟨a', u'⟩, ⟨ha', hu'⟩, rfl⟩ | ⟨⟨v', b'⟩, ⟨hv', hb'⟩, rfl⟩
    · -- On the face of `z₁`: `a' ⋆ u'` with `a'` unbroken and `u'` near `r ⋆ b`.
      have hl₁ := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc hd hd hf (a', u')
        ha₁.1.le
      have hl₂ := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc hd hd hf (a', u')
        ha₂.2.le
      have hl₃ := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc hd hd hf (a', u')
        (ha₃.2.trans (ha₂.1.trans ha₂.2)).le
      have hm₁ :=
        hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf hd ha' ha₁
      rcases hO₁w u' hu' with ⟨-, hm₂⟩ | ⟨-, hm₂, hm₃⟩
      · exact Or.inr (Or.inl ⟨hw', hl₁ ▸ hm₁, hl₂ ▸ hm₂⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hw', hl₁ ▸ hm₁, hl₂ ▸ hm₂, hl₃ ▸ hm₃⟩))
    · -- On the face of `z₂`: `v' ⋆ b'` with `v'` near `a ⋆ r` and `b'` unbroken.
      have hl₁ := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc hd hd hf (v', b')
        (ha₂.1.trans (ha₂.2.trans ha₁.1)).le
      have hl₂ := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc hd hd hf (v', b')
        ha₂.1.le
      have hl₃ := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc hd hd hf (v', b')
        ha₃.2.le
      have hm₃ :=
        hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf hd hb' ha₃
      rcases hO₂w v' hv' with ⟨-, hm₁⟩ | ⟨-, hm₁, hm₂⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hw', hl₁ ▸ hm₁, hl₃ ▸ hm₃⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hw', hl₁ ▸ hm₁, hl₂ ▸ hm₂, hl₃ ▸ hm₃⟩))
  · exact Or.inl ⟨hw', hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf hd
      hw' ⟨ha₃.1.trans (ha₃.2.trans (ha₂.1.trans (ha₂.2.trans ha₁.1))), ha₁.2⟩⟩

include hf hc hdense in
/-- **The trajectory space near a corner, read on three levels.** Let `a ⋆ (r ⋆ b)` be a
trajectory of `L(x, y)` broken at `z₁` and `z₂` into unbroken trajectories `a`, `r` and `b`, and let
`a₁`, `a₂` and `a₃` be levels strictly between `f z₁` and `f x`, between `f z₂` and `f z₁`, and
between `f y` and `f z₂`. Some open neighbourhood of `a ⋆ (r ⋆ b)` consists of

* unbroken trajectories, whose points on `a₁` lie on trajectories from `x` to `y`;
* trajectories broken exactly at `z₁`, whose points on `a₁` and `a₂` lie on trajectories from `x`
  to `z₁` and from `z₁` to `y`;
* trajectories broken exactly at `z₂`, whose points on `a₁` and `a₃` lie on trajectories from `x`
  to `z₂` and from `z₂` to `y`;
* trajectories broken at `z₁` and `z₂`, whose points on `a₁`, `a₂` and `a₃` lie on trajectories
  from `x` to `z₁`, from `z₁` to `z₂` and from `z₂` to `y`,

and on it the points on the three levels determine the trajectory. -/
theorem exists_isOpen_injOn_morseLevelPoint_corner (h : hX.IsMorseSmale) [Countable ι]
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y) {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ∈ Ioo (f z₁) (f x)) (ha₂ : a₂ ∈ Ioo (f z₂) (f z₁)) (ha₃ : a₃ ∈ Ioo (f y) (f z₂)) :
    ∃ O : Set (hX.morseBrokenTrajectorySpace c x y), IsOpen O ∧
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∈ O ∧
      InjOn (fun w : hX.morseBrokenTrajectorySpace c x y ↦
        (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁,
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂,
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃)) O ∧
      ∀ w ∈ O,
        (w ∉ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet y) ∨
        (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet z₁ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
            hX.flow.unstableSet z₁ ∩ hX.flow.stableSet y) ∨
        (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet z₂ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃ ∈
            hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y) ∨
        (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet z₁ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
            hX.flow.unstableSet z₁ ∩ hX.flow.stableSet z₂ ∧
          hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃ ∈
            hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y) := by
  obtain ⟨O, hO, hwO, hkind⟩ :=
    h.exists_isOpen_forall_morseLevelPoint_mem_corner hf hc hdense ha hr hb ha₁ ha₂ ha₃
  refine ⟨O, hO, hwO, fun w hw w' _ hww' ↦ ?_, hkind⟩
  obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj hww'
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
  refine eq_of_morseLevelPoint_eq_corner hf hc hdense ha₁ ha₂ ha₃ h₁ h₂ h₃ ?_
  rcases hkind w hw with ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨-, hm⟩
  exacts [Or.inl hm, Or.inr (Or.inl hm), Or.inr (Or.inr (Or.inl hm)), Or.inr (Or.inr (Or.inr hm))]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Chart
import TauCeti.Geometry.Manifold.Morse.Gluing.TwiceBroken
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner

/-!
# The trajectory space near a twice-broken trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between them. For critical points `x`
and `y`, let `L(x, y)` be the compactified space of trajectories from `x` to `y`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) and `∂L(x, y)` its boundary, the
trajectories that break (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`).

This file shows that `L(x, y)` is a topological manifold with corners near a trajectory broken
exactly twice between critical points of consecutive indices, and that its boundary is collared when
`ind x ≤ ind y + 3`.

The first step reads `L(x, y)` on three levels near a corner, a trajectory `a ⋆ r ⋆ b` broken
exactly twice, at critical points `z₁` and `z₂`, into unbroken trajectories `a` from `x` to `z₁`,
`r` from `z₁` to `z₂` and `b` from `z₂` to `y`. It holds in every index difference. Fix levels `a₁`,
`a₂`, `a₃`, one strictly inside each of the intervals `(f z₁, f x)`, `(f z₂, f z₁)` and
`(f y, f z₂)`, and read a trajectory `w` by its points `ℓ w a₁`, `ℓ w a₂`, `ℓ w a₃` on them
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
`(a ⋆ r) ⋆ b` (`TauCeti.IsAdaptedPseudoGradient.eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq`).
So near the corner a broken trajectory is `a' ⋆ u'` with `a'` unbroken and `u'` near the
once-broken `r ⋆ b` in `L(z₁, y)`, or `v' ⋆ b'` with `b'` unbroken and `v'` near the once-broken
`a ⋆ r` in `L(x, z₂)` (`IsMorseSmale.exists_isOpen_forall_mem_image_corner`); the once-broken
statement for `u'` and `v'` gives the four kinds. The second statement holds because a broken
trajectory contains the whole orbit of each of its regular points, so a point on a trajectory from
`q₁` to `q₂` determines the broken trajectory on every level between `f q₂` and `f q₁`
(`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_eq_of_morseLevelPoint_eq`).

**The corner chart.** Suppose that `ind x = ind z₁ + 1 = ind z₂ + 2` and `ind z₂ = ind y + n + 1`.
Then an open neighbourhood of the corner in `L(x, y)` is homeomorphic to the corner ball
`[0, δ)² × B(0, δ)` of `ℝ² × ℝⁿ`, the broken trajectories going to the points with a vanishing
coordinate in `ℝ²`
(`IsMorseSmale.exists_homeomorph_cornerBall_morseBrokenTrajectorySpace`). The three points of an
unbroken trajectory form a level triple (`TauCeti.IsAdaptedPseudoGradient.levelTriples`), and the
unbroken trajectories are dense, so the reading maps `L(x, y)` into the closure of the set of level
triples. That closure is a corner near the reading of `a ⋆ r ⋆ b`, by the gluing of trajectories in
two Morse boxes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_cornerChart_closure_levelTriples`). Each level
triple is read from a trajectory, and since `L(x, y)` is compact and the reading is injective near
the corner, these trajectories tend to `a ⋆ r ⋆ b` when their readings do. So the reading is a
homeomorphism near the corner.

**The collar.** The corner ball has a collar along the two faces, so the trajectories broken twice
have local collars in `L(x, y)`
(`IsMorseSmale.exists_isCollar_morseBrokenTrajectorySpaceComp_morseBrokenTrajectorySpaceComp`). In
index difference three every corner is of this kind, and the trajectories broken once have local
collars in every index difference (`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Chart`). By
M. Brown's collaring theorem the whole boundary is collared
(`IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_three`). Corners at which a
trajectory breaks more than twice, or twice with `ind x - ind z₁` or `ind z₁ - ind z₂` larger than
one, are not treated here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_isOpen_injOn_morseLevelPoint_corner`: near a trajectory broken exactly twice, every
  trajectory is of one of the four kinds above, and the reading on three levels is injective.
* `eq_of_morseLevelPoint_eq_corner`: a trajectory of one of the four kinds is determined by its
  points on the three levels.
* `exists_homeomorph_cornerBall_morseBrokenTrajectorySpace`: near a trajectory broken exactly twice,
  the trajectory space is a corner ball, with the broken trajectories on its faces.
* `exists_isCollar_morseBrokenTrajectorySpaceComp_morseBrokenTrajectorySpaceComp`: the twice-broken
  trajectories have local collars.
* `isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_three`: in index difference at most
  three, the boundary of the trajectory space is collared.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) 75 (1962),
  331–341 (locally collared subsets are collared).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1, the
  compactified trajectory spaces are manifolds with corners).
-/

public section

open Filter Set Topology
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

/-! ### Reading a corner on three levels -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Levels on the three pieces of a trajectory from `x` to `y` broken at `z₁` and `z₂` lie strictly
between `f y` and `f x`. -/
private theorem mem_Ioo_of_mem_Ioo_corner {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ Ioo (f z₁) (f x))
    (ha₂ : a₂ ∈ Ioo (f z₂) (f z₁)) (ha₃ : a₃ ∈ Ioo (f y) (f z₂)) :
    a₁ ∈ Ioo (f y) (f x) ∧ a₂ ∈ Ioo (f y) (f x) ∧ a₃ ∈ Ioo (f y) (f x) := by
  have h₁ := ha₁.1.trans ha₁.2
  have h₂ := ha₂.1.trans ha₂.2
  have h₃ := ha₃.1.trans ha₃.2
  exact ⟨⟨(h₃.trans h₂).trans ha₁.1, ha₁.2⟩, ⟨h₃.trans ha₂.1, ha₂.2.trans h₁⟩,
    ⟨ha₃.1, ha₃.2.trans (h₂.trans h₁)⟩⟩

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
  obtain ⟨hs₁, hs₂, hs₃⟩ := mem_Ioo_of_mem_Ioo_corner ha₁ ha₂ ha₃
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
  obtain ⟨O, hO, hwO, hOw⟩ := h.exists_isOpen_forall_mem_image_corner hc hf hdense ha hr hb
    (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x z₁).isOpen_compl ha hO₁ hrb hO₂
    har (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense z₂ y).isOpen_compl hb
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
        (by linarith [ha₃.2, ha₂.1, ha₂.2] : a₃ ≤ f z₁)
      have hm₁ :=
        hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf hd ha' ha₁
      rcases hO₁w u' hu' with ⟨-, hm₂⟩ | ⟨-, hm₂, hm₃⟩
      · exact Or.inr (Or.inl ⟨hw', hl₁ ▸ hm₁, hl₂ ▸ hm₂⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hw', hl₁ ▸ hm₁, hl₂ ▸ hm₂, hl₃ ▸ hm₃⟩))
    · -- On the face of `z₂`: `v' ⋆ b'` with `v'` near `a ⋆ r` and `b'` unbroken.
      have hl₁ := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc hd hd hf (v', b')
        (by linarith [ha₂.1, ha₂.2, ha₁.1] : f z₂ ≤ a₁)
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
      hw' ⟨by linarith [ha₁.1, ha₂.1, ha₂.2, ha₃.1, ha₃.2], ha₁.2⟩⟩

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
  exact eq_of_morseLevelPoint_eq_corner hf hc hdense ha₁ ha₂ ha₃ h₁ h₂ h₃
    ((hkind w hw).imp And.right (.imp And.right (.imp And.right And.right)))

/-! ### The corner chart -/

include hf hdense in
/-- If the point of a trajectory of `L(x, y)` on the level `s` lies on a trajectory from `q₁` to
`q₂`, then so do its points on the levels `t` between `f q₂` and `f q₁`, on the same orbit. -/
private theorem exists_flow_morseLevelPoint_eq (w : hX.morseBrokenTrajectorySpace c x y)
    {q₁ q₂ : criticalPoints 𝓘(ℝ, E) f} {s t : ℝ} (hs : s ∈ Icc (f y) (f x))
    (hm : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w s ∈
      hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂) (ht : t ∈ Ioo (f q₂) (f q₁)) :
    ∃ τ, hX.flow τ (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w s) =
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w t := by
  have hne : (q₁ : M) ≠ q₂ := fun h ↦ (ht.1.trans ht.2).ne' (congrArg f h)
  obtain ⟨τ, rfl⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hm ht.1 ht.2).exists
  exact ⟨τ, (hX.morseLevelPoint_apply_flow hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))
    (mem_morseBrokenTrajectorySpace.1 w.property).2 hs
    (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hne hm) τ).symm⟩

include hf hdense in
/-- The points of an unbroken trajectory on three levels form a level triple. -/
private theorem morseLevelPoint_mem_levelTriples {w : hX.morseBrokenTrajectorySpace c x y}
    (hw : w ∉ hX.morseBrokenTrajectorySpaceBoundary c x y) {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ∈ Ioo (f y) (f x)) (ha₂ : a₂ ∈ Ioo (f y) (f x)) (ha₃ : a₃ ∈ Ioo (f y) (f x)) :
    (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁,
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂,
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃) ∈
      hX.levelTriples x y a₁ a₂ a₃ := by
  have hwr := (mem_morseBrokenTrajectorySpace.1 w.property).2
  have hm := hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf (hdense x y)
    hw ha₁
  have hs := Ioo_subset_Icc_self ha₁
  exact mem_levelTriples.2 ⟨hm, exists_flow_morseLevelPoint_eq hf hdense w hs hm ha₂,
    exists_flow_morseLevelPoint_eq hf hdense w hs hm ha₃, hX.apply_morseLevelPoint hwr hs,
    hX.apply_morseLevelPoint hwr (Ioo_subset_Icc_self ha₂),
    hX.apply_morseLevelPoint hwr (Ioo_subset_Icc_self ha₃)⟩

include hf hc hdense in
/-- The reading of `L(x, y)` on three levels is continuous, with values in the closure of the set of
level triples. -/
private theorem continuous_morseLevelPoint_and_mem_closure_levelTriples (h : hX.IsMorseSmale)
    [Countable ι] (hxy : (x : M) ≠ y) {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ∈ Ioo (f y) (f x))
    (ha₂ : a₂ ∈ Ioo (f y) (f x)) (ha₃ : a₃ ∈ Ioo (f y) (f x)) :
    let Θ : hX.morseBrokenTrajectorySpace c x y → M × M × M := fun w ↦
      (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃)
    Continuous Θ ∧ ∀ w, Θ w ∈ closure (hX.levelTriples x y a₁ a₂ a₃) := by
  intro Θ
  have hΘ : Continuous Θ :=
    (continuous_morseLevelPoint_morseBrokenTrajectorySpace hf hdense _).prodMk
      ((continuous_morseLevelPoint_morseBrokenTrajectorySpace hf hdense _).prodMk
        (continuous_morseLevelPoint_morseBrokenTrajectorySpace hf hdense _))
  exact ⟨hΘ, fun w ↦ map_mem_closure hΘ
    ((dense_notMem_morseBrokenTrajectorySpaceBoundary hf hc h hxy) w)
    fun w' hw' ↦ morseLevelPoint_mem_levelTriples hf hdense hw' ha₁ ha₂ ha₃⟩

include hf hdense in
/-- Every level triple of trajectories from `x` to `y` is read from an unbroken trajectory. -/
private theorem exists_morseLevelPoint_eq_of_mem_levelTriples (hxy : (x : M) ≠ y) {a₁ a₂ a₃ : ℝ}
    {m : M × M × M} (hm : m ∈ hX.levelTriples x y a₁ a₂ a₃) :
    ∃ w : hX.morseBrokenTrajectorySpace c x y,
      (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₃) = m := by
  obtain ⟨hm₁, ⟨t, ht⟩, ⟨t', ht'⟩, rfl, rfl, rfl⟩ := mem_levelTriples.1 hm
  obtain ⟨w, -, hw⟩ := hX.exists_notMem_morseBrokenTrajectorySpaceBoundary hf (hdense x y)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) hxy hm₁
  have h₀ := hw 0
  rw [Flow.map_zero_apply] at h₀
  exact ⟨w, Prod.ext h₀ (Prod.ext (by simpa only [ht] using hw t)
    (by simpa only [ht'] using hw t'))⟩

include hf hdense in
/-- The points of `a ⋆ (r ⋆ b)` on the levels of three points of the orbits of `a`, `r` and `b` are
these points. -/
private theorem morseLevelPoint_corner_eq {a : hX.morseBrokenTrajectorySpace c x z₁}
    {r : hX.morseBrokenTrajectorySpace c z₁ z₂} {b : hX.morseBrokenTrajectorySpace c z₂ y}
    {m₁ m₂ m₃ y₁ y₂ y₃ : M} (hm₁ : m₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z₁)
    (ha : ∀ i, f ((a : _ → M) i) = (c ⁻¹' Ioo (f z₁) (f x)).domRestrict c i ∧
      ∃ t, hX.flow t m₁ = (a : _ → M) i)
    (hm₂ : m₂ ∈ hX.flow.unstableSet z₁ ∩ hX.flow.stableSet z₂)
    (hr : ∀ i, f ((r : _ → M) i) = (c ⁻¹' Ioo (f z₂) (f z₁)).domRestrict c i ∧
      ∃ t, hX.flow t m₂ = (r : _ → M) i)
    (hm₃ : m₃ ∈ hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y)
    (hb : ∀ i, f ((b : _ → M) i) = (c ⁻¹' Ioo (f y) (f z₂)).domRestrict c i ∧
      ∃ t, hX.flow t m₃ = (b : _ → M) i)
    (hy₁ : ∃ t, hX.flow t m₁ = y₁) (hy₂ : ∃ t, hX.flow t m₂ = y₂) (hy₃ : ∃ t, hX.flow t m₃ = y₃)
    (hf₁ : f z₁ ≤ f y₁) (hf₂ : f y₂ ∈ Icc (f z₂) (f z₁)) (hf₃ : f y₃ ≤ f z₂) :
    (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)
        (hX.morseBrokenTrajectorySpaceComp hc x z₁ y
          (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))) (f y₁),
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)
        (hX.morseBrokenTrajectorySpaceComp hc x z₁ y
          (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))) (f y₂),
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)
        (hX.morseBrokenTrajectorySpaceComp hc x z₁ y
          (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))) (f y₃)) = (y₁, y₂, y₃) := by
  have hd (p q : criticalPoints 𝓘(ℝ, E) f) := hdense p q
  -- A point of the orbit of an unbroken component is its point on its own level.
  have key {p q : criticalPoints 𝓘(ℝ, E) f} {u : hX.morseBrokenTrajectorySpace c p q} {m v : M}
      (hm : m ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
      (hu : ∀ i, f ((u : _ → M) i) = (c ⁻¹' Ioo (f q) (f p)).domRestrict c i ∧
        ∃ t, hX.flow t m = (u : _ → M) i) (hv : ∃ t, hX.flow t m = v) :
      hX.morseLevelPoint p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) u (f v) = v :=
    hX.morseLevelPoint_eq_of_orbit hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p q))
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property)
      (mem_morseBrokenTrajectorySpace.1 u.property).1 hm hu (Or.inr (Or.inr hv))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc (hd x y) (hd x z₁) hf _
      hf₁).trans (key hm₁ ha hy₁)
  · exact ((hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hd x y) (hd z₁ y) hf _
      hf₂.2).trans (hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc (hd z₁ y)
        (hd z₁ z₂) hf _ hf₂.1)).trans (key hm₂ hr hy₂)
  · exact ((hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hd x y) (hd z₁ y) hf _
      (hf₃.trans (hf₂.1.trans hf₂.2))).trans
        (hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hd z₁ y) (hd z₂ y) hf _
          hf₃)).trans (key hm₃ hb hy₃)

include hf hdense in
/-- Near a corner, a trajectory breaks exactly when its point on the middle level lies on `W^u(z₁)`
or on `W^s(z₂)`. -/
private theorem mem_boundary_iff_corner {w : hX.morseBrokenTrajectorySpace c x y} {a₁ a₂ : ℝ}
    (hxz₁ : (x : M) ≠ z₁) (hz₂y : (z₂ : M) ≠ y) (ha₁ : a₁ ∈ Ioo (f y) (f x))
    (ha₂ : a₂ ∈ Ioo (f y) (f x)) (hz₂ : f z₂ < a₂)
    (hkind : w ∉ hX.morseBrokenTrajectorySpaceBoundary c x y ∨
      (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
          hX.flow.unstableSet z₁) ∨
      (w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ∧
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₁ ∈
          hX.flow.unstableSet x ∩ hX.flow.stableSet z₂)) :
    w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y ↔
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
          hX.flow.unstableSet z₁ ∨
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a₂ ∈
          hX.flow.stableSet z₂ := by
  rcases hkind with hwb | ⟨hwb, hm⟩ | ⟨hwb, hm⟩
  · -- The middle point of an unbroken trajectory is on no trajectory from `z₁` or to `z₂`.
    have hm := hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf (hdense x y)
      hwb ha₂
    refine iff_of_false hwb (not_or.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    · exact (Flow.disjoint_unstableSet hxz₁).ne_of_mem hm.1 h rfl
    · exact (Flow.disjoint_stableSet hz₂y).ne_of_mem h hm.2 rfl
  · exact iff_of_true hwb (Or.inl hm)
  · -- The middle point of a trajectory broken at `z₂` is on the orbit of the first one.
    obtain ⟨τ, hτ⟩ := exists_flow_morseLevelPoint_eq hf hdense w (Ioo_subset_Icc_self ha₁) hm
      ⟨hz₂, ha₂.2⟩
    rw [← hτ]
    exact iff_of_true hwb (Or.inr ((Flow.apply_mem_stableSet_iff _ _).2 hm.2))

include hf hc hdense in
/-- **Convergence to a corner is seen on three levels.** If the points of trajectories on the levels
of points `y₁`, `y₂`, `y₃` of trajectories from `x` to `z₁`, from `z₁` to `z₂` and from `z₂` to `y`
tend to `y₁`, `y₂` and `y₃`, then these trajectories tend to the trajectory `w₀` with the points
`y₁`, `y₂`, `y₃`. -/
private theorem tendsto_of_tendsto_morseLevelPoint_corner (h : hX.IsMorseSmale) [Countable ι]
    {w₀ : hX.morseBrokenTrajectorySpace c x y} {y₁ y₂ y₃ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z₁)
    (hy₂ : y₂ ∈ hX.flow.unstableSet z₁ ∩ hX.flow.stableSet z₂)
    (hy₃ : y₃ ∈ hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y) {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ∈ Ioo (f z₁) (f x)) (ha₂ : a₂ ∈ Ioo (f z₂) (f z₁)) (ha₃ : a₃ ∈ Ioo (f y) (f z₂))
    (hw₀ : (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a₁,
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a₂,
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a₃) = (y₁, y₂, y₃))
    {α : Type*} {l : Filter α} {Λ : α → hX.morseBrokenTrajectorySpace c x y}
    (hΛ : Tendsto (fun s ↦
      (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (Λ s) a₁,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (Λ s) a₂,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (Λ s) a₃)) l
      (𝓝 (y₁, y₂, y₃))) :
    Tendsto Λ l (𝓝 w₀) := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x y
  obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj hw₀
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
  -- A cluster point has the points `y₁`, `y₂`, `y₃` on the three levels, so it is the corner.
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (univ_mem' fun _ ↦ mem_univ _)
    fun w _ hw ↦ ?_
  have hcont {a : ℝ} := (continuous_morseLevelPoint_morseBrokenTrajectorySpace (hX := hX)
    (p := x) (r := y) hf hdense a).continuousAt (x := w)
  have key {a : ℝ} {m : M} (hm : Tendsto (fun s ↦
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (Λ s) a) l (𝓝 m)) :
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a = m :=
    eq_of_nhds_neBot ((hw.continuousAt_comp hcont).clusterPt.mono hm)
  have hΛ₁ := key ((continuous_fst.tendsto _).comp hΛ)
  have hΛ₂ := key (((continuous_fst.comp continuous_snd).tendsto _).comp hΛ)
  have hΛ₃ := key (((continuous_snd.comp continuous_snd).tendsto _).comp hΛ)
  exact (eq_of_morseLevelPoint_eq_corner hf hc hdense ha₁ ha₂ ha₃ (h₁.trans hΛ₁.symm)
    (h₂.trans hΛ₂.symm) (h₃.trans hΛ₃.symm)
    (Or.inr (Or.inr (Or.inr ⟨by rwa [h₁], by rwa [h₂], by rwa [h₃]⟩)))).symm

include hf hc hdense in
/-- **Level triples tending to a corner are read from trajectories tending to it.** If the triples
`μ s` of points of one trajectory from `x` to `y` tend to the triple of points `(y₁, y₂, y₃)` of the
corner `w₀`, then they are the triples of points of trajectories `Λ s` tending to `w₀`. -/
private theorem exists_tendsto_morseLevelPoint_eq_corner (h : hX.IsMorseSmale) [Countable ι]
    (hxy : (x : M) ≠ y) {w₀ : hX.morseBrokenTrajectorySpace c x y} {y₁ y₂ y₃ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z₁)
    (hy₂ : y₂ ∈ hX.flow.unstableSet z₁ ∩ hX.flow.stableSet z₂)
    (hy₃ : y₃ ∈ hX.flow.unstableSet z₂ ∩ hX.flow.stableSet y) {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ∈ Ioo (f z₁) (f x)) (ha₂ : a₂ ∈ Ioo (f z₂) (f z₁)) (ha₃ : a₃ ∈ Ioo (f y) (f z₂))
    (hw₀ : (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a₁,
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a₂,
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a₃) = (y₁, y₂, y₃))
    {α : Type*} {l : Filter α} {μ : α → M × M × M} (hμ : Tendsto μ l (𝓝 (y₁, y₂, y₃)))
    (hμl : ∀ᶠ s in l, μ s ∈ hX.levelTriples x y a₁ a₂ a₃) :
    ∃ Λ : α → hX.morseBrokenTrajectorySpace c x y, Tendsto Λ l (𝓝 w₀) ∧ ∀ᶠ s in l,
      (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (Λ s) a₁,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (Λ s) a₂,
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (Λ s) a₃) = μ s := by
  have : Nonempty (hX.morseBrokenTrajectorySpace c x y) := ⟨w₀⟩
  obtain ⟨Λ, hΛ⟩ := Filter.skolem.1 (hμl.mono fun s hs ↦
    exists_morseLevelPoint_eq_of_mem_levelTriples hf hdense hxy hs)
  exact ⟨Λ, h.tendsto_of_tendsto_morseLevelPoint_corner hf hc hdense hy₁ hy₂ hy₃ ha₁ ha₂ ha₃ hw₀
    (hμ.congr' (hΛ.mono fun _ ↦ Eq.symm)), hΛ⟩

include hf hc hdense in
/-- **The trajectory space is a manifold with corners along its twice-broken trajectories.** Let `X`
satisfy the Morse–Smale condition, and record the broken trajectories on countably many levels that
avoid the critical values and are dense between them. Let `a ⋆ (r ⋆ b)` be a trajectory of `L(x, y)`
broken exactly at `z₁` and `z₂`, into unbroken trajectories, where `ind x = ind z₁ + 1`,
`ind z₁ = ind z₂ + 1` and `ind z₂ = ind y + n + 1`. Then an open neighbourhood of `a ⋆ (r ⋆ b)` in
`L(x, y)` is homeomorphic to the corner ball `[0, δ)² × B(0, δ)` of `ℝ² × ℝⁿ`, by a homeomorphism
carrying the broken trajectories of the neighbourhood onto the points with a vanishing coordinate in
`ℝ²`. In the construction the two coordinates are the gluing parameters at `z₁` and `z₂`, and the
ball parametrizes the nearby trajectories from `z₂` to `y`. -/
theorem exists_homeomorph_cornerBall_morseBrokenTrajectorySpace (h : hX.IsMorseSmale) [Countable ι]
    {n : ℕ} (hxz₁ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z₁ + 1)
    (hz₁z₂ : manifoldMorseIndex 𝓘(ℝ, E) f z₁ = manifoldMorseIndex 𝓘(ℝ, E) f z₂ + 1)
    (hz₂y : manifoldMorseIndex 𝓘(ℝ, E) f z₂ = manifoldMorseIndex 𝓘(ℝ, E) f y + n + 1)
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y) :
    ∃ (O : Set (hX.morseBrokenTrajectorySpace c x y)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall (Fin 2) (EuclideanSpace ℝ (Fin n)) δ),
      IsOpen O ∧ hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∈ O ∧ 0 < δ ∧
      ∀ w : O, (w : hX.morseBrokenTrajectorySpace c x y) ∈
        hX.morseBrokenTrajectorySpaceBoundary c x y ↔
          ∃ i, (χ w : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin n)).1 i = 0 := by
  set w₀ := hX.morseBrokenTrajectorySpaceComp hc x z₁ y
    (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))
  -- In index difference one, the trajectories `a` and `r` are unbroken.
  have ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁ := by
    simp [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf hxz₁.le]
  have hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂ := by
    simp [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf hz₁z₂.le]
  have hxz₁' := (mem_morseBrokenTrajectorySpace.1 a.property).1
  have hz₁z₂' := (mem_morseBrokenTrajectorySpace.1 r.property).1
  have hz₂y' := (mem_morseBrokenTrajectorySpace.1 b.property).1
  -- The corner chart in level points, near points `y₁`, `y₂`, `y₃` of the three components.
  obtain ⟨m₁, hm₁, hma⟩ := hX.mem_morseTrajectoryRecords.1
    (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  obtain ⟨m₂, hm₂, hmr⟩ := hX.mem_morseTrajectoryRecords.1
    (notMem_morseBrokenTrajectorySpaceBoundary.1 hr)
  obtain ⟨m₃, hm₃, hmb⟩ := hX.mem_morseTrajectoryRecords.1
    (notMem_morseBrokenTrajectorySpaceBoundary.1 hb)
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, V, hV, hyV, Ξ, hΞc, hΞi, hΞ₀, hΞV, μ, hμ, hΞμ⟩ :=
    h.exists_cornerChart_closure_levelTriples hf hxz₁ hz₁z₂ hz₂y hm₁ hm₂ hm₃
  have horb {p q : criticalPoints 𝓘(ℝ, E) f} {m v : M} (hv : ∃ t, hX.flow t m = v)
      (hm : m ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
      v ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q :=
    hv.elim fun t ht ↦ ht ▸ hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t hm
  have hf₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz₁' (horb hy₁ hm₁)
  have hf₂ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hz₁z₂' (horb hy₂ hm₂)
  have hf₃ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hz₂y' (horb hy₃ hm₃)
  obtain ⟨hs₁, hs₂, hs₃⟩ := mem_Ioo_of_mem_Ioo_corner hf₁ hf₂ hf₃
  have hxy : (x : M) ≠ y := fun h' ↦ (hs₁.1.trans hs₁.2).ne' (congrArg f h')
  -- The reading of a trajectory by its points on the three levels.
  set Θ : hX.morseBrokenTrajectorySpace c x y → M × M × M := fun w ↦
    (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f y₁),
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f y₂),
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f y₃))
  obtain ⟨hΘ, hΘG⟩ : Continuous Θ ∧ ∀ w, Θ w ∈ closure (hX.levelTriples x y _ _ _) :=
    continuous_morseLevelPoint_and_mem_closure_levelTriples hf hc hdense h hxy hs₁ hs₂ hs₃
  have hΘ₀ : Θ w₀ = (y₁, y₂, y₃) := morseLevelPoint_corner_eq hf hc hdense hm₁ hma hm₂ hmr hm₃ hmb
    hy₁ hy₂ hy₃ hf₁.1.le (Ioo_subset_Icc_self hf₂) hf₃.2.le
  obtain ⟨O₀, hO₀, hw₀O₀, hO₀i, hkind⟩ :=
    h.exists_isOpen_injOn_morseLevelPoint_corner hf hc hdense ha hr hb hf₁ hf₂ hf₃
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x y
  -- The trajectory space is compact, so `O₀` contains a compact neighbourhood `N` of the corner.
  obtain ⟨N, hNw, hNO, hNc⟩ := local_compact_nhds ((hO₀.inter (hV.preimage hΘ)).mem_nhds
    ⟨hw₀O₀, by rwa [mem_preimage, hΘ₀]⟩)
  have hmaps : MapsTo Θ N (closure (hX.levelTriples x y (f y₁) (f y₂) (f y₃)) ∩ V) :=
    fun w hw ↦ ⟨hΘG w, (hNO hw).2⟩
  -- The level triples `μ s` are read from trajectories tending to the corner.
  obtain ⟨Λ, hΛlim, hΛ⟩ := h.exists_tendsto_morseLevelPoint_eq_corner hf hc hdense hxy
    (horb hy₁ hm₁) (horb hy₂ hm₂) (horb hy₃ hm₃) hf₁ hf₂ hf₃ hΘ₀ hμ (hΞμ.mono fun s hs ↦ hs.1)
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hNw hNc
    (hΞc.comp hΘ.continuousOn hmaps) (hΞi.comp (hO₀i.mono fun w hw ↦ (hNO hw).1) hmaps)
    (fun w hw ↦ (hΞV _ (hmaps hw)).1) (by rw [Function.comp_apply, hΘ₀, hΞ₀]) hΛlim
    ((hΛ.and hΞμ).mono fun s hs ↦ (congrArg Ξ hs.1).trans hs.2.2)
  refine ⟨O, δ, χ, hO, hwO, hδ, fun w ↦ ?_⟩
  rw [hχ w, Fin.exists_fin_two]
  have hwN := hON w.property
  obtain ⟨-, h₁, h₂⟩ := hΞV _ (hmaps hwN)
  rw [Function.comp_apply, h₁, h₂]
  refine mem_boundary_iff_corner hf hdense hxz₁' hz₂y' hs₁ hs₂ hf₂.1 ?_
  -- Each kind of trajectory near the corner is unbroken, or broken at `z₁` or at `z₂`.
  rcases hkind w (hNO hwN).1 with ⟨hwb, -⟩ | ⟨hwb, -, hm₂, -⟩ | ⟨hwb, hm₁, -⟩ |
      ⟨hwb, -, ⟨hm₂, -⟩, -⟩
  exacts [Or.inl hwb, Or.inr (Or.inl ⟨hwb, hm₂⟩), Or.inr (Or.inr ⟨hwb, hm₁⟩),
    Or.inr (Or.inl ⟨hwb, hm₂⟩)]

/-! ### The collar of the boundary -/

include hf hc hdense in
/-- **Local collars of the trajectory space at its twice-broken trajectories.** Every trajectory
`a ⋆ (r ⋆ b)` of `∂L(x, y)` broken exactly at `z₁` and `z₂`, where `ind x = ind z₁ + 1` and
`ind z₁ = ind z₂ + 1`, has an open neighbourhood `U` in `∂L(x, y)` with a collar
`U × [0, 1) → L(x, y)`, in the sense of `TauCeti.IsCollar`, whose points of positive depth are
unbroken trajectories: the diagonal collar of the corner ball. -/
theorem exists_isCollar_morseBrokenTrajectorySpaceComp_morseBrokenTrajectorySpaceComp
    (h : hX.IsMorseSmale) [Countable ι]
    (hxz₁ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z₁ + 1)
    (hz₁z₂ : manifoldMorseIndex 𝓘(ℝ, E) f z₁ = manifoldMorseIndex 𝓘(ℝ, E) f z₂ + 1)
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y)
    {w : hX.morseBrokenTrajectorySpaceBoundary c x y}
    (hw : hX.morseBrokenTrajectorySpaceComp hc x z₁ y
      (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) = w) :
    ∃ U : Set (hX.morseBrokenTrajectorySpaceBoundary c x y), IsOpen U ∧ w ∈ U ∧
      ∃ col : U × Ico (0 : ℝ) 1 → hX.morseBrokenTrajectorySpace c x y,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseBrokenTrajectorySpaceBoundary c x y)) col ∧
          ∀ q, col q ∈ range (Subtype.val : hX.morseBrokenTrajectorySpaceBoundary c x y →
            hX.morseBrokenTrajectorySpace c x y) → (q.2 : ℝ) = 0 := by
  have hz₂y := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b.property
  obtain ⟨O, δ, χ, hO, hwO, -, hχ⟩ := h.exists_homeomorph_cornerBall_morseBrokenTrajectorySpace hf
    hc hdense (n := manifoldMorseIndex 𝓘(ℝ, E) f z₂ - manifoldMorseIndex 𝓘(ℝ, E) f y - 1) hxz₁
    hz₁z₂ (by omega) hb
  obtain ⟨col, hcol, hpos⟩ := hO.exists_isCollar_of_homeomorph_cornerBall χ hχ
  have hwO' : w.val ∈ O := hw ▸ hwO
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO', col, hcol, hpos⟩

include hf hc hdense in
/-- **In index difference at most three, the boundary of a trajectory space is collared.** Let `X`
satisfy the Morse–Smale condition, and record the broken trajectories on countably many levels that
avoid the critical values and are dense between them. If `ind x ≤ ind y + 3`, then `∂L(x, y)` is
collared in `L(x, y)`. In index difference three the boundary is a one-dimensional manifold with
the twice-broken trajectories as corners, which have local collars by the corner chart. -/
theorem isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_three (h : hX.IsMorseSmale)
    [Countable ι]
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 3) :
    IsCollared (Subtype.val : hX.morseBrokenTrajectorySpaceBoundary c x y →
      hX.morseBrokenTrajectorySpace c x y) := by
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 3) with h₁ | h₂ | h₃
  · exact h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf h₁
  · exact h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x y) h₂
  refine h.isCollared_morseBrokenTrajectorySpaceBoundary_of_forall_notMem_faceInterior hf hc hdense
    fun w hw ↦ ?_
  obtain ⟨z₁, z₂, a, r, b, hxz₁, hz₁z₂, -, -, -, hb, hab⟩ :=
    h.exists_morseBrokenTrajectorySpaceComp_eq_of_eq_add_three hf hc h₃ hw
  exact h.exists_isCollar_morseBrokenTrajectorySpaceComp_morseBrokenTrajectorySpaceComp hf hc
    hdense hxz₁ hz₁z₂ hb hab

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

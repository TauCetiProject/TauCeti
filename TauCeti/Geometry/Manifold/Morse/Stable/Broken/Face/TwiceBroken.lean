/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Chart
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Breaks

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
  `w ↦ (ℓ w a₁, ℓ w a₂, ℓ w a₃)` is injective there.

The first statement is the once-broken one (`IsMorseSmale.exists_isOpen_forall_morseLevelPoint_mem`)
applied twice. The corner lies on the faces of `z₁` and `z₂` only, as `a ⋆ (r ⋆ b)` and as
`(a ⋆ r) ⋆ b` (`TauCeti.IsAdaptedPseudoGradient.eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq`).
So near the corner a broken trajectory is `a' ⋆ u'` with `a'` unbroken and `u'` near the
once-broken `r ⋆ b` in `L(z₁, y)`, or `v' ⋆ b'` with `b'` unbroken and `v'` near the once-broken
`a ⋆ r` in `L(x, z₂)` (`IsMorseSmale.exists_isOpen_forall_mem_image_corner`); the once-broken
statement for `u'` and `v'` gives the four kinds. The second statement is the case of two breaks
of the injective reading near a trajectory broken any number of times
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isOpen_injOn_morseLevelPoint`): the corner
breaks only at `z₁` and `z₂`, so the three levels meet each of its three gaps.

This reading is the input of a chart of `L(x, y)` at the corner: in Morse boxes at `z₁` and `z₂`
the three points give the two gluing parameters and the transverse coordinates of the two-box
corner model
`IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_isOpen_injOn_morseLevelPoint_corner`: near a trajectory broken exactly twice, every
  trajectory is of one of the four kinds above, and the reading on three levels is injective.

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
  -- The corner breaks only at `z₁` and `z₂`, so each of its gaps contains one of the levels.
  have hbreak (q : criticalPoints 𝓘(ℝ, E) f)
      (hq : hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∈
          range (hX.morseBrokenTrajectorySpaceComp hc x q y)) : f q = f z₁ ∨ f q = f z₂ := by
    obtain ⟨p, hp⟩ := hq
    rcases hX.eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha hr hb hp with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  obtain ⟨O', hO', hwO', -, hinj⟩ := h.exists_isOpen_injOn_morseLevelPoint hc hdense hf
    (hX.morseBrokenTrajectorySpaceComp hc x z₁ y
      (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))) (A := {a₁, a₂, a₃})
    fun q q' hq hq' hlt _ ↦ by
      have hfq' : f q' = f y ∨ f q' = f z₁ ∨ f q' = f z₂ :=
        hq'.elim (fun h ↦ .inl (h ▸ rfl)) fun h ↦ .inr (hbreak q' h)
      have hfq : f q = f x ∨ f q = f z₁ ∨ f q = f z₂ :=
        hq.elim (fun h ↦ .inl (h ▸ rfl)) fun h ↦ .inr (hbreak q h)
      rcases hfq with h₁ | h₁ | h₁
      · refine ⟨a₁, .inl rfl, ?_, by linarith [ha₁.2]⟩
        rcases hfq' with h₂ | h₂ | h₂ <;> linarith [ha₁.1, ha₂.1, ha₂.2, ha₃.1, ha₃.2]
      · refine ⟨a₂, .inr (.inl rfl), ?_, by linarith [ha₂.2]⟩
        rcases hfq' with h₂ | h₂ | h₂ <;> linarith [ha₂.1, ha₃.1, ha₃.2]
      · refine ⟨a₃, .inr (.inr rfl), ?_, by linarith [ha₃.2]⟩
        rcases hfq' with h₂ | h₂ | h₂ <;> linarith [ha₁.1, ha₂.1, ha₂.2, ha₃.1]
  refine ⟨O ∩ O', hO.inter hO', ⟨hwO, hwO'⟩, fun w hw w' hw' hww' ↦ hinj hw.2 hw'.2 ?_,
    fun w hw ↦ hkind w hw.1⟩
  obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj hww'
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
  funext ⟨s, hs⟩
  rcases hs with rfl | rfl | rfl
  exacts [h₁, h₂, h₃]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

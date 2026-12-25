/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Summand
public import TauCeti.LowDimTopology.Heegaard.Reverse.Differential
public import TauCeti.LowDimTopology.Heegaard.Reverse.Summand

/-!
# Handle slides over a curve oriented oppositely along the region of the slide

The handle slide `TauCeti.HeegaardRegionSystem.handleSlide` slides the `α`-curve `α₁` through `a`
over the `α`-curve `α₂` along an arc `δ` through the region `R` to the left of the `α₁`-arc
starting at `a`, when `α₂` runs along `R` the same way as `α₁`: the `α₂`-arc reached by `δ` has
`R` on its *right*. This file performs the slide when `α₂` runs along `R` the other way, so that
the `α₂`-arc reached by `δ` has `R` on its *left*
(`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`).

**Construction.** The orientations of the attaching curves are auxiliary choices, and reversing
the orientation of `α₂` alone (`TauCeti.HeegaardRegionSystem.reverseAlpha`) turns the opposite
situation into the one of `handleSlide`. So the move is the handle slide of the diagram
`H.reverseAlpha {α₂}`, with the orientation of `α₂` reversed back afterwards. Its data are a
handle slide arc of that diagram, `(H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c`, where `c`
is the start of the reversed `α₂`-arc reached by `δ`. Read in the original diagram
(`TauCeti.HeegaardRegionSystem.isHandleSlideArc_reverseAlpha_iff`), these data say:

* `δ` joins the `α₁`-arc starting at `a` to the `α₂`-arc ending at `c`, from `c₀ = alphaNext⁻¹ c`
  to `c`, and both arcs have `R` on their left;
* the piece of `R` beyond `δ`, in the direction of `α₁`, is bounded by the `β`-arc from
  `alphaNext a` to `c₀`, which crosses `α₁` positively and `α₂` negatively, that is, positively
  once the `β`-curves are reversed. A crossing on a reversed `α`-curve is positive exactly when it
  is positive in the diagram with the `β`-curves reversed
  (`TauCeti.HeegaardRegionSystem.isPositiveCrossing_reverseAlpha_of_mem`).

**The new diagram.** As for `handleSlide`, every intersection point `q` of `α₂` has a copy
`Sum.inr q` on the new curve `α₁'`, and the regions are relabelled by `Region ⊕ {q // α q = α₂}`.
The curve `α₂` keeps its orientation, and `α₁'` runs from `a` along the band to the copy of `c`,
along the copies of `α₂` in the direction of `α₂`, and from the copy of `c₀` back along the band
to `alphaNext a` (`TauCeti.HeegaardRegionSystem.oppositeHandleSlide_alphaNext_inl_self` and its
companions).

**Domains.** Reversing an `α`-curve changes neither the domains between generators, nor the
periodic domains, nor the Maslov indices, nor niceness, so the transport of domains of the handle
slide of the reversed diagram, `(H.reverseAlpha {H.alpha c}).handleSlideDomain a c`, has all the
properties of the transport of `handleSlide`. It keeps the multiplicities on the old regions,
gives the multiplicity of `R` to the bigon `Sum.inr c` cut off from it
(`TauCeti.HeegaardRegionSystem.handleSlideDomain_reverseAlpha_inr_self`), and gives
`E(R'_q) - ∂E(a)` to the strip `Sum.inr q` along the `α₂`-arc ending at `q ≠ c`, where `R'_q` is
the old region to the *left* of that arc
(`TauCeti.HeegaardRegionSystem.handleSlideDomain_reverseAlpha_inr_of_ne`). So:

* the generators of the new diagram are those of the handle slide of the reversed diagram
  (`TauCeti.HeegaardRegionSystem.oppositeHandleSlideGeneratorEquiv`), joined by the same domains
  with the same Maslov indices, so that the domains counted by the hat differential and its
  coefficients are the same
  (`TauCeti.HeegaardRegionSystem.hatDomains_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv`);
* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_oppositeHandleSlide_iff`);
* the periodic domains of the two diagrams correspond
  (`TauCeti.HeegaardRegionSystem.oppositeHandleSlidePeriodicDomainsEquiv`);
* transported domains between old generators keep their Maslov indices
  (`TauCeti.HeegaardRegionSystem.maslovIndex_oppositeHandleSlide_handleSlideDomain`), for Euler
  characteristic one on the bigon and the strips;
* weak admissibility, and weak and strong admissibility at an old generator, pass to the new
  diagram, and the relative grading of old generators is unchanged
  (`TauCeti.HeegaardRegionSystem.relativeGrading_oppositeHandleSlide`);
* a nice handle slide whose band opens into a region containing a basepoint takes a nice diagram
  to a nice diagram (`TauCeti.HeegaardRegionSystem.IsNice.oppositeHandleSlide`): this is the
  opposite-orientation case of Ozsváth–Stipsicz–Szabó, Theorem 3.8, the same-orientation case
  being `TauCeti.HeegaardRegionSystem.IsNice.handleSlide`.

**`ε`-classes.** Reversing an `α`-curve identifies the groups in which the classes `ε(x, y)` live
and carries `ε(x, y)` to `ε(x, y)` (`TauCeti.HeegaardRegionSystem.reverseAlphaCurveHomologyEquiv`).
Composing these identifications with the transport along the handle slide of the reversed diagram
(`TauCeti.HeegaardRegionSystem.handleSlideCurveHomology`) gives an injective homomorphism of curve
homology groups (`TauCeti.HeegaardRegionSystem.oppositeHandleSlideCurveHomology`) carrying
`ε(x, y)` to the class of the same old generators in the new diagram
(`TauCeti.HeegaardRegionSystem.epsilon_oppositeHandleSlideGenerator`). So the slide preserves and
reflects lying in the same `ε`-class
(`TauCeti.HeegaardRegionSystem.epsilonClass_oppositeHandleSlideGenerator_eq_iff`), and embeds the
`ε`-classes of the old diagram into those of the new one, compatibly with their differences
(`TauCeti.HeegaardRegionSystem.oppositeHandleSlideEpsilonClassEmbedding`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.oppositeHandleSlide`: the handle slide over a curve oriented
  oppositely along the region of the slide.
* `TauCeti.HeegaardRegionSystem.oppositeHandleSlideGeneratorEquiv`: the generators of the new
  diagram are those of the handle slide of the reversed diagram.
* `TauCeti.HeegaardRegionSystem.oppositeHandleSlideGenerator`: an old generator in the new
  diagram.
* `TauCeti.HeegaardRegionSystem.oppositeHandleSlidePeriodicDomainsEquiv`: the periodic domains of
  the two diagrams are identified by transport.
* `TauCeti.HeegaardRegionSystem.oppositeHandleSlideCurveHomology`: the homomorphism of curve
  homology groups.
* `TauCeti.HeegaardRegionSystem.oppositeHandleSlideEpsilonClassEmbedding`: the embedding of
  `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.isPositiveCrossing_reverseAlpha_of_mem`,
  `TauCeti.HeegaardRegionSystem.isPositiveCrossing_reverseAlpha_of_notMem`: the sign of a crossing
  after reversing some `α`-curves.
* `TauCeti.HeegaardRegionSystem.isHandleSlideArc_reverseAlpha_iff`: the data of the slide, read in
  the original diagram.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_oppositeHandleSlide_iff`: domains between old
  generators.
* `TauCeti.HeegaardRegionSystem.mem_periodicDomains_oppositeHandleSlide_iff`: periodic domains.
* `TauCeti.HeegaardRegionSystem.maslovIndex_oppositeHandleSlide_handleSlideDomain` and
  `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_oppositeHandleSlide`: Maslov indices are
  unchanged.
* `TauCeti.HeegaardRegionSystem.hatDomains_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv`
  and `hatCoefficient_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv` in the same namespace:
  the counted domains and the coefficients after a handle slide over an oppositely oriented curve
  are those of the handle slide of the diagram with that curve reversed, between any two generators.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.oppositeHandleSlide`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.oppositeHandleSlide` and
  `TauCeti.HeegaardRegionSystem.StronglyAdmissible.oppositeHandleSlide`: admissibility is
  preserved.
* `TauCeti.HeegaardRegionSystem.coe_relativeGrading_oppositeHandleSlide` and
  `TauCeti.HeegaardRegionSystem.relativeGrading_oppositeHandleSlide`: the relative grading of old
  generators is unchanged.
* `TauCeti.HeegaardRegionSystem.IsNice.oppositeHandleSlide`: nice handle slides preserve
  niceness.
* `TauCeti.HeegaardRegionSystem.epsilon_oppositeHandleSlideGenerator` and
  `TauCeti.HeegaardRegionSystem.epsilonClass_oppositeHandleSlideGenerator_eq_iff`: the slide
  transports the classes `ε(x, y)`, and preserves and reflects lying in the same `ε`-class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains),
  §2.4 (the classes `ε(x, y)`), §4.2 (admissibility) and §7.3 (handle slide invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and Theorem 3.8 (nice moves preserve niceness).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### Crossings after reversing some `α`-curves -/

section Crossing

variable {H} {s : Finset (Fin n)} {p : Point}

/-- A crossing on an `α`-curve which is not reversed keeps its sign. -/
theorem isPositiveCrossing_reverseAlpha_of_notMem (hp : H.alpha p ∉ s) :
    (H.reverseAlpha s).IsPositiveCrossing p ↔ H.IsPositiveCrossing p := by
  simp [isPositiveCrossing_iff, hp]

/-- A crossing on a reversed `α`-curve is positive exactly when it is positive in the diagram with
the `β`-curves reversed: reversing either curve through a crossing exchanges its two local
orientations. -/
theorem isPositiveCrossing_reverseAlpha_of_mem (hp : H.alpha p ∈ s) :
    (H.reverseAlpha s).IsPositiveCrossing p ↔ H.reverseBeta.IsPositiveCrossing p := by
  have hp' : H.alpha (H.alphaNext p) ∈ s := by simpa using hp
  rw [isPositiveCrossing_reverseBeta_iff]
  simp only [isPositiveCrossing_iff, reverseAlpha_alphaNext_symm_of_mem hp,
    reverseAlpha_alphaLeft_of_mem hp, reverseAlpha_alphaRight_of_mem hp,
    reverseAlpha_alphaLeft_of_mem hp', reverseAlpha_alphaRight_of_mem hp',
    Equiv.symm_apply_apply, reverseAlpha_betaLeft, reverseAlpha_betaRight, reverseAlpha_betaNext]
  tauto

/-- **The data of a handle slide over a curve oriented oppositely.** A handle slide arc of the
diagram with the `α`-curve of `c` reversed, from the `α`-arc starting at `a` to the reversed arc
starting at `c`, is, in the original diagram: an arc between two different `α`-curves, from the
`α`-arc starting at `a` to the `α`-arc ending at `c`, which both have the region `R` on their left;
and a `β`-arc from `alphaNext a` to the start `alphaNext⁻¹ c` of the second arc, crossing the first
curve positively and the second one negatively, that is, positively once the `β`-curves are
reversed. -/
theorem isHandleSlideArc_reverseAlpha_iff {a c : Point} :
    (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c ↔
      H.alpha a ≠ H.alpha c ∧ H.alphaLeft (H.alphaNext.symm c) = H.alphaLeft a ∧
        H.IsPositiveCrossing (H.alphaNext a) ∧
          H.betaNext (H.alphaNext a) = H.alphaNext.symm c ∧
            H.reverseBeta.IsPositiveCrossing (H.alphaNext.symm c) := by
  have hc : H.alpha c ∈ ({H.alpha c} : Finset (Fin n)) := Finset.mem_singleton_self _
  have hc' : H.alpha (H.alphaNext.symm c) ∈ ({H.alpha c} : Finset (Fin n)) := by simp
  rw [isHandleSlideArc_iff, reverseAlpha_alpha]
  refine and_congr_right fun hne => ?_
  have ha : H.alpha a ∉ ({H.alpha c} : Finset (Fin n)) := Finset.notMem_singleton.2 hne
  have ha' : H.alpha (H.alphaNext a) ∉ ({H.alpha c} : Finset (Fin n)) := by simpa using ha
  simp only [reverseAlpha_alphaRight_of_mem hc, reverseAlpha_alphaLeft_of_notMem ha,
    reverseAlpha_alphaNext_of_notMem ha, reverseAlpha_alphaNext_of_mem hc, reverseAlpha_betaNext,
    isPositiveCrossing_reverseAlpha_of_notMem ha', isPositiveCrossing_reverseAlpha_of_mem hc']

/-- The curve `α₁` through `a` of a handle slide arc of the diagram with `α₂` reversed is not the
reversed curve `α₂`. -/
theorem IsHandleSlideArc.alpha_notMem_singleton {a c : Point}
    (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c) :
    H.alpha a ∉ ({H.alpha c} : Finset (Fin n)) := by
  simpa using h.alpha_ne

/-- A point of `α₂` is not the end of the `α`-arc starting at `a`, for a handle slide arc of the
diagram with `α₂` reversed. -/
theorem IsHandleSlideArc.ne_reverseAlpha_alphaNext {a c : Point}
    (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c) (hp : H.alpha p = H.alpha c) :
    p ≠ (H.reverseAlpha {H.alpha c}).alphaNext a :=
  h.ne_alphaNext (by simpa using hp)

end Crossing

variable [DecidableEq Point] {a c : Point} (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c)

/-! ### The slid curve is not the reversed curve -/

namespace IsHandleSlideArc

variable {H}

/-- The point `a` of `α₁'`, in the handle slide of the reversed diagram, is not on `α₂`. -/
theorem handleSlide_alpha_inl_notMem_singleton :
    ((H.reverseAlpha {H.alpha c}).handleSlide h).alpha (Sum.inl a) ∉
      ({H.alpha c} : Finset (Fin n)) := by
  rw [handleSlide_alpha, Sum.elim_inl, reverseAlpha_alpha]
  exact h.alpha_notMem_singleton

/-- The copies of the points of `α₂` lie on `α₁'`, not on `α₂`. -/
theorem handleSlide_alpha_inr_notMem_singleton
    (q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) :
    ((H.reverseAlpha {H.alpha c}).handleSlide h).alpha (Sum.inr q) ∉
      ({H.alpha c} : Finset (Fin n)) := by
  rw [handleSlide_alpha, Sum.elim_inr, reverseAlpha_alpha]
  exact h.alpha_notMem_singleton

end IsHandleSlideArc

/-! ### The new diagram -/

/-- **The handle slide over a curve oriented oppositely along the region of the slide.** Slide the
`α`-curve `α₁` through `a` over the `α`-curve `α₂` through `c`, along an arc from the `α`-arc
starting at `a` to the `α`-arc ending at `c`, through the region `R` to the left of both. This is
the handle slide of the diagram with the orientation of `α₂` reversed, in which the second arc
starts at `c` and has `R` on its right, with the orientation of `α₂` reversed back. The new curve
`α₁'` passes through the old points of `α₁` and through the copies `Sum.inr q` of the points `q`
of `α₂`; `α₂` and the other curves are unchanged. -/
noncomputable def oppositeHandleSlide :
    HeegaardRegionSystem n
      (Point ⊕ {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c})
      (Region ⊕ {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c})
      Basepoint :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlpha {H.alpha c}

theorem oppositeHandleSlide_def :
    H.oppositeHandleSlide h =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlpha {H.alpha c} :=
  (rfl)

/-- Reversing the orientation of `α₂` in the new diagram gives the handle slide of the reversed
diagram. -/
@[simp]
theorem reverseAlpha_oppositeHandleSlide :
    (H.oppositeHandleSlide h).reverseAlpha {H.alpha c} =
      (H.reverseAlpha {H.alpha c}).handleSlide h :=
  reverseAlpha_reverseAlpha_self _ _

/-- The copies of the points of `α₂` lie on `α₁'`. -/
@[simp]
theorem oppositeHandleSlide_alpha :
    (H.oppositeHandleSlide h).alpha = Sum.elim H.alpha fun _ => H.alpha a := by
  simp only [oppositeHandleSlide_def, reverseAlpha_alpha, handleSlide_alpha]

/-- The copy of a point lies on its `β`-curve. -/
@[simp]
theorem oppositeHandleSlide_beta :
    (H.oppositeHandleSlide h).beta = Sum.elim H.beta (H.beta ∘ Subtype.val) := by
  simp only [oppositeHandleSlide_def, reverseAlpha_beta, handleSlide_beta]

/-- The `β`-curves and the regions along them are those of the handle slide of the reversed
diagram. -/
@[simp]
theorem oppositeHandleSlide_betaNext :
    (H.oppositeHandleSlide h).betaNext = (H.reverseAlpha {H.alpha c}).handleSlideBetaNext c := by
  rw [oppositeHandleSlide_def, reverseAlpha_betaNext, handleSlide_betaNext]

@[simp]
theorem oppositeHandleSlide_betaLeft :
    (H.oppositeHandleSlide h).betaLeft = (H.reverseAlpha {H.alpha c}).handleSlideBetaLeft a c := by
  rw [oppositeHandleSlide_def, reverseAlpha_betaLeft, handleSlide_betaLeft]

@[simp]
theorem oppositeHandleSlide_betaRight :
    (H.oppositeHandleSlide h).betaRight =
      (H.reverseAlpha {H.alpha c}).handleSlideBetaRight a c := by
  rw [oppositeHandleSlide_def, reverseAlpha_betaRight, handleSlide_betaRight]

/-- The basepoints stay in their regions. -/
@[simp]
theorem oppositeHandleSlide_basepoint :
    (H.oppositeHandleSlide h).basepoint = Sum.inl ∘ H.basepoint := by
  simp only [oppositeHandleSlide_def, reverseAlpha_basepoint, handleSlide_basepoint]

/-! ### The order of the points along the `α`-curves -/

/-- The successor of `a` along `α₁'` is the copy of `c`. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inl_self :
    (H.oppositeHandleSlide h).alphaNext (Sum.inl a) = Sum.inr ⟨c, rfl⟩ := by
  rw [oppositeHandleSlide_def,
    reverseAlpha_alphaNext_of_notMem h.handleSlide_alpha_inl_notMem_singleton,
    handleSlide_alphaNext, handleSlideAlphaNext_inl_self]

/-- The successor of the copy of `alphaNext⁻¹ c` along `α₁'` is `alphaNext a`. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inr_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaNext (Sum.inr ⟨H.alphaNext.symm c, by simp⟩) =
      Sum.inl (H.alphaNext a) := by
  have hc : H.alpha c ∈ ({H.alpha c} : Finset (Fin n)) := Finset.mem_singleton_self _
  -- In the reversed diagram, `alphaNext⁻¹ c` is the successor of `c`.
  have hcopy : (⟨H.alphaNext.symm c, by simp⟩ :
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) =
        ⟨(H.reverseAlpha {H.alpha c}).alphaNext c, by simp⟩ :=
    Subtype.ext (reverseAlpha_alphaNext_of_mem hc).symm
  rw [oppositeHandleSlide_def,
    reverseAlpha_alphaNext_of_notMem (h.handleSlide_alpha_inr_notMem_singleton _),
    handleSlide_alphaNext, hcopy, handleSlideAlphaNext_inr_alphaNext,
    reverseAlpha_alphaNext_of_notMem h.alpha_notMem_singleton]

/-- Along `α₁'` the copies of the points of `α₂` follow each other in the direction of `α₂`, away
from the copy of `alphaNext⁻¹ c`. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inr_of_ne
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaNext (Sum.inr q) =
      Sum.inr ⟨H.alphaNext q, by simpa using q.property⟩ := by
  have hq' : H.alpha q.val ∈ ({H.alpha c} : Finset (Fin n)) := by simpa using q.property
  have hc : H.alpha c ∈ ({H.alpha c} : Finset (Fin n)) := Finset.mem_singleton_self _
  rw [oppositeHandleSlide_def,
    reverseAlpha_alphaNext_of_notMem (h.handleSlide_alpha_inr_notMem_singleton q),
    handleSlide_alphaNext,
    handleSlideAlphaNext_inr_of_ne _ (by simpa [reverseAlpha_alphaNext_of_mem hc] using hq)]
  simp [reverseAlpha_alphaNext_symm_of_mem hq']

/-- The curve `α₂`, and every other old curve except `α₁`, keeps its points in their order. -/
@[simp]
theorem oppositeHandleSlide_alphaNext_inl_of_ne {p : Point} (hp : p ≠ a) :
    (H.oppositeHandleSlide h).alphaNext (Sum.inl p) = Sum.inl (H.alphaNext p) := by
  by_cases hpc : H.alpha p = H.alpha c
  · simp [oppositeHandleSlide_def, h.ne_reverseAlpha_alphaNext hpc, hpc]
  · simp [oppositeHandleSlide_def, hp, hpc]

/-! ### The regions along the `α`-curves -/

/-- An old `α`-arc off `α₂` keeps the region on its left. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inl_of_alpha_ne {p : Point} (hp : H.alpha p ≠ H.alpha c) :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inl p) = Sum.inl (H.alphaLeft p) := by
  simp [oppositeHandleSlide_def, hp]

/-- The `α₂`-arc ending at `c` has on its left the region `D` to the right of the `α`-arc starting
at `a`, which the slide joins to the strip along it. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inl_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inl (H.alphaNext.symm c)) =
      Sum.inl (H.alphaRight a) := by
  have hc : H.alpha (H.alphaNext.symm c) = H.alpha c := by simp
  simp [oppositeHandleSlide_def,
    handleSlideAlphaNext_symm_inl_of_ne _ (h.ne_reverseAlpha_alphaNext hc),
    h.alpha_notMem_singleton]

/-- Every other `α₂`-arc has on its left the strip along it, labelled by its end. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inl_of_alpha_eq {p : Point} (hp : H.alpha p = H.alpha c)
    (hpc : p ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inl p) =
      Sum.inr ⟨H.alphaNext p, by simpa using hp⟩ := by
  have hpc' : H.alphaNext p ≠ c := fun h' => hpc (Equiv.eq_symm_apply _ |>.2 h')
  simp [oppositeHandleSlide_def, h.ne_reverseAlpha_alphaNext hp, hp, hpc']

/-- The bigon cut off from `R` lies to the left of the arc of `α₁'` from the copy of
`alphaNext⁻¹ c`. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inr_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inr ⟨H.alphaNext.symm c, by simp⟩) =
      Sum.inr ⟨c, rfl⟩ := by
  simpa [oppositeHandleSlide_def, reverseAlpha_alphaLeft_of_notMem
    (h.handleSlide_alpha_inr_notMem_singleton _)] using
    (H.reverseAlpha {H.alpha c}).handleSlideAlphaLeft_inr_alphaNext c

/-- Every other arc of `α₁'` from the copy of a point `q` of `α₂` has on its left the region to
the left of the `α₂`-arc starting at `q`. -/
@[simp]
theorem oppositeHandleSlide_alphaLeft_inr_of_ne
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaLeft (Sum.inr q) = Sum.inl (H.alphaLeft q) := by
  have hq' : H.alpha q.val = H.alpha c := by simpa using q.property
  simp [oppositeHandleSlide_def, reverseAlpha_alphaLeft_of_notMem
    (h.handleSlide_alpha_inr_notMem_singleton q), hq, hq']

/-- Every old `α`-arc keeps the region on its right. -/
@[simp]
theorem oppositeHandleSlide_alphaRight_inl (p : Point) :
    (H.oppositeHandleSlide h).alphaRight (Sum.inl p) = Sum.inl (H.alphaRight p) := by
  by_cases hpc : H.alpha p = H.alpha c
  · simp [oppositeHandleSlide_def, h.ne_reverseAlpha_alphaNext hpc, hpc]
  · simp [oppositeHandleSlide_def, hpc]

/-- The arc of `α₁'` from the copy of `alphaNext⁻¹ c` has on its right the region `D` to the right
of the `α`-arc starting at `a`, as on the `α₂`-arc ending at `c`. -/
@[simp]
theorem oppositeHandleSlide_alphaRight_inr_alphaNext_symm :
    (H.oppositeHandleSlide h).alphaRight (Sum.inr ⟨H.alphaNext.symm c, by simp⟩) =
      Sum.inl (H.alphaRight a) := by
  simp [oppositeHandleSlide_def, h.alpha_notMem_singleton]

/-- Every other arc of `α₁'` from the copy of a point `q` of `α₂` has on its right the strip along
the `α₂`-arc starting at `q`. -/
@[simp]
theorem oppositeHandleSlide_alphaRight_inr_of_ne
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ H.alphaNext.symm c) :
    (H.oppositeHandleSlide h).alphaRight (Sum.inr q) =
      Sum.inr ⟨H.alphaNext q, by simpa using q.property⟩ := by
  have hq' : H.alpha q.val = H.alpha c := by simpa using q.property
  have hqc : H.alphaNext q ≠ c := fun h' => hq (Equiv.eq_symm_apply _ |>.2 h')
  simp [oppositeHandleSlide_def, reverseAlpha_alphaRight_of_notMem
    (h.handleSlide_alpha_inr_notMem_singleton q), hq', hqc]

/-! ### Generators -/

/-- **The generators of the new diagram** are those of the handle slide of the reversed diagram:
reversing `α₂` back does not change the curve labels of the intersection points. -/
noncomputable def oppositeHandleSlideGeneratorEquiv :
    ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator ≃ (H.oppositeHandleSlide h).Generator :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaGeneratorEquiv {H.alpha c}

@[simp]
theorem oppositeHandleSlideGeneratorEquiv_fst
    (g : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator) :
    (H.oppositeHandleSlideGeneratorEquiv h g).1 = g.1 :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaGeneratorEquiv_fst _ g

@[simp]
theorem coe_oppositeHandleSlideGeneratorEquiv_snd_apply
    (g : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator) (i : Fin n) :
    ((H.oppositeHandleSlideGeneratorEquiv h g).2 i : Point ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) =
      g.2 i :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).coe_reverseAlphaGeneratorEquiv_snd_apply _ g i

@[simp]
theorem oppositeHandleSlideGeneratorEquiv_symm_fst (g : (H.oppositeHandleSlide h).Generator) :
    ((H.oppositeHandleSlideGeneratorEquiv h).symm g).1 = g.1 :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaGeneratorEquiv_symm_fst _ g

@[simp]
theorem coe_oppositeHandleSlideGeneratorEquiv_symm_snd_apply
    (g : (H.oppositeHandleSlide h).Generator) (i : Fin n) :
    (((H.oppositeHandleSlideGeneratorEquiv h).symm g).2 i : Point ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) =
      g.2 i :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).coe_reverseAlphaGeneratorEquiv_symm_snd_apply _ g i

/-- A generator of the original diagram is a generator of the diagram after the slide, using none
of the copies of the points of `α₂`. -/
noncomputable def oppositeHandleSlideGenerator (x : H.Generator) :
    (H.oppositeHandleSlide h).Generator :=
  H.oppositeHandleSlideGeneratorEquiv h
    (handleSlideGenerator h (H.reverseAlphaGeneratorEquiv {H.alpha c} x))

/-- An old generator of the handle slide of the reversed diagram is an old generator of the new
diagram. -/
theorem oppositeHandleSlideGeneratorEquiv_handleSlideGenerator
    (x : (H.reverseAlpha {H.alpha c}).Generator) :
    H.oppositeHandleSlideGeneratorEquiv h (handleSlideGenerator h x) =
      H.oppositeHandleSlideGenerator h ((H.reverseAlphaGeneratorEquiv {H.alpha c}).symm x) := by
  rw [oppositeHandleSlideGenerator, Equiv.apply_symm_apply]

/-- The old generators of the new diagram are the images of the old generators of the handle slide
of the diagram with `α₂` reversed. -/
theorem range_oppositeHandleSlideGenerator :
    Set.range (H.oppositeHandleSlideGenerator h) =
      H.oppositeHandleSlideGeneratorEquiv h '' Set.range (handleSlideGenerator h) := by
  rw [← Set.range_comp,
    ← (H.reverseAlphaGeneratorEquiv {H.alpha c}).symm.surjective.range_comp
      (H.oppositeHandleSlideGenerator h)]
  exact congrArg _
    (funext fun x => (H.oppositeHandleSlideGeneratorEquiv_handleSlideGenerator h x).symm)

@[simp]
theorem oppositeHandleSlideGenerator_fst (x : H.Generator) :
    (H.oppositeHandleSlideGenerator h x).1 = x.1 := by
  simp [oppositeHandleSlideGenerator]

/-- The intersection point of `H.oppositeHandleSlideGenerator h x` on the `α`-curve `i` is that
of `x`. -/
@[simp]
theorem oppositeHandleSlideGenerator_val (x : H.Generator) (i : Fin n) :
    ((H.oppositeHandleSlideGenerator h x).2 i : Point ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}) =
      Sum.inl (x.2 i : Point) := by
  simp [oppositeHandleSlideGenerator]

theorem oppositeHandleSlideGenerator_injective :
    Function.Injective (H.oppositeHandleSlideGenerator h) :=
  (H.oppositeHandleSlideGeneratorEquiv h).injective.comp <|
    (handleSlideGenerator_injective h).comp (H.reverseAlphaGeneratorEquiv _).injective

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem oppositeHandleSlideGenerator_inj {x y : H.Generator} :
    H.oppositeHandleSlideGenerator h x = H.oppositeHandleSlideGenerator h y ↔ x = y :=
  (H.oppositeHandleSlideGenerator_injective h).eq_iff

/-- The `0`-chain of an old generator in the new diagram is its old `0`-chain, vanishing at the
copies. -/
@[simp]
theorem generatorChain_oppositeHandleSlideGenerator (x : H.Generator) :
    (H.oppositeHandleSlide h).generatorChain (H.oppositeHandleSlideGenerator h x) =
      Sum.elim (H.generatorChain x) 0 :=
  (((H.reverseAlpha {H.alpha c}).handleSlide h).generatorChain_reverseAlphaGeneratorEquiv _
      _).trans <|
    (generatorChain_handleSlideGenerator h _).trans <| by
      rw [generatorChain_reverseAlphaGeneratorEquiv]

/-! ### Domains and periodic domains -/

variable {H} in
/-- The transport of domains along the slide gives the bigon cut off from `R` the multiplicity of
`R`, read in the original diagram. -/
theorem handleSlideDomain_reverseAlpha_inr_self (ha : H.alpha a ≠ H.alpha c) (E : Region → ℤ) :
    (H.reverseAlpha {H.alpha c}).handleSlideDomain a c E (Sum.inr ⟨c, rfl⟩) =
      E (H.alphaLeft a) := by
  rw [handleSlideDomain_inr_self, reverseAlpha_alphaLeft_of_notMem (Finset.notMem_singleton.2 ha)]

variable {H} in
/-- **The transport of domains along the slide**, read in the original diagram: the strip along
the `α₂`-arc ending at `q ≠ c` carries the old multiplicity to the left of that arc minus the
coefficient of `∂E` on the `α`-arc starting at `a`. -/
theorem handleSlideDomain_reverseAlpha_inr_of_ne (ha : H.alpha a ≠ H.alpha c) (E : Region → ℤ)
    {q : {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c}}
    (hq : q.val ≠ c) :
    (H.reverseAlpha {H.alpha c}).handleSlideDomain a c E (Sum.inr q) =
      E (H.alphaLeft (H.alphaNext.symm q)) - H.alphaBoundary E a := by
  have ha' : H.alpha a ∉ ({H.alpha c} : Finset (Fin n)) := by simpa using ha
  have hq' : H.alpha q.val ∈ ({H.alpha c} : Finset (Fin n)) := by simpa using q.property
  rw [handleSlideDomain_inr_of_ne _ _ hq, reverseAlpha_alphaRight_of_mem hq',
    alphaBoundary_reverseAlpha_apply_of_notMem _ ha']

variable {h} {x y : H.Generator}

/-- A domain connects two generators in the new diagram exactly when it connects them in the handle
slide of the reversed diagram. -/
theorem isDomainBetween_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv
    {g g' : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator}
    {D : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ} :
    (H.oppositeHandleSlide h).IsDomainBetween (H.oppositeHandleSlideGeneratorEquiv h g)
        (H.oppositeHandleSlideGeneratorEquiv h g') D ↔
      ((H.reverseAlpha {H.alpha c}).handleSlide h).IsDomainBetween g g' D :=
  isDomainBetween_reverseAlpha _ _

/-- A transported domain connects the old generators `x` and `y` in the new diagram exactly when
it connects them in the old one. -/
theorem isDomainBetween_oppositeHandleSlide_handleSlideDomain_iff {E : Region → ℤ} :
    (H.oppositeHandleSlide h).IsDomainBetween (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y)
        ((H.reverseAlpha {H.alpha c}).handleSlideDomain a c E) ↔
      H.IsDomainBetween x y E :=
  (isDomainBetween_reverseAlpha _ _).trans <|
    (isDomainBetween_handleSlide_handleSlideDomain_iff h).trans <| isDomainBetween_reverseAlpha _ _

/-- A domain of the new diagram connects two old generators exactly when it is the transport of its
restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_oppositeHandleSlide_iff
    {E : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ} :
    (H.oppositeHandleSlide h).IsDomainBetween (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) E ↔
      E = (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (E ∘ Sum.inl) ∧
        H.IsDomainBetween x y (E ∘ Sum.inl) :=
  (isDomainBetween_reverseAlpha _ _).trans <|
    (isDomainBetween_handleSlide_iff h).trans <|
      and_congr_right' <| isDomainBetween_reverseAlpha _ _

/-- The `α`- and `β`-parts of the boundary of a domain of the new diagram are cycles exactly when
the domain is the transport of its restriction to the old regions and the parts of that restriction
are cycles in the old diagram. -/
theorem arcBoundary_oppositeHandleSlide_eq_zero_iff
    {Q : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ} :
    ((H.oppositeHandleSlide h).alphaArcBoundary ((H.oppositeHandleSlide h).alphaBoundary Q) = 0 ∧
        (H.oppositeHandleSlide h).betaArcBoundary ((H.oppositeHandleSlide h).betaBoundary Q) = 0) ↔
      Q = (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (Q ∘ Sum.inl) ∧
        H.alphaArcBoundary (H.alphaBoundary (Q ∘ Sum.inl)) = 0 ∧
          H.betaArcBoundary (H.betaBoundary (Q ∘ Sum.inl)) = 0 := by
  rw [oppositeHandleSlide_def, alphaArcBoundary_reverseAlpha_alphaBoundary,
    betaBoundary_reverseAlpha, betaArcBoundary_reverseAlpha, arcBoundary_handleSlide_eq_zero_iff h,
    alphaArcBoundary_reverseAlpha_alphaBoundary, betaBoundary_reverseAlpha,
    betaArcBoundary_reverseAlpha]

variable (h) in
/-- The new diagram has the periodic domains of the handle slide of the reversed diagram. -/
@[simp]
theorem periodicDomains_oppositeHandleSlide :
    (H.oppositeHandleSlide h).periodicDomains =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).periodicDomains :=
  periodicDomains_reverseAlpha _ _

/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem handleSlideDomain_mem_periodicDomains_oppositeHandleSlide_iff {Q : Region → ℤ} :
    (H.reverseAlpha {H.alpha c}).handleSlideDomain a c Q ∈
        (H.oppositeHandleSlide h).periodicDomains ↔
      Q ∈ H.periodicDomains := by
  rw [periodicDomains_oppositeHandleSlide, handleSlideDomain_mem_periodicDomains_handleSlide_iff h,
    periodicDomains_reverseAlpha]

/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_oppositeHandleSlide_iff
    {Q : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ} :
    Q ∈ (H.oppositeHandleSlide h).periodicDomains ↔
      Q = (H.reverseAlpha {H.alpha c}).handleSlideDomain a c (Q ∘ Sum.inl) ∧
        Q ∘ Sum.inl ∈ H.periodicDomains := by
  rw [periodicDomains_oppositeHandleSlide, mem_periodicDomains_handleSlide_iff h,
    periodicDomains_reverseAlpha]

variable (h) in
/-- **The periodic domains are unchanged by the slide**: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
noncomputable def oppositeHandleSlidePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.oppositeHandleSlide h).periodicDomains :=
  (AddEquiv.addSubgroupCongr (H.periodicDomains_reverseAlpha {H.alpha c}).symm).trans <|
    (handleSlidePeriodicDomainsEquiv h).trans <|
      AddEquiv.addSubgroupCongr (H.periodicDomains_oppositeHandleSlide h).symm

@[simp]
theorem coe_oppositeHandleSlidePeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (H.oppositeHandleSlidePeriodicDomainsEquiv h Q : Region ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c Q := by
  simp [oppositeHandleSlidePeriodicDomainsEquiv]

@[simp]
theorem coe_oppositeHandleSlidePeriodicDomainsEquiv_symm_apply
    (Q : (H.oppositeHandleSlide h).periodicDomains) :
    ((H.oppositeHandleSlidePeriodicDomainsEquiv h).symm Q : Region → ℤ) =
      (Q : Region ⊕
        {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ) ∘
        Sum.inl := by
  simp [oppositeHandleSlidePeriodicDomainsEquiv]

/-- The slide preserves weak admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem WeaklyAdmissible.oppositeHandleSlide (hH : H.WeaklyAdmissible) :
    (H.oppositeHandleSlide h).WeaklyAdmissible :=
  (weaklyAdmissible_reverseAlpha _ _).2 <|
    WeaklyAdmissible.handleSlide h ((weaklyAdmissible_reverseAlpha H _).2 hH)

/-! ### The classes `ε(x, y)` -/

variable (h) in
/-- **Curve homology under the slide.** The new diagram is the handle slide of the diagram with
`α₂` reversed, with `α₂` reversed back, so the groups in which the classes `ε` live are related by
reversing `α₂` (`TauCeti.HeegaardRegionSystem.reverseAlphaCurveHomologyEquiv`), the transport
along the handle slide (`TauCeti.HeegaardRegionSystem.handleSlideCurveHomology`), and reversing
`α₂` back. -/
noncomputable def oppositeHandleSlideCurveHomology :
    H.CurveHomology →+ (H.oppositeHandleSlide h).CurveHomology :=
  ((((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaCurveHomologyEquiv
      {H.alpha c}).toAddMonoidHom.comp (handleSlideCurveHomology h)).comp
    (H.reverseAlphaCurveHomologyEquiv {H.alpha c}).toAddMonoidHom

variable (h) in
/-- The homomorphism sends the class of a cycle to the class of its reading in the new diagram:
reversed along `α₂`, transported along the slide, and reversed back. -/
@[simp]
theorem oppositeHandleSlideCurveHomology_mk (e : H.arcCycles) :
    H.oppositeHandleSlideCurveHomology h (CurveHomology.mk H e) =
      CurveHomology.mk (H.oppositeHandleSlide h)
        ⟨((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaChain {H.alpha c}
            ((H.reverseAlpha {H.alpha c}).handleSlideChain a c
              (H.reverseAlphaChain {H.alpha c} e)),
          by
            rw [oppositeHandleSlide_def, reverseAlphaChain_mem_arcCycles_reverseAlpha_iff,
              handleSlideChain_mem_arcCycles_handleSlide_iff h,
              reverseAlphaChain_mem_arcCycles_reverseAlpha_iff]
            exact e.property⟩ :=
  -- By definition, the new diagram is the slide of the reversed diagram with `α₂` reversed back.
  (congrArg
      (((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaCurveHomologyEquiv {H.alpha c})
      ((congrArg (handleSlideCurveHomology h) (H.reverseAlphaCurveHomologyEquiv_mk _ e)).trans
        (handleSlideCurveHomology_mk h _))).trans
    (((H.reverseAlpha {H.alpha c}).handleSlide h).reverseAlphaCurveHomologyEquiv_mk _ _)

variable (h) in
/-- **The homomorphism of curve homology groups is injective**, as a composite of two
identifications and the injective transport along the handle slide of the reversed diagram. -/
theorem oppositeHandleSlideCurveHomology_injective :
    Function.Injective (H.oppositeHandleSlideCurveHomology h) :=
  (AddEquiv.injective _).comp ((handleSlideCurveHomology_injective h).comp (AddEquiv.injective _))

variable (h) in
/-- **The slide transports the classes `ε`**: the class `ε(x, y)` of two old generators in the new
diagram is the image of their class in the old diagram. -/
@[simp]
theorem epsilon_oppositeHandleSlideGenerator (x y : H.Generator) :
    (H.oppositeHandleSlide h).epsilon (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) =
      H.oppositeHandleSlideCurveHomology h (H.epsilon x y) :=
  -- The new diagram and its old generators are, by definition, those of the slide of the reversed
  -- diagram, read with `α₂` reversed back.
  (((H.reverseAlpha {H.alpha c}).handleSlide h).epsilon_reverseAlphaGeneratorEquiv _ _ _).trans <|
    by rw [epsilon_handleSlideGenerator, epsilon_reverseAlphaGeneratorEquiv]; rfl

/-- The slide does not change the `ε`-classes of the old generators: two of them lie in the same
class of the new diagram exactly when they lie in the same class of the old one. -/
@[simp]
theorem epsilonClass_oppositeHandleSlideGenerator_eq_iff :
    (H.oppositeHandleSlide h).epsilonClass (H.oppositeHandleSlideGenerator h x) =
        (H.oppositeHandleSlide h).epsilonClass (H.oppositeHandleSlideGenerator h y) ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq (H.oppositeHandleSlideCurveHomology_injective h)
    (H.epsilon_oppositeHandleSlideGenerator h)

variable (h) in
/-- The embedding of the `ε`-classes of a diagram into those of the diagram after the slide,
sending the class of `x` to the class of `x` in the new diagram. -/
noncomputable def oppositeHandleSlideEpsilonClassEmbedding :
    H.EpsilonClass ↪ (H.oppositeHandleSlide h).EpsilonClass :=
  EpsilonClass.embedding (H.oppositeHandleSlideGenerator h) fun _ _ =>
    H.epsilonClass_oppositeHandleSlideGenerator_eq_iff

variable (h) in
/-- The embedding sends the class of `x` to the class of `x` in the new diagram. -/
@[simp]
theorem oppositeHandleSlideEpsilonClassEmbedding_epsilonClass (x : H.Generator) :
    H.oppositeHandleSlideEpsilonClassEmbedding h (H.epsilonClass x) =
      (H.oppositeHandleSlide h).epsilonClass (H.oppositeHandleSlideGenerator h x) :=
  EpsilonClass.embedding_epsilonClass _ _ x

variable (h) in
/-- **The slide transports the differences of `ε`-classes**: the difference of the images of two
`ε`-classes is the image of their difference in curve homology. -/
@[simp]
theorem EpsilonClass.epsilon_oppositeHandleSlideEpsilonClassEmbedding (d e : H.EpsilonClass) :
    EpsilonClass.epsilon (H.oppositeHandleSlide h) (H.oppositeHandleSlideEpsilonClassEmbedding h d)
        (H.oppositeHandleSlideEpsilonClassEmbedding h e) =
      H.oppositeHandleSlideCurveHomology h (EpsilonClass.epsilon H d e) :=
  EpsilonClass.epsilon_embedding _ (H.epsilon_oppositeHandleSlideGenerator h) d e

/-! ### Maslov indices, admissibility at a generator and niceness -/

variable [DecidableEq Region] [Fintype Point]

/-- **Nice handle slides preserve niceness**, when the two curves run oppositely along the region
`R` of the slide (the opposite-orientation case of Ozsváth–Stipsicz–Szabó, Theorem 3.8). If the
band opens into a region `D`, to the right of the `α`-arc starting at `a`, containing a basepoint,
the new diagram is nice: the new labels `Sum.inr q` receive Euler characteristic one and the old
labels `Sum.inl r` keep `χ r`. -/
theorem IsNice.oppositeHandleSlide {χ : Region → ℤ} (hH : H.IsNice χ)
    (hD : ∃ z, H.basepoint z = H.alphaRight a) :
    (H.oppositeHandleSlide h).IsNice (Sum.elim χ 1) := by
  rw [oppositeHandleSlide_def, isNice_reverseAlpha]
  exact IsNice.handleSlide h ((isNice_reverseAlpha _ _).2 hH)
    (by simpa [reverseAlpha_alphaRight_of_notMem h.alpha_notMem_singleton] using hD)

variable [Fintype Region]

variable (h) in
/-- **The Maslov index is unchanged by the slide**: a transported domain between old generators
has the Maslov index of the original domain, for Euler characteristic one on the bigon and the
strips. -/
theorem maslovIndex_oppositeHandleSlide_handleSlideDomain (χ : Region → ℤ) (x y : H.Generator)
    (E : Region → ℤ) :
    (H.oppositeHandleSlide h).maslovIndex (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y)
        ((H.reverseAlpha {H.alpha c}).handleSlideDomain a c E) = H.maslovIndex χ x y E :=
  (DFunLike.congr_fun
      (((H.reverseAlpha {H.alpha c}).handleSlide h).maslovIndex_reverseAlpha _ _ _ _) _).trans <|
    (maslovIndex_handleSlide_handleSlideDomain h χ _ _ E).trans <|
      DFunLike.congr_fun (H.maslovIndex_reverseAlpha _ χ x y) E

/-- The Maslov indices of the new diagram are those of the handle slide of the reversed diagram. -/
@[simp]
theorem maslovIndex_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv
    (χ' : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ)
    (g g' : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator) :
    (H.oppositeHandleSlide h).maslovIndex χ' (H.oppositeHandleSlideGeneratorEquiv h g)
        (H.oppositeHandleSlideGeneratorEquiv h g') =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).maslovIndex χ' g g' :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).maslovIndex_reverseAlpha _ χ' g g'

variable (h) in
/-- The domains counted in the new diagram between two generators are those counted in the handle
slide of the diagram with `α₂` reversed. -/
@[simp]
theorem hatDomains_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv
    (χ' : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ)
    (g g' : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator) :
    (H.oppositeHandleSlide h).hatDomains χ' (H.oppositeHandleSlideGeneratorEquiv h g)
        (H.oppositeHandleSlideGeneratorEquiv h g') =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).hatDomains χ' g g' :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).hatDomains_reverseAlpha _ χ' g g'

variable (h) in
/-- The coefficients of the hat differential of the new diagram are those of the handle slide of the
diagram with `α₂` reversed. -/
@[simp]
theorem hatCoefficient_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv
    (χ' : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ)
    (g g' : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator) :
    (H.oppositeHandleSlide h).hatCoefficient χ' (H.oppositeHandleSlideGeneratorEquiv h g)
        (H.oppositeHandleSlideGeneratorEquiv h g') =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).hatCoefficient χ' g g' :=
  ((H.reverseAlpha {H.alpha c}).handleSlide h).hatCoefficient_reverseAlpha _ χ' g g'

variable (h) in
/-- The periodic Maslov indices at an old generator are unchanged by the slide. -/
theorem periodicMaslovIndices_oppositeHandleSlide (χ : Region → ℤ) (x : H.Generator) :
    (H.oppositeHandleSlide h).periodicMaslovIndices (Sum.elim χ 1)
        (H.oppositeHandleSlideGenerator h x) = H.periodicMaslovIndices χ x :=
  (((H.reverseAlpha {H.alpha c}).handleSlide h).periodicMaslovIndices_reverseAlpha _ _ _).trans <|
    (periodicMaslovIndices_handleSlide h χ _).trans <| H.periodicMaslovIndices_reverseAlpha _ χ x

variable {χ : Region → ℤ}

/-- The slide preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.oppositeHandleSlide (hH : H.WeaklyAdmissibleAt χ x) :
    (H.oppositeHandleSlide h).WeaklyAdmissibleAt (Sum.elim χ 1)
      (H.oppositeHandleSlideGenerator h x) :=
  (weaklyAdmissibleAt_reverseAlpha _ _).2 <|
    WeaklyAdmissibleAt.handleSlide h ((weaklyAdmissibleAt_reverseAlpha H _).2 hH)

/-- The slide preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.oppositeHandleSlide (hH : H.StronglyAdmissible χ x) :
    (H.oppositeHandleSlide h).StronglyAdmissible (Sum.elim χ 1)
      (H.oppositeHandleSlideGenerator h x) :=
  (stronglyAdmissible_reverseAlpha _ _).2 <|
    StronglyAdmissible.handleSlide h ((stronglyAdmissible_reverseAlpha H _).2 hH)

/-! ### The relative grading -/

variable [Fintype Basepoint]

variable (h) in
/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a handle
slide over a curve oriented oppositely does not change the relative grading of two old
generators, modulo the periodic Maslov indices at the source. -/
theorem coe_relativeGrading_oppositeHandleSlide
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.oppositeHandleSlide h).relativeGrading (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) : ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y := by
  -- Reverse `α₂`, apply the handle slide of the reversed diagram, and reverse `α₂` back.
  have hself' (x' : (H.reverseAlpha {H.alpha c}).Generator) (E : Region → ℤ)
      (hE : (H.reverseAlpha {H.alpha c}).IsDomainBetween x' x' E) :
      (H.reverseAlpha {H.alpha c}).maslovIndex χ x' x' E -
          2 * ∑ z, (E ((H.reverseAlpha {H.alpha c}).basepoint z) : ℚ) ∈
        (H.reverseAlpha {H.alpha c}).periodicMaslovIndices χ x' := by
    obtain ⟨x₁, rfl⟩ := (H.reverseAlphaGeneratorEquiv {H.alpha c}).surjective x'
    rw [maslovIndex_reverseAlpha, periodicMaslovIndices_reverseAlpha, reverseAlpha_basepoint]
    exact hself x₁ E ((H.isDomainBetween_reverseAlpha _).mp hE)
  have hslide := coe_relativeGrading_handleSlide h hself'
    (H.reverseAlphaGeneratorEquiv {H.alpha c} x) (H.reverseAlphaGeneratorEquiv {H.alpha c} y)
  rw [relativeGrading_reverseAlpha, periodicMaslovIndices_reverseAlpha] at hslide
  rwa [← ((H.reverseAlpha {H.alpha c}).handleSlide h).relativeGrading_reverseAlpha {H.alpha c}]
    at hslide

variable (h) in
/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a handle
slide over a curve oriented oppositely does not change the relative grading of two old
generators. -/
theorem relativeGrading_oppositeHandleSlide
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0) (y : H.Generator) :
    (H.oppositeHandleSlide h).relativeGrading (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
      (H.oppositeHandleSlideGenerator h y) = H.relativeGrading χ x y :=
  coe_injective_of_forall_maslovIndex_eq_zero hper
    (H.coe_relativeGrading_oppositeHandleSlide h hself x y)

end HeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Periodic
public import TauCeti.LowDimTopology.Heegaard.Reverse.Alpha

/-!
# Reversing the orientations of some `α`-curves of a bordered diagram

The incidence data `TauCeti.BorderedHeegaardRegionSystem` of a bordered Heegaard diagram records an
orientation of every `α`-curve: the nodes along an `α`-arc or an `α`-circle follow each other in
the order of `alphaNext`, an `α`-arc runs from its initial end to its terminal end, and the
segments between the nodes have a region on their left and one on their right. These orientations
are auxiliary choices, not part of the diagram. This file reverses the orientations of the
`α`-curves in a finite set `s` of `α`-arcs and `α`-circles, keeping the other curves as they are
(`TauCeti.BorderedHeegaardRegionSystem.reverseAlpha`), as
`TauCeti.LowDimTopology.Heegaard.Reverse.Alpha` does for closed diagrams. Along a curve in `s` the
successor becomes the predecessor, `alphaNext.symm`; the segment starting at a node `v` in the
reversed diagram is the original segment ending at `v`, the one starting at `alphaNext.symm v`,
traversed backwards, so its left and right sides are exchanged:

* the region to the left of the segment starting at `v` is `alphaRight (alphaNext.symm v)`;
* the region to the right of the segment starting at `v` is `alphaLeft (alphaNext.symm v)`.

A reversed `α`-arc runs from its old terminal end to its old initial end, so the two ends of each
arc in `s` exchange their roles in `arcEnd`; the points of the pointed matched circle, the matching
of its points and the regions beside the boundary intervals are unchanged. The initial segment of a
reversed arc is its old terminal segment traversed backwards, which leaves the boundary with the
interval below its old terminal end on its left, as an initial segment should. The four region
labels at a crossing on a reversed curve stay compatible, with the two local orientations of the
crossing exchanged (`TauCeti.HeegaardRegionSystem.IsCrossingCompatible.reverse_left`). Reversing
the curves of `s` and then those of `t` reverses the curves of the symmetric difference `s ∆ t`
(`TauCeti.BorderedHeegaardRegionSystem.reverseAlpha_reverseAlpha`).

Nothing of the theory of domains depends on these orientations:

* the generators are the same, with the same occupied arcs, as the labels of the intersection
  points by their curves are unchanged
  (`TauCeti.BorderedHeegaardRegionSystem.reverseAlphaGeneratorEquiv`);
* the `β`-part of the boundary of a domain and its border class are unchanged; on a reversed curve
  the `α`-part changes sign and moves to the reversed segments, and the boundary of a `1`-chain is
  taken along the reversed segments, so the corner condition `∂(∂D ∩ α) = y - x` is unchanged
  (`TauCeti.BorderedHeegaardRegionSystem.alphaArcBoundary_reverseAlpha_alphaBoundary`); hence so
  are the domains connecting two generators
  (`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_reverseAlpha`), the periodic and the
  provincial periodic domains, and admissibility and provincial admissibility;
* the components of `Σ - β` are unchanged, as the two sides of every `α`-segment are
  (`TauCeti.BorderedHeegaardRegionSystem.sameBetaComponent_reverseAlpha`).

On a periodic domain the coefficient of the `α`-part of the boundary is constant along each
`α`-curve, and reversing a curve changes its sign: the multiplicity of a reversed `α`-curve in the
boundary of a periodic domain is minus the original one
(`TauCeti.BorderedHeegaardRegionSystem.alphaMultiplicity_reverseAlpha_of_mem_periodicDomains`).
This is what turns the winding regions `q(P) - N a(P)` produced by finger moves into the regions
`p(P) + N a(P)`, in `TauCeti.LowDimTopology.Bordered.Periodic.Transport.ReverseAlpha`.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.reverseAlpha`: the bordered diagram with the orientations
  of the `α`-curves in `s` reversed.
* `TauCeti.BorderedHeegaardRegionSystem.reverseAlphaGeneratorEquiv`: the generators of the two
  diagrams.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.reverseAlpha_reverseAlpha`,
  `TauCeti.BorderedHeegaardRegionSystem.reverseAlpha_reverseAlpha_self`,
  `TauCeti.BorderedHeegaardRegionSystem.reverseAlpha_empty`: composing reversals.
* `TauCeti.BorderedHeegaardRegionSystem.alphaArcBoundary_reverseAlpha_alphaBoundary`: the corner
  condition on the `α`-part of the boundary is unchanged.
* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_reverseAlpha`,
  `TauCeti.BorderedHeegaardRegionSystem.periodicDomains_reverseAlpha`,
  `TauCeti.BorderedHeegaardRegionSystem.provincialPeriodicDomains_reverseAlpha`: the domains
  between two generators, the periodic and the provincial periodic domains are unchanged.
* `TauCeti.BorderedHeegaardRegionSystem.admissible_reverseAlpha`,
  `TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_reverseAlpha`: and so are
  admissibility and provincial admissibility.
* `TauCeti.BorderedHeegaardRegionSystem.alphaBoundary_reverseAlpha_of_mem_periodicDomains`,
  `TauCeti.BorderedHeegaardRegionSystem.alphaMultiplicity_reverseAlpha_of_mem_periodicDomains`:
  the reversed curves have opposite multiplicities in the boundary of a periodic domain.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4:
  bordered Heegaard diagrams, their domains, periodic and provincial periodic domains, and
  (provincial) admissibility.
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
  [DecidableEq Arc] [DecidableEq AlphaCircle] (s : Finset (Arc ⊕ AlphaCircle))

/-- **The bordered diagram with the `α`-curves of `s` reversed.** The same curves, regions and
boundary intervals, with the orientations of the `α`-arcs and `α`-circles in `s` reversed. At a
node `v` of such a curve the successor is the predecessor `H.alphaNext.symm v`, and the segment
starting at `v`, which is the original segment starting at `H.alphaNext.symm v` traversed
backwards, has `H.alphaRight (H.alphaNext.symm v)` on its left and
`H.alphaLeft (H.alphaNext.symm v)` on its right. The initial and terminal ends of a reversed arc
are its old terminal and initial ends. The other `α`-curves and all the `β`-circles keep their
orientations. -/
def reverseAlpha : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region where
  toBorderedHeegaardIntersectionSystem := H.toBorderedHeegaardIntersectionSystem
  arcEnd :=
    { toFun e := H.arcEnd (if (.inl (Sum.elim id id e) : Arc ⊕ AlphaCircle) ∈ s then e.swap else e)
      invFun i := if (.inl (Sum.elim id id (H.arcEnd.symm i)) : Arc ⊕ AlphaCircle) ∈ s then
          (H.arcEnd.symm i).swap else H.arcEnd.symm i
      left_inv e := by
        rcases e with a | a <;> by_cases ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s <;> simp [ha]
      right_inv i := by
        obtain ⟨a | a, rfl⟩ := H.arcEnd.surjective i <;>
          by_cases ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s <;> simp [ha] }
  alphaNext :=
    { toFun v := if H.alphaCurve v ∈ s then H.alphaNext.symm v else H.alphaNext v
      invFun v := if H.alphaCurve v ∈ s then H.alphaNext v else H.alphaNext.symm v
      left_inv v := by by_cases hv : H.alphaCurve v ∈ s <;> simp [hv]
      right_inv v := by by_cases hv : H.alphaCurve v ∈ s <;> simp [hv] }
  alphaNext_isCycleOn c := by
    have hset : {v | Sum.elim H.alpha Sum.inl v = c} = {v | H.alphaCurve v = c} := by
      ext (p | a) <;> simp
    rw [hset]
    by_cases hc : c ∈ s
    · refine (Equiv.Perm.isCycleOn_inv.2 (H.alphaNext_isCycleOn_alphaCurve c)).congr fun v hv => ?_
      have hv : H.alphaCurve v ∈ s := by rwa [show H.alphaCurve v = c from hv]
      simp [hv]
    · refine (H.alphaNext_isCycleOn_alphaCurve c).congr fun v hv => ?_
      have hv : H.alphaCurve v ∉ s := by rwa [show H.alphaCurve v = c from hv]
      simp [hv]
  betaNext := H.betaNext
  betaNext_isCycleOn := H.betaNext_isCycleOn
  alphaLeft v := if H.alphaCurve v ∈ s then H.alphaRight (H.alphaNext.symm v) else H.alphaLeft v
  alphaRight v := if H.alphaCurve v ∈ s then H.alphaLeft (H.alphaNext.symm v) else H.alphaRight v
  betaLeft := H.betaLeft
  betaRight := H.betaRight
  borderRegion := H.borderRegion
  crossingCompatible p := by
    by_cases hp : H.alpha p ∈ s
    · have h := (H.crossingCompatible p).reverse_left
      simp only [HeegaardRegionSystem.isCrossingCompatible_iff, Function.comp_apply,
        Equiv.symm_symm, Equiv.symm_apply_apply] at h ⊢
      simpa [hp] using h
    · have h := H.crossingCompatible p
      simp only [HeegaardRegionSystem.isCrossingCompatible_iff] at h ⊢
      simpa [hp] using h
  alphaLeft_inr a := by
    by_cases ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s <;>
      simp [ha, H.alphaLeft_inr, H.alphaRight_symm_inr]
  alphaRight_inr a := by
    by_cases ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s <;>
      simp [ha, H.alphaRight_inr, H.alphaLeft_symm_inr]
  alphaLeft_symm_inr a := by
    by_cases ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s <;>
      simp [ha, H.alphaRight_inr, H.alphaLeft_symm_inr]
  alphaRight_symm_inr a := by
    by_cases ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s <;>
      simp [ha, H.alphaLeft_inr, H.alphaRight_symm_inr]
  borderRegion_last := H.borderRegion_last
  regionCovered r := by
    rcases H.regionCovered r with ⟨v, hv | hv⟩ | h | h
    · by_cases hs : H.alphaCurve v ∈ s
      · exact Or.inl ⟨H.alphaNext v, Or.inr (by simpa [hs] using hv)⟩
      · exact Or.inl ⟨v, Or.inl (by simpa [hs] using hv)⟩
    · by_cases hs : H.alphaCurve v ∈ s
      · exact Or.inl ⟨H.alphaNext v, Or.inl (by simpa [hs] using hv)⟩
      · exact Or.inl ⟨v, Or.inr (by simpa [hs] using hv)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

@[simp]
theorem reverseAlpha_alpha : (H.reverseAlpha s).alpha = H.alpha :=
  (rfl)

@[simp]
theorem reverseAlpha_beta : (H.reverseAlpha s).beta = H.beta :=
  (rfl)

@[simp]
theorem reverseAlpha_betaNext : (H.reverseAlpha s).betaNext = H.betaNext :=
  (rfl)

@[simp]
theorem reverseAlpha_betaLeft : (H.reverseAlpha s).betaLeft = H.betaLeft :=
  (rfl)

@[simp]
theorem reverseAlpha_betaRight : (H.reverseAlpha s).betaRight = H.betaRight :=
  (rfl)

@[simp]
theorem reverseAlpha_borderRegion : (H.reverseAlpha s).borderRegion = H.borderRegion :=
  (rfl)

@[simp]
theorem reverseAlpha_alphaCurve : (H.reverseAlpha s).alphaCurve = H.alphaCurve := by
  ext (p | a) <;> simp

variable {H s} {v : Point ⊕ Arc} {a : Arc}

/-- The initial end of a reversed arc is its old terminal end. -/
@[simp]
theorem reverseAlpha_arcEnd_inl_of_mem (ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s) :
    (H.reverseAlpha s).arcEnd (.inl a) = H.arcEnd (.inr a) := by
  simp [reverseAlpha, ha]

/-- The initial end of an arc which is not reversed is unchanged. -/
@[simp]
theorem reverseAlpha_arcEnd_inl_of_notMem (ha : (.inl a : Arc ⊕ AlphaCircle) ∉ s) :
    (H.reverseAlpha s).arcEnd (.inl a) = H.arcEnd (.inl a) := by
  simp [reverseAlpha, ha]

/-- The terminal end of a reversed arc is its old initial end. -/
@[simp]
theorem reverseAlpha_arcEnd_inr_of_mem (ha : (.inl a : Arc ⊕ AlphaCircle) ∈ s) :
    (H.reverseAlpha s).arcEnd (.inr a) = H.arcEnd (.inl a) := by
  simp [reverseAlpha, ha]

/-- The terminal end of an arc which is not reversed is unchanged. -/
@[simp]
theorem reverseAlpha_arcEnd_inr_of_notMem (ha : (.inl a : Arc ⊕ AlphaCircle) ∉ s) :
    (H.reverseAlpha s).arcEnd (.inr a) = H.arcEnd (.inr a) := by
  simp [reverseAlpha, ha]

/-- On a reversed `α`-curve the successor is the original predecessor. -/
@[simp]
theorem reverseAlpha_alphaNext_of_mem (hv : H.alphaCurve v ∈ s) :
    (H.reverseAlpha s).alphaNext v = H.alphaNext.symm v :=
  ite_eq_left hv

/-- On an `α`-curve which is not reversed the successor is unchanged. -/
@[simp]
theorem reverseAlpha_alphaNext_of_notMem (hv : H.alphaCurve v ∉ s) :
    (H.reverseAlpha s).alphaNext v = H.alphaNext v :=
  ite_eq_right hv

/-- On a reversed `α`-curve the predecessor is the original successor. -/
@[simp]
theorem reverseAlpha_alphaNext_symm_of_mem (hv : H.alphaCurve v ∈ s) :
    (H.reverseAlpha s).alphaNext.symm v = H.alphaNext v :=
  ite_eq_left hv

/-- On an `α`-curve which is not reversed the predecessor is unchanged. -/
@[simp]
theorem reverseAlpha_alphaNext_symm_of_notMem (hv : H.alphaCurve v ∉ s) :
    (H.reverseAlpha s).alphaNext.symm v = H.alphaNext.symm v :=
  ite_eq_right hv

/-- The region to the left of a reversed `α`-segment starting at `v` is the region to the right of
the original segment ending at `v`. -/
@[simp]
theorem reverseAlpha_alphaLeft_of_mem (hv : H.alphaCurve v ∈ s) :
    (H.reverseAlpha s).alphaLeft v = H.alphaRight (H.alphaNext.symm v) :=
  ite_eq_left hv

@[simp]
theorem reverseAlpha_alphaLeft_of_notMem (hv : H.alphaCurve v ∉ s) :
    (H.reverseAlpha s).alphaLeft v = H.alphaLeft v :=
  ite_eq_right hv

/-- The region to the right of a reversed `α`-segment starting at `v` is the region to the left of
the original segment ending at `v`. -/
@[simp]
theorem reverseAlpha_alphaRight_of_mem (hv : H.alphaCurve v ∈ s) :
    (H.reverseAlpha s).alphaRight v = H.alphaLeft (H.alphaNext.symm v) :=
  ite_eq_left hv

@[simp]
theorem reverseAlpha_alphaRight_of_notMem (hv : H.alphaCurve v ∉ s) :
    (H.reverseAlpha s).alphaRight v = H.alphaRight v :=
  ite_eq_right hv

variable (H s)

/-- The matching of the boundary points is unchanged: the two ends of a reversed arc are still its
two ends. -/
@[simp]
theorem reverseAlpha_matching : (H.reverseAlpha s).matching = H.matching := by
  ext i
  obtain ⟨e | e, rfl⟩ := H.arcEnd.surjective i <;>
    by_cases he : (.inl e : Arc ⊕ AlphaCircle) ∈ s
  · simpa [he] using (H.reverseAlpha s).matching_arcEnd_inr e
  · simpa [he] using (H.reverseAlpha s).matching_arcEnd_inl e
  · simpa [he] using (H.reverseAlpha s).matching_arcEnd_inl e
  · simpa [he] using (H.reverseAlpha s).matching_arcEnd_inr e

/-- **Composing reversals.** Reversing the `α`-curves of `s` and then those of `t` reverses the
`α`-curves lying in exactly one of the two sets. -/
theorem reverseAlpha_reverseAlpha (t : Finset (Arc ⊕ AlphaCircle)) :
    (H.reverseAlpha s).reverseAlpha t = H.reverseAlpha (symmDiff s t) := by
  ext x
  · rfl
  · rfl
  · rcases x with a | a <;> by_cases hs : (.inl a : Arc ⊕ AlphaCircle) ∈ s <;>
      by_cases ht : (.inl a : Arc ⊕ AlphaCircle) ∈ t <;> simp [Finset.mem_symmDiff, *]
  all_goals try (by_cases hs : H.alphaCurve x ∈ s <;> by_cases ht : H.alphaCurve x ∈ t)
  all_goals simp [Finset.mem_symmDiff, *]

/-- Reversing no `α`-curve gives back the original diagram. -/
@[simp]
theorem reverseAlpha_empty : H.reverseAlpha ∅ = H := by
  ext x
  · rfl
  · rfl
  · rcases x with a | a <;> simp
  all_goals simp

/-- **Reversing the same `α`-curves twice** gives back the original diagram. -/
@[simp]
theorem reverseAlpha_reverseAlpha_self : (H.reverseAlpha s).reverseAlpha s = H := by
  rw [reverseAlpha_reverseAlpha, symmDiff_self, Finset.bot_eq_empty, reverseAlpha_empty]

/-! ### Generators -/

/-- **The generators of the reversed diagram** are those of the original one: the curve labels of
the intersection points are unchanged. -/
def reverseAlphaGeneratorEquiv : H.Generator ≃ (H.reverseAlpha s).Generator :=
  Equiv.refl _

/-- The point of the generator of the reversed diagram on the `β`-circle `j` is that of `x`. -/
@[simp]
theorem reverseAlphaGeneratorEquiv_point (x : H.Generator) (j : Fin g) :
    (H.reverseAlphaGeneratorEquiv s x).point j = x.point j :=
  (rfl)

@[simp]
theorem reverseAlphaGeneratorEquiv_symm_point (y : (H.reverseAlpha s).Generator) (j : Fin g) :
    ((H.reverseAlphaGeneratorEquiv s).symm y).point j = y.point j :=
  (rfl)

/-- The generator of the reversed diagram occupies the same `α`-arcs. -/
@[simp]
theorem occupied_reverseAlphaGeneratorEquiv (x : H.Generator) :
    (H.reverseAlpha s).occupied (H.reverseAlphaGeneratorEquiv s x) = H.occupied x :=
  (rfl)

/-- The generator of the reversed diagram has the same `0`-chain. -/
@[simp]
theorem generatorChain_reverseAlphaGeneratorEquiv (x : H.Generator) :
    (H.reverseAlpha s).generatorChain (H.reverseAlphaGeneratorEquiv s x) = H.generatorChain x :=
  (rfl)

/-! ### Boundaries and domains -/

/-- The `β`-part of the boundary of a domain is unchanged. -/
@[simp]
theorem betaBoundary_reverseAlpha : (H.reverseAlpha s).betaBoundary = H.betaBoundary :=
  AddMonoidHom.ext fun D => funext fun p => by simp

@[simp]
theorem betaArcBoundary_reverseAlpha : (H.reverseAlpha s).betaArcBoundary = H.betaArcBoundary :=
  AddMonoidHom.ext fun c => funext fun q => by simp

/-- The border class of a domain is unchanged. -/
@[simp]
theorem borderClass_reverseAlpha : (H.reverseAlpha s).borderClass = H.borderClass :=
  AddMonoidHom.ext fun D => funext fun i => by simp

variable {H s}

/-- The coefficient of the `α`-part of the boundary of a domain on the reversed segment starting
at `v` is minus its coefficient on the original segment ending at `v`. -/
theorem alphaBoundary_reverseAlpha_apply_of_mem (D : Region → ℤ) (hv : H.alphaCurve v ∈ s) :
    (H.reverseAlpha s).alphaBoundary D v = -H.alphaBoundary D (H.alphaNext.symm v) := by
  simp only [alphaBoundary_apply, reverseAlpha_alphaLeft_of_mem hv,
    reverseAlpha_alphaRight_of_mem hv]
  abel

/-- The coefficient of the `α`-part of the boundary of a domain on a segment which is not reversed
is unchanged. -/
theorem alphaBoundary_reverseAlpha_apply_of_notMem (D : Region → ℤ) (hv : H.alphaCurve v ∉ s) :
    (H.reverseAlpha s).alphaBoundary D v = H.alphaBoundary D v := by
  simp [hv]

/-- The boundary of a `1`-chain at a node of a reversed `α`-curve: the reversed segment starting at
`w` ends at `H.alphaNext.symm w`, and the one ending at `w` starts at `H.alphaNext w`. -/
theorem alphaArcBoundary_reverseAlpha_apply_of_mem (c : Point ⊕ Arc → ℤ) {w : Point ⊕ Arc}
    (hw : H.alphaCurve w ∈ s) :
    (H.reverseAlpha s).alphaArcBoundary c w = c (H.alphaNext w) - c w := by
  simp [hw]

/-- The boundary of a `1`-chain at a node of an `α`-curve which is not reversed is unchanged. -/
theorem alphaArcBoundary_reverseAlpha_apply_of_notMem (c : Point ⊕ Arc → ℤ) {w : Point ⊕ Arc}
    (hw : H.alphaCurve w ∉ s) :
    (H.reverseAlpha s).alphaArcBoundary c w = H.alphaArcBoundary c w := by
  simp [hw]

variable (H s)

/-- **The corner condition on the `α`-part of the boundary is unchanged.** On a reversed curve,
reversing the segments changes the sign of the `α`-part of the boundary of a domain and the sign of
the boundary of each segment, so the boundary of the `α`-part of the boundary is the same, at the
intersection points as well as at the boundary nodes of the arcs. -/
@[simp]
theorem alphaArcBoundary_reverseAlpha_alphaBoundary (D : Region → ℤ) :
    (H.reverseAlpha s).alphaArcBoundary ((H.reverseAlpha s).alphaBoundary D) =
      H.alphaArcBoundary (H.alphaBoundary D) := by
  funext w
  by_cases hw : H.alphaCurve w ∈ s
  · rw [alphaArcBoundary_reverseAlpha_apply_of_mem _ hw,
      alphaBoundary_reverseAlpha_apply_of_mem _ (by simpa using hw),
      alphaBoundary_reverseAlpha_apply_of_mem _ hw, Equiv.symm_apply_apply, alphaArcBoundary_apply]
    abel
  · rw [alphaArcBoundary_reverseAlpha_apply_of_notMem _ hw, alphaArcBoundary_apply,
      alphaArcBoundary_apply, alphaBoundary_reverseAlpha_apply_of_notMem _ hw,
      alphaBoundary_reverseAlpha_apply_of_notMem _ (by simpa using hw)]

/-- **Domains of the reversed diagram.** A domain connects two generators in the reversed diagram
exactly when it connects them in the original one. -/
theorem isDomainBetween_reverseAlpha {x y : H.Generator} {D : Region → ℤ} :
    (H.reverseAlpha s).IsDomainBetween (H.reverseAlphaGeneratorEquiv s x)
      (H.reverseAlphaGeneratorEquiv s y) D ↔ H.IsDomainBetween x y D := by
  simp only [isDomainBetween_iff, alphaArcBoundary_reverseAlpha_alphaBoundary,
    betaBoundary_reverseAlpha, betaArcBoundary_reverseAlpha,
    generatorChain_reverseAlphaGeneratorEquiv]

/-- The reversed diagram has the same periodic domains. -/
@[simp]
theorem periodicDomains_reverseAlpha : (H.reverseAlpha s).periodicDomains = H.periodicDomains := by
  ext P
  simp only [mem_periodicDomains_iff, reverseAlpha_borderRegion,
    alphaArcBoundary_reverseAlpha_alphaBoundary, betaBoundary_reverseAlpha,
    betaArcBoundary_reverseAlpha]

/-- The reversed diagram has the same provincial periodic domains. -/
@[simp]
theorem provincialPeriodicDomains_reverseAlpha :
    (H.reverseAlpha s).provincialPeriodicDomains = H.provincialPeriodicDomains := by
  ext P
  simp only [mem_provincialPeriodicDomains_iff, periodicDomains_reverseAlpha,
    borderClass_reverseAlpha]

/-- The reversed diagram is admissible exactly when the original one is. -/
@[simp]
theorem admissible_reverseAlpha : (H.reverseAlpha s).Admissible ↔ H.Admissible := by
  simp only [admissible_iff, periodicDomains_reverseAlpha]

/-- The reversed diagram is provincially admissible exactly when the original one is. -/
@[simp]
theorem provinciallyAdmissible_reverseAlpha :
    (H.reverseAlpha s).ProvinciallyAdmissible ↔ H.ProvinciallyAdmissible := by
  simp only [provinciallyAdmissible_iff, provincialPeriodicDomains_reverseAlpha]

/-! ### Components of `Σ - β` and multiplicities of the `α`-curves -/

/-- Two regions in a common component of `Σ - β` of the reversed diagram lie in a common component
of the original one: the two sides of a reversed segment are those of an original segment. -/
private theorem SameBetaComponent.of_reverseAlpha {r r' : Region}
    (h : (H.reverseAlpha s).SameBetaComponent r r') : H.SameBetaComponent r r' := by
  rw [sameBetaComponent_iff] at h
  induction h with
  | rel _ _ h =>
    obtain ⟨v, rfl, rfl⟩ := h
    by_cases hv : H.alphaCurve v ∈ s
    · simpa [hv] using (H.sameBetaComponent_alphaLeft_alphaRight (H.alphaNext.symm v)).symm
    · simpa [hv] using H.sameBetaComponent_alphaLeft_alphaRight v
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The components of `Σ - β` are unchanged: the two sides of every `α`-segment are. -/
@[simp]
theorem sameBetaComponent_reverseAlpha {r r' : Region} :
    (H.reverseAlpha s).SameBetaComponent r r' ↔ H.SameBetaComponent r r' := by
  refine ⟨SameBetaComponent.of_reverseAlpha H s, fun h => ?_⟩
  rw [← H.reverseAlpha_reverseAlpha_self s] at h
  exact SameBetaComponent.of_reverseAlpha _ s h

variable {H s}

/-- **The `α`-boundary of a periodic domain in the reversed diagram.** On a periodic domain the
coefficient of the `α`-part of the boundary is constant along each `α`-curve, so reversing a curve
changes the sign of its coefficient on every segment. -/
theorem alphaBoundary_reverseAlpha_of_mem_periodicDomains {P : Region → ℤ}
    (hP : P ∈ H.periodicDomains) (v : Point ⊕ Arc) :
    (H.reverseAlpha s).alphaBoundary P v =
      if H.alphaCurve v ∈ s then -H.alphaBoundary P v else H.alphaBoundary P v := by
  obtain ⟨a, ha⟩ := (H.alphaArcBoundary_eq_zero_iff _).mp (H.mem_periodicDomains_iff.mp hP).2.1
  split_ifs with hv
  · rw [alphaBoundary_reverseAlpha_apply_of_mem _ hv, ha, ha, alphaCurve_alphaNext_symm]
  · exact alphaBoundary_reverseAlpha_apply_of_notMem _ hv

/-- **Reversed curves have opposite multiplicities.** When `t c` lies on `c` for each `α`-circle
`c`, the multiplicity of an `α`-curve in the boundary of a periodic domain changes sign when the
curve is reversed, and is unchanged otherwise. -/
theorem alphaMultiplicity_reverseAlpha_of_mem_periodicDomains {t : AlphaCircle → Point}
    (ht : ∀ c, H.alpha (t c) = .inr c) {P : Region → ℤ} (hP : P ∈ H.periodicDomains)
    (c : Arc ⊕ AlphaCircle) :
    (H.reverseAlpha s).alphaMultiplicity t P c =
      if c ∈ s then -H.alphaMultiplicity t P c else H.alphaMultiplicity t P c := by
  have hP' : P ∈ (H.reverseAlpha s).periodicDomains := by rwa [periodicDomains_reverseAlpha]
  obtain ⟨v, rfl⟩ : ∃ v, H.alphaCurve v = c := by
    rcases c with a | c
    exacts [⟨.inr a, H.alphaCurve_inr a⟩, ⟨.inl (t c), (H.alphaCurve_inl _).trans (ht c)⟩]
  have h := (H.reverseAlpha s).alphaBoundary_eq_alphaMultiplicity_alphaCurve (by simpa using ht)
    hP' v
  rw [reverseAlpha_alphaCurve] at h
  rw [← h, ← H.alphaBoundary_eq_alphaMultiplicity_alphaCurve ht hP,
    alphaBoundary_reverseAlpha_of_mem_periodicDomains hP]

end BorderedHeegaardRegionSystem

end TauCeti

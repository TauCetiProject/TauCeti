/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Reverse.Beta
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LowDimTopology.Heegaard.Swap.Basic

/-!
# Reversing the orientations of some `α`-curves

The incidence data `TauCeti.HeegaardRegionSystem` of a pointed Heegaard diagram records an
orientation of every attaching curve. These orientations are auxiliary choices, not part of the
diagram. This file reverses the orientations of the `α`-curves in a finite set `s` of `α`-curve
labels, keeping the other curves as they are (`TauCeti.HeegaardRegionSystem.reverseAlpha`). Along a
curve in `s` the successor becomes the predecessor, `alphaNext.symm`; the arc starting at `p` in the
reversed diagram is the arc of the original diagram ending at `p`, the one starting at
`alphaNext.symm p`, traversed backwards, so its left and right sides are exchanged:

* the region to the left of the arc starting at `p` is `alphaRight (alphaNext.symm p)`;
* the region to the right of the arc starting at `p` is `alphaLeft (alphaNext.symm p)`.

The `β`-curves, the regions and the basepoints are unchanged. The four region labels at a crossing
on a reversed curve stay compatible, with the two local orientations of the crossing exchanged
(`TauCeti.HeegaardRegionSystem.IsCrossingCompatible.reverse_left`). Reversing the curves of `s`
and then those of `t` reverses the curves of the symmetric difference `s ∆ t`
(`TauCeti.HeegaardRegionSystem.reverseAlpha_reverseAlpha`), so reversing twice gives back the
original diagram. Reversing the `α`-curves commutes with reversing all the `β`-curves
(`TauCeti.HeegaardRegionSystem.reverseBeta_reverseAlpha`).

Unlike the `β`-curves of `TauCeti.HeegaardRegionSystem.reverseBeta`, the `α`-curves can be reversed
one at a time. This is what the handle slide of `TauCeti.LowDimTopology.Heegaard.HandleSlide`
requires when the two curves are oriented oppositely along the region of the slide: reversing the
orientation of the curve slid over, `reverseAlpha {α₂}`, orients them the same way.

Nothing of the theory of domains depends on these orientations:

* the generators are the same, as the labels of the intersection points by their curves are
  unchanged (`TauCeti.HeegaardRegionSystem.reverseAlphaGeneratorEquiv`);
* on a reversed curve the `α`-part of the boundary of a domain changes sign and moves to the
  reversed arcs, and the boundary of a `1`-chain is taken along the reversed arcs, so the corner
  condition `∂(∂D ∩ α) = y - x` is unchanged
  (`TauCeti.HeegaardRegionSystem.alphaArcBoundary_reverseAlpha_alphaBoundary`); hence so are the
  domains connecting two generators (`TauCeti.HeegaardRegionSystem.isDomainBetween_reverseAlpha`)
  and the periodic domains (`TauCeti.HeegaardRegionSystem.periodicDomains_reverseAlpha`);
* at a point of a reversed curve the four corners, read along the reversed `α`-curve, are the
  original ones in the opposite order (`TauCeti.HeegaardRegionSystem.cornerRegion_reverseAlpha`),
  so the point measures, the numbers of corners of the regions, the Euler measures and the Maslov
  indices are unchanged (`TauCeti.HeegaardRegionSystem.maslovIndex_reverseAlpha`), and with them
  the periodic Maslov indices, weak and strong admissibility, the relative grading
  (`TauCeti.HeegaardRegionSystem.relativeGrading_reverseAlpha`) and niceness
  (`TauCeti.HeegaardRegionSystem.isNice_reverseAlpha`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.reverseAlpha`: the diagram with the orientations of the
  `α`-curves in `s` reversed.
* `TauCeti.HeegaardRegionSystem.reverseAlphaGeneratorEquiv`: the generators of the two diagrams.

## Main results

* `TauCeti.HeegaardRegionSystem.reverseAlpha_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.reverseAlpha_reverseAlpha_self`,
  `TauCeti.HeegaardRegionSystem.reverseAlpha_empty`: composing reversals.
* `TauCeti.HeegaardRegionSystem.alphaArcBoundary_reverseAlpha_alphaBoundary`: the corner
  condition on the `α`-part of the boundary is unchanged.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.periodicDomains_reverseAlpha`: the domains between two generators
  and the periodic domains are unchanged.
* `TauCeti.HeegaardRegionSystem.maslovIndex_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.relativeGrading_reverseAlpha`: so are the Maslov indices, the
  periodic Maslov indices and the relative grading.
* `TauCeti.HeegaardRegionSystem.weaklyAdmissible_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissibleAt_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.stronglyAdmissible_reverseAlpha`: and the admissibility
  conditions.
* `TauCeti.HeegaardRegionSystem.cornerCount_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.isNice_reverseAlpha`,
  `TauCeti.HeegaardRegionSystem.isNiceAwayFrom_reverseAlpha`: the regions keep their corners, so
  niceness is unchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains),
  §4.2 (admissibility) and §7.3 (handle slides).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

section Crossing

variable {A B R : Type*} {aNext : Equiv.Perm A} {aLeft aRight : A → R} {bNext : Equiv.Perm B}
  {bLeft bRight : B → R} {a₀ : A} {b₀ : B}

/-- Reversing the orientation of the first curve at a compatible crossing keeps it compatible,
with the two local orientations of the crossing exchanged: the arc of the reversed curve starting at
`a` is the arc of the original curve ending at `a`, traversed backwards, so its left and right
regions are those of the original arc starting at `aNext.symm a`, exchanged. -/
theorem IsCrossingCompatible.reverse_left
    (h : IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight a₀ b₀) :
    IsCrossingCompatible aNext.symm (aRight ∘ aNext.symm) (aLeft ∘ aNext.symm) bNext bLeft bRight
      a₀ b₀ :=
  h.swap.reverse_right.swap

end Crossing

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) (s : Finset (Fin n))

/-- **The diagram with the `α`-curves of `s` reversed.** The same curves, regions and basepoints,
with the orientations of the `α`-curves whose labels lie in `s` reversed. At a point `p` of such a
curve the successor is the predecessor `H.alphaNext.symm p`, and the arc starting at `p`, which is
the original arc starting at `H.alphaNext.symm p` traversed backwards, has
`H.alphaRight (H.alphaNext.symm p)` on its left and `H.alphaLeft (H.alphaNext.symm p)` on its
right. The other `α`-curves and all the `β`-curves keep their orientations. -/
def reverseAlpha : HeegaardRegionSystem n Point Region Basepoint where
  toHeegaardIntersectionSystem := H.toHeegaardIntersectionSystem
  alphaNext :=
    { toFun p := if H.alpha p ∈ s then H.alphaNext.symm p else H.alphaNext p
      invFun p := if H.alpha p ∈ s then H.alphaNext p else H.alphaNext.symm p
      left_inv p := by by_cases hp : H.alpha p ∈ s <;> simp [hp]
      right_inv p := by by_cases hp : H.alpha p ∈ s <;> simp [hp] }
  alphaNext_isCycleOn i := by
    by_cases hi : i ∈ s
    · refine (Equiv.Perm.isCycleOn_inv.2 (H.alphaNext_isCycleOn i)).congr fun q hq => ?_
      have hq : H.alpha q ∈ s := by simpa [show H.alpha q = i from hq] using hi
      simp [hq]
    · refine (H.alphaNext_isCycleOn i).congr fun q hq => ?_
      have hq : H.alpha q ∉ s := by simpa [show H.alpha q = i from hq] using hi
      simp [hq]
  betaNext := H.betaNext
  betaNext_isCycleOn := H.betaNext_isCycleOn
  alphaLeft p := if H.alpha p ∈ s then H.alphaRight (H.alphaNext.symm p) else H.alphaLeft p
  alphaRight p := if H.alpha p ∈ s then H.alphaLeft (H.alphaNext.symm p) else H.alphaRight p
  betaLeft := H.betaLeft
  betaRight := H.betaRight
  regionNonempty := H.regionNonempty
  crossingCompatible p := by
    by_cases hp : H.alpha p ∈ s
    · have hp' : H.alpha (H.alphaNext p) ∈ s := by simpa using hp
      have hps : H.alpha (H.alphaNext.symm p) ∈ s := by simpa using hp
      have h := (H.crossingCompatible p).reverse_left
      simp only [isCrossingCompatible_iff, Function.comp_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply] at h ⊢
      simpa [hp, hp', hps] using h
    · have hp' : H.alpha (H.alphaNext.symm p) ∉ s := by simpa using hp
      have h := H.crossingCompatible p
      simp only [isCrossingCompatible_iff] at h ⊢
      simpa [hp, hp'] using h
  regionCovered r := by
    rcases H.regionCovered r with ⟨p, hp | hp | hp | hp⟩ | h
    · by_cases hs : H.alpha p ∈ s
      · refine Or.inl ⟨H.alphaNext p, Or.inr (Or.inl ?_)⟩
        simpa [hs] using hp
      · exact Or.inl ⟨p, Or.inl (by simpa [hs] using hp)⟩
    · by_cases hs : H.alpha p ∈ s
      · refine Or.inl ⟨H.alphaNext p, Or.inl ?_⟩
        simpa [hs] using hp
      · exact Or.inl ⟨p, Or.inr (Or.inl (by simpa [hs] using hp))⟩
    · exact Or.inl ⟨p, Or.inr (Or.inr (Or.inl hp))⟩
    · exact Or.inl ⟨p, Or.inr (Or.inr (Or.inr hp))⟩
    · exact Or.inr h
  basepoint := H.basepoint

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
theorem reverseAlpha_basepoint : (H.reverseAlpha s).basepoint = H.basepoint :=
  (rfl)

variable {H s} in
/-- The components of `Σ - α` do not depend on the orientations of the `α`-curves. -/
@[simp]
theorem sameAlphaComponent_reverseAlpha_iff {r r' : Region} :
    (H.reverseAlpha s).SameAlphaComponent r r' ↔ H.SameAlphaComponent r r' := by
  simp only [sameAlphaComponent_iff, reverseAlpha_betaLeft, reverseAlpha_betaRight]

variable {H s} {p : Point}

/-- On a reversed `α`-curve the successor is the original predecessor. -/
@[simp]
theorem reverseAlpha_alphaNext_of_mem (hp : H.alpha p ∈ s) :
    (H.reverseAlpha s).alphaNext p = H.alphaNext.symm p :=
  ite_eq_left hp

/-- On an `α`-curve which is not reversed the successor is unchanged. -/
@[simp]
theorem reverseAlpha_alphaNext_of_notMem (hp : H.alpha p ∉ s) :
    (H.reverseAlpha s).alphaNext p = H.alphaNext p :=
  ite_eq_right hp

/-- On a reversed `α`-curve the predecessor is the original successor. -/
@[simp]
theorem reverseAlpha_alphaNext_symm_of_mem (hp : H.alpha p ∈ s) :
    (H.reverseAlpha s).alphaNext.symm p = H.alphaNext p :=
  ite_eq_left hp

/-- On an `α`-curve which is not reversed the predecessor is unchanged. -/
@[simp]
theorem reverseAlpha_alphaNext_symm_of_notMem (hp : H.alpha p ∉ s) :
    (H.reverseAlpha s).alphaNext.symm p = H.alphaNext.symm p :=
  ite_eq_right hp

/-- The region to the left of a reversed `α`-arc starting at `p` is the region to the right of the
original arc ending at `p`. -/
@[simp]
theorem reverseAlpha_alphaLeft_of_mem (hp : H.alpha p ∈ s) :
    (H.reverseAlpha s).alphaLeft p = H.alphaRight (H.alphaNext.symm p) :=
  ite_eq_left hp

@[simp]
theorem reverseAlpha_alphaLeft_of_notMem (hp : H.alpha p ∉ s) :
    (H.reverseAlpha s).alphaLeft p = H.alphaLeft p :=
  ite_eq_right hp

/-- The region to the right of a reversed `α`-arc starting at `p` is the region to the left of the
original arc ending at `p`. -/
@[simp]
theorem reverseAlpha_alphaRight_of_mem (hp : H.alpha p ∈ s) :
    (H.reverseAlpha s).alphaRight p = H.alphaLeft (H.alphaNext.symm p) :=
  ite_eq_left hp

@[simp]
theorem reverseAlpha_alphaRight_of_notMem (hp : H.alpha p ∉ s) :
    (H.reverseAlpha s).alphaRight p = H.alphaRight p :=
  ite_eq_right hp

variable (H s)

/-- **Composing reversals.** Reversing the `α`-curves of `s` and then those of `t` reverses the
`α`-curves lying in exactly one of the two sets. -/
theorem reverseAlpha_reverseAlpha (t : Finset (Fin n)) :
    (H.reverseAlpha s).reverseAlpha t = H.reverseAlpha (symmDiff s t) := by
  ext p
  · exact Subsingleton.elim _ _
  all_goals try (by_cases hs : H.alpha p ∈ s <;> by_cases ht : H.alpha p ∈ t)
  all_goals simp [Finset.mem_symmDiff, *]

/-- Reversing no `α`-curve gives back the original diagram. -/
@[simp]
theorem reverseAlpha_empty : H.reverseAlpha ∅ = H := by
  ext p
  · exact Subsingleton.elim _ _
  all_goals simp

/-- **Reversing the same `α`-curves twice** gives back the original diagram. -/
@[simp]
theorem reverseAlpha_reverseAlpha_self : (H.reverseAlpha s).reverseAlpha s = H := by
  rw [reverseAlpha_reverseAlpha, symmDiff_self, Finset.bot_eq_empty, reverseAlpha_empty]

/-- Reversing some `α`-curves commutes with reversing all the `β`-curves. -/
theorem reverseBeta_reverseAlpha :
    (H.reverseAlpha s).reverseBeta = H.reverseBeta.reverseAlpha s := by
  ext p
  · exact Subsingleton.elim _ _
  all_goals try by_cases hp : H.alpha p ∈ s
  all_goals simp [*]

/-! ### Generators -/

/-- **The generators of the reversed diagram** are those of the original one: the curve labels of
the intersection points are unchanged. -/
def reverseAlphaGeneratorEquiv : H.Generator ≃ (H.reverseAlpha s).Generator :=
  Equiv.refl _

@[simp]
theorem reverseAlphaGeneratorEquiv_fst (x : H.Generator) :
    (H.reverseAlphaGeneratorEquiv s x).1 = x.1 :=
  (rfl)

/-- The point of the generator of the reversed diagram on the `α`-curve `i` is that of `x`. -/
@[simp]
theorem coe_reverseAlphaGeneratorEquiv_snd_apply (x : H.Generator) (i : Fin n) :
    ((H.reverseAlphaGeneratorEquiv s x).2 i : Point) = x.2 i :=
  (rfl)

@[simp]
theorem reverseAlphaGeneratorEquiv_symm_fst (y : (H.reverseAlpha s).Generator) :
    ((H.reverseAlphaGeneratorEquiv s).symm y).1 = y.1 :=
  (rfl)

@[simp]
theorem coe_reverseAlphaGeneratorEquiv_symm_snd_apply (y : (H.reverseAlpha s).Generator)
    (i : Fin n) : (((H.reverseAlphaGeneratorEquiv s).symm y).2 i : Point) = y.2 i :=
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

variable {H s}

/-- The coefficient of the `α`-part of the boundary of a domain on the reversed arc starting at
`p` is minus its coefficient on the original arc ending at `p`. -/
theorem alphaBoundary_reverseAlpha_apply_of_mem (D : Region → ℤ) (hp : H.alpha p ∈ s) :
    (H.reverseAlpha s).alphaBoundary D p = -H.alphaBoundary D (H.alphaNext.symm p) := by
  simp only [alphaBoundary_apply, reverseAlpha_alphaLeft_of_mem hp,
    reverseAlpha_alphaRight_of_mem hp]
  abel

/-- The coefficient of the `α`-part of the boundary of a domain on an arc which is not reversed is
unchanged. -/
theorem alphaBoundary_reverseAlpha_apply_of_notMem (D : Region → ℤ) (hp : H.alpha p ∉ s) :
    (H.reverseAlpha s).alphaBoundary D p = H.alphaBoundary D p := by
  simp [hp]

/-- The boundary of a `1`-chain at a point of a reversed `α`-curve: the reversed arc starting at
`q` ends at `H.alphaNext.symm q`, and the one ending at `q` starts at `H.alphaNext q`. -/
theorem alphaArcBoundary_reverseAlpha_apply_of_mem (c : Point → ℤ) {q : Point}
    (hq : H.alpha q ∈ s) : (H.reverseAlpha s).alphaArcBoundary c q = c (H.alphaNext q) - c q := by
  simp [hq]

/-- The boundary of a `1`-chain at a point of an `α`-curve which is not reversed is unchanged. -/
theorem alphaArcBoundary_reverseAlpha_apply_of_notMem (c : Point → ℤ) {q : Point}
    (hq : H.alpha q ∉ s) : (H.reverseAlpha s).alphaArcBoundary c q = H.alphaArcBoundary c q := by
  simp [hq]

variable (H s)

/-- **The corner condition on the `α`-part of the boundary is unchanged.** On a reversed curve,
reversing the arcs changes the sign of the `α`-part of the boundary of a domain and the sign of the
boundary of each arc, so the boundary of the `α`-part of the boundary is the same. -/
@[simp]
theorem alphaArcBoundary_reverseAlpha_alphaBoundary (D : Region → ℤ) :
    (H.reverseAlpha s).alphaArcBoundary ((H.reverseAlpha s).alphaBoundary D) =
      H.alphaArcBoundary (H.alphaBoundary D) := by
  funext q
  by_cases hq : H.alpha q ∈ s
  · rw [alphaArcBoundary_reverseAlpha_apply_of_mem _ hq,
      alphaBoundary_reverseAlpha_apply_of_mem _ (by simpa using hq),
      alphaBoundary_reverseAlpha_apply_of_mem _ hq, Equiv.symm_apply_apply, alphaArcBoundary_apply]
    abel
  · rw [alphaArcBoundary_reverseAlpha_apply_of_notMem _ hq, alphaArcBoundary_apply,
      alphaArcBoundary_apply, alphaBoundary_reverseAlpha_apply_of_notMem _ hq,
      alphaBoundary_reverseAlpha_apply_of_notMem _ (by simpa using hq)]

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
  simp only [mem_periodicDomains_iff, reverseAlpha_basepoint,
    alphaArcBoundary_reverseAlpha_alphaBoundary, betaBoundary_reverseAlpha,
    betaArcBoundary_reverseAlpha]

/-- The reversed diagram is weakly admissible exactly when the original one is. -/
@[simp]
theorem weaklyAdmissible_reverseAlpha :
    (H.reverseAlpha s).WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp only [weaklyAdmissible_iff, periodicDomains_reverseAlpha]

/-! ### Point measures and Maslov indices -/

/-- **The corners at a point of the reversed diagram.** At a point of a reversed curve, the corners
read along the reversed `α`-curve are the original ones in the opposite order; at a point of
another curve they are unchanged. -/
theorem cornerRegion_reverseAlpha (p : Point) :
    (H.reverseAlpha s).cornerRegion p =
      if H.alpha p ∈ s then H.cornerRegion p ∘ Fin.rev else H.cornerRegion p := by
  by_cases hp : H.alpha p ∈ s
  · rw [ite_eq_left hp]
    funext k
    fin_cases k <;> simp [cornerRegion_eq, hp]
  · rw [ite_eq_right hp]
    funext k
    fin_cases k <;> simp [cornerRegion_eq, hp]

/-- The sum of a function over the corners at a point is unchanged in the reversed diagram. -/
private theorem sum_cornerRegion_reverseAlpha {M : Type*} [AddCommMonoid M] (g : Region → M)
    (p : Point) : ∑ k, g ((H.reverseAlpha s).cornerRegion p k) = ∑ k, g (H.cornerRegion p k) := by
  rw [cornerRegion_reverseAlpha]
  split_ifs
  · exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => by simp
  · rfl

/-- The reversed diagram has the same point measures. -/
@[simp]
theorem pointMeasure_reverseAlpha : (H.reverseAlpha s).pointMeasure = H.pointMeasure :=
  AddMonoidHom.ext fun D => funext fun p => by
    rw [pointMeasure_apply_eq_sum, pointMeasure_apply_eq_sum,
      sum_cornerRegion_reverseAlpha H s (fun r => (D r : ℚ))]

/-- The generator of the reversed diagram has the same point measures. -/
@[simp]
theorem generatorPointMeasure_reverseAlpha (x : H.Generator) :
    (H.reverseAlpha s).generatorPointMeasure (H.reverseAlphaGeneratorEquiv s x) =
      H.generatorPointMeasure x :=
  AddMonoidHom.ext fun D => by simp [generatorPointMeasure_apply]

section Nice

variable [Fintype Point] [DecidableEq Region]

/-- The regions keep their corners. -/
@[simp]
theorem cornerCount_reverseAlpha : (H.reverseAlpha s).cornerCount = H.cornerCount := by
  funext r
  rw [← Nat.cast_inj (R := ℤ), cornerCount_eq_sum_sum, cornerCount_eq_sum_sum]
  exact Finset.sum_congr rfl fun p _ =>
    sum_cornerRegion_reverseAlpha H s (fun r' => if r' = r then (1 : ℤ) else 0) p

variable {χ : Region → ℤ}

/-- The reversed diagram is nice exactly when the original one is. -/
@[simp]
theorem isNice_reverseAlpha : (H.reverseAlpha s).IsNice χ ↔ H.IsNice χ := by
  simp [isNice_iff]

/-- The reversed diagram is nice away from a region exactly when the original one is. -/
@[simp]
theorem isNiceAwayFrom_reverseAlpha {r₀ : Region} :
    (H.reverseAlpha s).IsNiceAwayFrom χ r₀ ↔ H.IsNiceAwayFrom χ r₀ := by
  simp [isNiceAwayFrom_iff]

end Nice

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The reversed diagram has the same Euler measures. -/
@[simp]
theorem eulerMeasure_reverseAlpha (χ : Region → ℤ) :
    (H.reverseAlpha s).eulerMeasure χ = H.eulerMeasure χ :=
  AddMonoidHom.ext fun D => by
    rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
      pointMeasure_reverseAlpha]

/-- **The Maslov indices of the reversed diagram.** At the same generators, a domain has the same
Maslov index in the two diagrams. -/
@[simp]
theorem maslovIndex_reverseAlpha (χ : Region → ℤ) (x y : H.Generator) :
    (H.reverseAlpha s).maslovIndex χ (H.reverseAlphaGeneratorEquiv s x)
      (H.reverseAlphaGeneratorEquiv s y) = H.maslovIndex χ x y :=
  AddMonoidHom.ext fun D => by
    simp only [maslovIndex_apply, eulerMeasure_reverseAlpha, generatorPointMeasure_reverseAlpha]

/-- The periodic Maslov indices at a generator are unchanged. -/
@[simp]
theorem periodicMaslovIndices_reverseAlpha (χ : Region → ℤ) (x : H.Generator) :
    (H.reverseAlpha s).periodicMaslovIndices χ (H.reverseAlphaGeneratorEquiv s x) =
      H.periodicMaslovIndices χ x := by
  simp only [periodicMaslovIndices_def, periodicDomains_reverseAlpha, maslovIndex_reverseAlpha]

/-- **The relative grading of the reversed diagram.** Two generators have the same relative grading
in the two diagrams, since they are joined by the same domains, with the same Maslov indices. -/
@[simp]
theorem relativeGrading_reverseAlpha [Fintype Basepoint] (χ : Region → ℤ) (x y : H.Generator) :
    (H.reverseAlpha s).relativeGrading χ (H.reverseAlphaGeneratorEquiv s x)
      (H.reverseAlphaGeneratorEquiv s y) = H.relativeGrading χ x y :=
  relativeGrading_eq_of_isDomainBetween_eq
    (funext fun _ => propext (H.isDomainBetween_reverseAlpha s))
    fun _ => by rw [maslovIndex_reverseAlpha, reverseAlpha_basepoint]

variable {χ : Region → ℤ} {x : H.Generator}

/-- The reversed diagram is weakly admissible at a generator exactly when the original one is. -/
@[simp]
theorem weaklyAdmissibleAt_reverseAlpha :
    (H.reverseAlpha s).WeaklyAdmissibleAt χ (H.reverseAlphaGeneratorEquiv s x) ↔
      H.WeaklyAdmissibleAt χ x := by
  simp only [weaklyAdmissibleAt_iff, periodicDomains_reverseAlpha, maslovIndex_reverseAlpha]

/-- The reversed diagram is strongly admissible at a generator exactly when the original one is. -/
@[simp]
theorem stronglyAdmissible_reverseAlpha :
    (H.reverseAlpha s).StronglyAdmissible χ (H.reverseAlphaGeneratorEquiv s x) ↔
      H.StronglyAdmissible χ x := by
  simp only [stronglyAdmissible_iff, periodicDomains_reverseAlpha, maslovIndex_reverseAlpha]

end HeegaardRegionSystem

end TauCeti

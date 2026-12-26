/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Domain
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Opposite
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.Reverse.Differential

/-!
# The hat differential after a handle slide

Slide the `α`-curve `α₁` through `a` over the `α`-curve `α₂` through `c` along an arc through the
region `R = H.alphaLeft a` (`TauCeti.HeegaardRegionSystem.handleSlide`). Every domain of the new
diagram between two old generators is the transport `TauCeti.HeegaardRegionSystem.handleSlideDomain`
of a domain `E` of the old diagram, with the same multiplicities at the basepoints and the same
Maslov index (`TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlide_iff`,
`TauCeti.HeegaardRegionSystem.maslovIndex_handleSlide_handleSlideDomain`). The transport keeps
the multiplicities of `E` on the old regions and puts `E(R) ≥ 0` on the bigon cut off from `R`, but
on the strip along the `α₂`-arc starting at `q ≠ c` it puts `E(R_q) - ∂E(a)`, where `R_q` is the
region to the right of that arc and `∂E(a)` is the coefficient of the boundary of `E` on the
`α`-arc starting at `a`. This can be negative while `E` is not.

So the domains counted by the hat differential of the new diagram between two old generators are
the transports of the domains counted in the old diagram with `∂E(a) ≤ E(R_q)` for every `q ≠ c`
on `α₂` (`TauCeti.HeegaardRegionSystem.hatDomains_handleSlide`), and the coefficient of the hat
differential is the number of the latter modulo two
(`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide`). When `R` contains a basepoint every
counted domain vanishes on `R`, so `∂E(a) ≤ 0`, and the coefficients of the hat differential
between old generators are unchanged
(`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide_of_mem_range_basepoint`).

The same holds for the handle slide over a curve oriented oppositely along the region of the slide
(`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`), with `R_q` replaced by the region
`H.alphaLeft (H.alphaNext.symm q)` to the left of the `α₂`-arc ending at `q ≠ c`
(`TauCeti.HeegaardRegionSystem.hatDomains_oppositeHandleSlide` and
`TauCeti.HeegaardRegionSystem.hatCoefficient_oppositeHandleSlide`).

These coefficients are the part of the hat complex of the new diagram among old generators; the
generators using the copies of the points of `α₂` are treated in
`TauCeti.LowDimTopology.Heegaard.HandleSlide.NewGenerator`. Between any two generators, old or new,
the counted domains and the coefficients after a handle slide over an oppositely oriented curve are
those of the handle slide of the diagram with that curve reversed, under the identification of
generators `TauCeti.HeegaardRegionSystem.oppositeHandleSlideGeneratorEquiv`, since reversing an
`α`-curve does not change them (`TauCeti.HeegaardRegionSystem.hatDomains_reverseAlpha`).

## Main results

* `TauCeti.HeegaardRegionSystem.handleSlideDomain_nonneg_iff`: a transported domain is nonnegative
  exactly when the original domain is nonnegative and `∂E(a) ≤ E(R_q)` for every `q ≠ c` on `α₂`.
* `TauCeti.HeegaardRegionSystem.hatDomains_handleSlide` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide`: the counted domains and the
  coefficients of the hat differential between old generators after a handle slide.
* `TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide_of_forall` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide_of_mem_range_basepoint`: the
  coefficients are unchanged when every counted domain satisfies these inequalities, in particular
  when `R` contains a basepoint.
* `TauCeti.HeegaardRegionSystem.hatDomains_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv`
  and `hatCoefficient_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv` in the same namespace:
  the counted domains and the coefficients after a handle slide over an oppositely oriented curve
  are those of the handle slide of the diagram with that curve reversed, between any two generators.
* `TauCeti.HeegaardRegionSystem.handleSlideDomain_reverseAlpha_nonneg_iff`,
  `TauCeti.HeegaardRegionSystem.hatDomains_oppositeHandleSlide`,
  `TauCeti.HeegaardRegionSystem.hatCoefficient_oppositeHandleSlide`,
  `TauCeti.HeegaardRegionSystem.hatCoefficient_oppositeHandleSlide_of_forall` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_oppositeHandleSlide_of_mem_range_basepoint`: the
  same for the handle slide over a curve oriented oppositely along the region of the slide.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the hat chain complex) and §7.3
  (handle slide invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and §7 (invariance under nice moves).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Nonneg

variable [DecidableEq Point]

variable (H) in
/-- A domain transported along a handle slide is nonnegative exactly when the original domain `E`
is nonnegative and its multiplicity `E(R_q) - ∂E(a)` on the strip along each `α₂`-arc starting at
`q ≠ c` is nonnegative: the coefficient `∂E(a)` of the boundary of `E` on the `α`-arc starting at
`a` is at most the multiplicity of `E` on the region `R_q` to the right of the arc starting at
`q`. -/
theorem handleSlideDomain_nonneg_iff (a c : Point) {E : Region → ℤ} :
    0 ≤ H.handleSlideDomain a c E ↔
      0 ≤ E ∧ ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q) := by
  refine ⟨fun h => ⟨fun r => by simpa using h (Sum.inl r), fun q hq hqc => ?_⟩,
    fun ⟨h0, h⟩ => ?_⟩
  · have hq' := h (Sum.inr ⟨q, hq⟩)
    rw [Pi.zero_apply, H.handleSlideDomain_inr_of_ne (q := ⟨q, hq⟩) _ hqc] at hq'
    linarith
  · rintro (r | ⟨q, hq⟩)
    · simpa using h0 r
    · by_cases hqc : q = c
      · subst hqc
        simpa using h0 (H.alphaLeft a)
      · rw [Pi.zero_apply, H.handleSlideDomain_inr_of_ne (q := ⟨q, hq⟩) _ hqc]
        linarith [h q hq hqc]

end Nonneg

section Same

variable [DecidableEq Point] [Fintype Point] [DecidableEq Region] [Fintype Region] {a c : Point}
  (h : H.IsHandleSlideArc a c)

/-- **The counted domains after a handle slide.** The domains counted by the hat differential of
the new diagram between two old generators are the transports of the domains `E` counted in the
old diagram whose boundary has coefficient `∂E(a)` on the `α`-arc starting at `a` at most the
multiplicity `E(R_q)` to the right of every `α₂`-arc starting at a point `q ≠ c`. -/
theorem hatDomains_handleSlide (χ : Region → ℤ) (x y : H.Generator) :
    (H.handleSlide h).hatDomains (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      H.handleSlideDomain a c '' {E ∈ H.hatDomains χ x y |
        ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)} := by
  rw [hatDomains_eq_image_of_isDomainBetween_iff (H.handleSlideDomain a c)
    (fun _ => isDomainBetween_handleSlide_handleSlideDomain_iff h)
    (fun _ hE => ⟨_, ((isDomainBetween_handleSlide_iff h).mp hE).1.symm⟩)
    (fun _ _ => by simp) (fun E _ => maslovIndex_handleSlide_handleSlideDomain h χ x y E)
    (fun _ hE => ((H.handleSlideDomain_nonneg_iff a c).mp hE).1)]
  congr 1
  ext E
  exact and_congr_right fun hE =>
    (H.handleSlideDomain_nonneg_iff a c).trans (and_iff_right (mem_hatDomains_iff.mp hE).2.2.1)

/-- **The coefficients of the hat differential after a handle slide.** The coefficient of an old
generator `y` in the hat differential of an old generator `x` in the new diagram is the number,
modulo two, of the domains `E` counted from `x` to `y` in the old diagram with `∂E(a) ≤ E(R_q)` for
every `q ≠ c` on `α₂`. -/
theorem hatCoefficient_handleSlide (χ : Region → ℤ) (x y : H.Generator) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      {E ∈ H.hatDomains χ x y |
        ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)}.ncard := by
  rw [hatCoefficient_def, hatDomains_handleSlide,
    Set.ncard_image_of_injective _ (H.handleSlideDomain_injective a c)]

/-- A handle slide does not change the coefficient of the hat differential between two old
generators when every domain `E` counted between them satisfies `∂E(a) ≤ E(R_q)` for every
`q ≠ c` on `α₂`. -/
theorem hatCoefficient_handleSlide_of_forall {χ : Region → ℤ} {x y : H.Generator}
    (hE : ∀ E ∈ H.hatDomains χ x y,
      ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) = H.hatCoefficient χ x y := by
  rw [hatCoefficient_handleSlide, hatCoefficient_def, Set.sep_eq_self_iff_mem_true.mpr hE]

/-- **A handle slide along an arc through a basepoint region does not change the hat differential
between old generators.** When the region `R = H.alphaLeft a` through which `α₁` is slid contains
a basepoint, the coefficient of an old generator `y` in the hat differential of an old generator
`x` is the same in the new diagram as in the old one. -/
theorem hatCoefficient_handleSlide_of_mem_range_basepoint {χ : Region → ℤ}
    (hR : H.alphaLeft a ∈ Set.range H.basepoint) (x y : H.Generator) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) = H.hatCoefficient χ x y :=
  hatCoefficient_handleSlide_of_forall h fun _ hE _ _ _ =>
    alphaBoundary_le_of_mem_hatDomains hE hR _

end Same

section Opposite

variable [DecidableEq Point] {a c : Point}

variable (H) in
/-- A domain transported along the handle slide over a curve oriented oppositely along the region
of the slide is nonnegative exactly when the original domain `E` is nonnegative and its
multiplicity `E(R'_q) - ∂E(a)` on the strip along each `α₂`-arc ending at `q ≠ c` is nonnegative,
where `R'_q` is the region to the left of that arc. -/
theorem handleSlideDomain_reverseAlpha_nonneg_iff (ha : H.alpha a ≠ H.alpha c) {E : Region → ℤ} :
    0 ≤ (H.reverseAlpha {H.alpha c}).handleSlideDomain a c E ↔
      0 ≤ E ∧ ∀ q, H.alpha q = H.alpha c → q ≠ c →
        H.alphaBoundary E a ≤ E (H.alphaLeft (H.alphaNext.symm q)) := by
  have ha' : H.alpha a ∉ ({H.alpha c} : Finset (Fin n)) := by simpa using ha
  simp only [(H.reverseAlpha {H.alpha c}).handleSlideDomain_nonneg_iff a c, reverseAlpha_alpha,
    alphaBoundary_reverseAlpha_apply_of_notMem _ ha']
  refine and_congr_right' (forall_congr' fun q => forall_congr' fun hq => ?_)
  rw [reverseAlpha_alphaRight_of_mem (Finset.mem_singleton.mpr hq)]

variable [Fintype Point] [DecidableEq Region] [Fintype Region]
  (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c)

/-- The domains counted in the new diagram between two generators are those counted in the handle
slide of the diagram with `α₂` reversed. -/
@[simp]
theorem hatDomains_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv
    (χ' : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ)
    (g g' : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator) :
    (H.oppositeHandleSlide h).hatDomains χ' (H.oppositeHandleSlideGeneratorEquiv h g)
        (H.oppositeHandleSlideGeneratorEquiv h g') =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).hatDomains χ' g g' := by
  rw [← ((H.reverseAlpha {H.alpha c}).handleSlide h).hatDomains_reverseAlpha {H.alpha c}]
  congr 1
  exacts [H.oppositeHandleSlide_def h, H.oppositeHandleSlideGeneratorEquiv_heq h g,
    H.oppositeHandleSlideGeneratorEquiv_heq h g']

/-- The coefficients of the hat differential of the new diagram are those of the handle slide of the
diagram with `α₂` reversed. -/
@[simp]
theorem hatCoefficient_oppositeHandleSlide_oppositeHandleSlideGeneratorEquiv
    (χ' : Region ⊕
      {q // (H.reverseAlpha {H.alpha c}).alpha q = (H.reverseAlpha {H.alpha c}).alpha c} → ℤ)
    (g g' : ((H.reverseAlpha {H.alpha c}).handleSlide h).Generator) :
    (H.oppositeHandleSlide h).hatCoefficient χ' (H.oppositeHandleSlideGeneratorEquiv h g)
        (H.oppositeHandleSlideGeneratorEquiv h g') =
      ((H.reverseAlpha {H.alpha c}).handleSlide h).hatCoefficient χ' g g' := by
  rw [← ((H.reverseAlpha {H.alpha c}).handleSlide h).hatCoefficient_reverseAlpha {H.alpha c}]
  congr 1
  exacts [H.oppositeHandleSlide_def h, H.oppositeHandleSlideGeneratorEquiv_heq h g,
    H.oppositeHandleSlideGeneratorEquiv_heq h g']

/-- **The counted domains after a handle slide over an oppositely oriented curve.** The domains
counted by the hat differential of the new diagram between two old generators are the transports
of the domains `E` counted in the old diagram whose boundary has coefficient `∂E(a)` on the
`α`-arc starting at `a` at most the multiplicity `E(R'_q)` to the left of every `α₂`-arc ending at
a point `q ≠ c`. -/
theorem hatDomains_oppositeHandleSlide (χ : Region → ℤ) (x y : H.Generator) :
    (H.oppositeHandleSlide h).hatDomains (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) =
      (H.reverseAlpha {H.alpha c}).handleSlideDomain a c '' {E ∈ H.hatDomains χ x y |
        ∀ q, H.alpha q = H.alpha c → q ≠ c →
          H.alphaBoundary E a ≤ E (H.alphaLeft (H.alphaNext.symm q))} := by
  have ha := Finset.notMem_singleton.mp h.alpha_notMem_singleton
  rw [hatDomains_eq_image_of_isDomainBetween_iff
    ((H.reverseAlpha {H.alpha c}).handleSlideDomain a c)
    (fun _ => H.isDomainBetween_oppositeHandleSlide_handleSlideDomain_iff)
    (fun _ hE => ⟨_, (H.isDomainBetween_oppositeHandleSlide_iff.mp hE).1.symm⟩)
    (fun _ _ => by simp [oppositeHandleSlide_basepoint])
    (fun E _ => H.maslovIndex_oppositeHandleSlide_handleSlideDomain h χ x y E)
    (fun _ hE => ((H.handleSlideDomain_reverseAlpha_nonneg_iff ha).mp hE).1)]
  congr 1
  ext E
  exact and_congr_right fun hE => (H.handleSlideDomain_reverseAlpha_nonneg_iff ha).trans
    (and_iff_right (mem_hatDomains_iff.mp hE).2.2.1)

/-- **The coefficients of the hat differential after a handle slide over an oppositely oriented
curve.** The coefficient of an old generator `y` in the hat differential of an old generator `x` in
the new diagram is the number, modulo two, of the domains `E` counted from `x` to `y` in the old
diagram with `∂E(a) ≤ E(R'_q)` for every `q ≠ c` on `α₂`. -/
theorem hatCoefficient_oppositeHandleSlide (χ : Region → ℤ) (x y : H.Generator) :
    (H.oppositeHandleSlide h).hatCoefficient (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) =
      {E ∈ H.hatDomains χ x y | ∀ q, H.alpha q = H.alpha c → q ≠ c →
        H.alphaBoundary E a ≤ E (H.alphaLeft (H.alphaNext.symm q))}.ncard := by
  rw [hatCoefficient_def, hatDomains_oppositeHandleSlide,
    Set.ncard_image_of_injective _ ((H.reverseAlpha {H.alpha c}).handleSlideDomain_injective a c)]

/-- A handle slide over an oppositely oriented curve does not change the coefficient of the hat
differential between two old generators when every domain `E` counted between them satisfies
`∂E(a) ≤ E(R'_q)` for every `q ≠ c` on `α₂`. -/
theorem hatCoefficient_oppositeHandleSlide_of_forall {χ : Region → ℤ} {x y : H.Generator}
    (hE : ∀ E ∈ H.hatDomains χ x y, ∀ q, H.alpha q = H.alpha c → q ≠ c →
      H.alphaBoundary E a ≤ E (H.alphaLeft (H.alphaNext.symm q))) :
    (H.oppositeHandleSlide h).hatCoefficient (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) = H.hatCoefficient χ x y := by
  rw [hatCoefficient_oppositeHandleSlide, hatCoefficient_def, Set.sep_eq_self_iff_mem_true.mpr hE]

/-- **A handle slide over an oppositely oriented curve, along an arc through a basepoint region,
does not change the hat differential between old generators.** When the region `R = H.alphaLeft a`
through which `α₁` is slid contains a basepoint, the coefficient of an old generator `y` in the hat
differential of an old generator `x` is the same in the new diagram as in the old one. -/
theorem hatCoefficient_oppositeHandleSlide_of_mem_range_basepoint {χ : Region → ℤ}
    (hR : H.alphaLeft a ∈ Set.range H.basepoint) (x y : H.Generator) :
    (H.oppositeHandleSlide h).hatCoefficient (Sum.elim χ 1) (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) = H.hatCoefficient χ x y :=
  hatCoefficient_oppositeHandleSlide_of_forall h fun _ hE _ _ _ =>
    alphaBoundary_le_of_mem_hatDomains hE hR _

end Opposite

end HeegaardRegionSystem

end TauCeti

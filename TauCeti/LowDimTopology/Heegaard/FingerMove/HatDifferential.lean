/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# The hat differential between old generators after a finger move

A finger move (`TauCeti.HeegaardRegionSystem.fingerMove`) pushes a finger of the `α`-arc starting
at `a = P.alphaStart` through the region `R = H.alphaLeft a` to its left and across a `β`-arc into
the region `R'` beyond it. Every domain of the new diagram between two old generators is the
transport `TauCeti.HeegaardRegionSystem.fingerMoveDomain` of a domain `D` of the old diagram, with
the same multiplicities at the basepoints and the same Maslov index
(`TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_iff`,
`TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_fingerMoveDomain`). The transport keeps the
multiplicities of `D` on the old regions and puts `D(R) ≥ 0` on the piece cut off from `R`, but on
the tip of the finger it puts `D(R') - ∂D(a)`, where `∂D(a) = D(R) - D(S)` is the coefficient of
the boundary of `D` on the `α`-arc of the finger and `S = H.alphaRight a` is the region inside the
finger. This can be negative while `D` is not.

So the domains counted by the hat differential of the new diagram between two old generators are
the transports of the domains counted in the old diagram with `∂D(a) ≤ D(R')`
(`TauCeti.HeegaardRegionSystem.hatDomains_fingerMove`), and the coefficient of the hat
differential is the number of the latter modulo two
(`TauCeti.HeegaardRegionSystem.hatCoefficient_fingerMove`). A finger move can therefore only lose
counted domains between old generators. It loses none when the finger leaves the `α`-curve into a
region containing a basepoint: every counted domain then vanishes on `R`, so `∂D(a) = -D(S) ≤ 0`,
and the coefficients of the hat differential between old generators are unchanged
(`TauCeti.HeegaardRegionSystem.hatCoefficient_fingerMove_of_mem_range_basepoint`). The same holds
for the finger move across a `β`-arc having the finger on its left
(`TauCeti.HeegaardRegionSystem.leftFingerMove`), for which the region beyond the `β`-arc is the
region to the right of the `β`-arc ending at `P.betaStart`.

These coefficients are the part of the hat complex of the new diagram among old generators. The
new generators, which use the two new intersection points, are joined by the tip of the finger,
and cancelling them is what identifies the hat homology of the two diagrams in the isotopy
invariance of Ozsváth and Szabó and in the nice-move invariance of Ozsváth, Stipsicz and Szabó.
Only part of this is formalized. The module
`TauCeti.LowDimTopology.Heegaard.FingerMove.Cancellation` cancels the new generators for a weakly
admissible diagram, and the module
`TauCeti.LowDimTopology.Heegaard.FingerMove.Invariance` identifies the result with the original
hat complex when the finger leaves into a region containing a basepoint, or into a bigon when the
new diagram is nice.

## Main results

* `TauCeti.HeegaardRegionSystem.fingerMoveDomain_nonneg_iff`: a transported domain is nonnegative
  exactly when the original domain is nonnegative and `∂D(a) ≤ D(R')`.
* `TauCeti.HeegaardRegionSystem.hatDomains_fingerMove` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_fingerMove`: the counted domains and the
  coefficients of the hat differential between old generators after a finger move.
* `TauCeti.HeegaardRegionSystem.hatCoefficient_fingerMove_of_forall` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_fingerMove_of_mem_range_basepoint`: the coefficients
  are unchanged when every counted domain satisfies `∂D(a) ≤ D(R')`, in particular when `R`
  contains a basepoint.
* `TauCeti.HeegaardRegionSystem.hatDomains_leftFingerMove`,
  `TauCeti.HeegaardRegionSystem.hatCoefficient_leftFingerMove`,
  `TauCeti.HeegaardRegionSystem.hatCoefficient_leftFingerMove_of_forall` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_leftFingerMove_of_mem_range_basepoint`: the same
  for the finger move across a `β`-arc having the finger on its left.
* `TauCeti.HeegaardRegionSystem.hatDomains_leftFingerMove_leftFingerMoveGeneratorEquiv` and
  `TauCeti.HeegaardRegionSystem.hatCoefficient_leftFingerMove_leftFingerMoveGeneratorEquiv`: the
  hat differential of the finger move across a `β`-arc having the finger on its left, between any
  two of its generators, is that of the finger move of the diagram with the `β`-curves reversed.
* `TauCeti.HeegaardRegionSystem.domLCongr_comp_hatDifferential_leftFingerMove` and
  `TauCeti.HeegaardRegionSystem.hatDifferential_reverseBeta_fingerMove_comp_self_eq_zero`: the
  resulting identification of the two hat differentials, and of whether they square to zero.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the hat chain complex) and §7.3
  (isotopy invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.3 (nice isotopies) and §7 (invariance under nice moves).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Nonneg

variable (H) in
/-- A domain transported along a finger move is nonnegative exactly when the original domain `D`
is nonnegative and its multiplicity `D(R') - ∂D(a)` on the tip of the finger is nonnegative: the
coefficient `∂D(a)` of the boundary of `D` on the `α`-arc of the finger is at most the
multiplicity of `D` on the region `R'` beyond the `β`-arc. -/
theorem fingerMoveDomain_nonneg_iff (P : FingerPath Point) {D : Region → ℤ} :
    0 ≤ H.fingerMoveDomain P D ↔
      0 ≤ D ∧ H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.betaStart) := by
  refine ⟨fun h => ⟨fun r => by simpa using h (Sum.inl r), ?_⟩, fun ⟨h0, h⟩ => ?_⟩
  · have h1 := h (Sum.inr 1)
    rw [Pi.zero_apply, fingerMoveDomain_inr_one_eq_sub_alphaBoundary] at h1
    linarith
  · rintro (r | k)
    · simpa using h0 r
    · fin_cases k
      · simpa using h0 (H.alphaLeft P.alphaStart)
      · simp only [Fin.mk_one, Pi.zero_apply, fingerMoveDomain_inr_one_eq_sub_alphaBoundary]
        linarith [h]

end Nonneg

section Right

variable [DecidableEq Point] [Fintype Point] [DecidableEq Region] [Fintype Region]
  {P : FingerPath Point} (hP : H.IsFingerPath P)

/-- **The counted domains after a finger move.** The domains counted by the hat differential of
the new diagram between two old generators are the transports of the domains `D` counted in the
old diagram whose boundary has coefficient `∂D(a)` on the `α`-arc of the finger at most the
multiplicity `D(R')` beyond the `β`-arc. -/
theorem hatDomains_fingerMove (χ : Region → ℤ) (e : ℤ) (x y : H.Generator) :
    (H.fingerMove hP).hatDomains (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) =
      H.fingerMoveDomain P ''
        {D ∈ H.hatDomains χ x y | H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.betaStart)} := by
  rw [hatDomains_eq_image_of_isDomainBetween_iff (H.fingerMoveDomain P)
    (fun _ => H.isDomainBetween_fingerMove_fingerMoveDomain_iff)
    (fun _ hD => ⟨_, (H.isDomainBetween_fingerMove_iff.mp hD).1.symm⟩)
    (fun _ _ => by simp) (fun D _ => H.maslovIndex_fingerMove_fingerMoveDomain hP χ e x y D)
    (fun _ h => ((H.fingerMoveDomain_nonneg_iff P).mp h).1)]
  congr 1
  ext D
  exact and_congr_right fun hD =>
    (H.fingerMoveDomain_nonneg_iff P).trans (and_iff_right (mem_hatDomains_iff.mp hD).2.2.1)

/-- **The coefficients of the hat differential after a finger move.** The coefficient of an old
generator `y` in the hat differential of an old generator `x` in the new diagram is the number,
modulo two, of the domains `D` counted from `x` to `y` in the old diagram with `∂D(a) ≤ D(R')`. -/
theorem hatCoefficient_fingerMove (χ : Region → ℤ) (e : ℤ) (x y : H.Generator) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) =
      {D ∈ H.hatDomains χ x y |
        H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.betaStart)}.ncard := by
  rw [hatCoefficient_def, hatDomains_fingerMove,
    Set.ncard_image_of_injective _ (H.fingerMoveDomain_injective P)]

/-- A finger move does not change the coefficient of the hat differential between two old
generators when every domain `D` counted between them satisfies `∂D(a) ≤ D(R')`. -/
theorem hatCoefficient_fingerMove_of_forall {χ : Region → ℤ} (e : ℤ) {x y : H.Generator}
    (h : ∀ D ∈ H.hatDomains χ x y, H.alphaBoundary D P.alphaStart ≤ D (H.betaLeft P.betaStart)) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) = H.hatCoefficient χ x y := by
  rw [hatCoefficient_fingerMove, hatCoefficient_def, Set.sep_eq_self_iff_mem_true.mpr h]

/-- **A finger move out of a basepoint region does not change the hat differential between old
generators.** When the region `R` into which the finger leaves the `α`-curve contains a basepoint,
the coefficient of an old generator `y` in the hat differential of an old generator `x` is the same
in the new diagram as in the old one. -/
theorem hatCoefficient_fingerMove_of_mem_range_basepoint {χ : Region → ℤ} (e : ℤ)
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) (x y : H.Generator) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) = H.hatCoefficient χ x y :=
  H.hatCoefficient_fingerMove_of_forall hP e fun _ hD =>
    alphaBoundary_le_of_mem_hatDomains hD hR _

end Right

section Left

variable [DecidableEq Point] [Fintype Point] [DecidableEq Region] [Fintype Region]
  {P : FingerPath Point} (hP : H.reverseBeta.IsFingerPath P)

/-- The domains counted by the hat differential of the new diagram between any two of its
generators are those counted in the finger move of the reversed diagram. -/
@[simp]
theorem hatDomains_leftFingerMove_leftFingerMoveGeneratorEquiv (χ' : Region ⊕ Fin 2 → ℤ)
    (x y : (H.reverseBeta.fingerMove hP).Generator) :
    (H.leftFingerMove hP).hatDomains χ' (H.leftFingerMoveGeneratorEquiv hP x)
        (H.leftFingerMoveGeneratorEquiv hP y) =
      (H.reverseBeta.fingerMove hP).hatDomains χ' x y := by
  ext D
  simp only [mem_hatDomains_iff, isDomainBetween_leftFingerMove_leftFingerMoveGeneratorEquiv,
    maslovIndex_leftFingerMove_leftFingerMoveGeneratorEquiv, leftFingerMove_basepoint,
    fingerMove_basepoint, reverseBeta_basepoint]

/-- The coefficients of the hat differential of the new diagram between any two of its generators
are those of the finger move of the reversed diagram. -/
@[simp]
theorem hatCoefficient_leftFingerMove_leftFingerMoveGeneratorEquiv (χ' : Region ⊕ Fin 2 → ℤ)
    (x y : (H.reverseBeta.fingerMove hP).Generator) :
    (H.leftFingerMove hP).hatCoefficient χ' (H.leftFingerMoveGeneratorEquiv hP x)
        (H.leftFingerMoveGeneratorEquiv hP y) =
      (H.reverseBeta.fingerMove hP).hatCoefficient χ' x y := by
  rw [hatCoefficient_def, hatCoefficient_def,
    hatDomains_leftFingerMove_leftFingerMoveGeneratorEquiv]

/-- Reversing the `β`-curves back intertwines the hat differentials of the finger move of the
reversed diagram and of the finger move across a `β`-arc having the finger on its left. -/
theorem domLCongr_comp_hatDifferential_leftFingerMove (χ' : Region ⊕ Fin 2 → ℤ) :
    (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
        (H.leftFingerMoveGeneratorEquiv hP)).toLinearMap ∘ₗ
        (H.reverseBeta.fingerMove hP).hatDifferential χ' =
      (H.leftFingerMove hP).hatDifferential χ' ∘ₗ
        (Finsupp.domLCongr (H.leftFingerMoveGeneratorEquiv hP)).toLinearMap :=
  (H.leftFingerMoveGeneratorEquiv hP).domLCongr_comp_hatDifferential
    (hatCoefficient_leftFingerMove_leftFingerMoveGeneratorEquiv hP χ')

/-- If the hat differential after a finger move across a `β`-arc having the finger on its left
squares to zero, so does the hat differential after the finger move of the reversed diagram. -/
theorem hatDifferential_reverseBeta_fingerMove_comp_self_eq_zero {χ : Region → ℤ} {e : ℤ}
    (hd : (H.leftFingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) ∘ₗ
      (H.leftFingerMove hP).hatDifferential (H.fingerMoveEuler P χ e) = 0) :
    (H.reverseBeta.fingerMove hP).hatDifferential (H.reverseBeta.fingerMoveEuler P χ e) ∘ₗ
      (H.reverseBeta.fingerMove hP).hatDifferential (H.reverseBeta.fingerMoveEuler P χ e) = 0 := by
  rw [fingerMoveEuler_reverseBeta]
  exact (LinearEquiv.comp_self_eq_zero_iff_of_comp_eq _
    (H.domLCongr_comp_hatDifferential_leftFingerMove hP _)).mp hd

/-- **The counted domains after a finger move across a `β`-arc having the finger on its left.** The
domains counted by the hat differential of the new diagram between two old generators are the
transports of the domains `D` counted in the old diagram with `∂D(a) ≤ D(R')`, where the region
`R'` beyond the `β`-arc is the region to the right of the `β`-arc ending at `P.betaStart`. -/
theorem hatDomains_leftFingerMove (χ : Region → ℤ) (e : ℤ) (x y : H.Generator) :
    (H.leftFingerMove hP).hatDomains (H.fingerMoveEuler P χ e) (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) =
      H.reverseBeta.fingerMoveDomain P '' {D ∈ H.hatDomains χ x y |
        H.alphaBoundary D P.alphaStart ≤ D (H.betaRight (H.betaNext.symm P.betaStart))} := by
  rw [hatDomains_eq_image_of_isDomainBetween_iff (H.reverseBeta.fingerMoveDomain P)
    (fun _ => H.isDomainBetween_leftFingerMove_fingerMoveDomain_iff)
    (fun _ hD => ⟨_, (H.isDomainBetween_leftFingerMove_iff.mp hD).1.symm⟩)
    (fun _ _ => by simp) (fun D _ => H.maslovIndex_leftFingerMove_fingerMoveDomain hP χ e x y D)
    (fun _ h => ((H.reverseBeta.fingerMoveDomain_nonneg_iff P).mp h).1)]
  congr 1
  ext D
  refine and_congr_right fun hD => (H.reverseBeta.fingerMoveDomain_nonneg_iff P).trans ?_
  rw [and_iff_right (mem_hatDomains_iff.mp hD).2.2.1, alphaBoundary_reverseBeta,
    reverseBeta_betaLeft]

/-- **The coefficients of the hat differential after a finger move across a `β`-arc having the
finger on its left.** The coefficient of an old generator `y` in the hat differential of an old
generator `x` in the new diagram is the number, modulo two, of the domains `D` counted from `x` to
`y` in the old diagram with `∂D(a) ≤ D(R')`. -/
theorem hatCoefficient_leftFingerMove (χ : Region → ℤ) (e : ℤ) (x y : H.Generator) :
    (H.leftFingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
      {D ∈ H.hatDomains χ x y |
        H.alphaBoundary D P.alphaStart ≤ D (H.betaRight (H.betaNext.symm P.betaStart))}.ncard := by
  rw [hatCoefficient_def, hatDomains_leftFingerMove,
    Set.ncard_image_of_injective _ (H.reverseBeta.fingerMoveDomain_injective P)]

/-- A finger move across a `β`-arc having the finger on its left does not change the coefficient
of the hat differential between two old generators when every domain `D` counted between them
satisfies `∂D(a) ≤ D(R')`. -/
theorem hatCoefficient_leftFingerMove_of_forall {χ : Region → ℤ} (e : ℤ) {x y : H.Generator}
    (h : ∀ D ∈ H.hatDomains χ x y,
      H.alphaBoundary D P.alphaStart ≤ D (H.betaRight (H.betaNext.symm P.betaStart))) :
    (H.leftFingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
      H.hatCoefficient χ x y := by
  rw [hatCoefficient_leftFingerMove, hatCoefficient_def, Set.sep_eq_self_iff_mem_true.mpr h]

/-- A finger move across a `β`-arc having the finger on its left, out of a region containing a
basepoint, does not change the coefficients of the hat differential between old generators. -/
theorem hatCoefficient_leftFingerMove_of_mem_range_basepoint {χ : Region → ℤ} (e : ℤ)
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) (x y : H.Generator) :
    (H.leftFingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
      H.hatCoefficient χ x y :=
  H.hatCoefficient_leftFingerMove_of_forall hP e fun _ hD =>
    alphaBoundary_le_of_mem_hatDomains hD hR _

end Left

end HeegaardRegionSystem

end TauCeti

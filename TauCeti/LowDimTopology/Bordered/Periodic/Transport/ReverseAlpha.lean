/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Periodic.Transport
public import TauCeti.LowDimTopology.Bordered.Reverse.Alpha

/-!
# Periodic transports along reversals of `α`-curves, and winding upwards

The admissibility criteria of `TauCeti.LowDimTopology.Bordered.Winding`, restated along periodic
transports in `TauCeti.LowDimTopology.Bordered.Periodic.Transport`, ask for two families of regions
in the wound diagram: regions on which the transported periodic domains `P` have multiplicities
`q(P) - N a(P)`, and regions on which they have multiplicities `p(P) + N a(P)`, where `a(P)` is the
multiplicity of an `α`-curve in the boundary of `P`. The finger move
`TauCeti.BorderedHeegaardRegionSystem.fingerMove` pushes a finger of an `α`-segment into the region
to its *left*, and the tip of the finger has multiplicity lowered by `a(P)`
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.fingerMove_equiv_inr_one`): these give the
first family. This file gives the second.

**Reversing `α`-curves.** Reversing the orientations of a set `s` of `α`-curves
(`TauCeti.BorderedHeegaardRegionSystem.reverseAlpha`) changes neither the periodic domains nor their
border classes, so a periodic transport into `H'` is one into `H'.reverseAlpha s`
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.reverseAlpha`). In the reversed diagram
the transported periodic domains have the opposite coefficient `-a(P)` on every segment of a
reversed curve
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.alphaBoundary_reverseAlpha_equiv`).

**Winding upwards.** The region to the left of a segment of a reversed curve is the region to the
right of the original segment. So a finger move of `H'.reverseAlpha s` along an `α`-segment of a
curve of `s` pushes a finger into the region to the *right* of the original `α`-segment, and its
tip has multiplicity *raised* by `a(P)`
(`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.reverseAlpha_fingerMove_equiv_inr_one`).
Further finger moves in the new diagram, along the new segments, which carry the coefficient
`-a(P)` (`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.alphaBoundary_fingerMove_equiv`),
raise the multiplicity one step at a time: in a diagram in which the `α`-segment of a finger has
coefficient `-a(P)`, a finger across a `β`-arc beyond which `P` has multiplicity `p(P) + k a(P)`
has a tip of multiplicity `p(P) + (k + 1) a(P)` (in the namespace
`TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport`, `fingerMove_equiv_inr_one_eq_add_mul`,
and `fingerMove_provincialEquiv_inr_one_eq_add_mul` for the provincial periodic domains). These are
the regions `p(P) + N a(P)` of the criteria; reversing the curves of `s` back at the end of the
winding changes no multiplicity.

The choice of the finger paths along a curve dual to an `α`-curve, which places the winding regions
in an actual diagram, is not made here.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport.reverseAlpha`: the extension of a periodic
  transport along the reversal of some `α`-curves.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem.PeriodicTransport`:

* `alphaBoundary_reverseAlpha_equiv`: the coefficients of the reversed curves in the boundaries of
  the transported periodic domains change sign.
* `reverseAlpha_fingerMove_equiv_inr_one`: the tip of a finger into the region to the right of an
  `α`-segment.
* `fingerMove_equiv_inr_one_eq_add_mul`, `fingerMove_provincialEquiv_inr_one_eq_add_mul`,
  `reverseAlpha_fingerMove_equiv_inr_one_eq_add_mul` and
  `reverseAlpha_fingerMove_provincialEquiv_inr_one_eq_add_mul`: one step of winding upwards.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §4.4:
  admissibility and provincial admissibility of bordered Heegaard diagrams, achieved by isotopies
  of the `α`-curves.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5, Lemma 5.2 (weakly admissible
  diagrams by winding, with the regions on both sides of the wound curve).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

namespace PeriodicTransport

universe u v w r u' v' w' r'

variable {g g' n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  {Arc' : Type u'} {AlphaCircle' : Type v'} {Point' : Type w'} {Region' : Type r'}
  {H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region}
  {H' : BorderedHeegaardRegionSystem g' n Arc' AlphaCircle' Point' Region'}

section Winding

variable [DecidableEq Point'] [DecidableEq Arc'] {F : FingerPath Point' Arc' n}
  (T : PeriodicTransport H H') (hF : H'.IsFingerPath F)

/-- **One step of winding upwards.** If the `α`-segment of a finger has coefficient `-a(P)` in the
boundary of a transported periodic domain `P`, which has multiplicity `p(P) + k a(P)` on the region
beyond the `β`-arc of the finger, then after the finger move it has multiplicity
`p(P) + (k + 1) a(P)` on the tip of the finger. -/
theorem fingerMove_equiv_inr_one_eq_add_mul {p a : H.periodicDomains →+ ℤ} {k : ℤ}
    (hp : ∀ P, (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = p P + k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.equiv P) F.alphaStart = -a P) (P : H.periodicDomains) :
    ((T.fingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) = p P + (k + 1) * a P := by
  rw [fingerMove_equiv_inr_one, hp, ha]
  ring

/-- **One step of winding upwards, for provincial periodic domains.** If the `α`-segment of a
finger has coefficient `-a(P)` in the boundary of a transported provincial periodic domain `P`,
which has multiplicity `p(P) + k a(P)` on the region beyond the `β`-arc of the finger, then after
the finger move it has multiplicity `p(P) + (k + 1) a(P)` on the tip of the finger. -/
theorem fingerMove_provincialEquiv_inr_one_eq_add_mul {p a : H.provincialPeriodicDomains →+ ℤ}
    {k : ℤ}
    (hp : ∀ P, (T.provincialEquiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = p P + k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.provincialEquiv P) F.alphaStart = -a P)
    (P : H.provincialPeriodicDomains) :
    ((T.fingerMove hF).provincialEquiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      p P + (k + 1) * a P := by
  rw [coe_provincialEquiv_apply, fingerMove_equiv_inr_one, ← coe_provincialEquiv_apply, hp, ha]
  ring

end Winding

section ReverseAlpha

variable [DecidableEq Arc'] [DecidableEq AlphaCircle'] (T : PeriodicTransport H H')
  (s : Finset (Arc' ⊕ AlphaCircle'))

/-- A periodic transport into `H'` is one into `H'.reverseAlpha s`, which has the same periodic
domains and border classes. -/
def reverseAlpha : PeriodicTransport H (H'.reverseAlpha s) where
  equiv := T.equiv.trans (AddEquiv.addSubgroupCongr (H'.periodicDomains_reverseAlpha s).symm)
  borderClass_equiv P := by
    rw [AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply, borderClass_reverseAlpha,
      T.borderClass_equiv]

@[simp]
theorem coe_reverseAlpha_equiv_apply (P : H.periodicDomains) :
    ((T.reverseAlpha s).equiv P : Region' → ℤ) = T.equiv P := by
  rw [reverseAlpha, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]

/-- **The `α`-boundary after reversing some `α`-curves.** In `H'.reverseAlpha s`, a transported
periodic domain has the opposite coefficient on every segment of a reversed curve, and the same
coefficient on the segments of the other curves. -/
theorem alphaBoundary_reverseAlpha_equiv (P : H.periodicDomains) (v : Point' ⊕ Arc') :
    (H'.reverseAlpha s).alphaBoundary ((T.reverseAlpha s).equiv P) v =
      if H'.alphaCurve v ∈ s then -H'.alphaBoundary (T.equiv P) v
        else H'.alphaBoundary (T.equiv P) v := by
  rw [coe_reverseAlpha_equiv_apply,
    alphaBoundary_reverseAlpha_of_mem_periodicDomains (T.equiv P).property]

variable [DecidableEq Point'] {F : FingerPath Point' Arc' n}
  (hF : (H'.reverseAlpha s).IsFingerPath F)

/-- **The tip of a finger into the region to the right of an `α`-segment.** A finger move of
`H'.reverseAlpha s` along a segment of a reversed curve pushes a finger into the region to the right
of the original segment. After the move, a transported periodic domain has on the tip of the finger
the multiplicity of the region beyond the `β`-arc, raised by the coefficient of the original
`α`-segment in its boundary. -/
theorem reverseAlpha_fingerMove_equiv_inr_one (hs : H'.alphaCurve F.alphaStart ∈ s)
    (P : H.periodicDomains) :
    (((T.reverseAlpha s).fingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) +
        H'.alphaBoundary (T.equiv P) F.alphaStart := by
  rw [fingerMove_equiv_inr_one, alphaBoundary_reverseAlpha_equiv, ite_eq_left hs,
    coe_reverseAlpha_equiv_apply, reverseAlpha_betaLeft, sub_neg_eq_add]

/-- **The first step of winding upwards.** If a transported periodic domain `P` has multiplicity
`p(P) + k a(P)` on the region beyond the `β`-arc of a finger into the region to the right of an
`α`-segment, and the `α`-segment has coefficient `a(P)` in its boundary, then after the finger move
of `H'.reverseAlpha s` it has multiplicity `p(P) + (k + 1) a(P)` on the tip of the finger. -/
theorem reverseAlpha_fingerMove_equiv_inr_one_eq_add_mul {p a : H.periodicDomains →+ ℤ} {k : ℤ}
    (hs : H'.alphaCurve F.alphaStart ∈ s)
    (hp : ∀ P, (T.equiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = p P + k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.equiv P) F.alphaStart = a P) (P : H.periodicDomains) :
    (((T.reverseAlpha s).fingerMove hF).equiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      p P + (k + 1) * a P := by
  rw [reverseAlpha_fingerMove_equiv_inr_one T s hF hs, hp, ha]
  ring

/-- **The first step of winding upwards, for provincial periodic domains.** If a transported
provincial periodic domain `P` has multiplicity `p(P) + k a(P)` on the region beyond the `β`-arc of
a finger into the region to the right of an `α`-segment, and the `α`-segment has coefficient `a(P)`
in its boundary, then after the finger move of `H'.reverseAlpha s` it has multiplicity
`p(P) + (k + 1) a(P)` on the tip of the finger. -/
theorem reverseAlpha_fingerMove_provincialEquiv_inr_one_eq_add_mul
    {p a : H.provincialPeriodicDomains →+ ℤ} {k : ℤ} (hs : H'.alphaCurve F.alphaStart ∈ s)
    (hp : ∀ P, (T.provincialEquiv P : Region' → ℤ) (H'.betaLeft F.betaStart) = p P + k * a P)
    (ha : ∀ P, H'.alphaBoundary (T.provincialEquiv P) F.alphaStart = a P)
    (P : H.provincialPeriodicDomains) :
    (((T.reverseAlpha s).fingerMove hF).provincialEquiv P : Region' ⊕ Fin 2 → ℤ) (.inr 1) =
      p P + (k + 1) * a P := by
  rw [coe_provincialEquiv_apply, reverseAlpha_fingerMove_equiv_inr_one T s hF hs,
    ← coe_provincialEquiv_apply, hp, ha]
  ring

end ReverseAlpha

end PeriodicTransport

end BorderedHeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell.Twisted
public import TauCeti.AlgebraicTopology.Singular.Twisted.FilteredSpace

/-!
# The top column of the Serre spectral sequence with local coefficients

Let `p : E ⟶ B` be a map and `C ⊆ B` a relative CW complex with skeleta `Xᵠ`, and let `K` be a
local coefficient system on `E`. Filtering the twisted chains of `E` by those of the preimages
`E_q = p⁻¹(Xᵠ)`, with the restrictions of `K`, gives the Serre spectral sequence of `p` with
coefficients in `K` (`TauCeti.TopCat.twistedSerreSpectralObject`). Its abutment `Hₖ(E; K)` is
filtered by the images `F_q Hₖ(E; K)` of the `Hₖ(E_q; K)`. If the `n`-skeleton of `C` is all of
`B`, then `E_n = E` and `Hₖ(E; K)` projects onto the graded piece `F_n Hₖ(E; K) / F_{n-1} Hₖ(E; K)`,
the object `E^∞_{n,k-n}` of the top column of the limit page
(`TauCeti.TopCat.toTwistedSerreTopColumnEInfty`). Its kernel is the image of the twisted homology
of the part of `E` over the `(n - 1)`-skeleton
(`TauCeti.TopCat.toTwistedSerreTopColumnEInfty_eq_zero_iff`).

Suppose moreover that `p` is a Serre fibration and that `C` has a single `n`-cell `j`, with centre
`b = χⱼ(0)`, as for a closed `n`-manifold with a CW structure having one top cell. Then a class
`α ∈ Hₖ(E; K)` lives over the fundamental class at `b`
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) exactly when its image on the top
column is nonzero
(`LocalCoefficientSystem.livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero`).
This is the spectral-sequence reading of Proposition 2.6 of Barraud–Damian–Humilière–Oancea over a
base which need not be orientable. A nonorientable manifold base `B` has a fundamental class only
in `Hₙ(B; or_B)`, and for `K = p*or_B` the classes of `Hₖ(E; p*or_B)` living over it are those
detected on the top column of the Serre spectral sequence with these coefficients. With constant
coefficients this is `TauCeti.TopCat.livesOverFundamentalClass_iff_toSerreTopColumnEInfty_ne_zero`.

The proof combines the description of the kernel of the projection with the criterion that a class
lives over the fundamental class exactly when it does not come from the part of `E` over the
`(n - 1)`-skeleton (`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`).

The spectral sequences are indexed as in `TauCeti.filteredSpaceSpectralSequence`: the classical
position `(n, k - n)` is `(a, b) = (1 - k - n, n - 1)`, so `E^∞_{n,k-n}` is the limit object at
`b = n - 1` in degree `a + b = -k`.

## Main definitions

* `TauCeti.TopCat.twistedSerreSpectralObject`: the Serre spectral object with coefficients in a
  local system on the total space.
* `TauCeti.TopCat.toTwistedSerreTopColumnEInfty`: the projection `Hₖ(E; K) ⟶ E^∞_{n,k-n}` onto the
  top column.

## Main results

* `TauCeti.TopCat.toTwistedSerreTopColumnEInfty_fac`: on the top piece of the filtration of the
  abutment, the projection is the quotient map onto the cokernel identified with `E^∞_{n,k-n}`.
* `TauCeti.TopCat.toTwistedSerreTopColumnEInfty_eq_zero_iff`: the kernel of the projection is the
  image of the twisted homology of the part of `E` over the `(n - 1)`-skeleton.
* `LocalCoefficientSystem.livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero`: a
  class lives over the fundamental class at the centre of the top cell exactly when its image on
  the top column of the limit page is nonzero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.6.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the Serre spectral sequence with local coefficients.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients, and the orientation local system of a manifold).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} [T2Space B] {R : Type*} [Ring R]

/-- **The Serre spectral object with local coefficients** of `p : E ⟶ B` over a relative CW
complex `C ⊆ B`, with coefficients in a local system `K` on `E`: the spectral object of the
filtration of the twisted chains of `E` by the twisted chains of the preimages of the skeleta, with
the restrictions of `K`. Its abutment in degree `-n` is `Hₙ(E; K)`
(`TauCeti.LocalCoefficientSystem.twistedChainFiltrationAbutmentIso`). -/
abbrev twistedSerreSpectralObject (C : Set B) {D : Set B} [RelCWComplex C D] (p : E ⟶ B)
    (K : LocalCoefficientSystem.{_, u, u} R E) :=
  CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
    (LocalCoefficientSystem.monotone_twistedChainFiltration K
      (monotone_preimageSkeleton (C := C) p)))

variable {p : E ⟶ B} {C D : Set B} [RelCWComplex C D] {n : ℕ}
  (K : LocalCoefficientSystem.{_, u, u} R E)
  (hC : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hC

variable (p) in
/-- **The projection onto the top column of the Serre spectral sequence with local
coefficients.** Let `C ⊆ B` be a relative CW complex whose `n`-skeleton is all of `B`, and `K` a
local coefficient system on `E`. The twisted homology `Hₖ(E; K)` is the top piece `F_n Hₖ(E; K)` of
the filtration of the abutment of the Serre spectral sequence of `p : E ⟶ B` with coefficients in
`K`, and this is its projection onto the graded piece `F_n Hₖ(E; K) / F_{n-1} Hₖ(E; K)`, the object
`E^∞_{n,k-n}` of the limit page at the classical position `(n, k - n)`. -/
def toTwistedSerreTopColumnEInfty (k : ℕ) :
    K.twistedHomology k ⟶ (twistedSerreSpectralObject C p K).EInfty ((n : ℤ) - 1) (-k) :=
  K.twistedChainFiltrationToTopColumnEInfty (monotone_preimageSkeleton p)
    (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC) k

/-- The projection onto the top column of the Serre spectral sequence with local coefficients is
the projection `TauCeti.LocalCoefficientSystem.twistedChainFiltrationToTopColumnEInfty` of the
skeletal filtration. -/
lemma toTwistedSerreTopColumnEInfty_def (k : ℕ) :
    toTwistedSerreTopColumnEInfty p K hC k =
      K.twistedChainFiltrationToTopColumnEInfty (monotone_preimageSkeleton p)
        (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC) k :=
  (rfl)

/-- **The defining property of the projection onto the top column.** On the top piece
`F_n Hₖ(E; K)` of the filtration of the abutment, identified with `Hₖ(E; K)`, the projection is the
quotient map onto the cokernel of `F_{n-1} Hₖ(E; K) ⟶ F_n Hₖ(E; K)`, identified with
`E^∞_{n,k-n}`. -/
@[reassoc]
theorem toTwistedSerreTopColumnEInfty_fac (k : ℕ) :
    (twistedSerreSpectralObject C p K).abutmentFiltrationι ((n : ℤ) - 1 + 1) (-k) ≫
        (K.twistedChainFiltrationAbutmentIso (monotone_preimageSkeleton p) k).hom ≫
          toTwistedSerreTopColumnEInfty p K hC k =
      cokernel.π ((twistedSerreSpectralObject C p K).abutmentFiltrationMap ((n : ℤ) - 1) (-k)) ≫
        ((twistedSerreSpectralObject C p K).EInftyIsoCokernel ((n : ℤ) - 1) (-k)).inv :=
  K.twistedChainFiltrationToTopColumnEInfty_fac _
    (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC) k

instance (k : ℕ) : Epi (toTwistedSerreTopColumnEInfty p K hC k) := by
  rw [toTwistedSerreTopColumnEInfty_def]
  infer_instance

/-- The projection onto the top column vanishes on a class `α ∈ Hₖ(E; K)` exactly when `α` comes
from the twisted homology of the part of `E` over the `(n - 1)`-skeleton, with coefficients in the
restriction of `K`. -/
theorem toTwistedSerreTopColumnEInfty_eq_zero_iff {k : ℕ} (α : K.twistedHomology k) :
    (toTwistedSerreTopColumnEInfty p K hC k).hom α = 0 ↔
      α ∈ LinearMap.range (LocalCoefficientSystem.twistedHomologyMap
        (TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).map K k).hom := by
  have h := K.twistedChainFiltrationToTopColumnEInfty_eq_zero_iff
    (monotone_preimageSkeleton (C := C) p) (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC)
    α
  rw [preimageSkeleton_natCast_sub_one] at h
  -- The embedding of the pair `(E, p⁻¹(Xⁿ⁻¹))` is `ContinuousMap.subtypeVal` up to unfolding
  -- `TopPair.ofSubset`, which `exact` performs.
  exact h

end TopCat

namespace LocalCoefficientSystem

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R] [T2Space B] {C D : Set B}
  [RelCWComplex C D] {n : ℕ} [Subsingleton (cell C n)] {j : cell C n}
  (hp : TopCat.serreFibrations p) (hC : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hp hC

/-- **Classes living over the fundamental class are detected on the top column of the Serre
spectral sequence with local coefficients**: the spectral-sequence form of Proposition 2.6 of
Barraud–Damian–Humilière–Oancea over a base which need not be orientable. Let `p : E ⟶ B` be a
Serre fibration, `C ⊆ B` a relative CW complex whose `n`-skeleton is all of `B` and which has a
single `n`-cell `j`, with centre `b = χⱼ(0)`, and `K` a local coefficient system on `E`. A class
`α ∈ Hₖ(E; K)` lives over the fundamental class at `b` exactly when its image in the object
`E^∞_{n,k-n}` of the top column of the limit page of the Serre spectral sequence with coefficients
in `K` is nonzero. -/
theorem livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p (map n j 0) α ↔
      (TopCat.toTwistedSerreTopColumnEInfty p K hC k).hom α ≠ 0 := by
  rw [livesOverFundamentalClass_iff_notMem_range hp hC K α, Ne,
    TopCat.toTwistedSerreTopColumnEInfty_eq_zero_iff K hC α]

end LocalCoefficientSystem

end TauCeti

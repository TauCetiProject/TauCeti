/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.LowDimTopology.Handlebody.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The higher homology of a handlebody vanishes

The singular homology of the standard handlebody of genus `g`, `TauCeti.handlebody g`, vanishes in
every degree `k ≥ 2`, with coefficients in any module over any ring
(`TauCeti.isZero_singularHomology_handlebody`); so does that of the closed disc with `g` holes,
`TauCeti.planarSurface g` (`TauCeti.isZero_singularHomology_planarSurface`). Together with path
connectedness and the first homology `ℤᵍ` (`TauCeti.handlebodyFirstHomologyEquiv`), this determines
the integral homology of a handlebody: it is that of a wedge of `g` circles.

This is the input that makes the Mayer–Vietoris sequence of a Heegaard splitting `M = H₁ ∪ H₂`
with Heegaard surface `Σ = H₁ ∩ H₂` compute `H₂(M)`: since `H₂(H₁) ⊕ H₂(H₂) = 0`, the connecting
map identifies `H₂(M)` with the classes of `H₁(Σ)` vanishing in both handlebodies, in every genus.

The handlebody is homotopy equivalent to the planar surface by projection
(`TauCeti.handlebodyHomotopyEquiv`), and the planar surface to the plane punctured at the centres
of its holes, by inclusion (`TauCeti.planarSurfaceHomotopyEquiv`). For `g ≥ 1` the punctured plane
is a proper open subset of the plane `ℂ`, a connected `2`-manifold, so its homology vanishes from
degree `2` on (Hatcher, Proposition 3.29, in the form
`TauCeti.isZero_singularHomology_of_isOpen_ne_univ`). For `g = 0` nothing is removed, and the plane
is contractible.

## Main results

* `TauCeti.isZero_singularHomology_planarSurface`: `Hₖ(planarSurface g; N) = 0` for `k ≥ 2`.
* `TauCeti.isZero_singularHomology_handlebody`: `Hₖ(handlebody g; N) = 0` for `k ≥ 2`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Proposition 3.29.
* J. Hempel, *3-Manifolds*, Annals of Mathematics Studies 86, Princeton University Press (1976),
  Chapter 2.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set

namespace TauCeti

open planarSurface

variable {g : ℕ} {Λ : Type*} [Ring Λ] (N : ModuleCat.{0} Λ) {k : ℕ}

/-- **The closed disc with `g` holes has no homology in degrees at least two.** For every module
`N` over a ring and every `k ≥ 2`, the singular homology `Hₖ(planarSurface g; N)` vanishes. -/
theorem isZero_singularHomology_planarSurface (hk : 2 ≤ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} Λ) k).obj N).obj
      (TopCat.of (planarSurface g))) := by
  refine IsZero.of_iso ?_ ((planarSurfaceHomotopyEquiv g).singularHomologyIso N k)
  by_cases hS : (range fun i ↦ (holeCenter g i : ℂ))ᶜ = univ
  · -- No hole: the punctured plane is the whole plane, which is contractible.
    have : ContractibleSpace ↥(range fun i ↦ (holeCenter g i : ℂ))ᶜ := by
      rw [hS]
      exact convex_univ.contractibleSpace univ_nonempty
    exact isZero_singularHomologyFunctor_of_contractibleSpace N _ (by omega)
  · exact isZero_singularHomology_of_isOpen_ne_univ (E := ℂ) N Complex.finrank_real_complex
      (finite_range _).isClosed.isOpen_compl hS hk

/-- **A handlebody has no homology in degrees at least two.** For every module `N` over a ring and
every `k ≥ 2`, the singular homology `Hₖ(handlebody g; N)` of the standard handlebody of genus `g`
vanishes. -/
theorem isZero_singularHomology_handlebody (hk : 2 ≤ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} Λ) k).obj N).obj
      (TopCat.of (handlebody g))) :=
  (isZero_singularHomology_planarSurface N hk).of_iso
    ((handlebodyHomotopyEquiv g).singularHomologyIso N k)

end TauCeti

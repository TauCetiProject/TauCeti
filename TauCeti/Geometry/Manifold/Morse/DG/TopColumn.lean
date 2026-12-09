/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.TopColumn
public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel

/-!
# The component of the DG Morse complex at the maximum

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, and let
`𝓕 ⊗ ⟨Crit f⟩` be its DG Morse complex (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) with
coefficients in a DG local system `𝓕`. Every critical point has Morse index at most `n`
(`TauCeti.manifoldMorseIndex_le_finrank`), and the twisted differential never raises the index,
so the coefficient `α_{x_max}` of a cycle `Σ_x α_x ⊗ x` at a critical point `x_max` of index `n`
is a cycle of `𝓕`. The **component at the maximum**
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`) sends the class of the cycle to the class
of `α_{x_max}` in the cohomology of `𝓕`, in degree `k + n` for a class of degree `k`
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ`); it vanishes on the class
of the cycle exactly when `α_{x_max}` is a boundary of `𝓕`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_homologyπ_eq_zero_iff`). In the homological
grading `C_k = C^{-k}` of DG Morse homology it is a map `H_k(M; 𝓕) → H_{k - n}(𝓕)`.

Suppose that `x_max` is the only critical point of index `n`, as for a Morse function with a unique
local maximum. Then the component at the maximum detects exactly the classes that do not come from
the critical points of lower index: it vanishes on a class exactly when the class comes from the
subcomplex spanned by the critical points of index at most `n - 1`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff`), equivalently when the class
vanishes on the top column `E^∞_{n,*}` of the index spectral sequence
(`TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_eq_zero_iff_dgMorseMaxComponent_eq_zero`).
These are the twisted-complex statements
`TauCeti.TwistingCocycle.topComponentCohomology_eq_zero_iff` and
`TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero` for the
Barraud–Cornea cocycle.

The component at the maximum is natural in the coefficients: for a morphism `φ : 𝓕 → 𝓖` of DG
local systems, which acts on the DG Morse complexes coefficientwise, the component at the maximum of
the image of a class is the image under `φ` of its component at the maximum
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap`).
So a class whose component at the maximum stays nonzero under `φ` is sent to a class with nonzero
component at the maximum
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_homologyMap_ne_zero`); the hypothesis that
`φ` keeps the component nonzero is needed, since `φ` may kill it. Applied to the morphism
`TauCeti.fibrationLocalSystemMap` induced by a map of fibrations over the base, these are the
Morse-side algebraic input to the reference's naturality of the shriek map of the inclusion of a
point under maps of fibrations (Proposition 2.12) and to its Corollary 2.13, where the hypothesis
on `φ` is the analogue of the condition `σ_*[F] ≠ 0` on the fibre class. They give these
statements only once the component at the maximum is identified with the shriek map, which is
not done here.

The same component is defined on the superlevel DG Morse complex
`𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩` (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplex`) of a level
`b ≤ f(x_max)`, the quotient of the DG Morse complex by the critical points below `b`. For a
regular value `b` its generators and trajectory spaces are those of the compact manifold with
boundary `{f ≥ b}`, so it is the Morse model of `{f ≥ b}` relative to its boundary. The
**component at the maximum of the superlevel**
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelMaxComponent`) sends the class of a cycle to the
class of its coefficient at `x_max`. Projecting onto the superlevel complex and then taking the
component at the maximum is the component at the maximum of the whole manifold
(`dgMorseSuperlevelMaxComponent_homologyMap_dgMorseStrictSublevelShortComplex_g`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`): the component at the maximum factors through the projection
onto every superlevel complex containing the maximum, so a class has nonzero component at the
maximum exactly when its projection does.
On the superlevel, the component at the maximum vanishes on the class of a cycle exactly when the
coefficient at `x_max` is a boundary
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelMaxComponent_homologyπ_eq_zero_iff`). If
`x_max` is the only critical point of index `n` at or above `b`, it vanishes exactly on the classes
coming from the critical points of lower index
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelMaxComponent_eq_zero_iff`). It is natural in the
coefficients (`coe_dgMorseSuperlevelMaxComponent_homologyMap_twistedCochainComplexMap` and
`dgMorseSuperlevelMaxComponent_homologyMap_ne_zero`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

The component at the maximum is compatible with the comparisons of the DG Morse complexes for
different choices of data, under the Morse–Smale condition; these comparisons are the continuation
maps of Barraud–Damian–Humilière–Oancea's book, Chapter 6. In each comparison only the entries
into the maximum from critical points of index `n` contribute to the component at the maximum
(`TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_continuationHom`), and when only one
of them is nonzero the class of that entry acts on the component at its source
(`TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_continuationHom_of_forall_ne`). For
the comparisons for one Morse function (changing the chain system or the collapse map) there are no
trajectories between distinct critical points of equal index, so only the diagonal entry at
`x_max` contributes. For a continuation map between two Morse functions the contributing entry is
the one from the maximum `x₀` of the first function to the maximum `x₁` of the second; the
entries into `x₁` from the other critical points of index `n` of the first function need not
vanish, so their vanishing is a hypothesis:

* the continuation isomorphism of a homotopy of chain systems
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy`), whose diagonal entries are the
  unit, preserves the component at the maximum
  (`dgMorseMaxComponent_homologyMap_dgMorseComplexIsoOfHomotopy_hom`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`);
* the continuation map of a homotopy `H` between two collapse maps
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`) multiplies it by the class in
  `H₀(Ω_{y₀} Y; R) = R[π₁(Y, y₀)]` of the track of `H` at `x_max`
  (`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexCollapseHom`),
  a unit, so whether the component at the maximum vanishes does not depend on the collapse map
  (`dgMorseMaxComponent_homologyMap_dgMorseComplexCollapseHom_eq_zero_iff`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`);
* the continuation map along a map `φ : M₀ → M₁` between two Morse functions on `n`-manifolds
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`), for `φ` the identity the
  comparison of two Morse functions on one manifold, multiplies it by the class in
  `R[π₁(Y, y₀)]` of the chain of dimension zero that its continuation chain system puts on the
  continuation trajectories from the maximum `x₀` of the first function to the maximum `x₁` of the
  second, provided the other critical points of index `n` of the first function have no chain
  into `x₁` (`coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`);
  when that class is a unit, as for a single continuation trajectory counted with a sign, whether
  the component at the maximum vanishes does not depend on the Morse function
  (`dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).

So whether a class of DG Morse homology has nonzero component at the maximum, the Morse-side
condition of the reference's Proposition 2.5 for living over the fundamental class, does not depend
on the chain system or on the collapse map, nor on the Morse function once the continuation chain
from one maximum to the other has a unit class and no other critical point of index `n` of the
first function has a chain into the second maximum.

Barraud, Damian, Humilière and Oancea characterize the classes living over the fundamental class
of the base by their component at the maximum (Proposition 2.5) and by the top column of the
spectral sequence (Proposition 2.6). This file gives the Morse side of that characterization: the
identification of the component at the maximum with the shriek map of the inclusion of a point is
not made here.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`: the component at a critical point of
  maximal index, `Hᵏ(𝓕 ⊗ ⟨Crit f⟩) → H^{k + n}(𝓕)`.

* `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelMaxComponent`: the component at the maximum
  of the superlevel DG Morse complex of a level `b ≤ f(x_max)`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ`: it sends the class of a
  cycle to the class of its coefficient at the maximum.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_homologyπ_eq_zero_iff`: it vanishes on the
  class of a cycle exactly when the coefficient at the maximum is a boundary.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff`: at the only critical point of
  maximal index, it vanishes exactly on the classes coming from the critical points of lower index.
* `TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_eq_zero_iff_dgMorseMaxComponent_eq_zero`:
  and exactly on the classes vanishing on the top column of the index spectral sequence.
* `TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap`:
  it is natural in the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_homologyMap_ne_zero`:
  a morphism of coefficients that keeps the component at the maximum nonzero sends the class to a
  class with nonzero component at the maximum.
* `dgMorseSuperlevelMaxComponent_homologyMap_dgMorseStrictSublevelShortComplex_g` (in the
  namespace `TauCeti.IsAdaptedPseudoGradient`): the component at the maximum factors through the
  projection onto the superlevel DG Morse complex.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelMaxComponent_eq_zero_iff`: on the superlevel,
  the component at the only critical point of maximal index at or above `b` vanishes exactly on the
  classes coming from the critical points of lower index.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_homologyMap_dgMorseComplexIsoOfHomotopy_hom`:
  changing the chain system preserves the component at the maximum.
* `TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexCollapseHom`:
  changing the collapse map multiplies it by the class of the track of the homotopy at `x_max`.
* `coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): a continuation map along `φ` between Morse functions
  multiplies it by the class of the continuation chain from one maximum to the other, when no
  other critical point of index `n` of the first function has a chain into the second maximum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Propositions 2.5 and 2.6; the
  coefficient naturality here is the Morse-side input to Proposition 2.12 and Corollary 2.13.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the continuation maps
  comparing the DG Morse complexes of different chain systems and collapse maps).
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}

/-- The Morse index of `f` at every point is at most `(n - 1) + 1`, for `n` the dimension of `M`:
`TauCeti.manifoldMorseIndex_le_finrank` in the integer grading of the DG Morse complex, as the
bound on the indices of the generators under which the top column of its index spectral sequence
is taken. -/
theorem natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (x : M) :
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) ≤ (finrank ℝ E : ℤ) - 1 + 1 := by
  rw [sub_add_cancel]
  exact_mod_cast manifoldMorseIndex_le_finrank

/-- A point of Morse index `(n - 1) + 1` in the integer grading has Morse index `n`. -/
private theorem manifoldMorseIndex_eq_finrank_of_natCast_eq {x : M}
    (hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = (finrank ℝ E : ℤ) - 1 + 1) :
    manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E := by
  exact_mod_cast hx.trans (sub_add_cancel _ _)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝓕 : DGLocalSystem Y y₀ R) {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- **The component of the DG Morse complex at a critical point of maximal index** `n`, the
dimension of `M`: the map `Hᵏ(𝓕 ⊗ ⟨Crit f⟩) → H^{k + n}(𝓕)` sending the class of a cycle
`Σ_x α_x ⊗ x` to the class of `α_{x_max}`
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ`). -/
def dgMorseMaxComponent (k : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k →ₗ[R]
      𝓕.isDGRightModule.cohomologyGrading (k + finrank ℝ E) :=
  (LinearEquiv.ofEq _ _ (by rw [sub_add_cancel])).toLinearMap ∘ₗ
    (hX.barraudCorneaCocycle hf hdense hθ hc S).topComponentCohomology 𝓕.differential
      𝓕.isDGRightModule (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x)
      ⟨xmax, by rw [sub_add_cancel, hmax]⟩ k

/-- The component at the maximum is `TauCeti.TwistingCocycle.topComponentCohomology` for the
Barraud–Cornea cocycle, read in degree `k + n`: on the class of a cycle it is the class of its
coefficient at the maximum (`TauCeti.TwistingCocycle.topComponentCohomology_homologyπ`). -/
theorem coe_dgMorseMaxComponent {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α : 𝓕.isDGRightModule.Cohomology) =
      (hX.barraudCorneaCocycle hf hdense hθ hc S).topComponentCohomology 𝓕.differential
        𝓕.isDGRightModule (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x)
        ⟨xmax, by rw [sub_add_cancel, hmax]⟩ k α := by
  rw [dgMorseMaxComponent]
  -- The composite applies `LinearEquiv.ofEq`, which does not change the underlying class.
  exact LinearEquiv.coe_ofEq_apply (by rw [sub_add_cancel]) _

/-- The component at the maximum sends the class of a cycle `g = Σ_x α_x ⊗ x` of the DG Morse
complex to the class of its coefficient `α_{x_max}` in the cohomology of `𝓕`. -/
@[simp]
theorem coe_dgMorseMaxComponent_homologyπ {k : ℤ}
    (g : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).X k)
    (hg : ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).d k (k + 1)).hom g = 0) :
    (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ k).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk g (k + 1) (by simp) hg)) :
        𝓕.isDGRightModule.Cohomology) =
      (Submodule.Quotient.mk (⟨(twistedCochainComplexXEquiv
          (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting 𝓕.isDGRightModule k g :
            criticalPoints 𝓘(ℝ, E) f → 𝓕) xmax,
        𝓕.isDGRightModule.mem_cycles.mpr
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).dM_twistedCochainComplexXEquiv_apply_eq_zero
            _ _ (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x)
            ⟨xmax, by rw [sub_add_cancel, hmax]⟩ g hg)⟩ : 𝓕.isDGRightModule.cycles) :
        𝓕.isDGRightModule.Cohomology) := by
  rw [coe_dgMorseMaxComponent]
  exact (hX.barraudCorneaCocycle hf hdense hθ hc S).topComponentCohomology_homologyπ _ _ _ _ g hg

/-- The component at the maximum vanishes exactly when
`TauCeti.TwistingCocycle.topComponentCohomology` does. -/
private theorem dgMorseMaxComponent_eq_zero_iff_topComponentCohomology {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α = 0 ↔
      (hX.barraudCorneaCocycle hf hdense hθ hc S).topComponentCohomology 𝓕.differential
        𝓕.isDGRightModule (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x)
        ⟨xmax, by rw [sub_add_cancel, hmax]⟩ k α = 0 := by
  rw [← Submodule.coe_eq_zero, coe_dgMorseMaxComponent, Submodule.coe_eq_zero]

/-- **The chain-level form of the component at the maximum.** The component at the maximum
vanishes on the class of a cycle `g = Σ_x α_x ⊗ x` of the DG Morse complex exactly when the
coefficient `α_{x_max}` is a boundary of `𝓕`. -/
theorem dgMorseMaxComponent_homologyπ_eq_zero_iff {k : ℤ}
    (g : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).X k)
    (hg : ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).d k (k + 1)).hom g = 0) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ k).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk g (k + 1) (by simp) hg)) =
        0 ↔
      (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting 𝓕.isDGRightModule k g :
            criticalPoints 𝓘(ℝ, E) f → 𝓕) xmax ∈ LinearMap.range 𝓕.differential :=
  (hX.dgMorseMaxComponent_eq_zero_iff_topComponentCohomology hf hdense hθ hc S 𝓕 hmax _).trans
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).topComponentCohomology_homologyπ_eq_zero_iff
      _ _ _ _ g hg)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- A critical point of index `(n - 1) + 1` is the only critical point `x_max` of index `n`. -/
private theorem eq_of_natCast_manifoldMorseIndex_eq
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    (y : {x : criticalPoints 𝓘(ℝ, E) f //
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = (finrank ℝ E : ℤ) - 1 + 1}) :
    (y : criticalPoints 𝓘(ℝ, E) f) = xmax :=
  huniq y (manifoldMorseIndex_eq_finrank_of_natCast_eq y.property)

/-- **The component at the only critical point of maximal index detects the classes that do not
come from lower index.** If `x_max` is the only critical point of index `n`, the dimension of `M`,
a DG Morse cohomology class has zero component at `x_max` exactly when it comes from the subcomplex
spanned by the critical points of index at most `n - 1`. -/
theorem dgMorseMaxComponent_eq_zero_iff
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α = 0 ↔
      α ∈ LinearMap.range (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S)
        |>.twistedIndexCochainComplexι 𝓕.isDGRightModule ((finrank ℝ E : ℤ) - 1)) k).hom :=
  (hX.dgMorseMaxComponent_eq_zero_iff_topComponentCohomology hf hdense hθ hc S 𝓕 hmax α).trans
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).topComponentCohomology_eq_zero_iff _ _ _ _
      (fun y ↦ Subtype.ext (eq_of_natCast_manifoldMorseIndex_eq huniq y)) α)

/-- **The component at the only critical point of maximal index detects the top column.** If
`x_max` is the only critical point of index `n`, the dimension of `M`, a DG Morse cohomology class
vanishes on the top column `E^∞_{n,*}` of the index spectral sequence exactly when its component
at `x_max` vanishes. -/
theorem indexToTopColumnEInfty_eq_zero_iff_dgMorseMaxComponent_eq_zero
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexToTopColumnEInfty 𝓕.differential
        𝓕.isDGRightModule
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x) k).hom α = 0 ↔
      hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α = 0 :=
  ((hX.barraudCorneaCocycle hf hdense hθ hc S)
    |>.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero _ _ _ _
      (fun y ↦ Subtype.ext (eq_of_natCast_manifoldMorseIndex_eq huniq y)) α).trans
    (hX.dgMorseMaxComponent_eq_zero_iff_topComponentCohomology hf hdense hθ hc S 𝓕 hmax α).symm

/-! ### Naturality in the coefficients -/

/-- **The component at the maximum is natural in the coefficients**: for a morphism `φ : 𝓕 → 𝓖`
of DG local systems, the component at the maximum of the image of a class under the induced map
of DG Morse complexes, which applies `φ` to the coefficient of every critical point, is the image
under `φ` of its component at the maximum. In the homological grading, the two
composites `H_k(M; 𝓕) → H_{k - n}(𝓕) → H_{k - n}(𝓖)` and `H_k(M; 𝓕) → H_k(M; 𝓖) → H_{k - n}(𝓖)`
agree. -/
@[simp]
theorem coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap
    {𝓖 : DGLocalSystem Y y₀ R} (φ : 𝓕 ⟶ 𝓖) {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax k
        ((homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
          𝓕.isDGRightModule 𝓖.isDGRightModule φ) k).hom α) :
        𝓖.isDGRightModule.Cohomology) =
      DGRightModuleHom.cohomologyMap φ (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α) := by
  refine (hX.coe_dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax _).trans ?_
  rw [coe_dgMorseMaxComponent]
  exact (hX.barraudCorneaCocycle hf hdense hθ hc S)
    |>.coe_topComponentCohomology_homologyMap_twistedCochainComplexMap _ _ _ _ _ φ _ α

/-- **Push-forward of classes with a nonzero component at the maximum.** If a morphism
`φ : 𝓕 → 𝓖` of DG local systems keeps the component at the maximum of a class nonzero, then the
image of the class has nonzero component at the maximum. When `x_max` is the only critical point
of maximal index, this says that the image does not come from the critical points of lower index
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff`). -/
theorem dgMorseMaxComponent_homologyMap_ne_zero
    {𝓖 : DGLocalSystem Y y₀ R} (φ : 𝓕 ⟶ 𝓖) {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k)
    (hα : DGRightModuleHom.cohomologyMap φ
      (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α) ≠ 0) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax k
      ((homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
          𝓕.isDGRightModule 𝓖.isDGRightModule φ) k).hom α) ≠ 0 := by
  intro h
  apply hα
  rw [← hX.coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap hf hdense hθ hc S 𝓕 hmax
    φ α, h, ZeroMemClass.coe_zero]

/-! ### The component at the maximum of a superlevel -/

section Superlevel

variable {b : ℝ} (hb : b ≤ f xmax)

/-- **The component at the maximum of the superlevel DG Morse complex** of a level `b ≤ f(x_max)`:
the map `Hᵏ(𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩) → H^{k + n}(𝓕)` sending the class of a cycle to the class of its
coefficient at `x_max`
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseSuperlevelMaxComponent_homologyπ`). For a regular
value `b`, the superlevel complex is the Morse model of the manifold with boundary `{f ≥ b}`
relative to its boundary. -/
def dgMorseSuperlevelMaxComponent (k : ℤ) :
    (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k →ₗ[R]
      𝓕.isDGRightModule.cohomologyGrading (k + finrank ℝ E) :=
  (LinearEquiv.ofEq _ _ (by rw [sub_add_cancel])).toLinearMap ∘ₗ
    TwistingCocycle.topComponentCohomology 𝓕.differential
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
          (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
      𝓕.isDGRightModule
      (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x.val)
      ⟨⟨xmax, hb⟩, by rw [sub_add_cancel, hmax]⟩ k

/-- The component at the maximum of the superlevel is
`TauCeti.TwistingCocycle.topComponentCohomology` for the restriction of the Barraud–Cornea cocycle
to the critical points at or above `b`, read in degree `k + n`. -/
theorem coe_dgMorseSuperlevelMaxComponent {k : ℤ}
    (α : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k) :
    (hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k α :
        𝓕.isDGRightModule.Cohomology) =
      TwistingCocycle.topComponentCohomology 𝓕.differential
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
            (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
        𝓕.isDGRightModule
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x.val)
        ⟨⟨xmax, hb⟩, by rw [sub_add_cancel, hmax]⟩ k α := by
  rw [dgMorseSuperlevelMaxComponent]
  -- The composite applies `LinearEquiv.ofEq`, which does not change the underlying class.
  exact LinearEquiv.coe_ofEq_apply (by rw [sub_add_cancel]) _

/-- The component at the maximum of the superlevel sends the class of a cycle
`g = Σ_{b ≤ f x} α_x ⊗ x` of the superlevel DG Morse complex to the class of its coefficient
`α_{x_max}` in the cohomology of `𝓕`. -/
@[simp]
theorem coe_dgMorseSuperlevelMaxComponent_homologyπ {k : ℤ}
    (g : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).X k)
    (hg : ((hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).d k (k + 1)).hom g = 0) :
    (hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k
        (((hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homologyπ k).hom
          ((hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).moduleCatCyclesMk g (k + 1)
            (by simp) hg)) :
        𝓕.isDGRightModule.Cohomology) =
      (Submodule.Quotient.mk (⟨(twistedCochainComplexXEquiv
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
              (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
                b))).mem_graded
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
              (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
                b))).twisting 𝓕.isDGRightModule k g :
            {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} → 𝓕) ⟨xmax, hb⟩,
        𝓕.isDGRightModule.mem_cycles.mpr
          (((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
              (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
                b))).dM_twistedCochainComplexXEquiv_apply_eq_zero _ _
            (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x.val)
            ⟨⟨xmax, hb⟩, by rw [sub_add_cancel, hmax]⟩ g hg)⟩ : 𝓕.isDGRightModule.cycles) :
        𝓕.isDGRightModule.Cohomology) := by
  rw [coe_dgMorseSuperlevelMaxComponent]
  exact TwistingCocycle.topComponentCohomology_homologyπ _ _ _ _ _ g hg

/-- **The chain-level form of the component at the maximum of a superlevel.** The component at the
maximum vanishes on the class of a cycle `g = Σ_{b ≤ f x} α_x ⊗ x` of the superlevel DG Morse
complex exactly when the coefficient `α_{x_max}` is a boundary of `𝓕`. -/
theorem dgMorseSuperlevelMaxComponent_homologyπ_eq_zero_iff {k : ℤ}
    (g : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).X k)
    (hg : ((hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).d k (k + 1)).hom g = 0) :
    hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k
        (((hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homologyπ k).hom
          ((hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).moduleCatCyclesMk g (k + 1)
            (by simp) hg)) = 0 ↔
      (twistedCochainComplexXEquiv
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
              (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
                b))).mem_graded
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
              (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
                b))).twisting 𝓕.isDGRightModule k g :
            {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} → 𝓕) ⟨xmax, hb⟩ ∈
        LinearMap.range 𝓕.differential := by
  rw [← Submodule.coe_eq_zero, coe_dgMorseSuperlevelMaxComponent, Submodule.coe_eq_zero]
  exact TwistingCocycle.topComponentCohomology_homologyπ_eq_zero_iff _ _ _ _ _ g hg

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-- **The component at the maximum factors through the superlevel.** For a level
`b ≤ f(x_max)`, projecting a class of the DG Morse complex onto the superlevel DG Morse complex
`𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩` and taking the component at the maximum there gives the component at the
maximum of the class. In particular a class has nonzero component at the maximum exactly when its
projection onto the superlevel does. A pre-order `simp` lemma, so that it fires before
`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplex_g` rewrites the projection. -/
@[simp↓]
theorem dgMorseSuperlevelMaxComponent_homologyMap_dgMorseStrictSublevelShortComplex_g {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k
        ((homologyMap (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).g k).hom α) =
      hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α := by
  refine Subtype.ext ((hX.coe_dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb _).trans ?_)
  rw [coe_dgMorseMaxComponent, dgMorseStrictSublevelShortComplex_g]
  exact congrArg Subtype.val
    (TwistingCocycle.topComponentCohomology_homologyMap_toRestrict 𝓕.differential
      (hX.barraudCorneaCocycle hf hdense hθ hc S) 𝓕.isDGRightModule
      (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x)
      {x | b ≤ f x} (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)
      ⟨xmax, by rw [sub_add_cancel, hmax]⟩ hb α)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **The component at the only critical point of maximal index of a superlevel detects the
classes that do not come from lower index.** If `x_max` is the only critical point of index `n` at
or above a level `b ≤ f(x_max)`, a class of the superlevel DG Morse complex has zero component at
`x_max` exactly when it comes from the subcomplex spanned by the critical points at or above `b` of
index at most `n - 1`. Other critical points of index `n` below `b` are allowed. -/
theorem dgMorseSuperlevelMaxComponent_eq_zero_iff
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, b ≤ f x →
      manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E → x = xmax)
    {k : ℤ} (α : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k) :
    hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k α = 0 ↔
      α ∈ LinearMap.range (homologyMap (((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict
        {x | b ≤ f x} ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
          (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
        |>.twistedIndexCochainComplexι 𝓕.isDGRightModule ((finrank ℝ E : ℤ) - 1)) k).hom := by
  rw [← Submodule.coe_eq_zero, coe_dgMorseSuperlevelMaxComponent, Submodule.coe_eq_zero]
  exact TwistingCocycle.topComponentCohomology_eq_zero_iff _ _ _ _ _
    (fun y ↦ Subtype.ext (Subtype.ext (huniq _ y.val.property
      (by exact_mod_cast y.property.trans (sub_add_cancel _ _))))) α

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **The component at the maximum of a superlevel is natural in the coefficients**: for a
morphism `φ : 𝓕 → 𝓖` of DG local systems, the component at the maximum of the image of a class of
the superlevel DG Morse complex is the image under `φ` of its component at the maximum. -/
@[simp]
theorem coe_dgMorseSuperlevelMaxComponent_homologyMap_twistedCochainComplexMap
    {𝓖 : DGLocalSystem Y y₀ R} (φ : 𝓕 ⟶ 𝓖) {k : ℤ}
    (α : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k) :
    (hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓖 hmax hb k
        ((homologyMap (((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
            (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
              b))).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ) k).hom α) :
        𝓖.isDGRightModule.Cohomology) =
      DGRightModuleHom.cohomologyMap φ
        (hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k α) := by
  refine (hX.coe_dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓖 hmax hb _).trans ?_
  rw [coe_dgMorseSuperlevelMaxComponent]
  exact TwistingCocycle.coe_topComponentCohomology_homologyMap_twistedCochainComplexMap
    _ _ _ _ _ _ φ _ α

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **Push-forward of superlevel classes with a nonzero component at the maximum.** If a morphism
`φ : 𝓕 → 𝓖` of DG local systems keeps the component at the maximum of a class of the superlevel
DG Morse complex nonzero, then the image of the class has nonzero component at the maximum. -/
theorem dgMorseSuperlevelMaxComponent_homologyMap_ne_zero
    {𝓖 : DGLocalSystem Y y₀ R} (φ : 𝓕 ⟶ 𝓖) {k : ℤ}
    (α : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k)
    (hα : DGRightModuleHom.cohomologyMap φ
      (hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k α) ≠ 0) :
    hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓖 hmax hb k
      ((homologyMap (((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
          (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
            b))).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ) k).hom α) ≠ 0 := by
  intro h
  apply hα
  rw [← hX.coe_dgMorseSuperlevelMaxComponent_homologyMap_twistedCochainComplexMap hf hdense hθ hc
    S 𝓕 hmax hb φ α, h, ZeroMemClass.coe_zero]

end Superlevel

/-! ### Continuation maps -/

section Continuation

universe w

/-- Under the continuation map `φ` of a continuation cocycle `ν` between the Barraud–Cornea
cocycles of two Morse functions `f₀` and `f₁` on `n`-manifolds, with no entry into a critical point
`x₁` of index `n` of `f₁` from a critical point of index `n` of `f₀` other than `x₀`, the component
at `x₁` of the image of a class is the action of the class of the entry `ν x₀ x₁` on its component
at `x₀`. -/
private theorem coe_dgMorseMaxComponent_homologyMap_continuationHom {M₀ M₁ : Type w}
    [TopologicalSpace M₀] [ChartedSpace E M₀] [IsManifold 𝓘(ℝ, E) ∞ M₀] [CompactSpace M₀]
    [T2Space M₀] [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℝ, E) ∞ M₁]
    [CompactSpace M₁] [T2Space M₁] {f₀ : M₀ → ℝ} {f₁ : M₁ → ℝ}
    {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x} {X₁ : (x : M₁) → TangentSpace 𝓘(ℝ, E) x}
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    {c₀ c₁ : ι → ℝ} (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
    {θ₀ : C(M₀, Y)} {θ₁ : C(M₁, Y)} (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = y₀)
    (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ₁ x = y₀)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    (S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R)
    (S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R)
    {x₀ : criticalPoints 𝓘(ℝ, E) f₀} {x₁ : criticalPoints 𝓘(ℝ, E) f₁}
    (hmax₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x₀ = finrank ℝ E)
    (hmax₁ : manifoldMorseIndex 𝓘(ℝ, E) f₁ x₁ = finrank ℝ E)
    (ν : ContinuationCocycle (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀)
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁))
    (hx : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
      x ≠ x₀ → ν.ν x x₁ = 0)
    {φ : hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 ⟶ hX₁.dgMorseComplex hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕}
    (hφ : φ = ν.continuationHom 𝓕.isDGRightModule)
    {k : ℤ} (α : (hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    (hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k ((homologyMap φ k).hom α) :
        𝓕.isDGRightModule.Cohomology) =
      (𝓕.isDGRightModule.cohomologyAction (ContinuationCocycle.indexClassicalClass
        (loopChain_isDGAlgebra Y y₀ R)
        (fun _ _ hxy ↦ ν.ν_eq_zero_of_lt_of_nonpos (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
        (x := x₀) (y := x₁) (by rw [hmax₀, hmax₁]))).unop
        (hX₀.dgMorseMaxComponent hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k α) := by
  rw [coe_dgMorseMaxComponent, coe_dgMorseMaxComponent, hφ]
  refine (congrArg Subtype.val
    (TwistingCocycle.topComponentCohomology_homologyMap_continuationHom_of_forall_ne
    𝓕.differential (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀) 𝓕.isDGRightModule
    (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one
      (f := f₀) (x : M₀))
    (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one
      (f := f₁) (x : M₁))
    (fun _ _ hxy ↦ ν.ν_eq_zero_of_lt_of_nonpos (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
    ⟨x₀, by rw [sub_add_cancel, hmax₀]⟩ ⟨x₁, by rw [sub_add_cancel, hmax₁]⟩
    (fun x hne ↦ hx x (manifoldMorseIndex_eq_finrank_of_natCast_eq x.property)
      fun h ↦ hne (Subtype.ext h)) α)).trans ?_
  rw [ContinuationCocycle.coe_indexCohomologyEntry_apply]

end Continuation

/-! ### Changing the chain system -/

section ChainSystem

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-- **The component at the maximum does not depend on the chain system.** Under the Morse–Smale
condition, a homotopy `T` from the chain system `S` to `S'` identifies the two DG Morse complexes
by the continuation isomorphism `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy`, and
this isomorphism preserves the component at the maximum: the entries of its cocycle into `x_max`
are the Kronecker symbol, since there are no trajectories between critical points of equal
index. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexIsoOfHomotopy_hom (hMS : hX.IsMorseSmale)
    {S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T : S.Homotopy S') {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ hc S' 𝓕 hmax k
        ((homologyMap (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc hMS T 𝓕).hom k).hom α) =
      hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α := by
  have hone {x : criticalPoints 𝓘(ℝ, E) f}
      (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f xmax) :
      (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).ν x xmax =
        (1 : Matrix _ _ (loopChainAlgebra Y y₀ R)) x xmax :=
    hX.barraudCorneaContinuationCocycle_ν_eq_one_of_le hf hdense hθ hc hMS T hx.le
  apply Subtype.ext
  -- The other critical points of index `n` have no entry into `x_max`.
  refine (coe_dgMorseMaxComponent_homologyMap_continuationHom 𝓕 hX hX hf hf hdense hdense hθ hθ hc
    hc S S' hmax hmax _ (fun x hx hne ↦ by rw [hone (hx.trans hmax.symm), Matrix.one_apply_ne hne])
    (dgMorseComplexIsoOfHomotopy_hom ..) α).trans ?_
  -- The diagonal entry at `x_max` is the unit, whose class acts as the identity.
  rw [ContinuationCocycle.indexClassicalClass_def]
  simp_rw [hone rfl, Matrix.one_apply_eq]
  -- The unit of the subalgebra of cycles is the unit `1` of the chain algebra.
  rw [show (⟨1, _⟩ : (loopChain_isDGAlgebra Y y₀ R).cycles) = 1 from rfl, map_one, map_one,
    MulOpposite.unop_one, one_apply_eq_self]

end ChainSystem

end IsAdaptedPseudoGradient

/-! ### Changing the collapse map -/

namespace IsAdaptedPseudoGradient

universe u

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ₀ θ₁ : C(M, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (H : θ₀.Homotopy θ₁)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (𝓕 : DGLocalSystem Y y₀ R) {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- **The component at the maximum under a change of collapse map.** Under the Morse–Smale
condition, let `H` be a homotopy from `θ₀` to `θ₁`, both sending every critical point to `y₀`.
The continuation map `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom` of `H` multiplies
the component at the maximum by the class of the track `t ↦ H (t, x_max)` of the homotopy at
`x_max`, a loop at `y₀`, acting on the cohomology of `𝓕` through the group ring
`R[π₁(Y, y₀)] = H₀(Ω_{y₀} Y; R)` (`TauCeti.groupAlgebraToLoopChainCohomology`). -/
theorem coe_dgMorseMaxComponent_homologyMap_dgMorseComplexCollapseHom (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ₀ hc S 𝓕).homology k) :
    (hX.dgMorseMaxComponent hf hdense hθ₁ hc S 𝓕 hmax k
        ((homologyMap (hX.dgMorseComplexCollapseHom hf hdense hθ₀ hθ₁ hc H T 𝓕) k).hom α) :
        𝓕.isDGRightModule.Cohomology) =
      (𝓕.isDGRightModule.cohomologyAction (groupAlgebraToLoopChainCohomology Y y₀ R
        (MonoidAlgebra.of R _ (MooreLoopSpace.fundamentalGroupHom y₀
          (H.mooreTrackLoop (hθ₀ xmax) (hθ₁ xmax)))))).unop
        (hX.dgMorseMaxComponent hf hdense hθ₀ hc S 𝓕 hmax k α) := by
  have hempty {x : criticalPoints 𝓘(ℝ, E) f}
      (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f xmax) :
      IsEmpty (hX.morseBrokenTrajectorySpace c x xmax) := by
    rw [hMS.morseBrokenTrajectorySpace_eq_empty_of_le hf hx.le]
    infer_instance
  -- The other critical points of index `n` have no entry into `x_max`.
  refine (coe_dgMorseMaxComponent_homologyMap_continuationHom 𝓕 hX hX hf hf hdense hdense hθ₀ hθ₁
    hc hc S S hmax hmax _ (fun x hx hne ↦ ?_) (dgMorseComplexCollapseHom_def ..) α).trans ?_
  · rw [barraudCorneaCollapseCocycle_ν_eq_mooreHomotopyCocycle_ν]
    exact TwistingChainSystem.MarkedHomotopy.mooreHomotopyCocycle_ν_eq_zero_of_ne hθ₀ hθ₁ H T
      (hempty (hx.trans hmax.symm)) hne
  · -- The diagonal entry at `x_max` is the point chain of the track, a chain of degree zero.
    rw [ContinuationCocycle.indexClassicalClass_def, quotientMk_eq_groupAlgebraToLoopChainCohomology
        ((hX.barraudCorneaCollapseCocycle hf hdense hθ₀ hθ₁ hc H T).ν_mem_zero_of_eq
          (x := xmax) (y := xmax) rfl),
      loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_self, MonoidAlgebra.of_apply]

/-- **Whether the component at the maximum vanishes does not depend on the collapse map.** Under
the Morse–Smale condition, the continuation map of a homotopy of collapse maps sends a class with
zero component at the maximum to one with zero component at the maximum, and conversely: it
multiplies the component by the class of a loop, a unit of `H₀(Ω_{y₀} Y; R)`. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexCollapseHom_eq_zero_iff
    (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ₀ hc S 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ₁ hc S 𝓕 hmax k
        ((homologyMap (hX.dgMorseComplexCollapseHom hf hdense hθ₀ hθ₁ hc H T 𝓕) k).hom α) = 0 ↔
      hX.dgMorseMaxComponent hf hdense hθ₀ hc S 𝓕 hmax k α = 0 := by
  -- The class of the track is a unit of `H₀(Ω_{y₀} Y; R)`, so it acts injectively.
  rw [← Submodule.coe_eq_zero,
    coe_dgMorseMaxComponent_homologyMap_dgMorseComplexCollapseHom (hMS := hMS),
    map_eq_zero_iff _ (𝓕.isDGRightModule.injective_cohomologyAction_of_isUnit
      (((Group.isUnit (MooreLoopSpace.fundamentalGroupHom y₀
        (H.mooreTrackLoop (hθ₀ xmax) (hθ₁ xmax)))).map (MonoidAlgebra.of R _)).map _)),
    Submodule.coe_eq_zero]

end IsAdaptedPseudoGradient

/-! ### Continuation maps between Morse functions -/

namespace IsAdaptedPseudoGradient

universe u v

variable {M₀ M₁ : Type u} [TopologicalSpace M₀] [ChartedSpace E M₀] [IsManifold 𝓘(ℝ, E) ∞ M₀]
  [CompactSpace M₀] [T2Space M₀] [TopologicalSpace M₁] [ChartedSpace E M₁]
  [IsManifold 𝓘(ℝ, E) ∞ M₁] [CompactSpace M₁] [T2Space M₁]
  {f₀ : M₀ → ℝ} {f₁ : M₁ → ℝ} {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M₁) → TangentSpace 𝓘(ℝ, E) x} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M₀, M₁)) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type v} [TopologicalSpace Y] {θ : C(M₁, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ x = y₀)
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝓕 : DGLocalSystem Y y₀ R) {x₀ : criticalPoints 𝓘(ℝ, E) f₀}
  {x₁ : criticalPoints 𝓘(ℝ, E) f₁} (hmax₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x₀ = finrank ℝ E)
  (hmax₁ : manifoldMorseIndex 𝓘(ℝ, E) f₁ x₁ = finrank ℝ E)

/-- **The component at the maximum under a continuation map along `φ`.** Let `x₀` and `x₁` be
critical points of maximal index `n` of `f₀` on `M₀` and of `f₁` on `M₁`, two `n`-manifolds, and let
`T` be a continuation chain system along `φ : M₀ → M₁` whose chains from the other critical points
of index `n` of `f₀` to `x₁` vanish, as they do when `x₀` is the only one. Under the continuation
map `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` of `T`, the component at `x₁`
of the image of a class is its component at `x₀` acted on by the class in
`H₀(Ω_{y₀} Y; R) = R[π₁(Y, y₀)]` (`TauCeti.groupAlgebraToLoopChainCohomology`) of the chain of `T`
from `x₀` to `x₁`. This chain has dimension zero on the continuation space `N(x₀, x₁)`, and its
class is `Σ_z r_z [γ_z]`, for the loops `γ_z` of its points `z` weighted by their coefficients
(`TauCeti.loopChainToGroupAlgebra_cubicalChainSumMap`). For `φ` the identity this compares the
components at the maximum of two Morse functions on one manifold. -/
theorem coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
      x ≠ x₀ → T.chain x x₁ = 0)
    {k : ℤ} (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    (hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) : 𝓕.isDGRightModule.Cohomology) =
      (𝓕.isDGRightModule.cohomologyAction (groupAlgebraToLoopChainCohomology Y y₀ R
        (loopChainToGroupAlgebra Y y₀ R (cubicalChainSumMap R
          (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
            x₀ x₁) (T.chain x₀ x₁))))).unop
        (hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k α) := by
  -- Only the entry from `x₀` contributes to the component at `x₁`.
  refine (coe_dgMorseMaxComponent_homologyMap_continuationHom 𝓕 hX₀ hX₁ hf₀ hf₁ hdense₀ hdense₁
    hθ₀ hθ₁ hc₀ hc₁ S₀ S₁ hmax₀ hmax₁ _ (fun x hx hne ↦ ?_)
    (dgMorseComplexContinuationHom_def ..) α).trans ?_
  · rw [morseContinuationCocycle_ν, hT x hx hne, map_zero]
  · -- The entry from `x₀` to `x₁` is a chain of degree zero, whose class lies in the group ring.
    rw [ContinuationCocycle.indexClassicalClass_def,
      quotientMk_eq_groupAlgebraToLoopChainCohomology
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
          T).ν_mem_zero_of_eq (x := x₀) (y := x₁) (by rw [hmax₀, hmax₁])),
      morseContinuationCocycle_ν]

/-- **Whether the component at the maximum vanishes is preserved by a continuation map along `φ`**
whose chain from `x₀` to `x₁` has a unit as its class in `R[π₁(Y, y₀)]`, such as the class `±[γ]`
of a single continuation trajectory, under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`:
the continuation map then multiplies the component at the maximum by a unit of
`H₀(Ω_{y₀} Y; R)`. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
      x ≠ x₀ → T.chain x x₁ = 0)
    (hu : IsUnit (loopChainToGroupAlgebra Y y₀ R (cubicalChainSumMap R
      (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x₀ x₁)
      (T.chain x₀ x₁))))
    {k : ℤ} (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) = 0 ↔
      hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k α = 0 := by
  -- The class acts injectively on the cohomology of `𝓕`.
  rw [← Submodule.coe_eq_zero,
    coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom (hmax₀ := hmax₀) (hT := hT),
    map_eq_zero_iff _ (𝓕.isDGRightModule.injective_cohomologyAction_of_isUnit (hu.map _)),
    Submodule.coe_eq_zero]

end IsAdaptedPseudoGradient

end TauCeti

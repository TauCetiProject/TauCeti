/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.TopColumn
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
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
With several critical points of index `n`, a class vanishing on the top column still has zero
component at each of them
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero`).
These are the twisted-complex statements
`TauCeti.TwistingCocycle.topComponentCohomology_eq_zero_iff` and
`TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero` for the
Barraud–Cornea cocycle.
If `x_max` is the only critical point of `f`, the component at the maximum is a bijection from DG
Morse cohomology to the cohomology of `𝓕`
(`TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_of_forall_eq`): the DG Morse
homology of a point is the homology of its coefficients, shifted by the dimension.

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
on `φ` is the analogue of the condition `σ_*[F] ≠ 0` on the fibre class. The component at the
maximum is related to the shriek map in `TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr`
(see below). Proposition 2.12, read through the shriek map, is the naturality of the shriek map in
the coefficients (`TauCeti.IsAdaptedPseudoGradient.shiftMap_dgMorseComplexUmkehrHom_naturality`,
in `TauCeti.Geometry.Manifold.Morse.DG.Umkehr`), and Corollary 2.13, read through the shriek map,
is in `TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.LivesOver`.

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
maps of Barraud–Damian–Humilière–Oancea's book, Chapter 6. For any continuation cocycle from the
Barraud–Cornea cocycle of `f` to that of a Morse function `f'` on a manifold of the same
dimension, in which no critical point of index `n` other than `x_max` has an entry into the
maximum `x'_max` of `f'`, the component at `x'_max` of the image of a class is the action of the
class of the entry from `x_max` to `x'_max` on its component at `x_max`
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_continuationHom`, from
`TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_continuationHom_of_forall_ne`). There
are no trajectories between critical points of equal index, so in each comparison of data on `M`
only the diagonal entry at `x_max` contributes to the component at the maximum:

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
  `TauCeti.IsAdaptedPseudoGradient`).

So whether a class of DG Morse homology has nonzero component at the maximum, the Morse-side
condition of the reference's Proposition 2.5 for living over the fundamental class, does not depend
on the chain system or on the collapse map.

With coefficients in a classical local system `L`, concentrated in degree zero
(`TauCeti.classicalDGLocalSystem`), the DG Morse complex in the top degree `-n` consists of the
chains `α ⊗ x_max`, with `α` in the fibre `L(y₀)`, whose cohomology is `L(y₀)` itself. So the
component at a unique maximum is injective in degree `-n`
(`TauCeti.IsAdaptedPseudoGradient.injective_dgMorseMaxComponent_classical`), and it is surjective
as soon as the differential out of degree `-n` vanishes
(`TauCeti.IsAdaptedPseudoGradient.surjective_dgMorseMaxComponent_classical`): the top homology is
then identified with the fibre at the base point by the component at the maximum, so every nonzero
class has nonzero component there. This is the case of the orientation local system on the
nonorientable `ℝℙ²`, in `TauCeti.Geometry.Manifold.Morse.DG.RealProjectivePlane`. The
differential vanishes when the cocycle entries out of a unique maximum act by zero on `L(y₀)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_d_eq_zero_classical`). More precisely, a chain of
degree `-n` is a cycle exactly when these entries kill its value at the maximum
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_d_eq_zero_iff_classical`), and an element `a` of
`L(y₀)` is then the component of the class of the cycle `a ⊗ x_max`
(`TauCeti.IsAdaptedPseudoGradient.exists_dgMorseMaxComponent_classical_eq_mk`).

Barraud, Damian, Humilière and Oancea characterize the classes living over the fundamental class
of the base by their component at the maximum (Proposition 2.5) and by the top column of the
spectral sequence (Proposition 2.6). This file gives the Morse side of that characterization. The
component at the maximum is related to the shriek map `i_!` of the inclusion of a point in
`TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr`: for a compact boundaryless base, `i_! α`
vanishes exactly when the component of `α` at the maximum does
(`TauCeti.IsAdaptedPseudoGradient.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_forall_eq`),
provided the maximum is the only critical point of top index with a nonzero entry of the
continuation cocycle into the point, and the class of that entry in `H₀(Ω_{y₀} Y; R)` is a unit.
Both hypotheses hold along a Morse–Smale map, for a continuation chain system representing
fundamental classes of the continuation spaces, in
`TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.Representing`. The shriek-map form of
Proposition 2.6, that `i_! α` vanishes exactly when `α` vanishes on the top column of the index
spectral sequence, and its ordinary top class with classical coefficients are in
`TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.LivesOver`. The same characterizations for a
sublevel of a Morse function relative to its boundary, on the component at the maximum of the
superlevel, are in `TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.Relative`.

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
* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff_of_forall_eq`: at the only
  critical point, it vanishes only on the zero class.
* `TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_of_forall_eq`: at the only
  critical point, it is a bijection onto the cohomology of the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_eq_zero_iff_dgMorseMaxComponent_eq_zero`:
  and exactly on the classes vanishing on the top column of the index spectral sequence.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero`:
  at any critical point of maximal index, it vanishes on the classes vanishing on the top column.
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
* `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelMaxComponent_eq_zero_iff_of_forall_eq`: when it
  is the only critical point at or above `b`, the component vanishes only on the zero class.
* `TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseSuperlevelMaxComponent_of_forall_eq`: it is then
  a bijection onto the cohomology of the coefficients.
* `dgMorseSuperlevelMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): at any critical point of maximal index at or above `b`, the
  component vanishes on the classes vanishing on the top column.
* `indexToTopColumnEInfty_eq_zero_iff_dgMorseSuperlevelMaxComponent_eq_zero` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): the component at the only critical point of maximal index at
  or above `b` detects the top column of the index spectral sequence of the superlevel.
* `TauCeti.IsAdaptedPseudoGradient.injective_dgMorseMaxComponent_classical`,
  `TauCeti.IsAdaptedPseudoGradient.surjective_dgMorseMaxComponent_classical`: with classical
  coefficients, in the top degree, the component at a unique maximum is injective, and surjective
  when the differential out of the top degree vanishes.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_d_eq_zero_iff_classical`: with classical
  coefficients, a top-degree chain is a cycle exactly when the cocycle entries out of a unique
  maximum kill its value there.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_d_eq_zero_classical`,
  `TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_classical`: with classical
  coefficients, when the cocycle entries out of a unique maximum act by zero on the fibre, the
  differential out of the top degree vanishes and the component at the maximum is bijective there.
* `TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_continuationHom`: a
  continuation cocycle to the Barraud–Cornea cocycle of a second Morse function, on a manifold of
  the same dimension, acts on the component at the maximum by the class of its entry between the
  maxima.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_homologyMap_dgMorseComplexIsoOfHomotopy_hom`:
  changing the chain system preserves the component at the maximum.
* `TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexCollapseHom`:
  changing the collapse map multiplies it by the class of the track of the homotopy at `x_max`.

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

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}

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

/-- **A single critical point detects every class.** If the critical point `x_max` of index `n`,
the dimension of `M`, is the only critical point of `f`, as for the point `ℝ⁰` and any function, a
DG Morse cohomology class vanishes exactly when its component at `x_max` does: there are no
critical points of lower index from which a class could come
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff`). -/
theorem dgMorseMaxComponent_eq_zero_iff_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) f, x = xmax) {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α = 0 ↔ α = 0 :=
  (hX.dgMorseMaxComponent_eq_zero_iff_topComponentCohomology hf hdense hθ hc S 𝓕 hmax α).trans
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).topComponentCohomology_eq_zero_iff_of_forall_eq
      _ _ _ _ hall α)

/-- **A single critical point: every class of the coefficients is a component.** If the critical
point `x_max` of index `n`, the dimension of `M`, is the only critical point of `f`, every class of
`H^{k + n}(𝓕)` is the component at `x_max` of a DG Morse cohomology class of degree `k`, that of
the cycle `z ⊗ x_max` of a cycle `z` of `𝓕`. -/
theorem surjective_dgMorseMaxComponent_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) f, x = xmax) (k : ℤ) :
    Function.Surjective (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k) := by
  rw [dgMorseMaxComponent]
  -- The composite `LinearEquiv.ofEq _ _ _ ∘ₗ topComponentCohomology` is, as a function, the
  -- composite of the two underlying functions (`LinearMap.coe_comp`), and both are surjective.
  exact (LinearEquiv.ofEq _ _ (by rw [sub_add_cancel])).surjective.comp
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).surjective_topComponentCohomology_of_forall_eq
      _ _ _ _ hall k)

/-- **The DG Morse homology of a single critical point is the homology of the coefficients.** If
the critical point `x_max` of index `n`, the dimension of `M`, is the only critical point of `f`,
as for the point `ℝ⁰` and any function, the component at `x_max` is a bijection
`Hᵏ(𝓕 ⊗ ⟨x_max⟩) → H^{k + n}(𝓕)`, from DG Morse cohomology to the cohomology of `𝓕`. -/
theorem bijective_dgMorseMaxComponent_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) f, x = xmax) (k : ℤ) :
    Function.Bijective (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k) :=
  ⟨(injective_iff_map_eq_zero _).2 fun α ↦
      (hX.dgMorseMaxComponent_eq_zero_iff_of_forall_eq hf hdense hθ hc S 𝓕 hmax hall α).1,
    hX.surjective_dgMorseMaxComponent_of_forall_eq hf hdense hθ hc S 𝓕 hmax hall k⟩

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

/-- **A class vanishing on the top column has zero component at every maximum.** For any critical
point `x_max` of index `n`, unique or not, a DG Morse cohomology class that vanishes on the top
column `E^∞_{n,*}` of the index spectral sequence has zero component at `x_max`. -/
theorem dgMorseMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero {k : ℤ}
    {α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k}
    (hα : ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexToTopColumnEInfty 𝓕.differential
        𝓕.isDGRightModule
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x) k).hom α = 0) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α = 0 :=
  (hX.dgMorseMaxComponent_eq_zero_iff_topComponentCohomology hf hdense hθ hc S 𝓕 hmax α).2
    ((hX.barraudCorneaCocycle hf hdense hθ hc S)
      |>.topComponentCohomology_eq_zero_of_indexToTopColumnEInfty_eq_zero _ _ _ _ hα)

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
/-- **A single critical point in a superlevel detects every class.** If the critical point `x_max`
of index `n`, the dimension of `M`, is the only critical point of `f` at or above a level
`b ≤ f(x_max)`, as when `{f ≥ b}` is a small ball around a maximum, a class of the superlevel DG
Morse complex vanishes exactly when its component at `x_max` does. -/
theorem dgMorseSuperlevelMaxComponent_eq_zero_iff_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) f, b ≤ f x → x = xmax)
    {k : ℤ} (α : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k) :
    hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k α = 0 ↔ α = 0 := by
  rw [← Submodule.coe_eq_zero, coe_dgMorseSuperlevelMaxComponent, Submodule.coe_eq_zero]
  exact TwistingCocycle.topComponentCohomology_eq_zero_iff_of_forall_eq _ _ _ _ _
    (fun y ↦ Subtype.ext (hall _ y.property)) α

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **A single critical point in a superlevel: every class of the coefficients is a component.** If
the critical point `x_max` of index `n`, the dimension of `M`, is the only critical point of `f` at
or above a level `b ≤ f(x_max)`, every class of `H^{k + n}(𝓕)` is the component at `x_max` of a
class of degree `k` of the superlevel DG Morse complex, that of the cycle `z ⊗ x_max` of a cycle `z`
of `𝓕`. -/
theorem surjective_dgMorseSuperlevelMaxComponent_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) f, b ≤ f x → x = xmax) (k : ℤ) :
    Function.Surjective (hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k) := by
  rw [dgMorseSuperlevelMaxComponent]
  -- As for `surjective_dgMorseMaxComponent_of_forall_eq`, the component is as a function the
  -- composite of `topComponentCohomology` and `LinearEquiv.ofEq`, and both are surjective.
  exact (LinearEquiv.ofEq _ _ (by rw [sub_add_cancel])).surjective.comp
    (TwistingCocycle.surjective_topComponentCohomology_of_forall_eq _ _ _ _ _
      (fun y ↦ Subtype.ext (hall _ y.property)) k)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **The homology of a superlevel with a single critical point is the homology of the
coefficients.** If the critical point `x_max` of index `n`, the dimension of `M`, is the only
critical point of `f` at or above a level `b ≤ f(x_max)`, the component at `x_max` is a bijection
from the cohomology of degree `k` of the superlevel DG Morse complex to `H^{k + n}(𝓕)`. -/
theorem bijective_dgMorseSuperlevelMaxComponent_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) f, b ≤ f x → x = xmax) (k : ℤ) :
    Function.Bijective (hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k) :=
  ⟨(injective_iff_map_eq_zero _).2 fun α ↦
      (hX.dgMorseSuperlevelMaxComponent_eq_zero_iff_of_forall_eq hf hdense hθ hc S 𝓕 hmax hb
        hall α).1,
    hX.surjective_dgMorseSuperlevelMaxComponent_of_forall_eq hf hdense hθ hc S 𝓕 hmax hb hall k⟩

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **The component at the only critical point of maximal index of a superlevel detects its top
column.** If `x_max` is the only critical point of index `n`, the dimension of `M`, at or above a
level `b ≤ f(x_max)`, a class of the superlevel DG Morse complex vanishes on the top column
`E^∞_{n,*}` of the index spectral sequence of that complex exactly when its component at `x_max`
vanishes. -/
theorem indexToTopColumnEInfty_eq_zero_iff_dgMorseSuperlevelMaxComponent_eq_zero
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, b ≤ f x →
      manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E → x = xmax)
    {k : ℤ} (α : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
          (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
            b))).indexToTopColumnEInfty 𝓕.differential 𝓕.isDGRightModule
      (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x.val) k).hom α = 0 ↔
      hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k α = 0 := by
  rw [← Submodule.coe_eq_zero (x := hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k
    α), coe_dgMorseSuperlevelMaxComponent, Submodule.coe_eq_zero]
  exact TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero _ _ _ _ _
    (fun y ↦ Subtype.ext (Subtype.ext (huniq _ y.val.property
      (manifoldMorseIndex_eq_finrank_of_natCast_eq y.property)))) α

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **A superlevel class vanishing on the top column has zero component at every maximum.** For any
critical point `x_max` of index `n`, the dimension of `M`, at or above the level `b`, unique or not,
a class of the superlevel DG Morse complex that vanishes on the top column `E^∞_{n,*}` of the index
spectral sequence of that complex has zero component at `x_max`. -/
theorem dgMorseSuperlevelMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero {k : ℤ}
    {α : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕).homology k}
    (hα : (((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x | b ≤ f x}
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
          (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
            b))).indexToTopColumnEInfty 𝓕.differential 𝓕.isDGRightModule
      (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x.val) k).hom α =
        0) :
    hX.dgMorseSuperlevelMaxComponent hf hdense hθ hc S 𝓕 hmax hb k α = 0 := by
  rw [← Submodule.coe_eq_zero, coe_dgMorseSuperlevelMaxComponent, Submodule.coe_eq_zero]
  exact TwistingCocycle.topComponentCohomology_eq_zero_of_indexToTopColumnEInfty_eq_zero
    _ _ _ _ _ hα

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

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type uM} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {f' : M' → ℝ} {X' : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  {ι' : Type*} {hX' : IsAdaptedPseudoGradient f' X'} {c' : ι' → ℝ} {hf' : IsMorse 𝓘(ℝ, E') f'}
  {hdense' : ∀ x y : criticalPoints 𝓘(ℝ, E') f', Ioo (f' y) (f' x) ⊆ closure (range c')}
  {θ' : C(M', Y)} {hθ' : ∀ x : criticalPoints 𝓘(ℝ, E') f', θ' x = y₀}
  {hc' : ∀ i (x : criticalPoints 𝓘(ℝ, E') f'), c' i ≠ f' x}
  [Fintype (criticalPoints 𝓘(ℝ, E') f')]
  {S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f' ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f' x : ℤ)) (hX'.morseBrokenTrajectorySpaceComp hc') R}
  {xmax' : criticalPoints 𝓘(ℝ, E') f'}

/-- **The component at the maximum under a continuation map.** Let `ν` be a continuation cocycle
from the Barraud–Cornea cocycle of `f` on `M` to that of a Morse function `f'` on a manifold `M'`
of the same dimension `n`, and let `φ` be its continuation map. If no critical point of `f` of
index `n` other than `x_max` has an entry into the critical point `x'_max` of `f'` of index `n`,
the component at `x'_max` of the image of a class is the action of the class in
`H⁰(Ω_{y₀} Y; R)` of the entry `ν x_max x'_max` on the component of the class at `x_max`. -/
theorem coe_dgMorseMaxComponent_homologyMap_continuationHom
    (hmax' : manifoldMorseIndex 𝓘(ℝ, E') f' xmax' = finrank ℝ E')
    (hdim : finrank ℝ E = finrank ℝ E')
    (ν : ContinuationCocycle (hX.barraudCorneaCocycle hf hdense hθ hc S)
      (hX'.barraudCorneaCocycle hf' hdense' hθ' hc' S'))
    (hx : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E → x ≠ xmax → ν.ν x xmax' = 0)
    {φ : hX.dgMorseComplex hf hdense hθ hc S 𝓕 ⟶ hX'.dgMorseComplex hf' hdense' hθ' hc' S' 𝓕}
    (hφ : φ = ν.continuationHom 𝓕.isDGRightModule)
    {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    (hX'.dgMorseMaxComponent hf' hdense' hθ' hc' S' 𝓕 hmax' k ((homologyMap φ k).hom α) :
        𝓕.isDGRightModule.Cohomology) =
      (𝓕.isDGRightModule.cohomologyAction (ContinuationCocycle.indexClassicalClass
        (loopChain_isDGAlgebra Y y₀ R)
        (fun _ _ hxy ↦ ν.ν_eq_zero_of_lt_of_nonpos (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
        (x := xmax) (y := xmax') (by rw [hmax, hmax', hdim]))).unop
        (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α) := by
  -- Both components are read with the top index `(n - 1) + 1` of `M`.
  have hq' (x : criticalPoints 𝓘(ℝ, E') f') :
      (manifoldMorseIndex 𝓘(ℝ, E') f' x : ℤ) ≤ (finrank ℝ E : ℤ) - 1 + 1 :=
    hdim ▸ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f') (x : M')
  rw [coe_dgMorseMaxComponent, coe_dgMorseMaxComponent, hφ]
  refine (TwistingCocycle.coe_topComponentCohomology_congr 𝓕.differential
    (hX'.barraudCorneaCocycle hf' hdense' hθ' hc' S') 𝓕.isDGRightModule hq' (by rw [hdim])
    (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f') (x : M'))
    ⟨xmax', by rw [sub_add_cancel, hmax', hdim]⟩ ⟨xmax', by rw [sub_add_cancel, hmax']⟩ rfl k
    _).symm.trans ?_
  refine (congrArg Subtype.val
    (TwistingCocycle.topComponentCohomology_homologyMap_continuationHom_of_forall_ne
    𝓕.differential (hX.barraudCorneaCocycle hf hdense hθ hc S) 𝓕.isDGRightModule
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one
      (f := f) (x : M)) hq'
    (fun _ _ hxy ↦ ν.ν_eq_zero_of_lt_of_nonpos (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
    ⟨xmax, by rw [sub_add_cancel, hmax]⟩ ⟨xmax', by rw [sub_add_cancel, hmax', hdim]⟩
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
  refine (coe_dgMorseMaxComponent_homologyMap_continuationHom hX hf hdense hθ hc S 𝓕 hmax hmax rfl
    _ (fun x hx hne ↦ by rw [hone (hx.trans hmax.symm), Matrix.one_apply_ne hne])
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
  -- The other critical points of index `n` have no entry into `x_max`.
  refine (coe_dgMorseMaxComponent_homologyMap_continuationHom hX hf hdense hθ₀ hc S 𝓕 hmax hmax
    rfl _ (fun x hx hne ↦ ?_) (dgMorseComplexCollapseHom_def ..) α).trans ?_
  · exact hX.barraudCorneaCollapseCocycle_ν_eq_zero_of_le hf hdense hθ₀ hθ₁ hc H hMS T
      (hx.trans hmax.symm).le hne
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

namespace IsAdaptedPseudoGradient

/-! ### Classical coefficients in the top degree -/

section Classical

universe u w

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y}
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (L : LocalCoefficientSystem.{u, u, w} R Y) {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- **With classical coefficients the component at a unique maximum is injective in the top
degree.** Let `L` be a local system on `Y`, read at `y₀` as a DG local system concentrated in
degree zero, and `x_max` the only critical point of index `n`, the dimension of `M`. In degree
`k = -n` a chain of the DG Morse complex has a value of degree `k + ind x ≠ 0` at every other
critical point `x`, hence vanishes there, and the fibre `L(y₀)` has zero differential. So a class
of degree `-n` with zero component at `x_max` is zero. -/
theorem injective_dgMorseMaxComponent_classical
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    {k : ℤ} (hk : k + finrank ℝ E = 0) :
    Function.Injective (hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ L) hmax
      k) := by
  obtain rfl : k = -(finrank ℝ E : ℤ) := by omega
  set e := twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
    (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L)
      (-(finrank ℝ E : ℤ))
  rw [injective_iff_map_eq_zero]
  intro α hα
  obtain ⟨g, hg, rfl⟩ := (hX.dgMorseComplex hf hdense hθ hc S
    (classicalDGLocalSystem y₀ L)).exists_homologyπ_moduleCatCyclesMk_eq
      (-(finrank ℝ E : ℤ) + 1) (by simp) α
  -- The value at the maximum is a boundary of the fibre, whose differential is zero.
  obtain ⟨a, ha⟩ :=
    (dgMorseMaxComponent_homologyπ_eq_zero_iff hX hf hdense hθ hc S _ hmax g hg).1 hα
  have hg0 : g = 0 := by
    refine e.map_eq_zero_iff.1 (Subtype.ext (funext fun p ↦ ?_))
    rw [ZeroMemClass.coe_zero, Pi.zero_apply]
    by_cases hp : p = xmax
    · subst hp
      exact ha.symm.trans (LinearMap.congr_fun (classicalDGLocalSystem_differential L) a)
    · -- Away from the maximum the value has degree `ind p - n ≠ 0` in the trivial grading.
      exact ((mem_trivialGrading_iff R _).1 (mem_twistedTotalGrading_iff.1 (e g).property p)
        ).resolve_left fun h ↦ hp (huniq p (by omega))
  subst hg0
  have : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).moduleCatCyclesMk 0
      (-(finrank ℝ E : ℤ) + 1) (by simp) hg = 0 :=
    (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).moduleCat_iCycles_injective
      _ (by rw [iCycles_moduleCatCyclesMk, map_zero])
  rw [this, map_zero]

/-- **With classical coefficients a cycle `a ⊗ x_max` gives a top class with component `a`.** Let
`L` be a local system on `Y`, read at `y₀` as a DG local system concentrated in degree zero, and
`x_max` a critical point of index `n`, the dimension of `M`. If every chain of degree `k = -n` with
value `a` at the maximum is a cycle, the chain `a ⊗ x_max` is one, and its class has component at
the maximum the class of `a`. -/
theorem exists_dgMorseMaxComponent_classical_eq_mk {k : ℤ} (hk : k + finrank ℝ E = 0)
    (a : (isDGRightModule_fiber L).cycles)
    (hd : ∀ g, (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) k g :
          criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) xmax = a →
      ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).d k (k + 1)).hom g =
        0) :
    ∃ α, (hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ L) hmax k α :
        (classicalDGLocalSystem y₀ L).isDGRightModule.Cohomology) = Submodule.Quotient.mk a := by
  obtain rfl : k = -(finrank ℝ E : ℤ) := by omega
  set e := twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
    (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L)
      (-(finrank ℝ E : ℤ))
  classical
  -- The chain `a ⊗ x_max` of degree `-n`.
  have hz : Pi.single xmax (a : L.obj (FundamentalGroupoid.mk y₀)) ∈ twistedTotalGrading
      (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀)))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (-(finrank ℝ E : ℤ)) := by
    refine mem_twistedTotalGrading_iff.2 fun p ↦ (mem_trivialGrading_iff R _).2 ?_
    by_cases hp : p = xmax
    · subst hp
      left
      omega
    · right
      exact Pi.single_eq_of_ne hp _
  -- The chain `a ⊗ x_max` takes the value `a` at the maximum.
  have hval : (e (e.symm ⟨_, hz⟩) :
      criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) xmax = a :=
    (congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨_, hz⟩)) xmax).trans
      (Pi.single_eq_same _ _)
  have hg := hd _ hval
  refine ⟨(hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).homologyπ _
    ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).moduleCatCyclesMk _ _
      (by simp) hg), ?_⟩
  refine (coe_dgMorseMaxComponent_homologyπ hX hf hdense hθ hc S _ hmax _ hg).trans ?_
  congr 1
  exact Subtype.ext hval

/-- **With classical coefficients the component at the maximum is surjective in the top degree
when the differential out of it vanishes.** Let `L` be a local system on `Y`, read at `y₀` as a DG
local system concentrated in degree zero, and `x_max` a critical point of index `n`, the dimension
of `M`. If the differential of the DG Morse complex out of degree `k = -n` vanishes, every element
`a` of the fibre `L(y₀)` gives a cycle `a ⊗ x_max`, whose component at the maximum is the class of
`a`. -/
theorem surjective_dgMorseMaxComponent_classical {k : ℤ} (hk : k + finrank ℝ E = 0)
    (hd : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).d k (k + 1) = 0) :
    Function.Surjective (hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ L)
      hmax k) := by
  rintro ⟨u, hu⟩
  obtain ⟨z, -, rfl⟩ := (isDGRightModule_fiber L).mem_cohomologyGrading.1 hu
  obtain ⟨α, hα⟩ := hX.exists_dgMorseMaxComponent_classical_eq_mk hf hdense hθ hc S L hmax hk z
    fun g _ ↦ by
      rw [hd]
      exact (LinearMap.congr_fun ModuleCat.hom_zero _).trans (LinearMap.zero_apply _)
  exact ⟨α, Subtype.ext hα⟩

/-- **With classical coefficients a top-degree chain is a cycle exactly when the cocycle entries
out of the maximum kill its value there.** Let `L` be a local system on `Y`, read at `y₀` as a DG
local system concentrated in degree zero, and `x_max` the only critical point of index `n`, the
dimension of `M`. A chain of degree `k = -n` vanishes away from `x_max`, and the fibre `L(y₀)` has
zero differential, so the chain is a cycle exactly when every entry of the Barraud–Cornea cocycle
out of `x_max` kills its value at `x_max`. -/
theorem dgMorseComplex_d_eq_zero_iff_classical
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    {k : ℤ} (hk : k + finrank ℝ E = 0)
    (g : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X k) :
    ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).d k (k + 1)).hom g = 0 ↔
      ∀ y, classicalAction L (MulOpposite.op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y))
        ((twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) k g :
            criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) xmax) = 0 := by
  refine (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl g).trans
    (funext_iff.trans (forall_congr' fun y ↦ ?_))
  -- The fibre has zero differential, so only the entries of the cocycle contribute. The complex in
  -- which `g` lives depends on that differential, so the motive of a rewrite with
  -- `classicalDGLocalSystem_differential` is not type-correct, and the lemmas are applied as terms.
  refine Eq.congr_left ((twistedDifferential_apply _ _ _ _).trans ((congrArg₂ (· + ·)
    (LinearMap.congr_fun (classicalDGLocalSystem_differential _) _)
    (Finset.sum_eq_single xmax (fun p _ hp ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim))).trans
      ((zero_add _).trans ?_)))
  · -- Away from the maximum the value has degree `ind p - n ≠ 0` in the trivial grading.
    have hp0 := ((mem_trivialGrading_iff R _).1 (mem_twistedTotalGrading_iff.1
      (twistedCochainComplexXEquiv _ _ (isDGRightModule_fiber L) k g).property p)).resolve_left
        fun h ↦ hp (huniq p (by omega))
    exact (congrArg _ ((congrArg _ hp0).trans (map_zero _))).trans (smul_zero _)
  · -- The value at the maximum has degree zero, so its Koszul sign is `1`.
    refine (congrArg _ ((koszulTwist_one_eq_negOnePow_smul (q := 0)
      ((mem_trivialGrading_iff R _).2 (Or.inl rfl))).trans ?_)).trans
        (op_smul_eq_classicalAction L _ _)
    rw [Int.negOnePow_zero, one_smul]
    -- Both sides are the value of `g` at the maximum, typed in the carrier of the DG local system
    -- `classicalDGLocalSystem y₀ L` on the left and in the fibre `L(y₀)` on the right; these agree
    -- by unfolding `classicalDGLocalSystem`.
    rfl

/-- **With classical coefficients the top-degree chains are cycles when the cocycle entries out of
the maximum act by zero.** Let `L` be a local system on `Y`, read at `y₀` as a DG local system
concentrated in degree zero, and `x_max` the only critical point of index `n`, the dimension of
`M`. If every entry of the Barraud–Cornea cocycle out of `x_max` acts by zero on the fibre `L(y₀)`,
the differential of the DG Morse complex out of degree `k = -n` vanishes. For a constant local
system the entries act through their augmentation (`TauCeti.op_smul_constantFunctor`), so it
suffices that these augmentations vanish. -/
theorem dgMorseComplex_d_eq_zero_classical
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    (hm : ∀ (y : criticalPoints 𝓘(ℝ, E) f) (a : L.obj (FundamentalGroupoid.mk y₀)),
      MulOpposite.op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y) • a = 0)
    {k : ℤ} (hk : k + finrank ℝ E = 0) :
    (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).d k (k + 1) = 0 := by
  ext g
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact (hX.dgMorseComplex_d_eq_zero_iff_classical hf hdense hθ hc S L huniq hk g).2 fun y ↦
    (op_smul_eq_classicalAction L _ _).symm.trans (hm y _)

/-- **With classical coefficients the component at a unique maximum is bijective in the top degree
when the cocycle entries out of the maximum act by zero.** The hypotheses are those of
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_d_eq_zero_classical`. -/
theorem bijective_dgMorseMaxComponent_classical
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    (hm : ∀ (y : criticalPoints 𝓘(ℝ, E) f) (a : L.obj (FundamentalGroupoid.mk y₀)),
      MulOpposite.op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y) • a = 0)
    {k : ℤ} (hk : k + finrank ℝ E = 0) :
    Function.Bijective (hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ L) hmax
      k) :=
  ⟨hX.injective_dgMorseMaxComponent_classical hf hdense hθ hc S L hmax huniq hk,
    hX.surjective_dgMorseMaxComponent_classical hf hdense hθ hc S L hmax hk
      (hX.dgMorseComplex_d_eq_zero_classical hf hdense hθ hc S L huniq hm hk)⟩

end Classical

end IsAdaptedPseudoGradient

end TauCeti

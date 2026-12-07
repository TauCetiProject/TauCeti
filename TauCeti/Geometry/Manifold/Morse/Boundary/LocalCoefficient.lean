/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.PiDegree
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.AlgebraicTopology.LocalCoefficient
public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Sign

/-!
# The Morse boundary with coefficients in a local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, `𝔬 : TauCeti.MorseOrientation f X` a choice of orientations of the unstable manifolds, and
`L` a local coefficient system of `R`-modules on `M` (`TauCeti.LocalCoefficientSystem`), a functor
from the fundamental groupoid of `M` to `R`-modules. This file defines the Morse boundary with
coefficients in `L`: the chains are the families `c` with `c p` in the fibre `L(p)` at each
critical point `p`, and a trajectory from `p` to `q` acts by parallel transport along it,
weighted by its sign.

A trajectory through a point `y` of the middle-level slice from `p` to `q`
(`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice`) traces a path from `p` to `q`
(`Flow.connectingPath`), whose homotopy class is
`TauCeti.IsAdaptedPseudoGradient.trajectoryPathClass`. The component `L(p) → L(q)` of the
boundary (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap`) is, when
`ind p = ind q + 1`, the sum over these trajectories of their signs
`TauCeti.IsAdaptedPseudoGradient.trajectorySign` times the transports along them, and `0`
otherwise; the boundary (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`) assembles these
components. As for the integral boundary, the definitions take no Morse–Smale hypothesis, and are
the signed counts of trajectories only when `X` is Morse–Smale.

The main results, all but the reversal and parity formulas under the Morse–Smale condition, are:

* **constant coefficients** (`IsMorseSmale.twistedMorseBoundary_constant`): for the constant system
  with fibre `N`, transport is the identity and the boundary is the integral boundary acting on
  `N`-valued chains; for `N = R` it is `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary`
  (`IsMorseSmale.twistedMorseBoundary_constant_eq_signedMorseBoundary`);
* **naturality** (`IsMorseSmale.twistedMorseBoundary_naturality`): a morphism of local systems
  commutes with the boundaries, so `∂ ∘ ∂ = 0` passes along isomorphisms of local systems
  (`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_of_iso`);
* **reversal of orientations** (`twistedMorseBoundaryMap_reverse`, with no Morse–Smale
  hypothesis): reversing the orientations at the critical points of a set `S` changes the sign of
  the component from `p` to `q` once for each of `p` and `q` that lies in `S`;
* **the parity sign** (`twistedMorseBoundary_neg_one_pow_smul`, with no Morse–Smale hypothesis):
  the boundary anticommutes with multiplying the value of a chain at `p` by `(-1) ^ ind p`;
* **the square of the boundary**
  (`IsMorseSmale.twistedMorseBoundary_twistedMorseBoundary_single_apply`): the component
  `L(p) → L(r)` of `∂ ∘ ∂` is the sum over the broken index-two trajectories from `p` to `r`
  (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySet`) of their signs
  `TauCeti.IsAdaptedPseudoGradient.brokenTrajectorySign` times the transports along their
  concatenated paths (`TauCeti.IsAdaptedPseudoGradient.brokenTrajectoryPathClass`). Hence
  `∂ ∘ ∂ = 0` exactly when these sums vanish
  (`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_iff`).

The last statement is the algebraic half of `∂² = 0` with local coefficients. The geometric half is
that the broken trajectories from `p` to `r` are the ends of the compact one-dimensional space of
index-two trajectories, that the two ends of each of its arcs carry opposite signs, and that the
arc is a homotopy between their concatenated paths, so that their transports agree. That half,
and with it `∂² = 0`, is proved in
`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Differential`
(`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`).

When `∂ ∘ ∂ = 0`, the boundary is the differential of the **Morse complex with coefficients in
`L`** (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`). It is written in the cohomological
grading `C^{-n} = C_n` of differential graded modules, with the families supported on the critical
points of Morse index `n` in degree `-n` (`TauCeti.twistedMorseGrading`), the boundary having
degree one there (`TauCeti.IsAdaptedPseudoGradient.isHomogeneous_twistedMorseBoundary`), so that it
compares directly with the DG Morse complex. It is a functor of the local system: a morphism of
local systems, applied at every critical point, is a cochain map
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexMap`), and isomorphic local
systems give isomorphic complexes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexIso`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `trajectoryPathClass`: the homotopy class of the path traced by a trajectory; for `-X` it is
  the reversed class (`neg_trajectoryPathClass`).
* `brokenTrajectoryPathClass`: the homotopy class of the concatenated path of a broken trajectory.
* `twistedMorseBoundaryMap`: the component `L(p) → L(q)` of the twisted Morse boundary.
* `twistedMorseBoundary`: the Morse boundary with coefficients in `L`.
* `twistedMorseComplex`: the Morse complex with coefficients in `L`, when the boundary squares to
  zero.
* `twistedMorseComplexHomOfMem`: degreewise maps from a cochain complex into it, given by linear
  maps to the chains that land in the right degrees; `isIso_twistedMorseComplexHomOfMem`: they are
  isomorphisms when those maps are bijective onto those degrees.
* `twistedMorseComplexToChains`, `twistedMorseComplexOfChains`: its terms read among all chains,
  and the part of a chain in a given degree.
* `projective_twistedMorseComplex_X`: its terms are projective when the fibres of `L` are.
* `IsMorseSmale.twistedMorseComplexMap`, `IsMorseSmale.twistedMorseComplexIso`: the cochain map
  of a morphism of local systems, and the isomorphism of an isomorphism.

In the namespace `TauCeti`:

* `twistedMorseGrading`: the Morse-index grading of the chains with coefficients in `L`, in
  cohomological degrees.
* `instDecompositionTwistedMorseGrading`: this grading is a direct-sum decomposition, so that the
  projection onto one degree is `TauCeti.homogeneousComponent (twistedMorseGrading f L) n`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the Morse complex over `ℤ`).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### Paths along trajectories -/

/-- The homotopy class of the path from `p` to `q` traced by the trajectory through a point `y` of
the middle-level slice of trajectories from `p` to `q` (`Flow.connectingPath`). -/
noncomputable def trajectoryPathClass {p q : M} (y : hX.morseTrajectorySlice p q) :
    Path.Homotopic.Quotient p q :=
  .mk (Flow.connectingPath (hX.mem_morseTrajectorySlice.1 y.property).1
    (hX.mem_morseTrajectorySlice.1 y.property).2.1)

/-- The path class of a trajectory is the class of the path it traces. -/
theorem trajectoryPathClass_def {p q : M} (y : hX.morseTrajectorySlice p q) :
    hX.trajectoryPathClass y =
      .mk (Flow.connectingPath (hX.mem_morseTrajectorySlice.1 y.property).1
        (hX.mem_morseTrajectorySlice.1 y.property).2.1) :=
  (rfl)

/-- **Trajectories of `-X` trace the reversed paths.** A point `y` of the middle-level slice of
trajectories of `X` from `p` to `q` also lies on a trajectory of `-X` from `q` to `p`
(`TauCeti.IsAdaptedPseudoGradient.neg_morseTrajectorySlice`), and the path class it traces for
`-X` is the reverse of the one it traces for `X`. -/
theorem neg_trajectoryPathClass (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    (y : hX.morseTrajectorySlice p q) (y' : (hX.neg hf).morseTrajectorySlice q p)
    (h : (y' : M) = y) :
    (hX.neg hf).trajectoryPathClass y' = (hX.trajectoryPathClass y).symm := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨y', hy'⟩ := y'
  subst h
  rw [trajectoryPathClass_def, trajectoryPathClass_def,
    Flow.connectingPath_eq_symm_of_eq_reverse (hX.neg_flow hf) (hX.mem_morseTrajectorySlice.1 hy).1
      (hX.mem_morseTrajectorySlice.1 hy).2.1, Path.Homotopic.Quotient.mk_symm]

/-- The homotopy class of the path from `p` to `r` traced by a broken trajectory `(q, z₁, z₂)`:
the trajectory through `z₁` from `p` to `q` followed by the trajectory through `z₂` from `q` to
`r`. -/
noncomputable def brokenTrajectoryPathClass {p r : M} (x : hX.morseBrokenTrajectorySet p r) :
    Path.Homotopic.Quotient p r :=
  (hX.trajectoryPathClass ⟨x.val.2.1, (hX.mem_morseBrokenTrajectorySet.1 x.property).2.2.1⟩).trans
    (hX.trajectoryPathClass ⟨x.val.2.2, (hX.mem_morseBrokenTrajectorySet.1 x.property).2.2.2⟩)

/-- The path class of a broken trajectory is the concatenation of the path classes of its two
components. -/
theorem brokenTrajectoryPathClass_def {p r : M} (x : hX.morseBrokenTrajectorySet p r) :
    hX.brokenTrajectoryPathClass x =
      (hX.trajectoryPathClass ⟨x.val.2.1, (hX.mem_morseBrokenTrajectorySet.1
          x.property).2.2.1⟩).trans
        (hX.trajectoryPathClass ⟨x.val.2.2, (hX.mem_morseBrokenTrajectorySet.1 x.property).2.2.2⟩)
            :=
  (rfl)

/-- The broken index-two trajectories from `p` to `r`, sorted by their intermediate critical point
`q`: each is a pair of trajectories from `p` to `q` and from `q` to `r`, with `q` of the
intermediate index. -/
private def brokenTrajectoryEquiv (p r : criticalPoints 𝓘(ℝ, E) f) :
    hX.morseBrokenTrajectorySet p r ≃
      Σ q : {q : criticalPoints 𝓘(ℝ, E) f //
          manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
            manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1},
        hX.morseTrajectorySlice p q × hX.morseTrajectorySlice q r where
  toFun x :=
    ⟨⟨x.val.1, (hX.mem_morseBrokenTrajectorySet.1 x.property).1,
        (hX.mem_morseBrokenTrajectorySet.1 x.property).2.1⟩,
      ⟨x.val.2.1, (hX.mem_morseBrokenTrajectorySet.1 x.property).2.2.1⟩,
      ⟨x.val.2.2, (hX.mem_morseBrokenTrajectorySet.1 x.property).2.2.2⟩⟩
  invFun s := ⟨(s.1.val, s.2.1.val, s.2.2.val),
    hX.mem_morseBrokenTrajectorySet.2 ⟨s.1.property.1, s.1.property.2, s.2.1.property,
        s.2.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The twisted boundary -/

variable (𝔬 : MorseOrientation f X) (L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M))

/-- **The component `L(p) → L(q)` of the Morse boundary with coefficients in `L`.** When
`ind p = ind q + 1`, it is the sum over the trajectories from `p` to `q`, read on the middle-level
slice, of their signs times the parallel transports along them; otherwise it is `0`. When `X` is
Morse–Smale the sum is finite; otherwise it is a junk value. -/
noncomputable def twistedMorseBoundaryMap (p q : criticalPoints 𝓘(ℝ, E) f) :
    L.obj (FundamentalGroupoid.mk (p : M)) →ₗ[R] L.obj (FundamentalGroupoid.mk (q : M)) :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
    ∑ᶠ y : hX.morseTrajectorySlice p q,
      hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
        (LocalCoefficientSystem.transport L (hX.trajectoryPathClass y)).toLinearMap
  else 0

variable {hX 𝔬 L}

/-- For critical points of consecutive index, the component of the twisted boundary is the sum of
the signed transports along the trajectories. -/
theorem twistedMorseBoundaryMap_of_morseIndex_eq_add_one {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.twistedMorseBoundaryMap 𝔬 L p q =
      ∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          (LocalCoefficientSystem.transport L (hX.trajectoryPathClass y)).toLinearMap :=
  dite_eq_left hpq

/-- For critical points of consecutive index, the component of the twisted boundary applied to `v`
is the finite sum of the signed transports of `v` along the trajectories, indexed through an
equivalence `φ` from a finite type. -/
theorem twistedMorseBoundaryMap_apply_eq_sum_of_equiv {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {ι : Type*}
    [Fintype ι] (φ : ι ≃ hX.morseTrajectorySlice p q) (v : L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundaryMap 𝔬 L p q v =
      ∑ i, hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq
        (φ i) • LocalCoefficientSystem.transport L (hX.trajectoryPathClass (φ i)) v := by
  rw [twistedMorseBoundaryMap_of_morseIndex_eq_add_one hpq, ← finsum_comp_equiv φ,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]

/-- For critical points of consecutive index whose middle-level slice of trajectories is a pair
`{y, z}`, the component of the twisted boundary applied to `v` is the sum of the signed transports
of `v` along the two trajectories. -/
theorem twistedMorseBoundaryMap_apply_eq_add_of_eq_pair {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {y z : M}
    (hslice : hX.morseTrajectorySlice p q = {y, z}) (hne : y ≠ z)
    (v : L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundaryMap 𝔬 L p q v =
      hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          LocalCoefficientSystem.transport L
            (hX.trajectoryPathClass ⟨y, hslice ▸ mem_insert _ _⟩) v +
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq z •
          LocalCoefficientSystem.transport L
            (hX.trajectoryPathClass ⟨z, hslice ▸ mem_insert_of_mem _ (mem_singleton _)⟩) v := by
  let φ : Fin 2 ≃ hX.morseTrajectorySlice p q := Equiv.ofBijective
    ![⟨y, hslice ▸ mem_insert _ _⟩, ⟨z, hslice ▸ mem_insert_of_mem _ (mem_singleton _)⟩] (by
    refine ⟨fun i j hij ↦ ?_, fun u ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact (hne (congrArg Subtype.val hij)).elim
      · exact (hne (congrArg Subtype.val hij).symm).elim
      · rfl
    · have hu : (u : M) ∈ ({y, z} : Set M) := hslice ▸ u.property
      rcases hu with hu | hu
      · exact ⟨0, Subtype.ext hu.symm⟩
      · exact ⟨1, Subtype.ext (mem_singleton_iff.1 hu).symm⟩)
  have hφ0 : φ 0 = ⟨y, hslice ▸ mem_insert _ _⟩ := rfl
  have hφ1 : φ 1 = ⟨z, hslice ▸ mem_insert_of_mem _ (mem_singleton _)⟩ := rfl
  rw [twistedMorseBoundaryMap_apply_eq_sum_of_equiv hpq φ, Fin.sum_univ_two, hφ0, hφ1]

/-- The component of the twisted boundary vanishes unless the index drops by one. -/
@[simp]
theorem twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : ¬manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.twistedMorseBoundaryMap 𝔬 L p q = 0 :=
  dite_eq_right hpq

/-- **Reversing orientations changes the signs of the components of the twisted boundary.**
Reversing the orientations at the critical points of `S` multiplies the component from `p` to `q`
by `-1` for each of `p` and `q` that lies in `S`. -/
theorem twistedMorseBoundaryMap_reverse (S : Set (criticalPoints 𝓘(ℝ, E) f))
    [DecidablePred (· ∈ S)] (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseBoundaryMap (𝔬.reverse S) L p q =
      ((if p ∈ S then -1 else 1) * (if q ∈ S then -1 else 1) : ℤ) •
        hX.twistedMorseBoundaryMap 𝔬 L p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [twistedMorseBoundaryMap_of_morseIndex_eq_add_one hpq,
      twistedMorseBoundaryMap_of_morseIndex_eq_add_one hpq, MorseOrientation.reverse_orientation,
      MorseOrientation.reverse_orientation]
    by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, MorseOrientation.reverse_chart, finsum_neg_distrib]
  · simp [hpq]

variable (hX 𝔬 L) in
/-- **The Morse boundary with coefficients in a local system `L`.** The `R`-linear map on the
families `c` with `c p ∈ L(p)` at each critical point `p` whose `q`-component is the sum over the
critical points `p` of the components `TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap`
from `p` to `q` applied to `c p`. When `X` is Morse–Smale, these components are the signed sums of
the transports along the trajectories from `p` to `q`; otherwise they are built from junk values. -/
noncomputable def twistedMorseBoundary (hf : IsMorse 𝓘(ℝ, E) f) :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      ((q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) where
  toFun c q := ∑ᶠ p, hX.twistedMorseBoundaryMap 𝔬 L p q (c p)
  map_add' c d := by
    have := hf.finite_criticalPoints.to_subtype
    funext q
    simp only [Pi.add_apply, map_add]
    exact finsum_add_distrib (toFinite _) (toFinite _)
  map_smul' a c := by
    have := hf.finite_criticalPoints.to_subtype
    funext q
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact (smul_finsum' a (toFinite _)).symm

variable (hf : IsMorse 𝓘(ℝ, E) f)

/-- The `q`-component of the twisted boundary of a chain `c` is the sum over the critical points
`p` of the components from `p` to `q` applied to `c p`. -/
theorem twistedMorseBoundary_apply
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    (q : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseBoundary 𝔬 L hf c q = ∑ᶠ p, hX.twistedMorseBoundaryMap 𝔬 L p q (c p) :=
  (rfl)

/-- The twisted boundary of a chain supported at one critical point `p` has `q`-component the
component from `p` to `q`. -/
@[simp]
theorem twistedMorseBoundary_single_apply [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    (p : criticalPoints 𝓘(ℝ, E) f) (a : L.obj (FundamentalGroupoid.mk (p : M)))
    (q : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseBoundary 𝔬 L hf (Pi.single p a) q = hX.twistedMorseBoundaryMap 𝔬 L p q a := by
  rw [twistedMorseBoundary_apply, finsum_eq_single _ p fun p' hp' ↦ by
    rw [Pi.single_eq_of_ne hp', map_zero], Pi.single_eq_same]

/-- **The components of a square-zero twisted boundary.** When the twisted boundary squares to
zero, the sum over the critical points `q` of the composites of its components from `p` to `q`
and from `q` to `r` vanishes. -/
theorem finsum_twistedMorseBoundaryMap_comp_eq_zero
    (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
    (p r : criticalPoints 𝓘(ℝ, E) f) :
    ∑ᶠ q, hX.twistedMorseBoundaryMap 𝔬 L q r ∘ₗ hX.twistedMorseBoundaryMap 𝔬 L p q = 0 := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  refine LinearMap.ext fun a ↦ ?_
  have h := congrFun (LinearMap.congr_fun hsq (Pi.single p a)) r
  rw [LinearMap.comp_apply, twistedMorseBoundary_apply, finsum_eq_sum_of_fintype] at h
  simpa only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.comp_apply,
    twistedMorseBoundary_single_apply, LinearMap.zero_apply, Pi.zero_apply] using h

/-- **The twisted boundary anticommutes with the parity sign.** The boundary lowers the Morse
index by one, so multiplying the value of a chain at each critical point `p` by `(-1) ^ ind p`
before taking the boundary gives the opposite of doing so after. This is the identity that makes
the Koszul sign of a product of twisted Morse complexes cancel the mixed terms of its square. -/
theorem twistedMorseBoundary_neg_one_pow_smul
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    (q : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseBoundary 𝔬 L hf (fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • c p) q =
      -((-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f q • hX.twistedMorseBoundary 𝔬 L hf c q) := by
  have := hf.finite_criticalPoints.to_subtype
  rw [twistedMorseBoundary_apply, twistedMorseBoundary_apply, smul_finsum' _ (toFinite _),
    ← finsum_neg_distrib]
  refine finsum_congr fun p ↦ ?_
  rw [map_zsmul]
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [hpq, pow_succ, mul_neg_one, neg_smul]
  · rw [twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.zero_apply, smul_zero,
      smul_zero, neg_zero]

/-- **The twisted boundary of `-f` as a sum over the trajectories of `X`.** For orientation data
`𝔬'` for `-X` and critical points `q`, `p` whose index rises by one for `-f`, the component of the
twisted boundary of `-f` from `q` to `p` is the sum over the trajectories `y` of `X` from `p` to `q`
of the sign of `y` for `-X` times the transport along the path traced by `y` as a trajectory of
`-X` from `q` to `p` (`neg_morseTrajectorySlice`); this path is the reverse of the one traced for
`X` (`neg_trajectoryPathClass`). -/
theorem twistedMorseBoundaryMap_neg_eq_sum (𝔬' : MorseOrientation (-f) (-X))
    {q p : criticalPoints 𝓘(ℝ, E) (-f)}
    (hqp : manifoldMorseIndex 𝓘(ℝ, E) (-f) q = manifoldMorseIndex 𝓘(ℝ, E) (-f) p + 1)
    [Fintype (hX.morseTrajectorySlice (Set.equivOfEq criticalPoints_neg p : M)
      (Set.equivOfEq criticalPoints_neg q))] :
    (hX.neg hf).twistedMorseBoundaryMap 𝔬' L q p =
      ∑ y : hX.morseTrajectorySlice (Set.equivOfEq criticalPoints_neg p : M)
          (Set.equivOfEq criticalPoints_neg q),
        (hX.neg hf).trajectorySign (𝔬'.chart q) (𝔬'.chart p) (𝔬'.orientation q)
            (𝔬'.orientation p) hqp y •
          (LocalCoefficientSystem.transport L ((hX.neg hf).trajectoryPathClass
            ⟨y, (Set.ext_iff.1 (hX.neg_morseTrajectorySlice hf p q) y).2
              y.property⟩)).toLinearMap := by
  -- Read the trajectories of `-X` from `q` to `p` as those of `X` from `p` to `q`.
  have hslice : ∀ y, y ∈ hX.morseTrajectorySlice (Set.equivOfEq criticalPoints_neg p : M)
      (Set.equivOfEq criticalPoints_neg q) ↔ y ∈ (hX.neg hf).morseTrajectorySlice q p :=
    fun y ↦ (Set.ext_iff.1 (hX.neg_morseTrajectorySlice hf p q) y).symm
  rw [twistedMorseBoundaryMap_of_morseIndex_eq_add_one hqp,
    ← finsum_comp_equiv (Equiv.subtypeEquivRight hslice), finsum_eq_sum_of_fintype]
  -- `Equiv.subtypeEquivRight` keeps the underlying point of each trajectory.
  rfl

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

include h hf in
/-- Under the Morse–Smale condition, the component of the twisted boundary from `p` to `q`, applied
to `a`, is the finite sum of the signed transports of `a` along the trajectories. -/
theorem twistedMorseBoundaryMap_apply {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundaryMap 𝔬 L p q a =
      ∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          LocalCoefficientSystem.transport L (hX.trajectoryPathClass y) a := by
  have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
  have := Fintype.ofFinite (hX.morseTrajectorySlice p q)
  rw [twistedMorseBoundaryMap_of_morseIndex_eq_add_one hpq, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]

include h hf in
/-- **Constant coefficients.** For the constant local system with fibre `N`, the component of the
twisted boundary from `p` to `q` is multiplication by the integral boundary coefficient
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff`: transport along every path is the
identity. -/
theorem twistedMorseBoundaryMap_constant (N : ModuleCat.{w} R) (p q : criticalPoints 𝓘(ℝ, E) f)
    (a : N) :
    hX.twistedMorseBoundaryMap 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N) p q a =
      hX.signedMorseBoundaryCoeff 𝔬 p q • a := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
    -- The fibres of the constant system are `N` only up to unfolding `constantFunctor`, so the
    -- general formulas are applied to `a : N` in term mode rather than by rewriting.
    refine (h.twistedMorseBoundaryMap_apply hf hpq
      (L := (LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N) a).trans ?_
    rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def,
      ← finsum_set_coe_eq_finsum_mem, finsum_smul' (toFinite _)]
    simp only [LocalCoefficientSystem.transport_constantFunctor]
    exact finsum_congr fun y ↦ congrArg _ (LinearEquiv.refl_apply a)
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq, zero_smul]
    exact (LinearMap.congr_fun (twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hpq
      (L := (LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N)) a).trans
        (LinearMap.zero_apply a)

include h in
/-- **Constant coefficients.** For the constant local system with fibre `N`, the twisted boundary
is the integral boundary acting on `N`-valued chains: the `q`-component of the boundary of `c` is
the sum over the critical points `p` of the integral boundary coefficients from `p` to `q` times
`c p`. -/
theorem twistedMorseBoundary_constant (N : ModuleCat.{w} R)
    (c : criticalPoints 𝓘(ℝ, E) f → N) (q : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseBoundary 𝔬 ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N) hf
        c q =
      ∑ᶠ p, hX.signedMorseBoundaryCoeff 𝔬 p q • c p :=
  finsum_congr fun p ↦ h.twistedMorseBoundaryMap_constant hf N p q (c p)

include h in
/-- **The twisted boundary generalizes the integral boundary.** For the constant local system with
fibre `R`, the twisted boundary of a finitely supported chain is its boundary
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary` with coefficients in `R`. -/
theorem twistedMorseBoundary_constant_eq_signedMorseBoundary
    (c : criticalPoints 𝓘(ℝ, E) f →₀ R) (q : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseBoundary 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (fun p ↦ c p) q =
      hX.signedMorseBoundary 𝔬 hf R c q := by
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  rw [h.twistedMorseBoundary_constant hf, signedMorseBoundary_apply,
    Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [zsmul_eq_mul, Int.cast_comm]

include h hf in
/-- **Naturality in the local system.** A morphism of local systems `η : L ⟶ K` commutes with the
components of the twisted boundaries. -/
theorem twistedMorseBoundaryMap_naturality {K : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}
    (η : L ⟶ K) (p q : criticalPoints 𝓘(ℝ, E) f) (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    η.app (FundamentalGroupoid.mk (q : M)) (hX.twistedMorseBoundaryMap 𝔬 L p q a) =
      hX.twistedMorseBoundaryMap 𝔬 K p q (η.app (FundamentalGroupoid.mk (p : M)) a) := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
    rw [h.twistedMorseBoundaryMap_apply hf hpq, h.twistedMorseBoundaryMap_apply hf hpq,
      map_finsum _ (toFinite _)]
    refine finsum_congr fun y ↦ ?_
    rw [map_zsmul, LocalCoefficientSystem.transport_naturality]
  · simp [hpq]

include h in
/-- **Naturality in the local system.** A morphism of local systems `η : L ⟶ K` commutes with the
twisted boundaries. -/
theorem twistedMorseBoundary_naturality {K : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}
    (η : L ⟶ K) (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    (q : criticalPoints 𝓘(ℝ, E) f) :
    η.app (FundamentalGroupoid.mk (q : M)) (hX.twistedMorseBoundary 𝔬 L hf c q) =
      hX.twistedMorseBoundary 𝔬 K hf (fun p ↦ η.app (FundamentalGroupoid.mk (p : M)) (c p)) q := by
  have := hf.finite_criticalPoints.to_subtype
  rw [twistedMorseBoundary_apply, twistedMorseBoundary_apply, map_finsum _ (toFinite _)]
  exact finsum_congr fun p ↦ h.twistedMorseBoundaryMap_naturality hf η p q (c p)

include h in
/-- **`∂ ∘ ∂` counts broken trajectories with signs and transports.** For the Morse boundary with
coefficients in a local system `L`, the `r`-component of the boundary of the boundary of `a ∈ L(p)`
is the sum over the broken index-two trajectories from `p` to `r` of their signs times the
transports of `a` along their concatenated paths. -/
theorem twistedMorseBoundary_twistedMorseBoundary_single_apply
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (p r : criticalPoints 𝓘(ℝ, E) f)
    (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundary 𝔬 L hf (hX.twistedMorseBoundary 𝔬 L hf (Pi.single p a)) r =
      ∑ᶠ x : hX.morseBrokenTrajectorySet p r,
        hX.brokenTrajectorySign 𝔬 p r x •
          LocalCoefficientSystem.transport L (hX.brokenTrajectoryPathClass x) a := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have := (h.finite_morseBrokenTrajectorySet hf p r).to_subtype
  set P : criticalPoints 𝓘(ℝ, E) f → Prop := fun q ↦
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1
  have hfin₁ (q : {q // P q}) := (h.finite_morseTrajectorySlice hf q.property.1).to_subtype
  have hfin₂ (q : {q // P q}) := (h.finite_morseTrajectorySlice hf q.property.2).to_subtype
  have := fun q : {q // P q} ↦ Fintype.ofFinite (hX.morseTrajectorySlice p q)
  have := fun q : {q // P q} ↦ Fintype.ofFinite (hX.morseTrajectorySlice q r)
  -- Sort the broken trajectories by their intermediate critical point.
  rw [← finsum_comp_equiv (hX.brokenTrajectoryEquiv p r).symm, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma, twistedMorseBoundary_apply, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype P]
  simp only [twistedMorseBoundary_single_apply]
  -- Away from the intermediate index, one of the two components vanishes.
  have hzero : ∑ q : {q // ¬P q},
      hX.twistedMorseBoundaryMap 𝔬 L q r (hX.twistedMorseBoundaryMap 𝔬 L p q a) = 0 := by
    refine Fintype.sum_eq_zero _ fun q ↦ ?_
    rcases not_and_or.1 q.property with hpq | hqr
    · rw [twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.zero_apply,
        map_zero]
    · rw [twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hqr, LinearMap.zero_apply]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  -- Through an intermediate critical point `q`, expand both components as finite sums.
  rw [h.twistedMorseBoundaryMap_apply hf q.property.1, finsum_eq_sum_of_fintype, map_sum]
  simp_rw [map_zsmul, h.twistedMorseBoundaryMap_apply hf q.property.2, finsum_eq_sum_of_fintype,
    Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [brokenTrajectoryPathClass_def, LocalCoefficientSystem.transport_trans,
    LinearEquiv.trans_apply]
  exact congrArg₂ _ (brokenTrajectorySign_of_morseIndex_eq_add_one
    (x := ((q : criticalPoints 𝓘(ℝ, E) f), (y₁ : M), (y₂ : M))) q.property.1 q.property.2).symm rfl

include h in
/-- **`∂² = 0` with local coefficients reduces to broken trajectories.** The Morse boundary with
coefficients in a local system `L` squares to zero exactly when, between any two critical points
`p` and `r`, the signed sum of the transports along the broken index-two trajectories from `p` to
`r` vanishes on `L(p)`. -/
theorem twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_iff :
    hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0 ↔
      ∀ (p r : criticalPoints 𝓘(ℝ, E) f) (a : L.obj (FundamentalGroupoid.mk (p : M))),
        ∑ᶠ x : hX.morseBrokenTrajectorySet p r,
          hX.brokenTrajectorySign 𝔬 p r x •
            LocalCoefficientSystem.transport L (hX.brokenTrajectoryPathClass x) a = 0 := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  simp_rw [← h.twistedMorseBoundary_twistedMorseBoundary_single_apply hf]
  constructor
  · intro h0 p r a
    simpa using congr_fun (LinearMap.congr_fun h0 (Pi.single p a)) r
  · intro h0
    refine LinearMap.pi_ext fun p a ↦ funext fun r ↦ ?_
    simpa using h0 p r a

end IsMorseSmale

/-! ### The Morse complex with local coefficients -/

section Complex

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
variable (f L) in
/-- **The Morse-index grading of the chains with coefficients in `L`.** In cohomological degree
`n`, the families `c` with `c p ∈ L(p)` supported on the critical points `p` of Morse index
`-n`: the grading of the product by the degree `p ↦ -ind p` (`TauCeti.piDegreePiece`). -/
noncomputable def _root_.TauCeti.twistedMorseGrading (n : ℤ) :
    Submodule R ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  piDegreePiece R _ (fun p ↦ -(manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ)) n

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A family lies in degree `n` of the Morse-index grading exactly when it vanishes at every
critical point whose Morse index is not `-n`. -/
@[simp]
theorem _root_.TauCeti.mem_twistedMorseGrading_iff {n : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))} :
    c ∈ twistedMorseGrading f L n ↔
      ∀ p : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) ≠ -n → c p = 0 := by
  rw [twistedMorseGrading, mem_piDegreePiece_iff]
  exact forall_congr' fun p ↦ by rw [ne_eq, neg_eq_iff_eq_neg]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
variable (f L) in
/-- The Morse-index grading is the grading of the product by the degree `p ↦ -ind p`. -/
theorem _root_.TauCeti.twistedMorseGrading_eq_piDegreePiece :
    twistedMorseGrading f L =
      piDegreePiece R _ fun p : criticalPoints 𝓘(ℝ, E) f ↦
        -(manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The Morse-index grading is an internal direct sum** of the chains with coefficients in `L`
(`TauCeti.isInternal_piDegreePiece`), since a Morse index lies between zero and the dimension. -/
theorem _root_.TauCeti.isInternal_twistedMorseGrading :
    DirectSum.IsInternal (twistedMorseGrading (E := E) f L) :=
  isInternal_piDegreePiece <| (Set.finite_Icc (-(Module.finrank ℝ E : ℤ)) 0).subset <|
    Set.range_subset_iff.2 fun p ↦ by
      have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := (p : M))
      exact Set.mem_Icc.2 ⟨by omega, by omega⟩

/-- The decomposition of the chains with coefficients in `L` by Morse index. The projection onto
degree `n` is `TauCeti.homogeneousComponent (twistedMorseGrading f L) n`. -/
noncomputable instance _root_.TauCeti.instDecompositionTwistedMorseGrading :
    DirectSum.Decomposition (twistedMorseGrading (E := E) f L) :=
  isInternal_twistedMorseGrading.chooseDecomposition

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The projection onto degree `n` of the Morse-index grading keeps the value of a chain at a
critical point of Morse index `-n` and replaces the other values by zero. -/
@[simp]
theorem _root_.TauCeti.homogeneousComponent_twistedMorseGrading_apply (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    (p : criticalPoints 𝓘(ℝ, E) f) :
    homogeneousComponent (twistedMorseGrading f L) n c p =
      if (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n then c p else 0 := by
  let : DirectSum.Decomposition (piDegreePiece R _
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ -(manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ)) :=
    instDecompositionTwistedMorseGrading (L := L)
  rw [homogeneousComponent_apply]
  exact (coe_decompose_piDegreePiece_apply (R := R) c n p).trans
    (by simp only [neg_eq_iff_eq_neg])

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- On a chain of cohomological degree `n`, the parity sign `(-1) ^ ind` is the sign `(-1) ^ n`. -/
theorem _root_.TauCeti.neg_one_pow_morseIndex_smul_of_mem_twistedMorseGrading {n : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseGrading f L n) :
    (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • c p) =
      (n.negOnePow : ℤ) • c := by
  funext p
  by_cases hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n
  · rw [Pi.smul_apply, ← Int.coe_negOnePow_natCast, hp, Int.negOnePow_neg]
  · rw [Pi.smul_apply, mem_twistedMorseGrading_iff.1 hc p hp, smul_zero, smul_zero]

/-- **The twisted boundary has degree one in the cohomological grading.** Put the families
supported on the critical points of Morse index `-n` in cohomological degree `n`; then the Morse
boundary with coefficients in `L`, which lowers the Morse index by one, raises this degree by
one. -/
theorem isHomogeneous_twistedMorseBoundary :
    LinearMap.IsHomogeneous (hX.twistedMorseBoundary 𝔬 L hf) (twistedMorseGrading f L)
      (twistedMorseGrading f L) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun n c hc ↦ ?_
  rw [mem_twistedMorseGrading_iff] at hc ⊢
  intro q hq
  rw [twistedMorseBoundary_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [hc p (by omega), map_zero]
  · rw [twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.zero_apply]

variable (hX 𝔬 L) in
/-- **The Morse complex with coefficients in a local system `L`**, when its boundary squares to
zero. It is written in the cohomological grading `C^{-n} = C_n` of differential graded modules,
so that it compares with the DG Morse complex: its term of degree `n` is the module of families
`c` with `c p ∈ L(p)`, supported on the critical points `p` of Morse index `-n`
(`TauCeti.twistedMorseGrading`), and its differential is the restriction of the twisted boundary
`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`. Its cohomology in degree `-n` is the Morse
homology of `(f, X)` in degree `n` with coefficients in `L`. -/
noncomputable def twistedMorseComplex
    (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0) :
    CochainComplex (ModuleCat.{max v w} R) ℤ :=
  gradedCochainComplex _ (hX.twistedMorseBoundary 𝔬 L hf) (isHomogeneous_twistedMorseBoundary hf)
    fun _ c ↦ LinearMap.congr_fun hsq c

variable (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)

/-- The term of degree `n` of the Morse complex with coefficients in `L` is the module of families
supported on the critical points of Morse index `-n`. -/
noncomputable def twistedMorseComplexXEquiv (n : ℤ) :
    (hX.twistedMorseComplex 𝔬 L hf hsq).X n ≃ₗ[R] twistedMorseGrading (E := E) f L n :=
  gradedCochainComplexXEquiv n

/-- Under `twistedMorseComplexXEquiv`, the differential of the Morse complex with coefficients in
`L` between any two consecutive degrees is the twisted boundary. -/
theorem twistedMorseComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (c : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    (twistedMorseComplexXEquiv hf hsq n' (((hX.twistedMorseComplex 𝔬 L hf hsq).d n n').hom c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      hX.twistedMorseBoundary 𝔬 L hf (twistedMorseComplexXEquiv hf hsq n c) := by
  unfold twistedMorseComplexXEquiv twistedMorseComplex
  exact gradedCochainComplexXEquiv_d_of_add_one_eq hn c

/-- Two cochain maps into the Morse complex with coefficients in `L` agree when they agree on
families, under `twistedMorseComplexXEquiv`. -/
theorem twistedMorseComplex_hom_ext {C : CochainComplex (ModuleCat.{max v w} R) ℤ}
    {φ ψ : C ⟶ hX.twistedMorseComplex 𝔬 L hf hsq}
    (hφψ : ∀ n (x : C.X n),
      (twistedMorseComplexXEquiv hf hsq n ((φ.f n).hom x) :
          (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
        twistedMorseComplexXEquiv hf hsq n ((ψ.f n).hom x)) : φ = ψ := by
  ext n x
  exact (twistedMorseComplexXEquiv hf hsq n).injective (Subtype.ext (hφψ n x))

/-- The Morse complex with coefficients in `L` vanishes in every cohomological degree `n` such that
no critical point has Morse index `-n`. -/
theorem isZero_twistedMorseComplex_X_of_forall_ne {n : ℤ}
    (hn : ∀ p : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) ≠ -n) :
    Limits.IsZero ((hX.twistedMorseComplex 𝔬 L hf hsq).X n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y ↦ (twistedMorseComplexXEquiv hf hsq n).injective
    (Subtype.ext (funext fun p ↦ ?_))⟩
  rw [mem_twistedMorseGrading_iff.1 (twistedMorseComplexXEquiv hf hsq n x).property p (hn p),
    mem_twistedMorseGrading_iff.1 (twistedMorseComplexXEquiv hf hsq n y).property p (hn p)]

/-- The Morse complex with coefficients in `L` vanishes in the cohomological degrees below minus
the dimension of `M`, since no critical point has Morse index above the dimension. -/
theorem isZero_twistedMorseComplex_X_of_lt_neg_finrank {n : ℤ}
    (hn : n < -(Module.finrank ℝ E : ℤ)) :
    Limits.IsZero ((hX.twistedMorseComplex 𝔬 L hf hsq).X n) :=
  isZero_twistedMorseComplex_X_of_forall_ne hf hsq fun p ↦ by
    have : manifoldMorseIndex 𝓘(ℝ, E) f (p : M) ≤ Module.finrank ℝ E :=
      manifoldMorseIndex_le_finrank
    omega

/-- The Morse complex with coefficients in `L` vanishes in positive cohomological degrees, since no
critical point has negative Morse index. -/
theorem isZero_twistedMorseComplex_X_of_pos {n : ℤ} (hn : 0 < n) :
    Limits.IsZero ((hX.twistedMorseComplex 𝔬 L hf hsq).X n) :=
  isZero_twistedMorseComplex_X_of_forall_ne hf hsq fun _ ↦ by omega

/-- The homology of the Morse complex with coefficients in `L` vanishes in the cohomological
degrees below minus the dimension of `M`, where the complex itself vanishes. -/
theorem isZero_homology_twistedMorseComplex_of_lt_neg_finrank {n : ℤ}
    (hn : n < -(Module.finrank ℝ E : ℤ)) :
    Limits.IsZero ((hX.twistedMorseComplex 𝔬 L hf hsq).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_twistedMorseComplex_X_of_lt_neg_finrank hf hsq hn)

/-- The homology of the Morse complex with coefficients in `L` vanishes in positive cohomological
degrees, where the complex itself vanishes. -/
theorem isZero_homology_twistedMorseComplex_of_pos {n : ℤ} (hn : 0 < n) :
    Limits.IsZero ((hX.twistedMorseComplex 𝔬 L hf hsq).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_twistedMorseComplex_X_of_pos hf hsq hn)

section HomOfMem

-- Linear maps `g i` from the terms of a cochain complex `C` to the chains, landing in degree `j`
-- of the Morse complex with coefficients in `L` when `i + a = j`.
variable {C : CochainComplex (ModuleCat.{max v w} R) ℤ} {a : ℤ}
  (g : ∀ i, C.X i →ₗ[R] ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))))
  (hg : ∀ {i j : ℤ}, i + a = j → ∀ x, g i x ∈ twistedMorseGrading f L j)

/-- **Degreewise maps into the Morse complex with coefficients in `L`, with an offset.** Given
linear maps `g i` from the terms of a cochain complex `C` to the chains with coefficients in `L`,
whose values on the term of degree `i` lie in degree `j` of the Morse complex when `i + a = j`, the
map from the term of degree `i` of `C` to the term of degree `j` of the Morse complex: `g i` when
`i + a = j`, and zero otherwise. -/
noncomputable def twistedMorseComplexHomOfMem (i j : ℤ) :
    C.X i ⟶ (hX.twistedMorseComplex 𝔬 L hf hsq).X j :=
  ModuleCat.ofHom <| if hij : i + a = j then
      (twistedMorseComplexXEquiv hf hsq j).symm.toLinearMap ∘ₗ (g i).codRestrict _ (hg hij)
    else 0

/-- When `i + a = j`, the degreewise map `twistedMorseComplexHomOfMem` is `g i`, read through
`twistedMorseComplexXEquiv`. -/
theorem twistedMorseComplexXEquiv_twistedMorseComplexHomOfMem {i j : ℤ} (hij : i + a = j)
    (x : C.X i) :
    (twistedMorseComplexXEquiv hf hsq j ((twistedMorseComplexHomOfMem hf hsq g hg i j).hom x) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      g i x := by
  simp only [twistedMorseComplexHomOfMem, dite_eq_left hij]
  exact congrArg Subtype.val ((twistedMorseComplexXEquiv hf hsq j).apply_symm_apply _)

/-- Outside the degrees `i + a = j`, the degreewise map `twistedMorseComplexHomOfMem` is zero. -/
theorem twistedMorseComplexHomOfMem_eq_zero {i j : ℤ} (hij : i + a ≠ j) :
    twistedMorseComplexHomOfMem hf hsq g hg i j = 0 := by
  rw [twistedMorseComplexHomOfMem, dite_eq_right hij]
  exact ModuleCat.ofHom_zero

/-- **The degreewise maps `twistedMorseComplexHomOfMem` commute with the differentials** when the
maps `g i` carry the differential of `C` to the twisted boundary. -/
theorem d_comp_twistedMorseComplexHomOfMem
    (hd : ∀ i x, g (i + 1) ((C.d i (i + 1)).hom x) = hX.twistedMorseBoundary 𝔬 L hf (g i x))
    {i i' j j' : ℤ} (hi : i + 1 = i') (hj : j + 1 = j') :
    C.d i i' ≫ twistedMorseComplexHomOfMem hf hsq g hg i' j' =
      twistedMorseComplexHomOfMem hf hsq g hg i j ≫ (hX.twistedMorseComplex 𝔬 L hf hsq).d j j' := by
  subst hi hj
  by_cases hij : i + a = j
  · ext x : 2
    refine (twistedMorseComplexXEquiv hf hsq (j + 1)).injective (Subtype.ext ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      twistedMorseComplexXEquiv_d_of_add_one_eq _ _ rfl,
      twistedMorseComplexXEquiv_twistedMorseComplexHomOfMem hf hsq g hg hij,
      twistedMorseComplexXEquiv_twistedMorseComplexHomOfMem hf hsq g hg (by omega), hd]
  · rw [twistedMorseComplexHomOfMem_eq_zero hf hsq g hg hij,
      twistedMorseComplexHomOfMem_eq_zero hf hsq g hg (by omega), Limits.comp_zero,
      Limits.zero_comp]

/-- **The degreewise maps `twistedMorseComplexHomOfMem` are isomorphisms when `i + a = j`**,
provided each `g i` is injective and, for `i + a = j`, every chain of degree `j` of the Morse
complex is a value of `g i`. -/
theorem isIso_twistedMorseComplexHomOfMem (hinj : ∀ i, Function.Injective (g i))
    (hsurj : ∀ {i j : ℤ}, i + a = j → ∀ c ∈ twistedMorseGrading f L j, ∃ x, g i x = c)
    {i j : ℤ} (hij : i + a = j) :
    IsIso (twistedMorseComplexHomOfMem hf hsq g hg i j) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy ↦ hinj i ?_, fun z ↦ ?_⟩
  · rw [← twistedMorseComplexXEquiv_twistedMorseComplexHomOfMem hf hsq g hg hij,
      ← twistedMorseComplexXEquiv_twistedMorseComplexHomOfMem hf hsq g hg hij]
    exact congrArg (fun z ↦ (twistedMorseComplexXEquiv hf hsq j z :
      (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))) hxy
  · obtain ⟨x, hx⟩ := hsurj hij _ (twistedMorseComplexXEquiv hf hsq j z).property
    refine ⟨x, (twistedMorseComplexXEquiv hf hsq j).injective (Subtype.ext ?_)⟩
    rw [twistedMorseComplexXEquiv_twistedMorseComplexHomOfMem hf hsq g hg hij, hx]

end HomOfMem

variable {hf} in
/-- The term of degree `n` of the Morse complex with coefficients in `L`, read among all chains:
the inclusion of the chains supported on the critical points of Morse index `-n`. -/
noncomputable def twistedMorseComplexToChains (n : ℤ) :
    (hX.twistedMorseComplex 𝔬 L hf hsq).X n →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  (twistedMorseGrading f L n).subtype ∘ₗ (twistedMorseComplexXEquiv hf hsq n).toLinearMap

variable {hf} in
/-- The part of index `-n` of a chain (`TauCeti.homogeneousProj`), as an element of the
term of degree `n` of the Morse complex with coefficients in `L`. -/
noncomputable def twistedMorseComplexOfChains (n : ℤ) :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      (hX.twistedMorseComplex 𝔬 L hf hsq).X n :=
  (twistedMorseComplexXEquiv hf hsq n).symm.toLinearMap ∘ₗ
    homogeneousProj (twistedMorseGrading f L) n

variable {hf hsq}

/-- An element of the term of degree `n` of the Morse complex with coefficients in `L`, read among
all chains, is the family it corresponds to under `twistedMorseComplexXEquiv`. -/
theorem twistedMorseComplexToChains_apply (n : ℤ) (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    twistedMorseComplexToChains hsq n x = twistedMorseComplexXEquiv hf hsq n x := by
  simp [twistedMorseComplexToChains]

/-- Reading the terms of the Morse complex with coefficients in `L` among all chains is
injective. -/
theorem twistedMorseComplexToChains_injective (n : ℤ) :
    Function.Injective (twistedMorseComplexToChains hsq n) :=
  Subtype.val_injective.comp (twistedMorseComplexXEquiv hf hsq n).injective

/-- An element of the term of degree `n` of the Morse complex with coefficients in `L`, read among
all chains, lies in degree `n` of the Morse-index grading. -/
theorem twistedMorseComplexToChains_mem (n : ℤ) (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    twistedMorseComplexToChains hsq n x ∈ twistedMorseGrading f L n :=
  (twistedMorseComplexXEquiv hf hsq n x).property

/-- Read among all chains, the differential of the Morse complex with coefficients in `L` is the
twisted boundary. -/
theorem twistedMorseComplexToChains_d {n n' : ℤ} (hn : n + 1 = n')
    (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    twistedMorseComplexToChains hsq n' (((hX.twistedMorseComplex 𝔬 L hf hsq).d n n').hom x) =
      hX.twistedMorseBoundary 𝔬 L hf (twistedMorseComplexToChains hsq n x) :=
  twistedMorseComplexXEquiv_d_of_add_one_eq hf hsq hn x

/-- Read among all chains, the part of degree `n` of a chain is its projection onto degree `n` of
the Morse-index grading. -/
@[simp]
theorem twistedMorseComplexToChains_ofChains (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    twistedMorseComplexToChains hsq n (twistedMorseComplexOfChains hsq n c) =
      homogeneousComponent (twistedMorseGrading f L) n c := by
  simp [twistedMorseComplexToChains, twistedMorseComplexOfChains]

/-- Taking the part of degree `n` of an element of degree `n`, read among all chains, gives the
element back. -/
@[simp]
theorem twistedMorseComplexOfChains_toChains (n : ℤ)
    (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    twistedMorseComplexOfChains hsq n (twistedMorseComplexToChains hsq n x) = x :=
  twistedMorseComplexToChains_injective n (by
    rw [twistedMorseComplexToChains_ofChains,
      homogeneousComponent_apply_of_mem _ (twistedMorseComplexToChains_mem n x)])

/-- The part of degree `n` of an element of another degree `n'`, read among all chains, is zero. -/
theorem twistedMorseComplexOfChains_toChains_of_ne {n n' : ℤ} (hn : n ≠ n')
    (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n') :
    twistedMorseComplexOfChains hsq n (twistedMorseComplexToChains hsq n' x) = 0 :=
  twistedMorseComplexToChains_injective n (by
    rw [twistedMorseComplexToChains_ofChains,
      homogeneousComponent_apply_of_mem_ne _ (twistedMorseComplexToChains_mem n' x) (Ne.symm hn),
      map_zero])

/-- The part of degree `n` of a chain supported at a single critical point whose Morse index is not
`-n` is zero. -/
theorem twistedMorseComplexOfChains_single_of_ne [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {n : ℤ} {p : criticalPoints 𝓘(ℝ, E) f} (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) ≠ -n)
    (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    twistedMorseComplexOfChains hsq n (Pi.single p a) = 0 := by
  refine twistedMorseComplexToChains_injective n ?_
  rw [twistedMorseComplexToChains_ofChains, map_zero]
  funext q
  rw [homogeneousComponent_twistedMorseGrading_apply]
  split_ifs with hq
  · exact Pi.single_eq_of_ne (M := fun p : criticalPoints 𝓘(ℝ, E) f ↦
      L.obj (FundamentalGroupoid.mk (p : M))) (fun h : q = p ↦ hp (h ▸ hq)) a
  · rfl

/-- The differential of the Morse complex with coefficients in `L` on the part of degree `n` of a
chain is the part of degree `n + 1` of its twisted boundary. -/
theorem twistedMorseComplex_d_twistedMorseComplexOfChains {n n' : ℤ} (hn : n + 1 = n')
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    ((hX.twistedMorseComplex 𝔬 L hf hsq).d n n').hom (twistedMorseComplexOfChains hsq n c) =
      twistedMorseComplexOfChains hsq n' (hX.twistedMorseBoundary 𝔬 L hf c) := by
  subst hn
  refine twistedMorseComplexToChains_injective (n + 1) ?_
  rw [twistedMorseComplexToChains_d rfl, twistedMorseComplexToChains_ofChains,
    twistedMorseComplexToChains_ofChains]
  simpa only [homogeneousComponent_apply] using
    (isHomogeneous_twistedMorseBoundary hf).map_decompose n c

/-- In degree `n`, multiplying the value of a chain at each critical point `p` by the parity sign
`(-1) ^ ind p` multiplies its part of degree `n` by `(-1) ^ n`. -/
theorem twistedMorseComplexOfChains_neg_one_pow_smul (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    twistedMorseComplexOfChains hsq n
        (fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • c p) =
      n.negOnePow • twistedMorseComplexOfChains hsq n c := by
  refine twistedMorseComplexToChains_injective n ?_
  rw [twistedMorseComplexToChains_ofChains, Units.smul_def, map_zsmul,
    twistedMorseComplexToChains_ofChains]
  funext p
  simp only [homogeneousComponent_twistedMorseGrading_apply, Pi.smul_apply]
  split_ifs with hp
  · rw [← Int.coe_negOnePow_natCast, hp, Int.negOnePow_neg]
  · rw [smul_zero]

variable (hsq) in
/-- **The terms of the Morse complex with coefficients in a projective local system are
projective.** If every fibre of `L` is a projective module, then so is each term of the Morse
complex with coefficients in `L`: it is a direct summand, through `twistedMorseComplexToChains` and
`twistedMorseComplexOfChains`, of the product of the fibres at the finitely many critical points. -/
instance projective_twistedMorseComplex_X [∀ x, Module.Projective R (L.obj x)] (n : ℤ) :
    Module.Projective R ((hX.twistedMorseComplex 𝔬 L hf hsq).X n) :=
  have := hf.finite_criticalPoints.to_subtype
  .of_split (twistedMorseComplexToChains hsq n) (twistedMorseComplexOfChains hsq n)
    (LinearMap.ext (twistedMorseComplexOfChains_toChains n))

end Complex

/-! ### Functoriality in the local system -/

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) {K : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

include h in
/-- **Naturality in the local system, on chains.** A morphism of local systems `η : L ⟶ K`, applied
at every critical point, commutes with the twisted boundaries. -/
theorem twistedMorseBoundary_piMap (η : L ⟶ K)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundary 𝔬 K hf (LinearMap.piMap
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (η.app (FundamentalGroupoid.mk (p : M))).hom) c) =
      LinearMap.piMap
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (η.app (FundamentalGroupoid.mk (p : M))).hom)
        (hX.twistedMorseBoundary 𝔬 L hf c) :=
  funext fun q ↦ (h.twistedMorseBoundary_naturality hf η c q).symm

include h in
/-- **`∂ ∘ ∂ = 0` passes along isomorphisms of local systems.** If the Morse boundary with
coefficients in `L` squares to zero, so does the Morse boundary with coefficients in every local
system isomorphic to `L`. -/
theorem twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_of_iso (e : L ≅ K)
    (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0) :
    hX.twistedMorseBoundary 𝔬 K hf ∘ₗ hX.twistedMorseBoundary 𝔬 K hf = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  -- Write `c` as the image under `e.hom` of the chain `e.inv c`.
  have hc : LinearMap.piMap
      (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (e.hom.app (FundamentalGroupoid.mk (p : M))).hom)
      (LinearMap.piMap
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (e.inv.app (FundamentalGroupoid.mk (p : M))).hom)
        c) = c :=
    funext fun p ↦ e.inv_hom_id_app_apply (FundamentalGroupoid.mk (p : M)) (c p)
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← hc, h.twistedMorseBoundary_piMap hf,
    h.twistedMorseBoundary_piMap hf, ← LinearMap.comp_apply (hX.twistedMorseBoundary 𝔬 L hf), hsq,
    LinearMap.zero_apply, map_zero]

end IsMorseSmale

variable {K : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}
  (hsqL : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
  (hsqK : hX.twistedMorseBoundary 𝔬 K hf ∘ₗ hX.twistedMorseBoundary 𝔬 K hf = 0)

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

/-- **The cochain map of a morphism of local systems.** A morphism `η : L ⟶ K` of local systems,
applied at every critical point, is a cochain map from the Morse complex with coefficients in `L`
to the Morse complex with coefficients in `K`. -/
noncomputable def twistedMorseComplexMap (η : L ⟶ K) :
    hX.twistedMorseComplex 𝔬 L hf hsqL ⟶ hX.twistedMorseComplex 𝔬 K hf hsqK :=
  gradedCochainComplexHom
    (LinearMap.piMap
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ (η.app (FundamentalGroupoid.mk (p : M))).hom)
    (LinearMap.isHomogeneous_def.2 fun n c hc ↦ by
      simp only [add_zero, mem_twistedMorseGrading_iff] at hc ⊢
      intro p hp
      simp only [LinearMap.coe_piMap, Pi.map_apply, hc p hp, map_zero])
    fun _ c ↦ h.twistedMorseBoundary_piMap hf η c

/-- Under `twistedMorseComplexXEquiv`, the cochain map of a morphism of local systems applies the
morphism at every critical point. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseComplexMap_f (η : L ⟶ K) (n : ℤ)
    (c : (hX.twistedMorseComplex 𝔬 L hf hsqL).X n) (p : criticalPoints 𝓘(ℝ, E) f) :
    (twistedMorseComplexXEquiv hf hsqK n (((h.twistedMorseComplexMap hf hsqL hsqK η).f n).hom c) :
        (q : criticalPoints 𝓘(ℝ, E) f) → K.obj (FundamentalGroupoid.mk (q : M))) p =
      η.app (FundamentalGroupoid.mk (p : M))
        ((twistedMorseComplexXEquiv hf hsqL n c :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p) := by
  unfold twistedMorseComplexXEquiv twistedMorseComplexMap twistedMorseComplex
  -- The component is the restriction of `LinearMap.piMap` to the grading submodules.
  exact congrFun (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c) p

/-- The cochain map of the identity of a local system is the identity. -/
@[simp]
theorem twistedMorseComplexMap_id :
    h.twistedMorseComplexMap hf hsqL hsqL (𝟙 L) = 𝟙 _ :=
  twistedMorseComplex_hom_ext hf hsqL fun n c ↦ funext fun p ↦ by
    simp only [twistedMorseComplexXEquiv_twistedMorseComplexMap_f, HomologicalComplex.id_f,
      ModuleCat.hom_id, LinearMap.id_apply, NatTrans.id_app]

/-- The cochain maps of morphisms of local systems compose. -/
@[reassoc]
theorem twistedMorseComplexMap_comp {K' : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}
    (hsqK' : hX.twistedMorseBoundary 𝔬 K' hf ∘ₗ hX.twistedMorseBoundary 𝔬 K' hf = 0)
    (η : L ⟶ K) (η' : K ⟶ K') :
    h.twistedMorseComplexMap hf hsqL hsqK' (η ≫ η') =
      h.twistedMorseComplexMap hf hsqL hsqK η ≫ h.twistedMorseComplexMap hf hsqK hsqK' η' :=
  twistedMorseComplex_hom_ext hf hsqK' fun n c ↦ funext fun p ↦ by
    simp only [twistedMorseComplexXEquiv_twistedMorseComplexMap_f, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.comp_app]

/-- **Isomorphic local systems give isomorphic Morse complexes.** An isomorphism of local systems
`L ≅ K`, applied at every critical point, is an isomorphism of the Morse complexes with
coefficients in `L` and in `K`. -/
noncomputable def twistedMorseComplexIso (e : L ≅ K) :
    hX.twistedMorseComplex 𝔬 L hf hsqL ≅ hX.twistedMorseComplex 𝔬 K hf hsqK where
  hom := h.twistedMorseComplexMap hf hsqL hsqK e.hom
  inv := h.twistedMorseComplexMap hf hsqK hsqL e.inv
  hom_inv_id := by
    rw [← h.twistedMorseComplexMap_comp, e.hom_inv_id, h.twistedMorseComplexMap_id]
  inv_hom_id := by
    rw [← h.twistedMorseComplexMap_comp, e.inv_hom_id, h.twistedMorseComplexMap_id]

@[simp]
theorem twistedMorseComplexIso_hom (e : L ≅ K) :
    (h.twistedMorseComplexIso hf hsqL hsqK e).hom = h.twistedMorseComplexMap hf hsqL hsqK e.hom :=
  (rfl)

@[simp]
theorem twistedMorseComplexIso_inv (e : L ≅ K) :
    (h.twistedMorseComplexIso hf hsqL hsqK e).inv = h.twistedMorseComplexMap hf hsqK hsqL e.inv :=
  (rfl)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Covering
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.SphereCover
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero

/-!
# The Morse boundary of `ℝℙ²` with coefficients in its double cover

The unit sphere double covers the projectivization
(`TauCeti.RealProjectiveSpace.sphereProjectivizationCover`). Its permutation local system
(`IsCoveringMap.permutationLocalSystem`) has as fibre over a line `x` the free module on the two
unit vectors spanning it, and transport along a path sends a unit vector to the end point of its
lift. Monodromy commutes with the antipode `t` of the fibres
(`TauCeti.RealProjectiveSpace.monodromy_fiberNeg`), so `t` commutes with transport. Negating a
coordinate of the unit vectors (`TauCeti.RealProjectiveSpace.sphereReflection`) lifts the
reflection `σ_b` of the projectivization negating the `b`-th homogeneous coordinate; it fixes the
unit vectors on the other coordinate lines and negates those on the `b`-th one.

This file computes the Morse boundary of the moment function `f` on `ℝℙ² = ℙ ℝ (Fin 3 → ℝ)`,
with minimum, saddle and maximum at coordinate points, with coefficients in this local system, for
a pseudo-gradient commuting with the sign changes of the homogeneous coordinates. Between critical
points `p` and `q = [e_b]` of consecutive index the two trajectories are `y` and `σ_b y`
(`exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real`; this and the results below
are in the namespace `TauCeti.IsAdaptedPseudoGradient`).
The trajectory through `σ_b y` is the image of the one through `y`, and `σ_b` lifts to a map fixing
the fibre over `p` and negating the fibre over `q`. So the two lifts from a point `e` over `p`
end at antipodal points `m(e)` and `t m(e)` over `q`
(`monodromy_trajectoryPathClass_smul`, which holds on any `ℙ(ℝⁿ⁺¹)` for a pseudo-gradient commuting
with `σ_b`). With the signs of the two
trajectories, read off the integral Morse boundary
(`exists_twistedMorseBoundaryMap_single_projectiveMomentFunction_real`):

* from the maximum to the saddle the signs agree, and the component of the boundary is
  `e ↦ ±([m(e)] + [t m(e)])`, that is `±(1 + t)` after transport
  (`exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real`);
* from the saddle to the minimum the signs are opposite, and it is `e ↦ ±([m(e)] - [t m(e)])`,
  that is `±(1 - t)`
  (`exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real`).

This is the cellular differential `∂e₂ = (1 + t)e₁` of the example in §2.4 of Barraud, Damian,
Humilière and Oancea on the double cover `S² → ℝℙ²`, with the fibre `C₀(F) = ℤ[ℤ/2]` of two points
swapped by `t`. With the integral boundary, where `t` acts trivially, the two components are `±2`
and `0` (`signedMorseBoundary_single_eq_two_or_eq_neg_two_projectiveMomentFunction_real`,
`signedMorseBoundary_single_eq_zero_projectiveMomentFunction_real`).

**The homology.** Each fibre is the free module on a unit vector `e` and its antipode `t e`. The
kernel of `±(1 + t)` is spanned by `[e] - [t e]`, its image is the chains invariant under `t`,
which are the kernel of `±(1 - t)`, and the image of `±(1 - t)` is the kernel of the augmentation
summing the coefficients. So the Morse complex with coefficients in the double cover has homology
`R` in cohomological degree `-2`, `0` in degree `-1` and `R` in degree `0`, over any ring `R`
(`nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_sphereProjectivizationCover`,
`isZero_homology_neg_one_twistedMorseComplex_sphereProjectivizationCover`,
`nonempty_linearEquiv_homology_zero_twistedMorseComplex_sphereProjectivizationCover`): through the
grading `C^{-n} = C_n`, the homology of the total space `S²` of the cover.

**The twist by the orientation system.** `ℝℙ²` is not orientable, and in the example the twist by
its orientation local system `o(Tℝℙ²)` changes the differential out of the top cell to `1 - t`, so
that the top class becomes `(1 + t)e₂`. The Morse complex of `-f` with coefficients in
`L^∨ ⊗ o(Tℝℙ²)`, for `L` the permutation local system with coefficients in a commutative ring `S`
and `L^∨` its dual, is up to signs the dual of the Morse complex of `f` with coefficients in `L`
(`IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual`), with no
orientation of `ℝℙ²` chosen. The fibre of `L^∨` over a line is the module of linear forms on the
free module on its two unit vectors, and the antipode `t` acts on it by precomposition. Read the
fibre of `L^∨ ⊗ o(Tℝℙ²)` at each critical point as that of `L^∨`, through the orientation of the
tangent space given by orientation data of `f` and `-f`
(`TauCeti.VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv`). The maximum of `-f` is
the minimum of `f`, and:

* from the maximum of `-f` to its saddle, the component of the boundary sends a form `φ` to the
  form `[e] ↦ ±(φ [m(e)] - φ [t m(e)])`, that is `±(1 - t)`
  (`exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_one_projectiveMomentFunction_real`);
* from the saddle of `-f` to its minimum, it sends `φ` to the form
  `[e] ↦ ±(φ [m(e)] + φ [t m(e)])`, that is `±(1 + t)`
  (`exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_two_projectiveMomentFunction_real`).

So the twist exchanges the two differentials of the untwisted complex. The component out of the
maximum of `-f` vanishes on a form exactly when the form takes the same value at the two unit
vectors of each line
(`twistedMorseBoundaryMap_neg_dual_eq_zero_iff_projectiveMomentFunction_real`).
The form summing the coefficients, which takes the value `1` at both unit vectors, is such a form
(`twistedMorseBoundaryMap_neg_dual_linearCombination_eq_zero_projectiveMomentFunction_real`):
it is the class `(1 + t)e₂` of the example, with value `(1, 1)` on the two points of the fibre.

## Main results

All in the namespace `TauCeti.IsAdaptedPseudoGradient`.

* `monodromy_trajectoryPathClass_smul`: on `ℙ(ℝⁿ⁺¹)`, two trajectories from `[e_a]` to `[e_b]`
  exchanged by the reflection `σ_b` lift to antipodal end points.
* `exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real`,
  `exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real`:
  the Morse boundary of `ℝℙ²` with coefficients in its double cover is `±(1 + t)` from the
  maximum and `±(1 - t)` from the saddle.
* `exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_one_projectiveMomentFunction_real`,
  `exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_two_projectiveMomentFunction_real`:
  twisted by the orientation system, the Morse boundary of `-f` with coefficients in the dual of
  the double cover is `±(1 - t)` from its maximum and `±(1 + t)` from its saddle.
* `nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_sphereProjectivizationCover`,
  `isZero_homology_neg_one_twistedMorseComplex_sphereProjectivizationCover`,
  `nonempty_linearEquiv_homology_zero_twistedMorseComplex_sphereProjectivizationCover`: the Morse
  homology of `ℝℙ²` with coefficients in its double cover is `R`, `0`, `R` in degrees `2`, `1`,
  `0`.
* `twistedMorseBoundaryMap_neg_dual_eq_zero_iff_projectiveMomentFunction_real`:
  the twisted component out of the maximum of `-f` vanishes exactly on the forms invariant under
  the antipode.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open Function Set CategoryTheory MonoidalCategory Metric
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

open RealProjectiveSpace

/-- **The reflected trajectory lifts to the negated lift.** Let `y` be a point of the middle-level
slice of the trajectories from `[e_a]` to `[e_b]`, `a ≠ b`, of a pseudo-gradient on `ℙ(ℝⁿ⁺¹)`
commuting with the reflection `σ_b` negating the `b`-th coordinate, and suppose `σ_b y` is in the
slice too. The trajectory through `σ_b y` is the image under `σ_b` of the trajectory through `y`,
and `σ_b` lifts to the sphere, fixing the fibre over `[e_a]` and negating the fibre over `[e_b]`. So
lifting the two trajectories from the same point of the fibre over `[e_a]` ends at antipodal points
over `[e_b]`. -/
theorem monodromy_trajectoryPathClass_smul {n : ℕ} {f : ℙ ℝ (Fin (n + 1) → ℝ) → ℝ}
    {X : (x : ℙ ℝ (Fin (n + 1) → ℝ)) → TangentSpace 𝓘(ℝ, Fin n → ℝ) x}
    (hX : IsAdaptedPseudoGradient f X) {a b : Fin (n + 1)} (hab : a ≠ b)
    (hXb : ∀ x, mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      ((Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • ·) x (X x) =
        X ((Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • x))
    (y : hX.morseTrajectorySlice
      (Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp))
      (Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)))
    (hy : (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • (y : ℙ ℝ (Fin (n + 1) → ℝ)) ∈
      hX.morseTrajectorySlice (Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp))
        (Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)))
    (e : sphereProjectivizationCover n ⁻¹'
      {Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)}) :
    (isCoveringMap_sphereProjectivizationCover n).monodromy
        (hX.trajectoryPathClass ⟨_, hy⟩) e =
      fiberNeg ((isCoveringMap_sphereProjectivizationCover n).monodromy
        (hX.trajectoryPathClass y) e) := by
  set hc := isCoveringMap_sphereProjectivizationCover n
  set ε : Fin (n + 1) → ℤˣ := Pi.mulSingle b (-1)
  set σ : ℙ ℝ (Fin (n + 1) → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ ℙ ℝ (Fin (n + 1) → ℝ) :=
    Diffeomorph.constSmul 𝓘(ℝ, Fin n → ℝ) ∞ ε
  set σc : C(ℙ ℝ (Fin (n + 1) → ℝ), ℙ ℝ (Fin (n + 1) → ℝ)) := ⟨σ, σ.continuous⟩
  have hσX (z : ℙ ℝ (Fin (n + 1) → ℝ)) :
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) σ z (X z) = X (σ z) := by
    rw [Diffeomorph.coe_constSmul]
    exact hXb z
  have hσc (c : Fin (n + 1)) :
      σc (Projectivization.mk ℝ (Pi.single c 1 : Fin (n + 1) → ℝ) (by simp)) =
        Projectivization.mk ℝ (Pi.single c 1 : Fin (n + 1) → ℝ) (by simp) := by
    rw [ContinuousMap.coe_mk, Diffeomorph.constSmul_apply, signs_smul_mk_single]
  -- `σ_b` lifts to the sphere reflection and conjugates the flow to itself.
  have hgf : sphereProjectivizationCover n ∘ sphereReflection b =
      σc ∘ sphereProjectivizationCover n := by
    funext v
    simp only [Function.comp_apply, σc, σ, ContinuousMap.coe_mk, Diffeomorph.constSmul_apply]
    exact sphereProjectivizationCover_sphereReflection b v
  have hφψ (t : ℝ) (z : ℙ ℝ (Fin (n + 1) → ℝ)) : σc (hX.flow t z) = hX.flow t (σc z) :=
    (flow_apply_diffeomorph hX hX hσX t z).symm
  -- The trajectory through `σ_b y` traces the image of the path of the trajectory through `y`
  -- (`Flow.connectingPath_map`), so monodromy along it is the sphere reflection of monodromy
  -- along `y` (`IsCoveringMap.coe_monodromy_map`). The end points are generalized so that the
  -- identifications `σ_b [e_a] = [e_a]`, `σ_b [e_b] = [e_b]` and `σ_b y = ε • y` can be
  -- substituted.
  have key {x' y' z : ℙ ℝ (Fin (n + 1) → ℝ)}
      (hx : σc (Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) = x')
      (hy' : σc (Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)) = y')
      (hz : σc y = z) (hu : z ∈ hX.flow.unstableSet x') (hs : z ∈ hX.flow.stableSet y')
      (e' : sphereProjectivizationCover n ⁻¹' {x'}) (he : sphereReflection b e = e') :
      (hc.monodromy (.mk (Flow.connectingPath hu hs)) e' :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
        sphereReflection b (hc.monodromy (hX.trajectoryPathClass y) e) := by
    subst hx hy' hz
    rw [← Flow.connectingPath_map σc.continuous hφψ
        (hX.mem_morseTrajectorySlice.1 y.property).1 (hX.mem_morseTrajectorySlice.1 y.property).2.1,
      Path.Homotopic.Quotient.mk_map, trajectoryPathClass_def]
    exact hc.coe_monodromy_map hc hgf _ e e' he
  refine Subtype.ext ?_
  rw [trajectoryPathClass_def (y := ⟨_, hy⟩),
    key (hσc a) (hσc b) (by rw [ContinuousMap.coe_mk, Diffeomorph.constSmul_apply]) _ _ e
      (sphereReflection_eq_self_of_ne hab e.property), coe_fiberNeg]
  exact sphereReflection_eq_neg (hc.monodromy (hX.trajectoryPathClass y) e).property

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))

include hXε in
/-- **Each component of the Morse boundary of `ℝℙ²` with coefficients in its double cover.**
Between critical points `p`, `q` of the moment function whose indices differ by one, the two
trajectories are `y` and `σ y` for a reflection `σ` fixing `p` and `q`. Transport in the
permutation local system of the double cover `S² → ℝℙ²` along `y` sends a point `e` of the fibre
over `p` to the end point `m(e)` of its lift, and along `σ y` to its antipode `t m(e)`. So the
component of the boundary sends the basis vector `[e]` to `ε(y) [m(e)] + ε(σ y) [t m(e)]`, a
combination of the two basis vectors of the fibre over `q`, where `ε` are the signs of the
trajectories, whose sum is the integral boundary coefficient. -/
theorem exists_twistedMorseBoundaryMap_single_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) (R : Type*) [Ring R]
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hpq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q + 1) :
    ∃ (y : hX.morseTrajectorySlice p q) (s s' : ℤ),
      hX.signedMorseBoundaryCoeff 𝔬 p q = s + s' ∧ (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
        ∀ e (r : R),
        hX.twistedMorseBoundaryMap 𝔬
            ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q
            (Finsupp.single e r) =
          s • Finsupp.single ((isCoveringMap_sphereProjectivizationCover 2).monodromy
              (hX.trajectoryPathClass y) e) r +
            s' • Finsupp.single (fiberNeg ((isCoveringMap_sphereProjectivizationCover 2).monodromy
              (hX.trajectoryPathClass y) e)) r := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  obtain ⟨a, rfl⟩ : ∃ a, Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) = p := by
    simpa [criticalPoints_projectiveMomentFunction hw] using hp
  obtain ⟨b, rfl⟩ : ∃ b, Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp) = q := by
    simpa [criticalPoints_projectiveMomentFunction hw] using hq
  have hab : a ≠ b := by
    rintro rfl
    simp at hpq
  obtain ⟨y, hslice, hne⟩ := exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real hX
    hXε hw (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp) hpq
  have hy : y ∈ hX.morseTrajectorySlice _ _ := hslice ▸ mem_insert _ _
  have hσy : (Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • y ∈ hX.morseTrajectorySlice _ _ :=
    hslice ▸ mem_insert_of_mem _ (mem_singleton _)
  have hsign {z : ℙ ℝ (Fin 3 → ℝ)} (hz : z ∈ hX.morseTrajectorySlice _ _) :
      hX.trajectorySign (𝔬.chart _) (𝔬.chart _) (𝔬.orientation _) (𝔬.orientation _) hpq z = 1 ∨
        hX.trajectorySign (𝔬.chart _) (𝔬.chart _) (𝔬.orientation _) (𝔬.orientation _) hpq z =
          -1 :=
    trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart _) (𝔬.coord_mfderiv_chart _)
      (hX.isMorseSmale_projectiveMomentFunction_real hw) hf
      ⟨(hX.mem_morseTrajectorySlice.1 hz).1, (hX.mem_morseTrajectorySlice.1 hz).2.1⟩
  refine ⟨⟨y, hy⟩, hX.trajectorySign (𝔬.chart _) (𝔬.chart _) (𝔬.orientation _) (𝔬.orientation _)
    hpq y, hX.trajectorySign (𝔬.chart _) (𝔬.chart _) (𝔬.orientation _) (𝔬.orientation _) hpq
    ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • y), ?_, hsign hy, hsign hσy, fun e r ↦ ?_⟩
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def, hslice,
      finsum_mem_pair hne.symm]
  · refine (twistedMorseBoundaryMap_apply_eq_add_of_eq_pair hpq hslice hne.symm _).trans ?_
    rw [IsCoveringMap.permutationLocalSystem_transport_single,
      IsCoveringMap.permutationLocalSystem_transport_single,
      ← monodromy_trajectoryPathClass_smul hX hab (hXε _) ⟨y, hy⟩ hσy e]
    -- The two sides now differ only by the projections `↑⟨y, hy⟩ = y` and
    -- `↑⟨Projectivization.mk ℝ (Pi.single a 1) _, hp⟩ = Projectivization.mk ℝ (Pi.single a 1) _`
    -- (and the same at `b`) in the indices of the trajectory slices.
    rfl

include hXε in
/-- **The differential from the maximum of `ℝℙ²` with coefficients in its double cover is
`±(1 + t)`.** For a pseudo-gradient commuting with the sign changes, the two trajectories from the
maximum `p` to the saddle `q` carry the same sign, so the component of the Morse boundary with
coefficients in the permutation local system of `S² → ℝℙ²` sends the basis vector `[e]` of a point
`e` of the fibre over `p` to `±([m(e)] + [t m(e)])`: the sum of the basis vectors of the two
points `m(e)` and `t m(e)` of the fibre over the saddle. -/
theorem exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) (R : Type*) [Ring R]
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) :
    ∃ (y : hX.morseTrajectorySlice p q) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ e (r : R),
      hX.twistedMorseBoundaryMap 𝔬
          ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q
          (Finsupp.single e r) =
        s • (Finsupp.single ((isCoveringMap_sphereProjectivizationCover 2).monodromy
            (hX.trajectoryPathClass y) e) r +
          Finsupp.single (fiberNeg ((isCoveringMap_sphereProjectivizationCover 2).monodromy
            (hX.trajectoryPathClass y) e)) r) := by
  obtain ⟨y, s, s', hcoeff, hs, hs', h⟩ :=
    exists_twistedMorseBoundaryMap_single_projectiveMomentFunction_real hX
      hXε hf 𝔬 R (p := p) (q := q) (by omega)
  have h2 := signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf
    𝔬 hp hq
  have hss : s' = s := by omega
  exact ⟨y, s, hs, fun e r ↦ by rw [h, hss, smul_add]⟩

include hXε in
/-- **The differential from the saddle of `ℝℙ²` with coefficients in its double cover is
`±(1 - t)`.** The two trajectories from the saddle `p` to the minimum `q` carry opposite signs, so
the component of the Morse boundary with coefficients in the permutation local system of
`S² → ℝℙ²` sends the basis vector `[e]` of a point `e` of the fibre over `p` to
`±([m(e)] - [t m(e)])`: the difference of the basis vectors of the two points `m(e)` and `t m(e)`
of the fibre over the minimum. -/
theorem exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) (R : Type*) [Ring R]
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0) :
    ∃ (y : hX.morseTrajectorySlice p q) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ e (r : R),
      hX.twistedMorseBoundaryMap 𝔬
          ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q
          (Finsupp.single e r) =
        s • (Finsupp.single ((isCoveringMap_sphereProjectivizationCover 2).monodromy
            (hX.trajectoryPathClass y) e) r -
          Finsupp.single (fiberNeg ((isCoveringMap_sphereProjectivizationCover 2).monodromy
            (hX.trajectoryPathClass y) e)) r) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨y, s, s', hcoeff, hs, -, h⟩ :=
    exists_twistedMorseBoundaryMap_single_projectiveMomentFunction_real hX
      hXε hf 𝔬 R (p := p) (q := q) (by omega)
  have h0 := IsMorseSmale.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero
    (hX.isMorseSmale_projectiveMomentFunction_real hw) hf 𝔬
    (fun z hz hz0 ↦ subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0
      ⟨hz, hz0⟩ ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property, hq⟩) p
  have hss : s' = -s := by omega
  exact ⟨y, s, hs, fun e r ↦ by rw [h, hss, smul_sub, neg_smul, sub_eq_add_neg]⟩

/-- Evaluating an integer multiple of a dual map at a vector that the map sends to a multiple of
`u`. The fibres of the dual system below are the dual modules only after unfolding the permutation
system, so this computation is stated for abstract modules and applied by unification. -/
private lemma eval_zsmul_dualMap_of_eq_zsmul {S M N : Type} [CommRing S] [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module S N] (z s : ℤ) (A : M →ₗ[S] N) (φ : Module.Dual S N)
    {a : M} {u : N} (hA : A a = s • u) :
    Module.Dual.eval S M a (z • A.dualMap φ) = (z * s) • φ u := by
  simp [hA, mul_smul]

section OrientationTwist

variable (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
  (o' : ∀ p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) p)))
  (S : Type) [CommRing S]

include hXε in
/-- **The differential from the maximum of `-f` on `ℝℙ²`, twisted by the orientation system, is
`±(1 - t)`.** Let `f` be the moment function, with a pseudo-gradient commuting with the sign
changes, and let `p`, `q` be its saddle and minimum, so that `q` is the maximum of `-f`. Read the
fibres of `L^∨ ⊗ o(Tℝℙ²)`, for `L` the permutation local system of the double cover `S² → ℝℙ²`,
as those of `L^∨` through the orientations of `p` and `q` given by `𝔬` and `o'`. Then the
component from `q` to `p` of the Morse boundary of `-f` with these coefficients sends a form `φ`
to the form taking the value `±(φ [m(e)] - φ [t m(e)])` on the basis vector `[e]`, where `m(e)`
is the end point of the lift of a trajectory from `p` to `q` starting at `e` and `t` is the
antipode. Without the twist, the component out of the maximum of `f` is `±(1 + t)`
(`exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real`). -/
theorem exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_one_projectiveMomentFunction_real
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0) :
    ∃ (y : hX.morseTrajectorySlice (Set.equivOfEq criticalPoints_neg p)
      (Set.equivOfEq criticalPoints_neg q)) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ c e (r : S),
      Module.Dual.eval S _ (Finsupp.single e r)
          (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
            ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
            (hX.criticalOrientation
              (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
              (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg p).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
            ((hX.neg hf).twistedMorseBoundaryMap (𝔬.neg hf o')
              (((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual ⊗
                VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
                  (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type _) S (Fintype.card_fin _))
              q p c)) =
        s • (Module.Dual.eval S _
              (Finsupp.single ((isCoveringMap_sphereProjectivizationCover 2).monodromy
                (hX.trajectoryPathClass y) e) r)
            (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
              (hX.criticalOrientation
                (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
                (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                  (Set.equivOfEq criticalPoints_neg q).property)
                (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c) -
          Module.Dual.eval S _
              (Finsupp.single (fiberNeg ((isCoveringMap_sphereProjectivizationCover 2).monodromy
                (hX.trajectoryPathClass y) e)) r)
            (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
              (hX.criticalOrientation
                (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
                (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                  (Set.equivOfEq criticalPoints_neg q).property)
                (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c)) := by
  obtain ⟨y, s, hs, h⟩ :=
    exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real hX hXε hf 𝔬 S
      (p := Set.equivOfEq criticalPoints_neg p) (q := Set.equivOfEq criticalPoints_neg q) hp hq
  refine ⟨y, (-1) ^ manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p * s, ?_,
    fun c e r ↦ ?_⟩
  · rw [hp]
    rcases hs with rfl | rfl <;> simp
  · rw [IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual 𝔬 hf o' _
      (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf))]
    exact (eval_zsmul_dualMap_of_eq_zsmul _ _ _ _ (h e r)).trans
      (congrArg _ (map_sub _ _ _))

include hXε in
/-- **The differential from the saddle of `-f` on `ℝℙ²`, twisted by the orientation system, is
`±(1 + t)`.** Let `p`, `q` be the maximum and the saddle of the moment function `f`, so that `p`
is the minimum of `-f`. Reading the fibres of `L^∨ ⊗ o(Tℝℙ²)` as those of `L^∨` through the
orientations of `p` and `q` given by `𝔬` and `o'`, the component from `q` to `p` of the Morse
boundary of `-f` sends a form `φ` to the form taking the value `±(φ [m(e)] + φ [t m(e)])` on the
basis vector `[e]`. Without the twist, the component out of the saddle of `f` is `±(1 - t)`
(`exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real`). -/
theorem exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_two_projectiveMomentFunction_real
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) :
    ∃ (y : hX.morseTrajectorySlice (Set.equivOfEq criticalPoints_neg p)
      (Set.equivOfEq criticalPoints_neg q)) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ c e (r : S),
      Module.Dual.eval S _ (Finsupp.single e r)
          (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
            ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
            (hX.criticalOrientation
              (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
              (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg p).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
            ((hX.neg hf).twistedMorseBoundaryMap (𝔬.neg hf o')
              (((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual ⊗
                VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
                  (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type _) S (Fintype.card_fin _))
              q p c)) =
        s • (Module.Dual.eval S _
              (Finsupp.single ((isCoveringMap_sphereProjectivizationCover 2).monodromy
                (hX.trajectoryPathClass y) e) r)
            (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
              (hX.criticalOrientation
                (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
                (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                  (Set.equivOfEq criticalPoints_neg q).property)
                (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c) +
          Module.Dual.eval S _
              (Finsupp.single (fiberNeg ((isCoveringMap_sphereProjectivizationCover 2).monodromy
                (hX.trajectoryPathClass y) e)) r)
            (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
              (hX.criticalOrientation
                (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
                (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                  (Set.equivOfEq criticalPoints_neg q).property)
                (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c)) := by
  obtain ⟨y, s, hs, h⟩ :=
    exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real hX hXε hf 𝔬 S
      (p := Set.equivOfEq criticalPoints_neg p) (q := Set.equivOfEq criticalPoints_neg q) hp hq
  refine ⟨y, (-1) ^ manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p * s, ?_,
    fun c e r ↦ ?_⟩
  · rw [hp]
    rcases hs with rfl | rfl <;> simp
  · rw [IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual 𝔬 hf o' _
      (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf))]
    exact (eval_zsmul_dualMap_of_eq_zsmul _ _ _ _ (h e r)).trans
      (congrArg _ (map_add _ _ _))

include hXε in
/-- **The forms killed by the twisted differential from the maximum of `-f`.** With `p`, `q` the
saddle and the minimum of the moment function `f`, the component from `q` to `p` of the Morse
boundary of `-f` with coefficients in `L^∨ ⊗ o(Tℝℙ²)`, read through the orientations given by `𝔬`
and `o'`, vanishes on a chain `c` exactly when the form read off `c` takes the same value on the
basis vectors of the two unit vectors `x` and `t x` of each line. -/
theorem twistedMorseBoundaryMap_neg_dual_eq_zero_iff_projectiveMomentFunction_real
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0) (c) :
    VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
      ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
      (hX.criticalOrientation
        (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
        (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
          (Set.equivOfEq criticalPoints_neg p).property)
        (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
      ((hX.neg hf).twistedMorseBoundaryMap (𝔬.neg hf o')
        (((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual ⊗
          VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
            (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type _) S (Fintype.card_fin _))
        q p c) = 0 ↔
      ∀ x (r : S),
        Module.Dual.eval S _ (Finsupp.single x r)
            (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
              (hX.criticalOrientation
                (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
                (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                  (Set.equivOfEq criticalPoints_neg q).property)
                (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c) =
          Module.Dual.eval S _ (Finsupp.single (fiberNeg x) r)
            (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
              (hX.criticalOrientation
                (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
                (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                  (Set.equivOfEq criticalPoints_neg q).property)
                (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c) := by
  obtain ⟨y, s, hs, h⟩ :=
    exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_one_projectiveMomentFunction_real
      hX hXε hf 𝔬 o' S hp hq
  have hs' : IsUnit s := by rcases hs with rfl | rfl <;> simp
  constructor
  · intro h0 x r
    -- Every point of the fibre over `q` is the end point `m(e)` of a lift.
    obtain ⟨e, rfl⟩ := ((isCoveringMap_sphereProjectivizationCover 2).monodromy_bijective
      (hX.trajectoryPathClass y)).2 x
    have h1 := ((h c e r).symm.trans
      (congrArg (Module.Dual.eval S _ (Finsupp.single e r)) h0)).trans
        (map_zero (Module.Dual.eval S _ (Finsupp.single e r)))
    rwa [hs'.smul_eq_zero, sub_eq_zero] at h1
  · intro hinv
    -- A linear form on the free module on the fibre over `p` is determined by its values on the
    -- basis vectors.
    refine Finsupp.lhom_ext fun e r ↦ (h c e r).trans ?_
    -- The right side is the zero form evaluated at `[e]`.
    rw [hinv, sub_self, smul_zero]
    exact (map_zero (Module.Dual.eval S _ (Finsupp.single e r))).symm

include hXε in
/-- **The class `(1 + t)e₂` of the twisted complex.** With `p`, `q` the saddle and the minimum of
the moment function `f`, the twisted differential of `-f` from `q` to `p`, with coefficients in
`L^∨ ⊗ o(Tℝℙ²)` read through the orientations given by `𝔬` and `o'`, vanishes on the form summing
the coefficients, which takes the value `1` at both unit vectors over `q`. -/
theorem twistedMorseBoundaryMap_neg_dual_linearCombination_eq_zero_projectiveMomentFunction_real
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0) :
    VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
      ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
      (hX.criticalOrientation
        (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
        (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
          (Set.equivOfEq criticalPoints_neg p).property)
        (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
      ((hX.neg hf).twistedMorseBoundaryMap (𝔬.neg hf o')
        (((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual ⊗
          VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
            (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type _) S (Fintype.card_fin _))
        q p ((VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _)
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem S).dual
              (hX.criticalOrientation
                (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
                (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                  (Set.equivOfEq criticalPoints_neg q).property)
                (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q))).symm
            (Finsupp.linearCombination S fun _ : sphereProjectivizationCover 2 ⁻¹'
              {(Set.equivOfEq criticalPoints_neg q : ℙ ℝ (Fin 3 → ℝ))} ↦ (1 : S)))) = 0 := by
  refine (twistedMorseBoundaryMap_neg_dual_eq_zero_iff_projectiveMomentFunction_real
    hX hXε hf 𝔬 o' S hp hq _).2 fun x r ↦ ?_
  -- The fibres of the dual system are the dual modules only after unfolding the permutation
  -- system, so the value of the form on basis vectors is computed for an abstract free module and
  -- the steps are chained by `Eq.trans` rather than rewritten.
  have key {α : Type} (x y : α) :
      Module.Dual.eval S (α →₀ S) (Finsupp.single x r) (Finsupp.linearCombination S fun _ ↦ 1) =
        Module.Dual.eval S (α →₀ S) (Finsupp.single y r)
          (Finsupp.linearCombination S fun _ ↦ 1) := by
    simp
  exact (congrArg (Module.Dual.eval S _ (Finsupp.single x r))
    (LinearEquiv.apply_symm_apply _ _)).trans ((key x (fiberNeg x)).trans
      (congrArg (Module.Dual.eval S _ (Finsupp.single (fiberNeg x) r))
        (LinearEquiv.apply_symm_apply _ _)).symm)

end OrientationTwist

/-! ### Homology with coefficients in the double cover -/

section Homology

/-- A chain on the fibre of the double cover over a line is a combination of a unit vector `e`
spanning the line and of its antipode. -/
private theorem eq_single_add_single_fiberNeg {R : Type*} [Ring R] {x : ℙ ℝ (Fin 3 → ℝ)}
    (e : sphereProjectivizationCover 2 ⁻¹' {x}) (v : sphereProjectivizationCover 2 ⁻¹' {x} →₀ R) :
    v = Finsupp.single e (v e) + Finsupp.single (fiberNeg e) (v (fiberNeg e)) := by
  ext e'
  rcases eq_or_eq_fiberNeg e e' with rfl | rfl
  · simp [fiberNeg_ne e']
  · simp [(fiberNeg_ne e).symm]

/-- A combination of a unit vector and of its antipode vanishes only when both coefficients do. -/
private theorem single_add_single_fiberNeg_eq_zero_iff {R : Type*} [Ring R]
    {x : ℙ ℝ (Fin 3 → ℝ)} (e : sphereProjectivizationCover 2 ⁻¹' {x}) (a b : R) :
    Finsupp.single e a + Finsupp.single (fiberNeg e) b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by simp [h.1, h.2]⟩
  · simpa [Finsupp.single_apply, fiberNeg_ne e] using congrArg (· e) h
  · simpa [Finsupp.single_apply, (fiberNeg_ne e).symm] using congrArg (· (fiberNeg e)) h

variable (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) (R : Type*) [Ring R]

include hXε hf in
/-- From the maximum to the saddle, the component of the Morse boundary with coefficients in the
double cover sends a chain `v` on the fibre over the maximum to `±c ([m(e)] + [t m(e)])`, for any
point `e` of that fibre, where `c = v(e) + v(t e)` and `m` is a map of the fibres. -/
private theorem exists_twistedMorseBoundaryMap_eq_add_of_eq_two
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) :
    ∃ (μ : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →
        sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))}) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ ∀ (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))})
        (v : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →₀ R),
        hX.twistedMorseBoundaryMap 𝔬
            ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q v =
          (s • (Finsupp.single (μ e) (v e + v (fiberNeg e)) +
            Finsupp.single (fiberNeg (μ e)) (v e + v (fiberNeg e))) :
              sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) := by
  obtain ⟨y, s, hs, h⟩ :=
    exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real hX hXε hf 𝔬 R
      hp hq
  set μ := (isCoveringMap_sphereProjectivizationCover 2).monodromy (hX.trajectoryPathClass y)
  have hμ (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))}) :
      μ (fiberNeg e) = fiberNeg (μ e) :=
    monodromy_fiberNeg _ e
  -- The fibres of the local system are modules of finitely supported functions only after
  -- unfolding, so the component is computed as a map between those modules.
  let A : (sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →₀ R) →ₗ[R]
      (sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) :=
    hX.twistedMorseBoundaryMap 𝔬
      ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q
  have hA (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))}) (r : R) :
      A (Finsupp.single e r) = s • (Finsupp.single (μ e) r + Finsupp.single (fiberNeg (μ e)) r) :=
    h e r
  refine ⟨μ, s, hs, fun e v ↦ ?_⟩
  suffices A v = s • (Finsupp.single (μ e) (v e + v (fiberNeg e)) +
      Finsupp.single (fiberNeg (μ e)) (v e + v (fiberNeg e))) from this
  nth_rw 1 [eq_single_add_single_fiberNeg e v]
  rw [map_add, hA, hA, hμ, fiberNeg_fiberNeg, ← smul_add, Finsupp.single_add,
    Finsupp.single_add]
  abel_nf

include hXε hf in
/-- From the saddle to the minimum, the component of the Morse boundary with coefficients in the
double cover sends a chain `v` on the fibre over the saddle to `±c ([m(e)] - [t m(e)])`, for any
point `e` of that fibre, where `c = v(e) - v(t e)` and `m` is a map of the fibres. -/
private theorem exists_twistedMorseBoundaryMap_eq_sub_of_eq_one
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0) :
    ∃ (μ : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →
        sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))}) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ ∀ (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))})
        (v : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →₀ R),
        hX.twistedMorseBoundaryMap 𝔬
            ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q v =
          (s • (Finsupp.single (μ e) (v e - v (fiberNeg e)) -
            Finsupp.single (fiberNeg (μ e)) (v e - v (fiberNeg e))) :
              sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) := by
  obtain ⟨y, s, hs, h⟩ :=
    exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real hX hXε hf 𝔬 R
      hp hq
  set μ := (isCoveringMap_sphereProjectivizationCover 2).monodromy (hX.trajectoryPathClass y)
  have hμ (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))}) :
      μ (fiberNeg e) = fiberNeg (μ e) :=
    monodromy_fiberNeg _ e
  -- The fibres of the local system are modules of finitely supported functions only after
  -- unfolding, so the component is computed as a map between those modules.
  let A : (sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →₀ R) →ₗ[R]
      (sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) :=
    hX.twistedMorseBoundaryMap 𝔬
      ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q
  have hA (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))}) (r : R) :
      A (Finsupp.single e r) = s • (Finsupp.single (μ e) r - Finsupp.single (fiberNeg (μ e)) r) :=
    h e r
  refine ⟨μ, s, hs, fun e v ↦ ?_⟩
  suffices A v = s • (Finsupp.single (μ e) (v e - v (fiberNeg e)) -
      Finsupp.single (fiberNeg (μ e)) (v e - v (fiberNeg e))) from this
  nth_rw 1 [eq_single_add_single_fiberNeg e v]
  rw [map_add, hA, hA, hμ, fiberNeg_fiberNeg, ← smul_add, Finsupp.single_sub,
    Finsupp.single_sub]
  abel_nf

/-- The only critical point of index `-n` of the moment function, for `-2 ≤ n ≤ 0`, with the
hypotheses of `IsMorseSmale.twistedMorseComplexXEquivFiber` in cohomological degree `n`. -/
private theorem exists_morseIndex_eq_neg_and_forall_eq (hw : Function.Injective w) {n : ℤ}
    (hn₀ : -2 ≤ n) (hn₁ : n ≤ 0) :
    ∃ p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w),
      (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p : ℤ) = -n ∧
      ∀ q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w),
        (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q : ℤ) = -n →
          q = p := by
  obtain ⟨⟨p, hp⟩, hpu⟩ :=
    exists_forall_eq_projectiveMomentFunction_real hw (k := (-n).toNat) (by omega)
  exact ⟨p, by omega, fun q hq ↦ congrArg Subtype.val (hpu ⟨q, by omega⟩)⟩

/-- The fibre over a line of the permutation local system of the double cover is the module of
finitely supported functions on the two unit vectors spanning the line. The two are equal by
definition, but their module structures agree only after unfolding, so computations in the fibre
pass through this equivalence. -/
private noncomputable def permutationLocalSystemObjLinearEquiv (x : ℙ ℝ (Fin 3 → ℝ)) :
    ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).obj
        (FundamentalGroupoid.mk x) ≃ₗ[R] (sphereProjectivizationCover 2 ⁻¹' {x} →₀ R) :=
  LinearEquiv.refl R _

private theorem permutationLocalSystemObjLinearEquiv_apply (x : ℙ ℝ (Fin 3 → ℝ))
    (v : ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).obj
      (FundamentalGroupoid.mk x)) :
    permutationLocalSystemObjLinearEquiv R x v = v :=
  (rfl)

/-- A point of the fibre of the double cover over a line. -/
private theorem nonempty_fiber (x : ℙ ℝ (Fin 3 → ℝ)) :
    Nonempty (sphereProjectivizationCover 2 ⁻¹' {x}) :=
  let ⟨v, hv⟩ := surjective_sphereProjectivizationCover 2 x
  ⟨⟨v, hv⟩⟩

include hXε in
/-- **The Morse homology of `ℝℙ²` with coefficients in its double cover is `R` in degree `2`.**
For an adapted pseudo-gradient of the moment function commuting with the sign changes of the
homogeneous coordinates, the Morse complex with coefficients in the permutation local system of the
double cover `S² → ℝℙ²` has homology `R` in cohomological degree `-2`, over any ring `R`: the
differential out of the maximum is `±(1 + t)`, whose kernel is spanned by `[e] - [t e]`. This is
the homology `H₂(S²) = R` of the total space of the cover. -/
theorem nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_sphereProjectivizationCover :
    Nonempty (((hX.isMorseSmale_projectiveMomentFunction_real
      (isMorse_projectiveMomentFunction_iff.1 hf)).twistedMorseComplex hf 𝔬
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R)).homology
          (-2) ≃ₗ[R] R) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  set h := hX.isMorseSmale_projectiveMomentFunction_real hw
  set L := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R
  obtain ⟨p, hp', hpu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -2) le_rfl (by norm_num)
  obtain ⟨q, hq', hqu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -1) (by norm_num)
    (by norm_num)
  obtain ⟨μ, s, hs, hA⟩ :=
    exists_twistedMorseBoundaryMap_eq_add_of_eq_two hX hXε hf 𝔬 R (p := p) (q := q) (by omega)
      (by omega)
  obtain ⟨e⟩ := nonempty_fiber (p : ℙ ℝ (Fin 3 → ℝ))
  -- No critical point has index `3`, so the incoming differential vanishes.
  have hd : (h.twistedMorseComplex hf 𝔬 L).d (-3) (-2) = 0 :=
    (h.isZero_twistedMorseComplex_X_of_lt_neg_finrank hf (by simp)).eq_of_src _ _
  refine ⟨(h.twistedMorseComplex hf 𝔬 L).homologyEquivOfIncomingDEqZero (by simp) (by simp)
      (h.twistedMorseComplexXEquivFiber hf 𝔬 L hp' hpu) hd
      (h.map_ker_d_twistedMorseComplexXEquivFiber (by norm_num) hp' hpu hq' hqu) ≪≫ₗ
    LinearEquiv.ofBijective (Finsupp.lapply e ∘ₗ (LinearMap.ker _).subtype) ⟨?_, fun r ↦ ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun ⟨v, hv⟩ hv₀ ↦ Subtype.ext ?_
    replace hv₀ : v e = 0 := hv₀
    have hv' : (Finsupp.single (μ e) (v e + v (fiberNeg e)) +
        Finsupp.single (fiberNeg (μ e)) (v e + v (fiberNeg e)) :
          sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = 0 := by
      have h₀ : (s • (Finsupp.single (μ e) (v e + v (fiberNeg e)) +
          Finsupp.single (fiberNeg (μ e)) (v e + v (fiberNeg e))) :
            sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = 0 :=
        (hA e v).symm.trans (LinearMap.mem_ker.1 hv)
      rcases hs with rfl | rfl
      · simpa only [one_smul] using h₀
      · simpa only [neg_smul, one_smul, neg_eq_zero] using h₀
    have hv₁ : v (fiberNeg e) = 0 := by
      simpa [hv₀] using ((single_add_single_fiberNeg_eq_zero_iff (μ e) _ _).1 hv').1
    exact (eq_single_add_single_fiberNeg e v).trans (by simp [hv₀, hv₁])
  · refine ⟨⟨(Finsupp.single e r + Finsupp.single (fiberNeg e) (-r) :
      sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →₀ R), ?_⟩, ?_⟩
    · refine LinearMap.mem_ker.2 ((hA e _).trans
        (?_ : (_ : sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = 0))
      simp [fiberNeg_ne e, (fiberNeg_ne e).symm]
    · simp [(fiberNeg_ne e).symm]

include hXε in
/-- **The Morse homology of `ℝℙ²` with coefficients in its double cover vanishes in degree `1`.**
For an adapted pseudo-gradient of the moment function commuting with the sign changes of the
homogeneous coordinates, the Morse complex with coefficients in the permutation local system of the
double cover `S² → ℝℙ²` has no homology in cohomological degree `-1`, over any ring `R`: the
image `±(1 + t)` of the differential out of the maximum is the kernel of the differential
`±(1 - t)` out of the saddle, the chains invariant under the antipode. This is the homology
`H₁(S²) = 0` of the total space of the cover. -/
theorem isZero_homology_neg_one_twistedMorseComplex_sphereProjectivizationCover :
    Limits.IsZero (((hX.isMorseSmale_projectiveMomentFunction_real
      (isMorse_projectiveMomentFunction_iff.1 hf)).twistedMorseComplex hf 𝔬
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R)).homology
          (-1)) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  set h := hX.isMorseSmale_projectiveMomentFunction_real hw
  set L := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R
  obtain ⟨p, hp', hpu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -2) le_rfl (by norm_num)
  obtain ⟨q, hq', hqu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -1) (by norm_num)
    (by norm_num)
  obtain ⟨r, hr', hru⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := 0) (by norm_num) le_rfl
  obtain ⟨μ, s, hs, hA⟩ :=
    exists_twistedMorseBoundaryMap_eq_add_of_eq_two hX hXε hf 𝔬 R (p := p) (q := q) (by omega)
      (by omega)
  obtain ⟨ν, s', hs', hB⟩ :=
    exists_twistedMorseBoundaryMap_eq_sub_of_eq_one hX hXε hf 𝔬 R (p := q) (q := r) (by omega)
      (by omega)
  obtain ⟨e⟩ := nonempty_fiber (p : ℙ ℝ (Fin 3 → ℝ))
  refine ((h.twistedMorseComplex hf 𝔬 L).exactAt_iff_isZero_homology (-1)).1
    (((h.twistedMorseComplex hf 𝔬 L).exactAt_iff_range_eq_ker (i := -2) (k := 0) (by simp)
      (by simp)).2 (Submodule.map_injective_of_injective
        (h.twistedMorseComplexXEquivFiber hf 𝔬 L hq' hqu).injective ?_))
  rw [h.map_range_d_twistedMorseComplexXEquivFiber (by norm_num) hp' hpu hq' hqu,
    h.map_ker_d_twistedMorseComplexXEquivFiber (by norm_num) hq' hqu hr' hru]
  refine Submodule.ext fun (v : sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) ↦
    ⟨fun ⟨x, hx⟩ ↦ LinearMap.mem_ker.2 ?_, fun hv ↦ ?_⟩
  · rw [← hx, hA e x]
    refine (hB (μ e) _).trans
      (?_ : (_ : sphereProjectivizationCover 2 ⁻¹' {(r : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = 0)
    simp [fiberNeg_ne (μ e), (fiberNeg_ne (μ e)).symm]
  · have h₀ : (s' • (Finsupp.single (ν (μ e)) (v (μ e) - v (fiberNeg (μ e))) -
        Finsupp.single (fiberNeg (ν (μ e))) (v (μ e) - v (fiberNeg (μ e)))) :
          sphereProjectivizationCover 2 ⁻¹' {(r : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = 0 :=
      (hB (μ e) v).symm.trans (LinearMap.mem_ker.1 hv)
    have hvu : v (fiberNeg (μ e)) = v (μ e) := by
      have h₁ : (Finsupp.single (ν (μ e)) (v (μ e) - v (fiberNeg (μ e))) -
          Finsupp.single (fiberNeg (ν (μ e))) (v (μ e) - v (fiberNeg (μ e))) :
            sphereProjectivizationCover 2 ⁻¹' {(r : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = 0 := by
        rcases hs' with rfl | rfl
        · simpa only [one_smul] using h₀
        · simpa only [neg_smul, one_smul, neg_eq_zero] using h₀
      rw [sub_eq_add_neg, ← Finsupp.single_neg, single_add_single_fiberNeg_eq_zero_iff] at h₁
      exact (sub_eq_zero.1 h₁.1).symm
    refine ⟨(Finsupp.single e ((s : R) * v (μ e)) :
      sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →₀ R), ?_⟩
    refine (hA e _).trans ((?_ : (_ : sphereProjectivizationCover 2 ⁻¹'
      {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = _).trans (eq_single_add_single_fiberNeg (μ e) v).symm)
    rcases hs with rfl | rfl <;> simp [(fiberNeg_ne e).symm, hvu]

include hXε in
/-- **The Morse homology of `ℝℙ²` with coefficients in its double cover is `R` in degree `0`.**
For an adapted pseudo-gradient of the moment function commuting with the sign changes of the
homogeneous coordinates, the Morse complex with coefficients in the permutation local system of the
double cover `S² → ℝℙ²` has homology `R` in cohomological degree `0`, over any ring `R`: the image
of the differential `±(1 - t)` into the minimum is the kernel of the augmentation summing the
coefficients. This is the homology `H₀(S²) = R` of the total space of the cover. -/
theorem nonempty_linearEquiv_homology_zero_twistedMorseComplex_sphereProjectivizationCover :
    Nonempty (((hX.isMorseSmale_projectiveMomentFunction_real
      (isMorse_projectiveMomentFunction_iff.1 hf)).twistedMorseComplex hf 𝔬
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R)).homology
          0 ≃ₗ[R] R) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  set h := hX.isMorseSmale_projectiveMomentFunction_real hw
  set L := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R
  obtain ⟨p, hp', hpu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -1) (by norm_num)
    (by norm_num)
  obtain ⟨q, hq', hqu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := 0) (by norm_num) le_rfl
  obtain ⟨μ, s, hs, hB⟩ :=
    exists_twistedMorseBoundaryMap_eq_sub_of_eq_one hX hXε hf 𝔬 R (p := p) (q := q) (by omega)
      (by omega)
  obtain ⟨e⟩ := nonempty_fiber (p : ℙ ℝ (Fin 3 → ℝ))
  -- No critical point has negative index, so the outgoing differential vanishes.
  have hd : (h.twistedMorseComplex hf 𝔬 L).d 0 1 = 0 :=
    (h.isZero_twistedMorseComplex_X_of_pos hf one_pos).eq_of_tgt _ _
  let ε : (sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R fun _ ↦ 1
  have hε : Function.Surjective ε := fun c ↦ ⟨Finsupp.single (μ e) c, by simp [ε]⟩
  -- The image of the differential into the minimum is the kernel of the augmentation.
  have hrange : (LinearMap.range ((h.twistedMorseComplex hf 𝔬 L).d (-1) 0).hom).map
      ((h.twistedMorseComplexXEquivFiber hf 𝔬 L hq' hqu).trans
        (permutationLocalSystemObjLinearEquiv R q) : _ →ₗ[R] _) = LinearMap.ker ε := by
    rw [LinearEquiv.coe_trans, Submodule.map_comp,
      h.map_range_d_twistedMorseComplexXEquivFiber (by norm_num) hp' hpu hq' hqu]
    ext v
    refine ⟨fun ⟨_, ⟨x, hx⟩, hxv⟩ ↦ LinearMap.mem_ker.2 ?_, fun hv ↦ ?_⟩
    · rw [← hxv, ← hx, LinearEquiv.coe_toLinearMap, permutationLocalSystemObjLinearEquiv_apply,
        hB e x]
      simp only [ε, map_zsmul, map_sub, Finsupp.linearCombination_single, smul_eq_mul, mul_one,
        sub_self, smul_zero]
    · have hv' : v (fiberNeg (μ e)) = -v (μ e) := by
        have h₀ : ε v = 0 := LinearMap.mem_ker.1 hv
        rw [eq_single_add_single_fiberNeg (μ e) v] at h₀
        simp only [ε, map_add, Finsupp.linearCombination_single, smul_eq_mul, mul_one] at h₀
        exact eq_neg_of_add_eq_zero_right h₀
      refine ⟨_, ⟨(Finsupp.single e ((s : R) * v (μ e)) :
        sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →₀ R), rfl⟩, ?_⟩
      rw [LinearEquiv.coe_toLinearMap, permutationLocalSystemObjLinearEquiv_apply, hB e]
      refine (?_ : (_ : sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))} →₀ R) = _).trans
        (eq_single_add_single_fiberNeg (μ e) v).symm
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (fiberNeg_ne e), sub_zero, hv',
        Finsupp.single_neg, ← sub_eq_add_neg]
      rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]
  exact ⟨((h.twistedMorseComplex hf 𝔬 L).homologyEquivQuotOfOutgoingDEqZero (by simp) (by simp)
    _ hd hrange).trans (ε.quotKerEquivOfSurjective hε)⟩

end Homology

end IsAdaptedPseudoGradient

end TauCeti

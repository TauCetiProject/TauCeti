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
with minimum, saddle and maximum at coordinate points, with coefficients in this local system.
For the component from `p` to `q` of index one less, assume the pseudo-gradient commutes with
the reflection `σ` negating the coordinate of either endpoint. Thus the two trajectories are `y`
and `σ y` (`exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real`; this and the results
below are in the namespace `TauCeti.IsAdaptedPseudoGradient`).
The trajectory through `σ y` is the image of the one through `y`. The lift of `σ` negates the
fibre at one endpoint and fixes the other. Since transport commutes with the antipode, the two
lifts from a point `e` over `p` end at antipodal points `m(e)` and `t m(e)` over `q`
(`monodromy_trajectoryPathClass_smul`, which holds on any `ℙ(ℝⁿ⁺¹)`). With the signs of the two
trajectories, read off the integral Morse boundary
(`exists_twistedMorseBoundaryMap_single_projectiveMomentFunction_real`):

* from the maximum to the saddle, assuming the saddle reflection, the signs agree and we get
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

**The homology.** The saddle reflection suffices for all degrees. For `H₀` the minimum
reflection also suffices. Each fibre is free on a unit vector `e` and its antipode `t e`. The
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
  exchanged by either endpoint reflection lift to antipodal end points.
* `exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real`,
  `exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real`:
  the Morse boundary of `ℝℙ²` with coefficients in its double cover is `±(1 + t)` from the
  maximum and `±(1 - t)` from the saddle.
* `exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_one_projectiveMomentFunction_real`,
  `exists_eval_twistedMorseBoundaryMap_neg_dual_of_eq_two_projectiveMomentFunction_real`:
  twisted by the orientation system, the Morse boundary of `-f` with coefficients in the dual of
  the double cover is `±(1 - t)` from its maximum and `±(1 + t)` from its saddle.
* `twistedMorseBoundaryMap_eq_zero_iff_of_eq_two_projectiveMomentFunction_real`,
  `twistedMorseBoundaryMap_eq_zero_iff_of_eq_one_projectiveMomentFunction_real`: the kernels of
  these two components are the multiples of `[e] - [t e]` and of `[e] + [t e]`.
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

/-- **Reflected trajectories lift to antipodal endpoints.** Suppose a pseudo-gradient on
`ℙ(ℝⁿ⁺¹)` commutes with the reflection negating the coordinate of either endpoint of a trajectory
from `[e_a]` to `[e_b]`, `a ≠ b`. The reflection lifts to the sphere, fixing one endpoint fibre
and negating the other. Thus the original and reflected trajectories lifted from the same point
over `[e_a]` end at antipodal points over `[e_b]`. -/
theorem monodromy_trajectoryPathClass_smul {n : ℕ} {f : ℙ ℝ (Fin (n + 1) → ℝ) → ℝ}
    {X : (x : ℙ ℝ (Fin (n + 1) → ℝ)) → TangentSpace 𝓘(ℝ, Fin n → ℝ) x}
    (hX : IsAdaptedPseudoGradient f X) {a b c : Fin (n + 1)} (hab : a ≠ b) (hcab : c = a ∨ c = b)
    (hXc : ∀ x, mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      ((Pi.mulSingle c (-1) : Fin (n + 1) → ℤˣ) • ·) x (X x) =
        X ((Pi.mulSingle c (-1) : Fin (n + 1) → ℤˣ) • x))
    (y : hX.morseTrajectorySlice
      (Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp))
      (Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)))
    (hy : (Pi.mulSingle c (-1) : Fin (n + 1) → ℤˣ) • (y : ℙ ℝ (Fin (n + 1) → ℝ)) ∈
      hX.morseTrajectorySlice (Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp))
        (Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)))
    (e : sphereProjectivizationCover n ⁻¹'
      {Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)}) :
    (isCoveringMap_sphereProjectivizationCover n).monodromy
        (hX.trajectoryPathClass ⟨_, hy⟩) e =
      fiberNeg ((isCoveringMap_sphereProjectivizationCover n).monodromy
        (hX.trajectoryPathClass y) e) := by
  set hc := isCoveringMap_sphereProjectivizationCover n
  set ε : Fin (n + 1) → ℤˣ := Pi.mulSingle c (-1)
  set σ : ℙ ℝ (Fin (n + 1) → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ ℙ ℝ (Fin (n + 1) → ℝ) :=
    Diffeomorph.constSmul 𝓘(ℝ, Fin n → ℝ) ∞ ε
  set σc : C(ℙ ℝ (Fin (n + 1) → ℝ), ℙ ℝ (Fin (n + 1) → ℝ)) := ⟨σ, σ.continuous⟩
  have hσX (z : ℙ ℝ (Fin (n + 1) → ℝ)) :
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) σ z (X z) = X (σ z) := by
    rw [Diffeomorph.coe_constSmul]
    exact hXc z
  have hσc (d : Fin (n + 1)) :
      σc (Projectivization.mk ℝ (Pi.single d 1 : Fin (n + 1) → ℝ) (by simp)) =
        Projectivization.mk ℝ (Pi.single d 1 : Fin (n + 1) → ℝ) (by simp) := by
    rw [ContinuousMap.coe_mk, Diffeomorph.constSmul_apply, signs_smul_mk_single]
  -- `σ_c` lifts to the sphere reflection and conjugates the flow to itself.
  have hgf : sphereProjectivizationCover n ∘ sphereReflection c =
      σc ∘ sphereProjectivizationCover n := by
    funext v
    simp only [Function.comp_apply, σc, σ, ContinuousMap.coe_mk, Diffeomorph.constSmul_apply]
    exact sphereProjectivizationCover_sphereReflection c v
  have hφψ (t : ℝ) (z : ℙ ℝ (Fin (n + 1) → ℝ)) : σc (hX.flow t z) = hX.flow t (σc z) :=
    (flow_apply_diffeomorph hX hX hσX t z).symm
  -- Compare transport from an arbitrary lift `v` with transport from its reflection.
  have key (v : sphereProjectivizationCover n ⁻¹'
      {Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)})
      {x' y' z : ℙ ℝ (Fin (n + 1) → ℝ)}
      (hx : σc (Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) = x')
      (hy' : σc (Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)) = y')
      (hz : σc y = z) (hu : z ∈ hX.flow.unstableSet x') (hs : z ∈ hX.flow.stableSet y')
      (e' : sphereProjectivizationCover n ⁻¹' {x'}) (he : sphereReflection c v = e') :
      (hc.monodromy (.mk (Flow.connectingPath hu hs)) e' :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
        sphereReflection c (hc.monodromy (hX.trajectoryPathClass y) v) := by
    subst hx hy' hz
    rw [← Flow.connectingPath_map σc.continuous hφψ
        (hX.mem_morseTrajectorySlice.1 y.property).1 (hX.mem_morseTrajectorySlice.1 y.property).2.1,
      Path.Homotopic.Quotient.mk_map, trajectoryPathClass_def]
    exact hc.coe_monodromy_map hc hgf _ v e' he
  have hσy : σc y = ε • (y : ℙ ℝ (Fin (n + 1) → ℝ)) := by
    rw [ContinuousMap.coe_mk, Diffeomorph.constSmul_apply]
  refine Subtype.ext ?_
  rw [trajectoryPathClass_def (y := ⟨_, hy⟩), coe_fiberNeg]
  rcases hcab with h | h <;> subst c
  · -- Reflect the lift from the antipode of `e` to start at `e`.
    rw [key (fiberNeg e) (hσc a) (hσc b) hσy _ _ e
        (by rw [sphereReflection_eq_neg (fiberNeg e).property, coe_fiberNeg, neg_neg]),
      sphereReflection_eq_self_of_ne hab.symm
        (hc.monodromy (hX.trajectoryPathClass y) (fiberNeg e)).property,
      monodromy_fiberNeg, coe_fiberNeg]
  · rw [key e (hσc a) (hσc b) hσy _ _ e (sphereReflection_eq_self_of_ne hab e.property)]
    exact sphereReflection_eq_neg (hc.monodromy (hX.trajectoryPathClass y) e).property

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)

/-- **Each component of the Morse boundary of `ℝℙ²` with coefficients in its double cover.**
Suppose the pseudo-gradient commutes with the reflection `σ` at `p` or `q`.
Between critical points `p`, `q` of the moment function whose indices differ by one, the two
trajectories are then `y` and `σ y`. Transport along `y` in the permutation local system
of the double cover `S² → ℝℙ²` sends a point `e` of the fibre
over `p` to the end point `m(e)` of its lift, and along `σ y` to its antipode `t m(e)`. So the
component of the boundary sends the basis vector `[e]` to `ε(y) [m(e)] + ε(σ y) [t m(e)]`, a
combination of the two basis vectors of the fibre over `q`, where `ε` are the signs of the
trajectories, whose sum is the integral boundary coefficient. -/
theorem exists_twistedMorseBoundaryMap_single_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) (R : Type*) [Ring R]
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hXpq : ∀ a b : Fin 3,
      Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (Pi.single_ne_zero_iff.2 one_ne_zero) = p →
      Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (Pi.single_ne_zero_iff.2 one_ne_zero) = q →
      ∃ c : Fin 3, (c = a ∨ c = b) ∧ ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        ((Pi.mulSingle c (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
          X ((Pi.mulSingle c (-1) : Fin 3 → ℤˣ) • x))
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
  obtain ⟨c, hcab, hXc⟩ := hXpq a b rfl rfl
  obtain ⟨y, hslice, hne⟩ := exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real hX
    hXc hw (by rcases hcab with h | h <;> simp [h])
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq) hpq
  have hy : y ∈ hX.morseTrajectorySlice _ _ := hslice ▸ mem_insert _ _
  have hσy : (Pi.mulSingle c (-1) : Fin 3 → ℤˣ) • y ∈ hX.morseTrajectorySlice _ _ :=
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
    ((Pi.mulSingle c (-1) : Fin 3 → ℤˣ) • y), ?_, hsign hy, hsign hσy, fun e r ↦ ?_⟩
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def, hslice,
      finsum_mem_pair hne.symm]
  · refine (twistedMorseBoundaryMap_apply_eq_add_of_eq_pair hpq hslice hne.symm _).trans ?_
    rw [IsCoveringMap.permutationLocalSystem_transport_single,
      IsCoveringMap.permutationLocalSystem_transport_single,
      ← monodromy_trajectoryPathClass_smul hX hab hcab hXc ⟨y, hy⟩ hσy e]
    -- The two sides now differ only by the projections `↑⟨y, hy⟩ = y` and
    -- `↑⟨Projectivization.mk ℝ (Pi.single a 1) _, hp⟩ = Projectivization.mk ℝ (Pi.single a 1) _`
    -- (and the same at `b`) in the indices of the trajectory slices.
    rfl

variable (hX₁ : ∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 1 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) = X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x))
  (hX₀₁ : (∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 0 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
        X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x)) ∨
    (∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 1 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
        X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x)))

include hX₁ in
/-- **The differential from the maximum of `ℝℙ²` with coefficients in its double cover is
`±(1 + t)`.** If the field commutes with the saddle reflection, the two trajectories from the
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
      hf 𝔬 R (p := p) (q := q) (fun _ b _ hb ↦ ⟨b, Or.inr rfl, hX₁ b (by rwa [hb])⟩)
        (by omega)
  have h2 := signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX
    hX₁ hf 𝔬 hp hq
  have hss : s' = s := by omega
  exact ⟨y, s, hs, fun e r ↦ by rw [h, hss, smul_add]⟩

include hX₀₁ in
/-- **The differential from the saddle of `ℝℙ²` with coefficients in its double cover is
`±(1 - t)`.** Suppose the field commutes with the minimum or saddle reflection.
The two trajectories from the saddle `p` to the minimum `q` carry opposite signs, so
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
      hf 𝔬 R (p := p) (q := q) (by
        intro a b ha hb
        rcases hX₀₁ with h | h
        · exact ⟨b, Or.inr rfl, h b (by rwa [hb])⟩
        · exact ⟨a, Or.inl rfl, h a (by rwa [ha])⟩) (by omega)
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

include hX₀₁ in
/-- **The differential from the maximum of `-f` on `ℝℙ²`, twisted by the orientation system, is
`±(1 - t)`.** Let `p`, `q` be the saddle and minimum of the moment function `f`, so that `q`
is the maximum of `-f`. Suppose the field commutes with the reflection at `p` or `q`. Read the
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
    exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real hX hX₀₁ hf 𝔬 S
      (p := Set.equivOfEq criticalPoints_neg p) (q := Set.equivOfEq criticalPoints_neg q) hp hq
  refine ⟨y, (-1) ^ manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p * s, ?_,
    fun c e r ↦ ?_⟩
  · rw [hp]
    rcases hs with rfl | rfl <;> simp
  · rw [IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual 𝔬 hf o' _
      (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf))]
    exact (eval_zsmul_dualMap_of_eq_zsmul _ _ _ _ (h e r)).trans
      (congrArg _ (map_sub _ _ _))

include hX₁ in
/-- **The differential from the saddle of `-f` on `ℝℙ²`, twisted by the orientation system, is
`±(1 + t)`.** Let `p`, `q` be the maximum and the saddle of the moment function `f`, so that `p`
is the minimum of `-f`. Suppose the field commutes with the reflection at `q`. Read the fibres
of `L^∨ ⊗ o(Tℝℙ²)` as those of `L^∨` through the orientations of `p` and `q` given by `𝔬` and
`o'`. Then the component from `q` to `p` of the Morse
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
    exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real hX hX₁ hf 𝔬 S
      (p := Set.equivOfEq criticalPoints_neg p) (q := Set.equivOfEq criticalPoints_neg q) hp hq
  refine ⟨y, (-1) ^ manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p * s, ?_,
    fun c e r ↦ ?_⟩
  · rw [hp]
    rcases hs with rfl | rfl <;> simp
  · rw [IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual 𝔬 hf o' _
      (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf))]
    exact (eval_zsmul_dualMap_of_eq_zsmul _ _ _ _ (h e r)).trans
      (congrArg _ (map_add _ _ _))

include hX₀₁ in
/-- **The forms killed by the twisted differential from the maximum of `-f`.** With `p`, `q` the
saddle and the minimum of the moment function `f`, suppose the field commutes with the reflection
at `p` or `q`. The component from `q` to `p` of the Morse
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
      hX hX₀₁ hf 𝔬 o' S hp hq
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

include hX₀₁ in
/-- **The class `(1 + t)e₂` of the twisted complex.** With `p`, `q` the saddle and the minimum of
the moment function `f`, suppose the field commutes with the reflection at `p` or `q`.
The twisted differential of `-f` from `q` to `p`, with coefficients in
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
    hX hX₀₁ hf 𝔬 o' S hp hq _).2 fun x r ↦ ?_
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

/-- A linear map between the chains on two fibres of the double cover that sends each `[e]` to
`s ([m(e)] + ε [t m(e)])`, for a map `m` of the fibres commuting with the antipode `t` and an `ε`
with `ε² = 1`, sends a chain `v` to `s (c [m(e)] + ε c [t m(e)])`, where `c = v(e) + ε v(t e)`,
for any point `e` of the fibre. -/
private theorem apply_eq_smul_single_add_single_fiberNeg {R : Type*} [Ring R]
    {x y : ℙ ℝ (Fin 3 → ℝ)}
    (A : (sphereProjectivizationCover 2 ⁻¹' {x} →₀ R) →ₗ[R]
      (sphereProjectivizationCover 2 ⁻¹' {y} →₀ R))
    {μ : sphereProjectivizationCover 2 ⁻¹' {x} → sphereProjectivizationCover 2 ⁻¹' {y}}
    (hμ : ∀ e, μ (fiberNeg e) = fiberNeg (μ e)) {s : ℤ} {ε : R} (hε : ε * ε = 1)
    (hA : ∀ e r, A (Finsupp.single e r) =
      s • (Finsupp.single (μ e) r + Finsupp.single (fiberNeg (μ e)) (ε * r)))
    (e : sphereProjectivizationCover 2 ⁻¹' {x}) (v : sphereProjectivizationCover 2 ⁻¹' {x} →₀ R) :
    A v = s • (Finsupp.single (μ e) (v e + ε * v (fiberNeg e)) +
      Finsupp.single (fiberNeg (μ e)) (ε * (v e + ε * v (fiberNeg e)))) := by
  nth_rw 1 [eq_single_add_single_fiberNeg e v]
  rw [map_add, hA, hA, hμ, fiberNeg_fiberNeg, ← smul_add, mul_add, ← mul_assoc, hε, one_mul,
    Finsupp.single_add, Finsupp.single_add]
  abel_nf

variable (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) (R : Type*) [Ring R]

include hX₁ hf in
/-- Assume the field commutes with the saddle reflection.
From the maximum to the saddle, the component of the Morse boundary with coefficients in the
double cover sends a chain `v` on the fibre over the maximum to `±c ([m(e)] + [t m(e)])`, for any
point `e` of that fibre, where `c = v(e) + v(t e)` and `m` is a map of the fibres. -/
private theorem exists_twistedMorseBoundaryMap_eq_add_of_eq_two
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) :
    ∃ (μ : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →
        sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))}) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ ∀ (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))})
        (v : ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).obj
          (FundamentalGroupoid.mk (p : ℙ ℝ (Fin 3 → ℝ)))),
        (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _
            (hX.twistedMorseBoundaryMap 𝔬
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q v) =
          letI c := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _
            v
          s • (Finsupp.single (μ e) (c e + c (fiberNeg e)) +
            Finsupp.single (fiberNeg (μ e)) (c e + c (fiberNeg e))) := by
  obtain ⟨y, s, hs, h⟩ :=
    exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real hX hX₁ hf 𝔬 R
      hp hq
  set T := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R
  refine ⟨(isCoveringMap_sphereProjectivizationCover 2).monodromy (hX.trajectoryPathClass y), s, hs,
    fun e v ↦ ?_⟩
  have := apply_eq_smul_single_add_single_fiberNeg (s := s) ((T _).toLinearMap ∘ₗ
      hX.twistedMorseBoundaryMap 𝔬
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q ∘ₗ
      (T _).symm.toLinearMap) (monodromy_fiberNeg (hX.trajectoryPathClass y))
    (mul_one 1) (fun e r ↦ ?_) e (T _ v)
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      one_mul] using this
  -- The fibres of the local system are the modules of finitely supported functions, so the
  -- formula for a basis vector is read through the identity `T`.
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, IsCoveringMap.permutationLocalSystemObjEquiv_symm_apply,
      IsCoveringMap.permutationLocalSystemObjEquiv_apply, one_mul]
    exact h e r

include hX₀₁ hf in
/-- Assume the field commutes with the minimum or saddle reflection.
From the saddle to the minimum, the component of the Morse boundary with coefficients in the
double cover sends a chain `v` on the fibre over the saddle to `±c ([m(e)] - [t m(e)])`, for any
point `e` of that fibre, where `c = v(e) - v(t e)` and `m` is a map of the fibres. -/
private theorem exists_twistedMorseBoundaryMap_eq_sub_of_eq_one
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0) :
    ∃ (μ : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))} →
        sphereProjectivizationCover 2 ⁻¹' {(q : ℙ ℝ (Fin 3 → ℝ))}) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ ∀ (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))})
        (v : ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).obj
          (FundamentalGroupoid.mk (p : ℙ ℝ (Fin 3 → ℝ)))),
        (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _
            (hX.twistedMorseBoundaryMap 𝔬
              ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q v) =
          letI c := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _
            v
          s • (Finsupp.single (μ e) (c e - c (fiberNeg e)) -
            Finsupp.single (fiberNeg (μ e)) (c e - c (fiberNeg e))) := by
  obtain ⟨y, s, hs, h⟩ :=
    exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real hX hX₀₁ hf 𝔬 R
      hp hq
  set T := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R
  refine ⟨(isCoveringMap_sphereProjectivizationCover 2).monodromy (hX.trajectoryPathClass y), s, hs,
    fun e v ↦ ?_⟩
  have := apply_eq_smul_single_add_single_fiberNeg (s := s) ((T _).toLinearMap ∘ₗ
      hX.twistedMorseBoundaryMap 𝔬
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q ∘ₗ
      (T _).symm.toLinearMap) (monodromy_fiberNeg (hX.trajectoryPathClass y))
    (by rw [neg_one_mul, neg_neg])
    (fun e r ↦ ?_) e (T _ v)
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      neg_one_mul, ← sub_eq_add_neg, Finsupp.single_neg] using this
  -- As above, the formula for a basis vector is read through the identity `T`.
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, IsCoveringMap.permutationLocalSystemObjEquiv_symm_apply,
      IsCoveringMap.permutationLocalSystemObjEquiv_apply, neg_one_mul, Finsupp.single_neg,
      ← sub_eq_add_neg]
    exact h e r

include hX₁ hf in
/-- **The kernel of the differential from the maximum of `ℝℙ²` with coefficients in its double
cover.** If the field commutes with the saddle reflection, a chain on the fibre over the maximum is
killed by the component of the Morse boundary into the saddle exactly when its coefficients at a
point `e` of the fibre and at the antipode `t e` are opposite: it is a multiple of `[e] - [t e]`. -/
theorem twistedMorseBoundaryMap_eq_zero_iff_of_eq_two_projectiveMomentFunction_real
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1)
    (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))})
    (v : ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).obj
      (FundamentalGroupoid.mk (p : ℙ ℝ (Fin 3 → ℝ)))) :
    hX.twistedMorseBoundaryMap 𝔬
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q v = 0 ↔
      (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _ v
          (fiberNeg e) =
        -(isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _ v e := by
  obtain ⟨μ, s, hs, h⟩ := exists_twistedMorseBoundaryMap_eq_add_of_eq_two hX hX₁ hf 𝔬 R hp hq
  rw [← ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R
      _).map_eq_zero_iff, h e, (Int.isUnit_iff.2 hs).smul_eq_zero,
    single_add_single_fiberNeg_eq_zero_iff, and_self, add_comm, add_eq_zero_iff_eq_neg]

include hX₀₁ hf in
/-- **The kernel of the differential from the saddle of `ℝℙ²` with coefficients in its double
cover.** If the field commutes with the minimum or saddle reflection, a chain on the fibre over the
saddle is killed by the component of the Morse boundary into the minimum exactly when its
coefficients at a point `e` of the fibre and at the antipode `t e` agree: it is a multiple of
`[e] + [t e]`. -/
theorem twistedMorseBoundaryMap_eq_zero_iff_of_eq_one_projectiveMomentFunction_real
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0)
    (e : sphereProjectivizationCover 2 ⁻¹' {(p : ℙ ℝ (Fin 3 → ℝ))})
    (v : ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).obj
      (FundamentalGroupoid.mk (p : ℙ ℝ (Fin 3 → ℝ)))) :
    hX.twistedMorseBoundaryMap 𝔬
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R) p q v = 0 ↔
      (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _ v
          (fiberNeg e) =
        (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R _ v e := by
  obtain ⟨μ, s, hs, h⟩ := exists_twistedMorseBoundaryMap_eq_sub_of_eq_one hX hX₀₁ hf 𝔬 R hp hq
  rw [← ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R
      _).map_eq_zero_iff, h e, (Int.isUnit_iff.2 hs).smul_eq_zero, sub_eq_add_neg,
    ← Finsupp.single_neg, single_add_single_fiberNeg_eq_zero_iff, neg_eq_zero, and_self,
    sub_eq_zero, eq_comm]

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

/-- A point of the fibre of the double cover over a line. -/
private theorem nonempty_fiber (x : ℙ ℝ (Fin 3 → ℝ)) :
    Nonempty (sphereProjectivizationCover 2 ⁻¹' {x}) :=
  let ⟨v, hv⟩ := (isQuotientCoveringMap_sphereProjectivizationCover 2).surjective x
  ⟨⟨v, hv⟩⟩

include hX₁ in
/-- **The Morse homology of `ℝℙ²` with coefficients in its double cover is `R` in degree `2`.**
Suppose the adapted pseudo-gradient commutes with the saddle reflection.
The Morse complex with coefficients in the permutation local system of the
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
  set T := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R
  obtain ⟨p, hp', hpu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -2) le_rfl (by norm_num)
  obtain ⟨q, hq', hqu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -1) (by norm_num)
    (by norm_num)
  obtain ⟨μ, s, hs, hA⟩ :=
    exists_twistedMorseBoundaryMap_eq_add_of_eq_two hX hX₁ hf 𝔬 R (p := p) (q := q) (by omega)
      (by omega)
  obtain ⟨e⟩ := nonempty_fiber (p : ℙ ℝ (Fin 3 → ℝ))
  -- No critical point has index `3`, so the incoming differential vanishes.
  have hd : (h.twistedMorseComplex hf 𝔬 L).d (-3) (-2) = 0 :=
    (h.isZero_twistedMorseComplex_X_of_lt_neg_finrank hf (by simp)).eq_of_src _ _
  refine ⟨(h.twistedMorseComplex hf 𝔬 L).homologyEquivOfIncomingDEqZero (by simp) (by simp)
      (h.twistedMorseComplexXEquivFiber hf 𝔬 L hp' hpu) hd
      (h.map_ker_d_twistedMorseComplexXEquivFiber (by norm_num) hp' hpu hq' hqu) ≪≫ₗ
    LinearEquiv.ofBijective (FunLike.evalLinearMap R (_ →₀ R) e ∘ₗ (T _).toLinearMap ∘ₗ
        (LinearMap.ker _).subtype)
      ⟨?_, fun r ↦ ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun ⟨v, hv⟩ hv₀ ↦
      Subtype.ext ((T _).map_eq_zero_iff.1 ?_)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
      FunLike.evalLinearMap_apply] at hv₀
    have hv' := (hA e v).symm.trans ((T _).map_eq_zero_iff.2 (LinearMap.mem_ker.1 hv))
    rw [(Int.isUnit_iff.2 hs).smul_eq_zero, hv₀, zero_add,
      single_add_single_fiberNeg_eq_zero_iff] at hv'
    rw [eq_single_add_single_fiberNeg e (T _ v), hv₀, hv'.1, Finsupp.single_zero,
      Finsupp.single_zero, add_zero]
  · refine ⟨⟨(T _).symm (Finsupp.single e r + Finsupp.single (fiberNeg e) (-r)),
      LinearMap.mem_ker.2 ((T _).map_eq_zero_iff.1 ?_)⟩, ?_⟩
    · rw [hA e, LinearEquiv.apply_symm_apply]
      simp [fiberNeg_ne e, ne_fiberNeg e]
    · simp [ne_fiberNeg e]

include hX₁ in
/-- **The Morse homology of `ℝℙ²` with coefficients in its double cover vanishes in degree `1`.**
Suppose the adapted pseudo-gradient commutes with the saddle reflection.
The Morse complex with coefficients in the permutation local system of the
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
  set T := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R
  obtain ⟨p, hp', hpu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -2) le_rfl (by norm_num)
  obtain ⟨q, hq', hqu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -1) (by norm_num)
    (by norm_num)
  obtain ⟨r, hr', hru⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := 0) (by norm_num) le_rfl
  obtain ⟨μ, s, hs, hA⟩ :=
    exists_twistedMorseBoundaryMap_eq_add_of_eq_two hX hX₁ hf 𝔬 R (p := p) (q := q) (by omega)
      (by omega)
  obtain ⟨ν, s', hs', hB⟩ :=
    exists_twistedMorseBoundaryMap_eq_sub_of_eq_one hX (Or.inr hX₁) hf 𝔬 R (p := q) (q := r)
      (by omega)
      (by omega)
  obtain ⟨e⟩ := nonempty_fiber (p : ℙ ℝ (Fin 3 → ℝ))
  refine ((h.twistedMorseComplex hf 𝔬 L).exactAt_iff_isZero_homology (-1)).1
    (((h.twistedMorseComplex hf 𝔬 L).exactAt_iff_range_eq_ker (i := -2) (k := 0) (by simp)
      (by simp)).2 (Submodule.map_injective_of_injective
        (h.twistedMorseComplexXEquivFiber hf 𝔬 L hq' hqu).injective ?_))
  rw [h.map_range_d_twistedMorseComplexXEquivFiber (by norm_num) hp' hpu hq' hqu,
    h.map_ker_d_twistedMorseComplexXEquivFiber (by norm_num) hq' hqu hr' hru]
  refine Submodule.ext fun v ↦ ⟨fun ⟨x, hx⟩ ↦ LinearMap.mem_ker.2 ?_, fun hv ↦ ?_⟩
  · refine (T _).map_eq_zero_iff.1 ?_
    rw [hB (μ e), ← hx, hA e x]
    simp [fiberNeg_ne (μ e), ne_fiberNeg (μ e)]
  · have h₀ := (hB (μ e) v).symm.trans ((T _).map_eq_zero_iff.2 (LinearMap.mem_ker.1 hv))
    rw [(Int.isUnit_iff.2 hs').smul_eq_zero, sub_eq_add_neg, ← Finsupp.single_neg,
      single_add_single_fiberNeg_eq_zero_iff] at h₀
    have hvu : T _ v (fiberNeg (μ e)) = T _ v (μ e) := (sub_eq_zero.1 h₀.1).symm
    refine ⟨(T _).symm (Finsupp.single e ((s : R) * T _ v (μ e))), (T _).injective ?_⟩
    rw [hA e, LinearEquiv.apply_symm_apply]
    refine Eq.trans ?_ (eq_single_add_single_fiberNeg (μ e) (T _ v)).symm
    rcases hs with rfl | rfl <;> simp [ne_fiberNeg e, hvu]

include hX₀₁ in
/-- **The Morse homology of `ℝℙ²` with coefficients in its double cover is `R` in degree `0`.**
Suppose the adapted pseudo-gradient commutes with the minimum or saddle reflection.
The Morse complex with coefficients in the permutation local system of the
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
  set T := (isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystemObjEquiv R
  obtain ⟨p, hp', hpu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := -1) (by norm_num)
    (by norm_num)
  obtain ⟨q, hq', hqu⟩ := exists_morseIndex_eq_neg_and_forall_eq hw (n := 0) (by norm_num) le_rfl
  obtain ⟨μ, s, hs, hB⟩ :=
    exists_twistedMorseBoundaryMap_eq_sub_of_eq_one hX hX₀₁ hf 𝔬 R (p := p) (q := q) (by omega)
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
      ((h.twistedMorseComplexXEquivFiber hf 𝔬 L hq' hqu).trans (T _) : _ →ₗ[R] _) =
        LinearMap.ker ε := by
    rw [LinearEquiv.coe_trans, Submodule.map_comp,
      h.map_range_d_twistedMorseComplexXEquivFiber (by norm_num) hp' hpu hq' hqu]
    ext v
    refine ⟨fun ⟨_, ⟨x, hx⟩, hxv⟩ ↦ LinearMap.mem_ker.2 ?_, fun hv ↦ ?_⟩
    · rw [← hxv, ← hx, LinearEquiv.coe_toLinearMap, hB e x]
      simp only [ε, map_zsmul, map_sub, Finsupp.linearCombination_single, smul_eq_mul, mul_one,
        sub_self, smul_zero]
    · have hv' : v (fiberNeg (μ e)) = -v (μ e) := by
        have h₀ : ε v = 0 := LinearMap.mem_ker.1 hv
        rw [eq_single_add_single_fiberNeg (μ e) v] at h₀
        simp only [ε, map_add, Finsupp.linearCombination_single, smul_eq_mul, mul_one] at h₀
        exact eq_neg_of_add_eq_zero_right h₀
      refine ⟨_, ⟨(T _).symm (Finsupp.single e ((s : R) * v (μ e))), rfl⟩, ?_⟩
      rw [LinearEquiv.coe_toLinearMap, hB e, LinearEquiv.apply_symm_apply]
      refine Eq.trans ?_ (eq_single_add_single_fiberNeg (μ e) v).symm
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (fiberNeg_ne e), sub_zero, hv',
        Finsupp.single_neg, ← sub_eq_add_neg]
      rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]
  exact ⟨((h.twistedMorseComplex hf 𝔬 L).homologyEquivQuotOfOutgoingDEqZero (by simp) (by simp)
    _ hd hrange).trans (ε.quotKerEquivOfSurjective hε)⟩

end Homology

end IsAdaptedPseudoGradient

end TauCeti

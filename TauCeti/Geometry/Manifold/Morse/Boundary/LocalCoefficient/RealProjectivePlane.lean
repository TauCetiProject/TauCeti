/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Covering
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.SphereCover
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane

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
(`monodromy_trajectoryPathClass_smul_projectiveMomentFunction_real`). With the signs of the two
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

## Main results

All in the namespace `TauCeti.IsAdaptedPseudoGradient`.

* `monodromy_trajectoryPathClass_smul_projectiveMomentFunction_real`: the two trajectories
  between consecutive critical points of `ℝℙ²` lift to antipodal end points.
* `exists_twistedMorseBoundaryMap_single_of_eq_two_projectiveMomentFunction_real`,
  `exists_twistedMorseBoundaryMap_single_of_eq_one_projectiveMomentFunction_real`:
  the Morse boundary of `ℝℙ²` with coefficients in its double cover is `±(1 + t)` from the
  maximum and `±(1 - t)` from the saddle.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open Function Set CategoryTheory Metric
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

open RealProjectiveSpace

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))

include hXε in
/-- **The reflected trajectory lifts to the negated lift.** Let `y` be a point of the middle-level
slice of the trajectories from `[e_a]` to `[e_b]`, `a ≠ b`, of a pseudo-gradient commuting with the
sign changes, and `σ_b` the reflection negating the `b`-th coordinate. The trajectory through
`σ_b y` is the image under `σ_b` of the trajectory through `y`, and `σ_b` lifts to the sphere,
fixing the fibre over `[e_a]` and negating the fibre over `[e_b]`. So lifting the two trajectories
from the same point of the fibre over `[e_a]` ends at antipodal points over `[e_b]`. -/
theorem monodromy_trajectoryPathClass_smul_projectiveMomentFunction_real {a b : Fin 3}
    (hab : a ≠ b)
    (y : hX.morseTrajectorySlice (Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp))
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)))
    (hy : (Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • (y : ℙ ℝ (Fin 3 → ℝ)) ∈
      hX.morseTrajectorySlice (Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp))
        (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)))
    (e : sphereProjectivizationCover 2 ⁻¹'
      {Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp)}) :
    (isCoveringMap_sphereProjectivizationCover 2).monodromy
        (hX.trajectoryPathClass ⟨_, hy⟩) e =
      fiberNeg ((isCoveringMap_sphereProjectivizationCover 2).monodromy
        (hX.trajectoryPathClass y) e) := by
  set hc := isCoveringMap_sphereProjectivizationCover 2
  set ε : Fin 3 → ℤˣ := Pi.mulSingle b (-1)
  set σ : ℙ ℝ (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ ℙ ℝ (Fin 3 → ℝ) :=
    Diffeomorph.constSmul 𝓘(ℝ, Fin 2 → ℝ) ∞ ε
  set σc : C(ℙ ℝ (Fin 3 → ℝ), ℙ ℝ (Fin 3 → ℝ)) := ⟨σ, σ.continuous⟩
  have hσX (z : ℙ ℝ (Fin 3 → ℝ)) :
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) σ z (X z) = X (σ z) := by
    rw [Diffeomorph.coe_constSmul]
    exact hXε _ z
  have hσa : σc (Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp)) =
      Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) := by
    rw [ContinuousMap.coe_mk, Diffeomorph.constSmul_apply, signs_smul_mk_single]
  have hσb : σc (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)) =
      Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp) := by
    rw [ContinuousMap.coe_mk, Diffeomorph.constSmul_apply, signs_smul_mk_single]
  -- `σ_b` lifts to the sphere reflection and conjugates the flow to itself.
  have hgf : sphereProjectivizationCover 2 ∘ sphereReflection b =
      σc ∘ sphereProjectivizationCover 2 := by
    funext v
    simp only [Function.comp_apply, σc, σ, ContinuousMap.coe_mk, Diffeomorph.constSmul_apply]
    exact sphereProjectivizationCover_sphereReflection b v
  have hφψ (t : ℝ) (z : ℙ ℝ (Fin 3 → ℝ)) : σc (hX.flow t z) = hX.flow t (σc z) :=
    (flow_apply_diffeomorph hX hX hσX t z).symm
  -- The trajectory through `σ_b y` traces the image of the path of the trajectory through `y`
  -- (`Flow.connectingPath_map`), so monodromy along it is the sphere reflection of monodromy
  -- along `y` (`IsCoveringMap.coe_monodromy_map`). The end points are generalized so that the
  -- identifications `σ_b [e_a] = [e_a]`, `σ_b [e_b] = [e_b]` and `σ_b y = ε • y` can be
  -- substituted.
  have key {x' y' z : ℙ ℝ (Fin 3 → ℝ)}
      (hx : σc (Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp)) = x')
      (hy' : σc (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)) = y') (hz : σc y = z)
      (hu : z ∈ hX.flow.unstableSet x') (hs : z ∈ hX.flow.stableSet y')
      (e' : sphereProjectivizationCover 2 ⁻¹' {x'}) (he : sphereReflection b e = e') :
      (hc.monodromy (.mk (Flow.connectingPath hu hs)) e' :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        sphereReflection b (hc.monodromy (hX.trajectoryPathClass y) e) := by
    subst hx hy' hz
    rw [← Flow.connectingPath_map σc.continuous hφψ
        (hX.mem_morseTrajectorySlice.1 y.property).1 (hX.mem_morseTrajectorySlice.1 y.property).2.1,
      Path.Homotopic.Quotient.mk_map, trajectoryPathClass_def]
    exact hc.coe_monodromy_map hc hgf _ e e' he
  refine Subtype.ext ?_
  rw [trajectoryPathClass_def (y := ⟨_, hy⟩),
    key hσa hσb (by rw [ContinuousMap.coe_mk, Diffeomorph.constSmul_apply]) _ _ e
      (sphereReflection_eq_self_of_ne hab e.property), coe_fiberNeg]
  exact sphereReflection_eq_neg (hc.monodromy (hX.trajectoryPathClass y) e).property

/-- The component of the Morse boundary between critical points whose middle-level slice of
trajectories is a pair `{y, z}` is the signed sum of the transports along the two trajectories. -/
private theorem twistedMorseBoundaryMap_apply_eq_add_of_eq_pair
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) {R : Type*} [Ring R]
    (L : LocalCoefficientSystem R (TopCat.of (ℙ ℝ (Fin 3 → ℝ))))
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hpq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q + 1)
    {y z : ℙ ℝ (Fin 3 → ℝ)} (hslice : hX.morseTrajectorySlice p q = {y, z}) (hne : y ≠ z)
    (v : L.obj (FundamentalGroupoid.mk (p : ℙ ℝ (Fin 3 → ℝ)))) :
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
    · have hu : (u : ℙ ℝ (Fin 3 → ℝ)) ∈ ({y, z} : Set (ℙ ℝ (Fin 3 → ℝ))) := hslice ▸ u.property
      rcases hu with hu | hu
      · exact ⟨0, Subtype.ext hu.symm⟩
      · exact ⟨1, Subtype.ext (mem_singleton_iff.1 hu).symm⟩)
  have hφ0 : φ 0 = ⟨y, hslice ▸ mem_insert _ _⟩ := rfl
  have hφ1 : φ 1 = ⟨z, hslice ▸ mem_insert_of_mem _ (mem_singleton _)⟩ := rfl
  rw [twistedMorseBoundaryMap_apply_eq_sum_of_equiv hpq φ, Fin.sum_univ_two, hφ0, hφ1]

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
  refine ⟨⟨y, hy⟩, hX.trajectorySign (𝔬.chart _) (𝔬.chart _) (𝔬.orientation _) (𝔬.orientation _)
    hpq y, hX.trajectorySign (𝔬.chart _) (𝔬.chart _) (𝔬.orientation _) (𝔬.orientation _) hpq
    ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • y), ?_, trajectorySign_eq_one_or_eq_neg_one
    (𝔬.coord_mfderiv_chart _) (𝔬.coord_mfderiv_chart _)
    (hX.isMorseSmale_projectiveMomentFunction_real hw) hf
    ⟨(hX.mem_morseTrajectorySlice.1 hy).1, (hX.mem_morseTrajectorySlice.1 hy).2.1⟩,
    trajectorySign_eq_one_or_eq_neg_one
    (𝔬.coord_mfderiv_chart _) (𝔬.coord_mfderiv_chart _)
    (hX.isMorseSmale_projectiveMomentFunction_real hw) hf
    ⟨(hX.mem_morseTrajectorySlice.1 hσy).1, (hX.mem_morseTrajectorySlice.1 hσy).2.1⟩,
    fun e r ↦ ?_⟩
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def, hslice,
      finsum_mem_pair hne.symm]
  · have ht {p' q' : ℙ ℝ (Fin 3 → ℝ)} (z : hX.morseTrajectorySlice p' q')
        (e' : sphereProjectivizationCover 2 ⁻¹' {p'}) :
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).transport
            (hX.trajectoryPathClass z) (Finsupp.single e' r) =
          Finsupp.single ((isCoveringMap_sphereProjectivizationCover 2).monodromy
            (hX.trajectoryPathClass z) e') r :=
      (LocalCoefficientSystem.transport_apply _ _ _).trans
        (IsCoveringMap.permutationLocalSystem_map_single _ _ _ _ _)
    refine (twistedMorseBoundaryMap_apply_eq_add_of_eq_pair hX 𝔬 _ hpq hslice hne.symm _).trans ?_
    rw [ht, ht,
      ← monodromy_trajectoryPathClass_smul_projectiveMomentFunction_real hX hXε hab ⟨y, hy⟩ hσy e]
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

end IsAdaptedPseudoGradient

end TauCeti

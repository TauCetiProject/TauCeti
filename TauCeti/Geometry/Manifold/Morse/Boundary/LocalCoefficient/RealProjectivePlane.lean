/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Covering
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# The Morse boundary of `ℝℙ²` with coefficients in its double cover

The unit sphere double covers the projectivization, `Sⁿ → ℙ(ℝⁿ⁺¹)`, `v ↦ [v]`
(`TauCeti.RealProjectiveSpace.sphereProjectivizationCover`). Its permutation local system
(`IsCoveringMap.permutationLocalSystem`) has as fibre over a line `x` the free module on the two
unit vectors spanning it, and transport along a path sends a unit vector to the end point of its
lift. Lifting commutes with the antipode
(`TauCeti.RealProjectiveSpace.monodromy_fiberNeg`), so the antipode `t` of the fibres commutes with
transport. Negating a coordinate of the unit vectors
(`TauCeti.RealProjectiveSpace.sphereReflection`) lifts the reflection `σ_b` of the
projectivization negating the `b`-th homogeneous coordinate; it fixes the unit vectors on the other
coordinate lines and negates those on the `b`-th one.

This file computes the Morse boundary of the moment function `f` on `ℝℙ² = ℙ ℝ (Fin 3 → ℝ)`,
with minimum, saddle and maximum at coordinate points, with coefficients in this local system, for
a pseudo-gradient commuting with the sign changes of the homogeneous coordinates. Between critical
points `p` and `q = [e_b]` of consecutive index the two trajectories are `y` and `σ_b y`
(`exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real`; this and the results below
are in the namespace `TauCeti.IsAdaptedPseudoGradient`).
The trajectory through `σ_b y` is the image of the one through `y`, and `σ_b` lifts to a map fixing
the fibre over `p` and negating the fibre over `q`. So the two lifts from a point `e` over `p`
end at antipodal points `m(e)` and `-m(e) = t m(e)` over `q`
(`monodromy_trajectoryPathClass_smul`). With the signs of the two
trajectories, read off the integral Morse boundary
(`exists_twistedMorseBoundaryMap_permutationLocalSystem_single`):

* from the maximum to the saddle the signs agree, and the component of the boundary is
  `e ↦ ±(m(e) + t m(e))`, that is `±(1 + t)` after transport
  (`exists_twistedMorseBoundaryMap_permutationLocalSystem_single_of_eq_two`);
* from the saddle to the minimum the signs are opposite, and it is `e ↦ ±(m(e) - t m(e))`, that is
  `±(1 - t)`
  (`exists_twistedMorseBoundaryMap_permutationLocalSystem_single_of_eq_one`).

This is the cellular differential `∂e₂ = (1 + t)e₁` of the check of Barraud, Damian, Humilière and
Oancea's §2.4 on the double cover `S² → ℝℙ²`, with the fibre `C₀(F) = ℤ[ℤ/2]` of two points swapped
by `t`. The chains of the maximum killed by the boundary are the multiples of `e - t e`, the class
`(1 - t)e₂` of `[S²]`, whose image in the homology `ℤ²` of the fibre is `±(1, -1)`. With the
integral boundary, where `t` acts trivially, the two components are `±2` and `0`
(`signedMorseBoundary_single_eq_two_or_eq_neg_two_projectiveMomentFunction_real`,
`signedMorseBoundary_single_eq_zero_projectiveMomentFunction_real`).

## Main definitions

* `TauCeti.RealProjectiveSpace.sphereProjectivizationCover`: the double cover `Sⁿ → ℙ(ℝⁿ⁺¹)`.
* `TauCeti.RealProjectiveSpace.fiberNeg`: the antipode of its fibres.
* `TauCeti.RealProjectiveSpace.sphereReflection`: negating a coordinate of a unit vector.

## Main results

The last three are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

* `TauCeti.RealProjectiveSpace.isCoveringMap_sphereProjectivizationCover`: it is a covering map.
* `TauCeti.RealProjectiveSpace.monodromy_fiberNeg`: its monodromy commutes with the antipode.
* `monodromy_trajectoryPathClass_smul`: the two trajectories
  between consecutive critical points of `ℝℙ²` lift to antipodal end points.
* `exists_twistedMorseBoundaryMap_permutationLocalSystem_single_of_eq_two`,
  `exists_twistedMorseBoundaryMap_permutationLocalSystem_single_of_eq_one`:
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

namespace RealProjectiveSpace

variable (n : ℕ)

/-- The double cover `Sⁿ → ℙ(ℝⁿ⁺¹)` of the projectivization by the unit sphere, sending a unit
vector to its line: the antipodal quotient `TauCeti.RealProjectiveSpace.mk` followed by
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
@[expose] noncomputable def sphereProjectivizationCover :
    TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ⟶
      TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)) :=
  TopCat.ofHom ((homeomorphProjectivization n).toContinuousMap.comp ⟨mk n, continuous_mk n⟩)

/-- The double cover sends a unit vector to the line of its coordinates. -/
@[simp]
theorem sphereProjectivizationCover_apply (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n v =
      Projectivization.mk ℝ (WithLp.ofLp v.val) (by
        simpa using (ne_zero_of_mem_unit_sphere v : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0)) :=
  homeomorphProjectivization_mk n v

/-- The sphere is a covering space of the projectivization. -/
theorem isCoveringMap_sphereProjectivizationCover :
    IsCoveringMap (sphereProjectivizationCover n) :=
  ((isQuotientCoveringMap_mk n).homeomorph_comp (homeomorphProjectivization n)).isCoveringMap

/-- Antipodal unit vectors span the same line. -/
@[simp]
theorem sphereProjectivizationCover_neg (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n (-v) = sphereProjectivizationCover n v := by
  simp [sphereProjectivizationCover]

variable {n}

/-- The antipode `v ↦ -v` on the fibre of the double cover over a line. -/
noncomputable def fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    sphereProjectivizationCover n ⁻¹' {x} :=
  ⟨-e, (sphereProjectivizationCover_neg n e).trans e.property⟩

@[simp]
theorem coe_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    (fiberNeg e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = -e :=
  (rfl)

@[simp]
theorem fiberNeg_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    fiberNeg (fiberNeg e) = e :=
  Subtype.ext (neg_neg _)

/-- **Monodromy of the double cover commutes with the antipode**: the lift of a path from `-v` is
the negative of its lift from `v`. -/
theorem monodromy_fiberNeg {x y : ℙ ℝ (Fin (n + 1) → ℝ)} (γ : Path.Homotopic.Quotient x y)
    (e : sphereProjectivizationCover n ⁻¹' {x}) :
    (isCoveringMap_sphereProjectivizationCover n).monodromy γ (fiberNeg e) =
      fiberNeg ((isCoveringMap_sphereProjectivizationCover n).monodromy γ e) := by
  set hc := isCoveringMap_sphereProjectivizationCover n
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  refine Subtype.ext ?_
  set Γ := hc.liftPath γ.toContinuousMap e (γ.source.trans e.property.symm)
  rw [hc.monodromy_eq_apply_one (Γ := (⟨fun v ↦ -v, by fun_prop⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, _)).comp Γ) ?_
      (by simp [Γ, hc.liftPath_zero]),
    coe_fiberNeg, hc.coe_monodromy_mk]
  · rfl
  · funext t
    change sphereProjectivizationCover n (-(Γ t)) = γ t
    rw [sphereProjectivizationCover_neg]
    exact congrFun (hc.liftPath_lifts γ.toContinuousMap e (γ.source.trans e.property.symm)) t

/-- Changing the signs of the coordinates of a unit vector gives a unit vector. -/
theorem toLp_signs_smul_mem_sphere (ε : Fin (n + 1) → ℤˣ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    WithLp.toLp 2 (ε • WithLp.ofLp v.val) ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have hu (u : ℤˣ) (r : ℝ) : ‖u • r‖ = ‖r‖ := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hv := norm_eq_of_mem_sphere v
  rw [EuclideanSpace.norm_eq] at hv
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simpa [hu] using hv

/-- Negating the `b`-th coordinate of a unit vector, the lift to the sphere of the reflection
`[v] ↦ σ_b [v]` of the projectivization. -/
@[expose] noncomputable def sphereReflection (b : Fin (n + 1)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    where
  toFun v := ⟨WithLp.toLp 2 ((Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • WithLp.ofLp v.val),
    toLp_signs_smul_mem_sphere _ v⟩
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    ((continuous_const_smul _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))) _

@[simp]
theorem ofLp_sphereReflection (b : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    WithLp.ofLp (sphereReflection b v).val =
      (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • WithLp.ofLp v.val :=
  (rfl)

/-- The sphere reflection covers the reflection of the projectivization. -/
theorem sphereProjectivizationCover_sphereReflection (b : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n (sphereReflection b v) =
      (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • sphereProjectivizationCover n v := by
  rw [sphereProjectivizationCover_apply, sphereProjectivizationCover_apply,
    Projectivization.smul_mk]
  simp only [ofLp_sphereReflection]

/-- A unit vector spanning a coordinate line is a multiple of the coordinate vector. -/
private theorem exists_ofLp_eq_smul_single {a : Fin (n + 1)}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) :
    ∃ t : ℝ, WithLp.ofLp v.val = t • (Pi.single a 1 : Fin (n + 1) → ℝ) := by
  rw [sphereProjectivizationCover_apply, Projectivization.mk_eq_mk_iff] at hv
  obtain ⟨t, ht⟩ := hv
  exact ⟨t, ht.symm⟩

/-- The reflection negating the `b`-th coordinate fixes the unit vectors spanning another
coordinate line. -/
theorem sphereReflection_of_ne {a b : Fin (n + 1)} (hab : a ≠ b)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) :
    sphereReflection b v = v := by
  obtain ⟨t, ht⟩ := exists_ofLp_eq_smul_single hv
  refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
  rw [ofLp_sphereReflection, ht]
  funext i
  rcases eq_or_ne i a with rfl | hia
  · simp [hab]
  · simp [hia]

/-- The reflection negating the `b`-th coordinate negates the unit vectors spanning that
coordinate line. -/
theorem sphereReflection_of_eq {b : Fin (n + 1)} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)) :
    sphereReflection b v = -v := by
  obtain ⟨t, ht⟩ := exists_ofLp_eq_smul_single hv
  refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
  rw [ofLp_sphereReflection, show ((-v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) = -(v : EuclideanSpace ℝ (Fin (n + 1))) from rfl,
    WithLp.ofLp_neg, ht]
  funext i
  rcases eq_or_ne i b with rfl | hib
  · simp [Units.smul_def]
  · simp [hib]

end RealProjectiveSpace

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
theorem monodromy_trajectoryPathClass_smul {a b : Fin 3} (hab : a ≠ b)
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
  have hσX (z : ℙ ℝ (Fin 3 → ℝ)) :
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) σ z (X z) = X (σ z) := by
    rw [Diffeomorph.coe_constSmul]
    exact hXε _ z
  have hσa : ε • Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) =
      Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) := signs_smul_mk_single _ _
  have hσb : ε • Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp) =
      Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp) := signs_smul_mk_single _ _
  obtain ⟨hyu, hys, -⟩ := hX.mem_morseTrajectorySlice.1 y.property
  obtain ⟨hyu', hys', -⟩ := hX.mem_morseTrajectorySlice.1 hy
  -- The trajectory through `σ_b y` is the image of the trajectory through `y`.
  have hpath (t : unitInterval) : Flow.connectingPath hyu' hys' t =
      ε • Flow.connectingPath hyu hys t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hσa]
    rcases eq_or_ne t 1 with rfl | ht1
    · simp [hσb]
    have ht : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.2 ht0, unitInterval.lt_one_iff_ne_one.2 ht1⟩
    rw [Flow.connectingPath_apply_of_mem_Ioo _ _ ht, Flow.connectingPath_apply_of_mem_Ioo _ _ ht]
    have h := flow_apply_diffeomorph hX hX hσX (Real.log (t / (1 - t))) y
    simpa only [σ, Diffeomorph.constSmul_apply] using h
  set γ := Flow.connectingPath hyu hys
  set Γ := hc.liftPath γ.toContinuousMap e (γ.source.trans e.property.symm)
  have hΓ := hc.liftPath_lifts γ.toContinuousMap e (γ.source.trans e.property.symm)
  have hΓ0 : Γ 0 = e := hc.liftPath_zero ..
  have hΓ1 : sphereProjectivizationCover 2 (Γ 1) =
      Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp) := by
    rw [← Function.comp_apply (f := sphereProjectivizationCover 2), hΓ]
    exact γ.target
  refine Subtype.ext ?_
  rw [trajectoryPathClass_def, hc.monodromy_eq_apply_one (Γ := (sphereReflection b).comp Γ) ?_ ?_,
    coe_fiberNeg, trajectoryPathClass_def, hc.coe_monodromy_mk, ContinuousMap.comp_apply,
    sphereReflection_of_eq hΓ1]
  · funext t
    rw [Function.comp_apply, ContinuousMap.comp_apply, sphereProjectivizationCover_sphereReflection,
      ← Function.comp_apply (f := sphereProjectivizationCover 2), hΓ]
    exact (hpath t).symm
  · rw [ContinuousMap.comp_apply, hΓ0]
    exact sphereReflection_of_ne hab e.property

include hXε in
/-- **Each component of the Morse boundary of `ℝℙ²` with coefficients in its double cover.**
Between critical points `p`, `q` of the moment function whose indices differ by one, the two
trajectories are `y` and `σ y` for a reflection `σ` fixing `p` and `q`. Transport in the
permutation local system of the double cover `S² → ℝℙ²` along `y` sends a point `e` of the fibre
over `p` to the end point `m(e)` of its lift, and along `σ y` to the antipode `-m(e)`. So the
component of the boundary sends `e` to `ε(y) m(e) + ε(σ y) (-m(e))`, where `ε` are the signs of
the trajectories, whose sum is the integral boundary coefficient. -/
theorem exists_twistedMorseBoundaryMap_permutationLocalSystem_single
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
  let φ : Fin 2 ≃ hX.morseTrajectorySlice _ _ := Equiv.ofBijective ![⟨y, hy⟩, ⟨_, hσy⟩] (by
    refine ⟨fun i j hij ↦ ?_, fun z ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact (hne (congrArg Subtype.val hij).symm).elim
      · exact (hne (congrArg Subtype.val hij)).elim
      · rfl
    · have hz : (z : ℙ ℝ (Fin 3 → ℝ)) ∈ ({y, (Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • y} :
          Set (ℙ ℝ (Fin 3 → ℝ))) := hslice ▸ z.property
      rcases hz with hz | hz
      · exact ⟨0, Subtype.ext hz.symm⟩
      · exact ⟨1, Subtype.ext (mem_singleton_iff.1 hz).symm⟩)
  have hφ0 : φ 0 = ⟨y, hy⟩ := rfl
  have hφ1 : φ 1 = ⟨_, hσy⟩ := rfl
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
  · have ht (z : hX.morseTrajectorySlice
        (Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp))
        (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp))) :
        ((isCoveringMap_sphereProjectivizationCover 2).permutationLocalSystem R).transport
            (hX.trajectoryPathClass z) (Finsupp.single e r) =
          Finsupp.single ((isCoveringMap_sphereProjectivizationCover 2).monodromy
            (hX.trajectoryPathClass z) e) r := by
      exact (LocalCoefficientSystem.transport_apply _ _ _).trans
        (IsCoveringMap.permutationLocalSystem_map_single _ _ _ _ _)
    erw [twistedMorseBoundaryMap_apply_eq_sum_of_equiv hpq φ]
    rw [Fin.sum_univ_two, hφ0, hφ1, ht, ht,
      monodromy_trajectoryPathClass_smul hX hXε hab ⟨y, hy⟩ hσy e]
    rfl

include hXε in
/-- **The differential from the maximum of `ℝℙ²` with coefficients in its double cover is
`±(1 + t)`.** For a pseudo-gradient commuting with the sign changes, the two trajectories from the
maximum `p` to the saddle `q` carry the same sign, so the component of the Morse boundary with
coefficients in the permutation local system of `S² → ℝℙ²` sends a point `e` of the fibre over
`p` to `±(m(e) + (-m(e)))`: the sum of the two points of the fibre over the saddle. -/
theorem exists_twistedMorseBoundaryMap_permutationLocalSystem_single_of_eq_two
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
    exists_twistedMorseBoundaryMap_permutationLocalSystem_single hX hXε hf 𝔬 R (p := p) (q := q)
      (by omega)
  have h2 := signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf
    𝔬 hp hq
  have hss : s' = s := by omega
  exact ⟨y, s, hs, fun e r ↦ by rw [h, hss, smul_add]⟩

include hXε in
/-- **The differential from the saddle of `ℝℙ²` with coefficients in its double cover is
`±(1 - t)`.** The two trajectories from the saddle `p` to the minimum `q` carry opposite signs, so
the component of the Morse boundary with coefficients in the permutation local system of
`S² → ℝℙ²` sends a point `e` of the fibre over `p` to `±(m(e) - (-m(e)))`: the difference of the
two points of the fibre over the minimum. -/
theorem exists_twistedMorseBoundaryMap_permutationLocalSystem_single_of_eq_one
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
    exists_twistedMorseBoundaryMap_permutationLocalSystem_single hX hXε hf 𝔬 R (p := p) (q := q)
      (by omega)
  have h0 := IsMorseSmale.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero
    (hX.isMorseSmale_projectiveMomentFunction_real hw) hf 𝔬
    (fun z hz hz0 ↦ subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0
      ⟨hz, hz0⟩ ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property, hq⟩) p
  have hss : s' = -s := by omega
  exact ⟨y, s, hs, fun e r ↦ by rw [h, hss, smul_sub, neg_smul, sub_eq_add_neg]⟩

end IsAdaptedPseudoGradient

end TauCeti

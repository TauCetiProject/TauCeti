/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.Basic
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Trajectory
import TauCeti.Geometry.Symplectic.Hamiltonian.Gradient

/-!
# Floer trajectory spaces of small autonomous Hamiltonians are spaces of integral curves of `J₀ X_H`

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a smooth function. The vector field `J₀ X_H` satisfies
`dH(J₀ X_H) = ω(X_H, J₀ X_H) ≥ 0`, and is the gradient of `H` when `ω(·, J₀ ·)` is a Riemannian
metric (`TauCeti.SmoothTwoForm.IsNondegenerate.apply_hamiltonianVectorField_eq_mgradient`).

For small `ε > 0` the Floer trajectories of the autonomous Hamiltonian `ε H` are exactly the maps
`(s, t) ↦ γ(s)` for the integral curves `γ` of `ε J₀ X_H` which converge at both ends
(`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_isFloerTrajectory_smul_iff`). In terms of
the flow `φ` of `J₀ X_H`, evaluation at the origin is a homeomorphism from the space of Floer
trajectories from `p` to `q` to `Wᵘ(p) ∩ Wˢ(q)`, and it descends to a homeomorphism from the moduli
space of Floer trajectories to the space of unparametrized orbits of `φ` from `p` to `q`
(`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_exists_homeomorph_floerTrajectorySpace`).

For `H = -f` the function `f` is nonincreasing along `J₀ X_H`, and `J₀ X_H` is the negative gradient
of `f` when `ω(·, J₀ ·)` is a Riemannian metric. When `J₀ X_H` is an adapted pseudo-gradient of a
Morse function `f`, the theorem applies to its flow
`TauCeti.IsAdaptedPseudoGradient.flow`, and the spaces on the right are the Morse trajectory spaces
of `f` from `p` to `q`.

## Main results

* `TauCeti.SmoothTwoForm.Tames.exists_pos_forall_isFloerTrajectory_smul_iff`: for small `ε` the
  Floer trajectories of `ε H` are the maps `(s, t) ↦ γ(s)` for the integral curves `γ` of
  `ε J₀ X_H` converging at both ends (`TauCeti.SmoothTwoForm.Tames.isFloerTrajectory_comp_fst`).
* `TauCeti.SmoothTwoForm.Tames.exists_pos_forall_exists_homeomorph_floerTrajectorySpace`: the
  trajectory spaces and the moduli spaces of `ε H` are those of the flow of `J₀ X_H`.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221 (the Floer trajectories of a small autonomous Hamiltonian are gradient
  lines).
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 10.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}

variable [FiniteDimensional ℝ E] [I.Boundaryless]

section Flow

variable [T2Space M] {φ : _root_.Flow ℝ M} {ε : ℝ} {p q : M}

/-- If the Floer trajectories of `ε H` are time-independent, then evaluation at the origin is a
homeomorphism from the space of those from `p` to `q` to the set of points whose orbit under the
flow of `J₀ X_H` runs from `p` to `q`. -/
private theorem exists_homeomorph_floerTrajectorySpace
    (hti : ω.HasTimeIndependentFloerTrajectories (ε • H) J₀) (hJ : ω.Tames J₀)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) fun x ↦ J₀ x (ω.hamiltonianVectorField H x))
    (hε : 0 < ε) :
    ∃ e : floerTrajectorySpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
        (fun _ ↦ p) (fun _ ↦ q) ≃ₜ ↥(φ.unstableSet p ∩ φ.stableSet q),
      ∀ u z, u.val z = φ (ε * z.1) (e u) := by
  have hεH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (ε • H) := (contDiff_const_smul ε).contMDiff.comp hH
  have hXH := congrFun (apply_hamiltonianVectorField_const_smul (σ := ω) (J := J₀) (f := H) ε)
  have himage : φ.orbitCylinder ε '' (φ.unstableSet p ∩ φ.stableSet q) =
      floerTrajectorySpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
        (fun _ ↦ p) (fun _ ↦ q) := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy ↦ mem_floerTrajectorySpace.2
      (hJ.isFloerTrajectory_orbitCylinder (hεH.of_le (by simp)) hε hXH hφ hy)) fun u hu ↦ ?_
    have hu := mem_floerTrajectorySpace.1 hu
    have h := hasTimeIndependentFloerTrajectories_iff.1 hti hu
    exact ⟨u (0, 0), hu.mem_unstableSet_inter_stableSet hJ.isNondegenerate (hεH.of_le (by simp))
      hε hXH hφ h,
      (hu.eq_orbitCylinder hJ.isNondegenerate (hεH.of_le (by simp)) hXH hφ h).symm⟩
  let e := ((φ.isEmbedding_orbitCylinder ε).homeomorphImage _).trans (.setCongr himage)
  refine ⟨e.symm, fun u z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective u
  rw [e.symm_apply_apply]
  exact φ.orbitCylinder_apply ε y z

end Flow

variable [CompactSpace M] [T2Space M]

/-- **The Floer trajectories of a small autonomous Hamiltonian.** Let `(M, ω)` be a closed weakly
exact symplectic manifold, `J₀` a smooth almost complex structure tamed by `ω`, and `H` a smooth
function. For small `ε > 0`, a map `u` is a Floer trajectory of `ε H` for `J₀` exactly when
`u(s, t) = γ(s)` for an integral curve `γ` of `ε J₀ X_H` converging at both ends, and its ends are
the constant loops at the limits of `γ`. -/
theorem Tames.exists_pos_forall_isFloerTrajectory_smul_iff (hJ : ω.Tames J₀)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M},
      IsFloerTrajectory ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u ↔
        ∃ (p q : M) (γ : ℝ → M), (x₀ = fun _ ↦ p) ∧ (x₁ = fun _ ↦ q) ∧ (u = fun z ↦ γ z.1) ∧
          IsMIntegralCurve γ (ε • fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) ∧
          Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) := by
  obtain ⟨ε₀, hε₀, h⟩ := hJ.exists_pos_forall_apply_eq_of_isFloerTrajectory_smul hωe hH
  refine ⟨ε₀, hε₀, fun ε hε hεle {x₀ x₁ u} ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
  · obtain ⟨⟨p, -, rfl⟩, ⟨q, -, rfl⟩, hut⟩ := h ε hε hεle hu
    exact ⟨p, q, fun s ↦ u (s, 0), rfl, rfl, funext fun z ↦ hut _ _,
      apply_hamiltonianVectorField_const_smul (σ := ω) (f := H) (J := J₀) ε ▸
        hu.isMIntegralCurve_of_forall_apply_eq hut,
      hu.tendsto_apply_atBot 0, hu.tendsto_apply_atTop 0⟩
  · rintro ⟨p, q, γ, rfl, rfl, rfl, hγ, hp, hq⟩
    rw [← apply_hamiltonianVectorField_const_smul] at hγ
    exact hJ.isFloerTrajectory_comp_fst (((contDiff_const_smul ε).contMDiff.comp hH).of_le
      (by simp)) hγ hp hq

/-- **Floer trajectory spaces of small autonomous Hamiltonians.** Let `(M, ω)` be a closed weakly
exact symplectic manifold, `J₀` a smooth almost complex structure tamed by `ω`, `H` a smooth
function and `φ` the flow of `J₀ X_H`. For small `ε > 0` and all points `p` and `q`, the space of
Floer trajectories of `ε H` from the constant loop at `p` to that at `q` is homeomorphic to
`Wᵘ(p) ∩ Wˢ(q)`, the trajectory `u` corresponding to the point `y` with `u(s, t) = φ (ε s) y`. This
descends to a homeomorphism from the moduli space of Floer trajectories to the space of orbits of
`φ` from `p` to `q`. -/
theorem Tames.exists_pos_forall_exists_homeomorph_floerTrajectorySpace
    (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    {φ : _root_.Flow ℝ M}
    (hφ : ∀ y, IsMIntegralCurve (φ · y) fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p q : M,
      ∃ e : floerTrajectorySpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
          (fun _ ↦ p) (fun _ ↦ q) ≃ₜ ↥(φ.unstableSet p ∩ φ.stableSet q),
        (∀ u z, u.val z = φ (ε * z.1) (e u)) ∧
        ∃ e' : FloerModuliSpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
            (fun _ ↦ p) (fun _ ↦ q) ≃ₜ
              Quotient (Flow.orbitRelOn φ (φ.unstableSet p ∩ φ.stableSet q)),
          ∀ u, e' (Quotient.mk _ u) = Quotient.mk _ (e u) := by
  obtain ⟨ε₀, hε₀, h⟩ :=
    hJ.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul hωe hH
  refine ⟨ε₀, hε₀, fun ε hε hεle p q ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_homeomorph_floerTrajectorySpace (p := p) (q := q) (h ε hε hεle) hJ hH
    hφ hε
  refine ⟨e, he, Homeomorph.Quotient.congr e fun u v ↦ ?_, fun _ ↦ rfl⟩
  -- Translating a trajectory by `c` flows its value at the origin for the time `ε c`.
  have h₀ (w) : (e w : M) = w.val (0, 0) := by simpa using (he w (0, 0)).symm
  rw [Flow.orbitRelOn_apply, Flow.orbitRelOn_apply]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨ε * c, ?_⟩
    rw [h₀ u, ← hc, ← he v (c, 0)]
    simp
  · rintro ⟨t, ht⟩
    refine ⟨ε⁻¹ * t, ContinuousMap.ext fun z ↦ ?_⟩
    rw [he u, ← ht, ← Flow.map_add, translationFlow_apply, he v]
    congr 1
    simp [mul_add, hε.ne']

end TauCeti.SmoothTwoForm

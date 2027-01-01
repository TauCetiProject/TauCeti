/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Orbit.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Manifold
import TauCeti.Geometry.Symplectic.Hamiltonian.Gradient
import TauCeti.Topology.Homeomorph.IsEmbedding
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Time-independent Floer trajectories of autonomous Hamiltonians are integral curves

Let `ω` be a two-form on a manifold `M`, `J₀` a smooth almost complex structure and `H : M → ℝ` an
autonomous Hamiltonian. A Floer cylinder `u` of `H` for `J₀` which does not depend on `t` is
`u(s, t) = γ(s)` for an integral curve `γ` of `J₀ X_H`. Conversely, when `ω` tames `J₀` and `H`
is `C¹`, every integral curve of `J₀ X_H` converging at both ends gives a Floer trajectory between
the constant loops at its limits. Neither compactness of `M`, weak exactness of `ω` nor smallness of
`H` is needed.

Let `φ` be the flow of a field `X` with `J₀ X_H = ε X`, `ε > 0`. If `ω` tames `J₀` and `H` is `C¹`,
the cylinders `(s, t) ↦ φ (ε s) y` over the points `y` of `Wᵘ(p) ∩ Wˢ(q)` are Floer trajectories
between the constant loops at `p` and `q`. They are the cylinders over the orbits
(`Flow.orbitCylinder`) of the time change `φ.timeChange ε`, which has the same stable and unstable
sets as `φ`. That every time-independent Floer trajectory is such a cylinder rests on the uniqueness
of integral curves, and is proved for nondegenerate `ω` and `H` of class `C²`. So for `H` of class
`C²` and `ω` taming `J₀`, if all Floer trajectories of `H` are time-independent
(`HasTimeIndependentFloerTrajectories`), then the space of those from `p` to `q` is homeomorphic to
`Wᵘ(p) ∩ Wˢ(q)`.

## Main definitions

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`: all Floer trajectories of an
  autonomous Hamiltonian are time-independent.
* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.floerTrajectorySpaceHomeomorph`: the
  homeomorphism from `Wᵘ(p) ∩ Wˢ(q)` to the space of Floer trajectories from `p` to `q`.

## Main results

* `TauCeti.SmoothTwoForm.IsFloerCylinder.isMIntegralCurve_of_forall_apply_eq`: a
  time-independent Floer cylinder is an integral curve of `J₀ X_H`.
* `TauCeti.SmoothTwoForm.Tames.isFloerTrajectory_comp_fst`: an integral curve of `J₀ X_H` which
  converges at both ends is a Floer trajectory.
* `TauCeti.SmoothTwoForm.Tames.isFloerTrajectory_orbitCylinder`: the cylinder over a connecting
  orbit is a Floer trajectory.
* `TauCeti.SmoothTwoForm.IsFloerCylinder.eq_orbitCylinder`,
  `TauCeti.SmoothTwoForm.IsFreeLoopFloerTrajectory.mem_unstableSet_inter_stableSet`: a
  time-independent Floer cylinder is the cylinder over an orbit, and if it converges to loops at
  both ends, the orbit connects their values.
* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.image_orbitCylinder`: if all Floer
  trajectories are time-independent, those from `p` to `q` are the cylinders over `Wᵘ(p) ∩ Wˢ(q)`.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}

/-! ### Time-independence -/

/-- All Floer trajectories of the autonomous Hamiltonian `H` for the almost complex structure `J₀`
are **time-independent**: `u(s, t)` does not depend on `t`. -/
def HasTimeIndependentFloerTrajectories (ω : SmoothTwoForm I M) (H : M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ ⦃x₀ x₁ : ℝ → M⦄ ⦃u : ℝ × ℝ → M⦄,
    IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
      ∀ s t, u (s, t) = u (s, 0)

/-- The Floer trajectories of `H` are time-independent when `u(s, t) = u(s, 0)` for all of them. -/
theorem hasTimeIndependentFloerTrajectories_iff :
    ω.HasTimeIndependentFloerTrajectories H J₀ ↔ ∀ ⦃x₀ x₁ : ℝ → M⦄ ⦃u : ℝ × ℝ → M⦄,
      IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
        ∀ s t, u (s, t) = u (s, 0) :=
  Iff.rfl

/-! ### Time-independent Floer cylinders -/

/-- **Time-independent Floer cylinders are integral curves.** A Floer cylinder of an autonomous
Hamiltonian `H` which does not depend on `t` is `u(s, t) = γ(s)` for an integral curve `γ` of
`J₀ X_H`. -/
theorem IsFloerCylinder.isMIntegralCurve_of_forall_apply_eq {u : ℝ × ℝ → M}
    (hu : IsFloerCylinder ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) u)
    (h : ∀ s t, u (s, t) = u (s, 0)) :
    IsMIntegralCurve (fun s ↦ u (s, 0)) fun x ↦ J₀ x (ω.hamiltonianVectorField H x) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : ℝ → M, u = fun z ↦ γ z.1 := ⟨fun s ↦ u (s, 0), funext fun z ↦ h _ _⟩
  refine Manifold.isMIntegralCurve_iff_curveVelocity_eq.2 fun s ↦
    ⟨(hu.contMDiff_one.comp (contMDiff_id.prodMk_space contMDiff_const)
      |>.mdifferentiable one_ne_zero) s, ?_⟩
  exact (isComplexLinearMap_perturbedMFDeriv_comp_fst_iff.1 (hu.isComplexLinearMap (s, 0))).trans
    (J₀.almostComplexStructureAt_apply _ _)

variable {X : (x : M) → TangentSpace I x} {ε : ℝ} {φ : _root_.Flow ℝ M}

/-- The orbits of the flow of `X`, run at speed `ε`, are integral curves of `J₀ X_H = ε X`. -/
private theorem isMIntegralCurve_timeChange
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) (y : M) :
    IsMIntegralCurve (φ.timeChange ε · y) fun x ↦ J₀ x (ω.hamiltonianVectorField H x) := by
  have h := (hφ y).comp_mul ε
  simp only [Function.comp_def, mul_comm _ ε, Pi.smul_def] at h
  simpa only [Flow.timeChange_apply, hXH] using h

variable [FiniteDimensional ℝ E]

section Uniqueness

variable [BoundarylessManifold I M] [T2Space M]

/-- **Time-independent Floer cylinders are cylinders over orbits.** Let `J₀ X_H = ε X`, and let
`φ` be the flow of `X`. A time-independent Floer cylinder of `H` for `J₀` is the cylinder over an
orbit of `φ`, run at speed `ε`. -/
theorem IsFloerCylinder.eq_orbitCylinder (hω : ω.IsNondegenerate) (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) {u : C(ℝ × ℝ, M)}
    (hu : IsFloerCylinder ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) u)
    (h : ∀ s t, u (s, t) = u (s, 0)) : u = (φ.timeChange ε).orbitCylinder (u (0, 0)) := by
  ext z
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hω.contMDiff_apply_hamiltonianVectorField J₀ (n := 1) (by simp)
      (by rwa [one_add_one_eq_two]))
    (hu.isMIntegralCurve_of_forall_apply_eq h) (isMIntegralCurve_timeChange hXH hφ (u (0, 0)))
    (by simp)
  rw [Flow.orbitCylinder_apply, ← Prod.mk.eta (p := z), h]
  exact congrFun heq z.1

/-- **The orbit under a time-independent Floer trajectory connects its ends.** Let `J₀ X_H = ε X`,
`ε > 0`, and let `φ` be the flow of `X`. The orbit of the value at the origin of a time-independent
Floer trajectory of `H` for `J₀` runs from the value at `0` of its left end to that of its right
end. -/
theorem IsFreeLoopFloerTrajectory.mem_unstableSet_inter_stableSet (hω : ω.IsNondegenerate)
    (hH : ContMDiff I 𝓘(ℝ) 2 H) (hε : 0 < ε)
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) {x₀ x₁ : ℝ → M} {u : C(ℝ × ℝ, M)}
    (hu : IsFreeLoopFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u)
    (h : ∀ s t, u (s, t) = u (s, 0)) :
    u (0, 0) ∈ φ.unstableSet (x₀ 0) ∩ φ.stableSet (x₁ 0) := by
  have hflow (s : ℝ) : u (s, 0) = φ.timeChange ε s (u (0, 0)) :=
    (DFunLike.congr_fun (hu.eq_orbitCylinder hω hH hXH hφ h) _).trans
      (Flow.orbitCylinder_apply _ _ _)
  exact ⟨(Flow.unstableSet_timeChange φ hε _).subset
      (Flow.mem_unstableSet.2 ((hu.tendsto_apply_atBot 0).congr hflow)),
    (Flow.stableSet_timeChange φ hε _).subset
      (Flow.mem_stableSet.2 ((hu.tendsto_apply_atTop 0).congr hflow))⟩

end Uniqueness

/-! ### Connecting orbits as Floer trajectories -/

variable [I.Boundaryless]

/-- **Connecting integral curves are Floer trajectories.** Let `ω` tame `J₀`, `H` be `C¹`, and let
`γ` be an integral curve of `J₀ X_H` running from `p` to `q`. Then `(s, t) ↦ γ(s)` is a Floer
trajectory of the autonomous Hamiltonian `H` between the constant loops at `p` and `q`. -/
theorem Tames.isFloerTrajectory_comp_fst (hJ : ω.Tames J₀) (hH : ContMDiff I 𝓘(ℝ) 1 H)
    {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) {p q : M}
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) (fun _ ↦ p) (fun _ ↦ q)
      fun z ↦ γ z.1 := by
  have hω := hJ.isNondegenerate
  have hγ₁ : ContMDiff 𝓘(ℝ) I 1 γ := by
    have : IsManifold I (0 + 1 : ℕ) M := .of_le (n := (⊤ : ℕ∞)) (by simp)
    exact_mod_cast Manifold.contMDiff_succ_of_isMIntegralCurve 0 hγ
      (hω.contMDiff_apply_hamiltonianVectorField J₀ (n := 0) (by simp) hH)
  have hv := Manifold.isMIntegralCurve_iff_curveVelocity_eq.1 hγ
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z : ℝ × ℝ ↦ γ z.1 := hγ₁.comp contDiff_fst.contMDiff
  have hfl (z : ℝ × ℝ) := (isComplexLinearMap_perturbedMFDeriv_comp_fst_iff (ω := ω) (H := H)
    (J := J₀.almostComplexStructureAt (γ z.1))).2
      ((hv z.1).2.trans (J₀.almostComplexStructureAt_apply _ _).symm)
  have hdens : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ ↦ H) fun z ↦ γ z.1) :=
    hω.continuous_floerEnergyDensity_zero_left (hH.comp contMDiff_snd) hu
  have hnonneg (z : ℝ × ℝ) := floerEnergyDensity_nonneg hω ((hω.tames_iff).1 hJ _) (hfl z)
  refine ⟨⟨⟨hu, fun _ _ ↦ rfl, hfl⟩, fun t ↦ hp.comp tendsto_fst, fun t ↦ hq.comp tendsto_fst⟩,
    ?_, ⟨0, _, (isLoopCylinder_const (γ 0)).isCap⟩⟩
  -- The energy over the strip is `H q - H p`, since `H` increases along `γ`.
  have hmono (s : ℝ) : 0 ≤ mvfderiv I H (γ s) (Manifold.curveVelocity I γ s) := by
    rw [(hv s).2, ← hω.eval₂_hamiltonianVectorField]
    exact hJ.eval₂_nonneg _ _
  refine IntegrableOn.mono_set (t := univ ×ˢ Icc 0 1) ⟨hdens.aestronglyMeasurable, ?_⟩
    (prod_mono subset_rfl Ico_subset_Icc_self)
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg),
    hω.lintegral_floerEnergyDensity_comp_fst hH hγ₁ hmono hp hq]
  exact ENNReal.ofReal_lt_top

/-- **Cylinders over connecting orbits are Floer trajectories.** Let `ω` tame `J₀`, `H` be `C¹`, and
let `φ` be the flow of a field `X` with `J₀ X_H = ε X`, `ε > 0`. If the orbit of `y` runs from `p`
to `q`, the cylinder over it, run at speed `ε`, is a Floer trajectory of `H` between the constant
loops at `p` and `q`. -/
theorem Tames.isFloerTrajectory_orbitCylinder (hJ : ω.Tames J₀) (hH : ContMDiff I 𝓘(ℝ) 1 H)
    (hε : 0 < ε) (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) {p q y : M}
    (hy : y ∈ φ.unstableSet p ∩ φ.stableSet q) :
    IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) (fun _ ↦ p) (fun _ ↦ q)
      ((φ.timeChange ε).orbitCylinder y) :=
  (φ.timeChange ε).coe_orbitCylinder y ▸
    hJ.isFloerTrajectory_comp_fst hH (isMIntegralCurve_timeChange hXH hφ y)
      (Flow.mem_unstableSet.1 ((Flow.unstableSet_timeChange φ hε p).superset hy.1))
      (Flow.mem_stableSet.1 ((Flow.stableSet_timeChange φ hε q).superset hy.2))

/-! ### The trajectory spaces when all Floer trajectories are time-independent -/

namespace HasTimeIndependentFloerTrajectories

variable [T2Space M] (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
  (hH : ContMDiff I 𝓘(ℝ) 2 H) (hε : 0 < ε)
  (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
  (hφ : ∀ y, IsMIntegralCurve (φ · y) X) (p q : M)

include hti hJ hH hε hXH hφ in
/-- **The Floer trajectories are the cylinders over the connecting orbits.** Let all Floer
trajectories of `H` for `J₀` be time-independent, and let `φ` be the flow of a field `X` with
`J₀ X_H = ε X`, `ε > 0`. The Floer trajectories of `H` between the constant loops at `p` and `q` are
the cylinders, run at speed `ε`, over the orbits of `φ` from `p` to `q`. -/
theorem image_orbitCylinder :
    (φ.timeChange ε).orbitCylinder '' (φ.unstableSet p ∩ φ.stableSet q) =
      floerTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt)
        (fun _ ↦ p) (fun _ ↦ q) := by
  refine Subset.antisymm (image_subset_iff.2 fun y hy ↦ mem_floerTrajectorySpace.2
    (hJ.isFloerTrajectory_orbitCylinder (hH.of_le (by norm_num)) hε hXH hφ hy)) fun u hu ↦ ?_
  have hu := mem_floerTrajectorySpace.1 hu
  have h := hasTimeIndependentFloerTrajectories_iff.1 hti hu
  exact ⟨u (0, 0), hu.mem_unstableSet_inter_stableSet hJ.isNondegenerate hH hε hXH hφ h,
    (hu.eq_orbitCylinder hJ.isNondegenerate hH hXH hφ h).symm⟩

/-- **The space of Floer trajectories is the space of connecting orbits.** Let all Floer
trajectories of `H` for `J₀` be time-independent, and let `φ` be the flow of a field `X` with
`J₀ X_H = ε X`, `ε > 0`. Sending `y` to the cylinder over its orbit, run at speed `ε`, is a
homeomorphism from `Wᵘ(p) ∩ Wˢ(q)` to the space of Floer trajectories of `H` between the constant
loops at `p` and `q`. Its inverse is the evaluation at the origin. -/
noncomputable def floerTrajectorySpaceHomeomorph :
    ↥(φ.unstableSet p ∩ φ.stableSet q) ≃ₜ
      floerTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt)
        (fun _ ↦ p) (fun _ ↦ q) :=
  ((φ.timeChange ε).isEmbedding_orbitCylinder.homeomorphImage _).trans
    (.setCongr (hti.image_orbitCylinder hJ hH hε hXH hφ p q))

/-- The Floer trajectory of a point is the cylinder over its orbit. -/
@[simp]
theorem coe_floerTrajectorySpaceHomeomorph_apply (y : ↥(φ.unstableSet p ∩ φ.stableSet q)) :
    (hti.floerTrajectorySpaceHomeomorph hJ hH hε hXH hφ p q y).val =
      (φ.timeChange ε).orbitCylinder y := by
  rw [floerTrajectorySpaceHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.homeomorphImage_apply_coe]

/-- The point of a Floer trajectory is its value at the origin. -/
@[simp]
theorem coe_floerTrajectorySpaceHomeomorph_symm_apply
    (u : floerTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt)
      (fun _ ↦ p) (fun _ ↦ q)) :
    ((hti.floerTrajectorySpaceHomeomorph hJ hH hε hXH hφ p q).symm u : M) = u.val (0, 0) := by
  obtain ⟨y, rfl⟩ := (hti.floerTrajectorySpaceHomeomorph hJ hH hε hXH hφ p q).surjective u
  rw [Homeomorph.symm_apply_apply, coe_floerTrajectorySpaceHomeomorph_apply,
    Flow.orbitCylinder_apply, Flow.map_zero_apply]

end HasTimeIndependentFloerTrajectories

end TauCeti.SmoothTwoForm

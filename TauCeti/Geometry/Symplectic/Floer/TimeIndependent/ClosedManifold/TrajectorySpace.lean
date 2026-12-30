/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.Basic
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Manifold

/-!
# Floer trajectory spaces of small autonomous Hamiltonians are spaces of gradient lines

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a smooth function. The vector field `J₀ X_H` satisfies
`dH(J₀ X_H) = ω(X_H, J₀ X_H) ≥ 0`, and is the gradient of `H` when `ω(·, J₀ ·)` is a Riemannian
metric (`TauCeti.SmoothTwoForm.IsNondegenerate.apply_hamiltonianVectorField_eq_mgradient`).

For small `ε > 0` the Floer trajectories of the autonomous Hamiltonian `ε H` are exactly the maps
`(s, t) ↦ γ(s)` for the integral curves `γ` of `ε J₀ X_H` which converge at both ends
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_isFloerTrajectory_smul_iff`). In terms of
the flow `φ` of `J₀ X_H`, evaluation at the origin is a homeomorphism from the space of Floer
trajectories from `p` to `q` to `Wᵘ(p) ∩ Wˢ(q)`, and it descends to a homeomorphism from the moduli
space of Floer trajectories to the space of unparametrized orbits of `φ` from `p` to `q`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_homeomorph_floerTrajectorySpace`).

For `H = -f` the field `J₀ X_H` is the negative gradient of `f`. When it is an adapted
pseudo-gradient of a Morse function `f`, the theorem applies to its flow
`TauCeti.IsAdaptedPseudoGradient.flow`, and the spaces on the right are the Morse trajectory spaces
of `f` from `p` to `q`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.isFloerTrajectory_comp_fst`: an integral curve of `J₀ X_H`
  which converges at both ends is a Floer trajectory, without smallness of `H`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_isFloerTrajectory_smul_iff`: for small
  `ε` there are no other Floer trajectories of `ε H`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_homeomorph_floerTrajectorySpace`:
  the trajectory spaces and the moduli spaces of `ε H` are those of the flow of `J₀ X_H`.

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

/-- The field `J₀ X_H` is linear in `H`. -/
private theorem apply_hamiltonianVectorField_const_smul (ε : ℝ) :
    (fun x ↦ J₀ x (ω.hamiltonianVectorField (ε • H) x)) =
      ε • fun x ↦ J₀ x (ω.hamiltonianVectorField H x) := by
  funext x
  rw [hamiltonianVectorField_const_smul]
  exact map_smul (J₀.toEndomorphism x) ε _

/-- **Time-independent Floer trajectories are integral curves.** A Floer trajectory of an autonomous
Hamiltonian `H` which does not depend on `t` is `u(s, t) = γ(s)` for an integral curve `γ` of
`J₀ X_H`. -/
theorem IsFloerTrajectory.isMIntegralCurve {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}
    (hu : IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u)
    (h : ∀ s t, u (s, t) = u (s, 0)) :
    IsMIntegralCurve (fun s ↦ u (s, 0)) fun x ↦ J₀ x (ω.hamiltonianVectorField H x) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : ℝ → M, u = fun z ↦ γ z.1 := ⟨fun s ↦ u (s, 0), funext fun z ↦ h _ _⟩
  refine Manifold.isMIntegralCurve_iff_curveVelocity_eq.2 fun s ↦
    ⟨(hu.contMDiff_one.comp (contMDiff_id.prodMk_space contMDiff_const)
      |>.mdifferentiable one_ne_zero) s, ?_⟩
  exact (isComplexLinearMap_perturbedMFDeriv_comp_fst_iff.1 (hu.isComplexLinearMap (s, 0))).trans
    (J₀.almostComplexStructureAt_apply _ _)

variable [FiniteDimensional ℝ E]

/-- The field `J₀ X_H` of a smooth Hamiltonian is `C¹`. -/
private theorem IsNondegenerate.contMDiff_apply_hamiltonianVectorField (hω : ω.IsNondegenerate)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) :
    ContMDiff I I.tangent 1 fun x ↦
      (⟨x, J₀ x (ω.hamiltonianVectorField H x)⟩ : TangentBundle I M) :=
  J₀.contMDiff_apply (n := 1) (b := id)
    (hω.contMDiff_hamiltonianVectorField (by simp) (hH.of_le (by simp)))

variable [I.Boundaryless]

/-- **Connecting integral curves are Floer trajectories.** Let `ω` tame `J₀`, and let `γ` be an
integral curve of `J₀ X_H` running from `p` to `q`. Then `(s, t) ↦ γ(s)` is a Floer trajectory of
the autonomous Hamiltonian `H` between the constant loops at `p` and `q`. Its energy is
`H(q) - H(p)`. -/
theorem IsNondegenerate.isFloerTrajectory_comp_fst (hω : ω.IsNondegenerate) (hJ : ω.Tames J₀)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) {p q : M}
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) (fun _ ↦ p) (fun _ ↦ q)
      fun z ↦ γ z.1 := by
  have hγ₁ : ContMDiff 𝓘(ℝ) I 1 γ := by
    have : IsManifold I (0 + 1 : ℕ) M := .of_le (n := (⊤ : ℕ∞)) (by simp)
    exact_mod_cast Manifold.contMDiff_succ_of_isMIntegralCurve 0 hγ
      ((hω.contMDiff_apply_hamiltonianVectorField hH).of_le (by simp))
  have hv := Manifold.isMIntegralCurve_iff_curveVelocity_eq.1 hγ
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z : ℝ × ℝ ↦ γ z.1 := hγ₁.comp contDiff_fst.contMDiff
  have hfl (z : ℝ × ℝ) := (isComplexLinearMap_perturbedMFDeriv_comp_fst_iff (ω := ω) (H := H)
    (J := J₀.almostComplexStructureAt (γ z.1))).2
      ((hv z.1).2.trans (J₀.almostComplexStructureAt_apply _ _).symm)
  have hH₁ : ContMDiff I 𝓘(ℝ) 1 H := hH.of_le (by simp)
  have hdens : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ ↦ H) fun z ↦ γ z.1) :=
    hω.continuous_floerEnergyDensity_zero_left (hH₁.comp contMDiff_snd) hu
  have hnonneg (z : ℝ × ℝ) := floerEnergyDensity_nonneg hω ((hω.tames_iff).1 hJ _) (hfl z)
  refine ⟨hu, fun _ _ ↦ rfl, hfl, ?_, ⟨0, _, (isLoopCylinder_const (γ 0)).isCap⟩,
    fun t ↦ hp.comp tendsto_fst, fun t ↦ hq.comp tendsto_fst⟩
  -- The energy over the strip is `H q - H p`, since `H` increases along `γ`.
  have hmono (s : ℝ) : 0 ≤ mvfderiv I H (γ s) (Manifold.curveVelocity I γ s) := by
    rw [(hv s).2, ← hω.eval₂_hamiltonianVectorField]
    exact hJ.eval₂_nonneg _ _
  refine IntegrableOn.mono_set (t := univ ×ˢ Icc 0 1) ⟨hdens.aestronglyMeasurable, ?_⟩
    (prod_mono subset_rfl Ico_subset_Icc_self)
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg),
    hω.lintegral_floerEnergyDensity_comp_fst hH₁ hγ₁ hmono hp hq]
  exact ENNReal.ofReal_lt_top

section Flow

variable [T2Space M] {φ : _root_.Flow ℝ M} {ε : ℝ} {p q : M}

/-- A time-independent Floer trajectory of `ε H` is an orbit of the flow of `J₀ X_H`, run at speed
`ε`. -/
private theorem IsFloerTrajectory.eq_flow_apply (hω : ω.IsNondegenerate)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) fun x ↦ J₀ x (ω.hamiltonianVectorField H x))
    {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}
    (hu : IsFloerTrajectory ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u)
    (h : ∀ s t, u (s, t) = u (s, 0)) (z : ℝ × ℝ) : u z = φ (ε * z.1) (u (0, 0)) := by
  have hφε := (hφ (u (0, 0))).comp_mul ε
  rw [← apply_hamiltonianVectorField_const_smul] at hφε
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hω.contMDiff_apply_hamiltonianVectorField ((contDiff_const_smul ε).contMDiff.comp hH))
    (hu.isMIntegralCurve h) hφε (by simp)
  rw [← Prod.mk.eta (p := z), h, mul_comm]
  exact congrFun heq z.1

/-- If the Floer trajectories of `ε H` from `p` to `q` are time-independent, then evaluation at the
origin is a homeomorphism from their space to the set of points whose orbit under the flow of
`J₀ X_H` runs from `p` to `q`. -/
private theorem exists_homeomorph_floerTrajectorySpace (hω : ω.IsNondegenerate) (hJ : ω.Tames J₀)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) (hε : 0 < ε)
    (h : ∀ {u : ℝ × ℝ → M}, IsFloerTrajectory ω (fun _ ↦ ε • H)
      (fun _ ↦ J₀.almostComplexStructureAt) (fun _ ↦ p) (fun _ ↦ q) u →
        ∀ s t, u (s, t) = u (s, 0)) :
    ∃ e : floerTrajectorySpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
        (fun _ ↦ p) (fun _ ↦ q) ≃ₜ ↥(φ.unstableSet p ∩ φ.stableSet q),
      ∀ u z, u.val z = φ (ε * z.1) (e u) := by
  have hkey (u : floerTrajectorySpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
      (fun _ ↦ p) (fun _ ↦ q)) :=
    (mem_floerTrajectorySpace.1 u.property).eq_flow_apply hω hH hφ
      (h (mem_floerTrajectorySpace.1 u.property))
  have hmem (u : floerTrajectorySpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
      (fun _ ↦ p) (fun _ ↦ q)) : u.val (0, 0) ∈ φ.unstableSet p ∩ φ.stableSet q := by
    have hu := mem_floerTrajectorySpace.1 u.property
    have hs (t : ℝ) : u.val (ε⁻¹ * t, 0) = φ t (u.val (0, 0)) := by
      rw [hkey, mul_inv_cancel_left₀ hε.ne']
    exact ⟨Flow.mem_unstableSet.2 (((hu.tendsto_apply_atBot 0).comp
        (tendsto_id.const_mul_atBot (inv_pos.2 hε))).congr hs),
      Flow.mem_stableSet.2 (((hu.tendsto_apply_atTop 0).comp
        (tendsto_id.const_mul_atTop (inv_pos.2 hε))).congr hs)⟩
  have hcont : Continuous fun x : M × (ℝ × ℝ) ↦ φ (ε * x.2.1) x.1 :=
    φ.continuous (by fun_prop) continuous_fst
  have hcont' : Continuous fun x : ↥(φ.unstableSet p ∩ φ.stableSet q) × (ℝ × ℝ) ↦
      φ (ε * x.2.1) x.1 := hcont.comp (continuous_subtypeVal.prodMap continuous_id)
  have hinv (y : ↥(φ.unstableSet p ∩ φ.stableSet q)) : IsFloerTrajectory ω (fun _ ↦ ε • H)
      (fun _ ↦ J₀.almostComplexStructureAt) (fun _ ↦ p) (fun _ ↦ q)
        fun z ↦ φ (ε * z.1) y := by
    have hy := (hφ y).comp_mul ε
    rw [← apply_hamiltonianVectorField_const_smul] at hy
    simp only [Function.comp_def, mul_comm _ ε] at hy
    exact hω.isFloerTrajectory_comp_fst hJ ((contDiff_const_smul ε).contMDiff.comp hH) hy
      ((Flow.mem_unstableSet.1 y.property.1).comp (tendsto_id.const_mul_atBot hε))
      ((Flow.mem_stableSet.1 y.property.2).comp (tendsto_id.const_mul_atTop hε))
  exact ⟨{
    toFun u := ⟨u.val (0, 0), hmem u⟩
    invFun y := ⟨⟨fun z ↦ φ (ε * z.1) y, hcont.comp (.prodMk_right y.val)⟩,
      mem_floerTrajectorySpace.2 (hinv y)⟩
    left_inv u := Subtype.ext (ContinuousMap.ext fun z ↦ (hkey u z).symm)
    right_inv y := Subtype.ext (by simp)
    continuous_toFun := ((continuous_eval_const (0, 0)).comp continuous_subtypeVal).subtype_mk _
    continuous_invFun :=
      (ContinuousMap.continuous_of_continuous_uncurry _ hcont').subtype_mk _ }, hkey⟩

end Flow

variable [CompactSpace M] [T2Space M]

/-- **The Floer trajectories of a small autonomous Hamiltonian.** Let `(M, ω)` be a closed weakly
exact symplectic manifold, `J₀` a smooth almost complex structure tamed by `ω`, and `H` a smooth
function. For small `ε > 0`, a map `u` is a Floer trajectory of `ε H` for `J₀` exactly when
`u(s, t) = γ(s)` for an integral curve `γ` of `ε J₀ X_H` converging at both ends, and its ends are
the constant loops at the limits of `γ`. -/
theorem IsNondegenerate.exists_pos_forall_isFloerTrajectory_smul_iff (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) (hJ : ω.Tames J₀) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M},
      IsFloerTrajectory ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u ↔
        ∃ (p q : M) (γ : ℝ → M), (x₀ = fun _ ↦ p) ∧ (x₁ = fun _ ↦ q) ∧ (u = fun z ↦ γ z.1) ∧
          IsMIntegralCurve γ (ε • fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) ∧
          Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) := by
  obtain ⟨ε₀, hε₀, h⟩ := hω.exists_pos_forall_isFloerTrajectory_smul_eq hωe hH hJ
  refine ⟨ε₀, hε₀, fun ε hε hεle {x₀ x₁ u} ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
  · obtain ⟨⟨p, -, rfl⟩, ⟨q, -, rfl⟩, hut⟩ := h ε hε hεle hu
    exact ⟨p, q, fun s ↦ u (s, 0), rfl, rfl, funext fun z ↦ hut _ _,
      apply_hamiltonianVectorField_const_smul (ω := ω) (H := H) (J₀ := J₀) ε ▸
        hu.isMIntegralCurve hut,
      hu.tendsto_apply_atBot 0, hu.tendsto_apply_atTop 0⟩
  · rintro ⟨p, q, γ, rfl, rfl, rfl, hγ, hp, hq⟩
    rw [← apply_hamiltonianVectorField_const_smul] at hγ
    exact hω.isFloerTrajectory_comp_fst hJ ((contDiff_const_smul ε).contMDiff.comp hH) hγ hp hq

/-- **Floer trajectory spaces of small autonomous Hamiltonians.** Let `(M, ω)` be a closed weakly
exact symplectic manifold, `J₀` a smooth almost complex structure tamed by `ω`, `H` a smooth
function and `φ` the flow of `J₀ X_H`. For small `ε > 0` and all points `p` and `q`, the space of
Floer trajectories of `ε H` from the constant loop at `p` to that at `q` is homeomorphic to
`Wᵘ(p) ∩ Wˢ(q)`, the trajectory `u` corresponding to the point `y` with `u(s, t) = φ (ε s) y`. This
descends to a homeomorphism from the moduli space of Floer trajectories to the space of orbits of
`φ` from `p` to `q`. -/
theorem IsNondegenerate.exists_pos_forall_exists_homeomorph_floerTrajectorySpace
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hJ : ω.Tames J₀) {φ : _root_.Flow ℝ M}
    (hφ : ∀ y, IsMIntegralCurve (φ · y) fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ p q : M,
      ∃ e : floerTrajectorySpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
          (fun _ ↦ p) (fun _ ↦ q) ≃ₜ ↥(φ.unstableSet p ∩ φ.stableSet q),
        (∀ u z, u.val z = φ (ε * z.1) (e u)) ∧
        ∃ e' : FloerModuliSpace ω (fun _ ↦ ε • H) (fun _ ↦ J₀.almostComplexStructureAt)
            (fun _ ↦ p) (fun _ ↦ q) ≃ₜ
              Quotient (Flow.orbitRelOn φ (φ.unstableSet p ∩ φ.stableSet q)),
          ∀ u, e' (Quotient.mk _ u) = Quotient.mk _ (e u) := by
  obtain ⟨ε₀, hε₀, h⟩ := hω.exists_pos_forall_isFloerTrajectory_smul_eq hωe hH hJ
  refine ⟨ε₀, hε₀, fun ε hε hεle p q ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_homeomorph_floerTrajectorySpace (p := p) (q := q) hω hJ hH hφ hε
    fun hu ↦ (h ε hε hεle hu).2.2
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

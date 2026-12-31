/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Rotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Area

/-!
# The cylinder of a rotation, and the action of a rotated cap

Let `f` be a `1`-periodic curve in `M`. Rotating the loop `t ↦ f t` by `θ` glues to its caps the
annulus of the loops `t ↦ f (t + s θ)`, `0 ≤ s ≤ 1` (`TauCeti.rotationHomotopy`). This file writes
this annulus as a cylinder, the *rotation cylinder* `u(s, t) = f (t + χ(s) θ)` for a smooth cutoff
`χ` which is `1` for `s ≤ -1` and `0` for `s ≥ 0` (`TauCeti.rotationCylinder`). It runs from the
rotated loop at `-∞` to the loop at `∞`, and lifting cap classes along it is rotating them
(`TauCeti.Floer.SphericalCapClass.transportAlong_cylinderLoopHomotopy_rotationCylinder`), so what is
known about caps lifted along cylinders applies to rotations.

The rotation cylinder of a smooth curve runs inside the curve, so its differential has rank at most
one and every two-form pulls back to zero along it. Hence rotating a cap class does not change its
area (`TauCeti.Floer.SphericalCapClass.area_transportAlong_rotationHomotopy`). For a Hamiltonian of
period one in time, the Hamiltonian term of the action is the integral of a periodic function over
a shifted period, so the action of a cap class for `H(t)` is the action of the rotated cap class
for `H(t + θ)` (`TauCeti.Floer.SphericalCapClass.action_transportAlong_rotationHomotopy`).

## Main definitions

* `TauCeti.rotationCylinder`: the cylinder swept out by rotating a curve.

## Main results

* `TauCeti.Floer.SphericalCapClass.transportAlong_cylinderLoopHomotopy_rotationCylinder`: lifting
  cap classes along the rotation cylinder is rotating them.
* `TauCeti.Floer.SphericalCapClass.area_transportAlong_rotationHomotopy`,
  `TauCeti.Floer.SphericalCapClass.action_transportAlong_rotationHomotopy`: rotation preserves the
  area and the action of cap classes.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on the action of capped orbits.
-/

public section

noncomputable section

open Function Set Filter ContinuousMap MeasureTheory AlgebraicTopology HomotopyGroup
open scoped Topology Manifold

namespace TauCeti

local notation "𝕀" => unitInterval

/-! ### The rotation cylinder -/

section Cylinder

variable {X : Type*}

/-- The **rotation cylinder** `(s, t) ↦ f (t + χ(s) θ)` of a curve `f` and an angle `θ`, for the
smooth cutoff `χ(s) = Real.smoothTransition (-s)`: it is `f (t + θ)` for `s ≤ -1` and `f t` for
`s ≥ 0`. -/
def rotationCylinder (f : ℝ → X) (θ : ℝ) (z : ℝ × ℝ) : X :=
  f (z.2 + Real.smoothTransition (-z.1) * θ)

theorem rotationCylinder_apply (f : ℝ → X) (θ : ℝ) (z : ℝ × ℝ) :
    rotationCylinder f θ z = f (z.2 + Real.smoothTransition (-z.1) * θ) :=
  (rfl)

/-- The rotation cylinder is the curve `f` for `s ≥ 0`. -/
theorem rotationCylinder_of_nonneg (f : ℝ → X) (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    rotationCylinder f θ (s, t) = f t := by
  rw [rotationCylinder_apply, Real.smoothTransition.zero_of_nonpos (by simpa using hs), zero_mul,
    add_zero]

/-- The rotation cylinder is the rotated curve `t ↦ f (t + θ)` for `s ≤ -1`. -/
theorem rotationCylinder_of_le_neg_one (f : ℝ → X) (θ : ℝ) {s : ℝ} (hs : s ≤ -1) (t : ℝ) :
    rotationCylinder f θ (s, t) = f (t + θ) := by
  rw [rotationCylinder_apply, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The rotation cylinder of a `1`-periodic curve has period one in its second coordinate. -/
theorem rotationCylinder_add_one {f : ℝ → X} (hp : Periodic f 1) (θ : ℝ) (z : ℝ × ℝ) :
    rotationCylinder f θ (z.1, z.2 + 1) = rotationCylinder f θ z := by
  rw [rotationCylinder_apply, rotationCylinder_apply, add_right_comm, hp]

theorem rotationCylinder_zero_eq_one {f : ℝ → X} (hp : Periodic f 1) (θ s : ℝ) :
    rotationCylinder f θ (s, 0) = rotationCylinder f θ (s, 1) := by
  simpa using (rotationCylinder_add_one hp θ (s, 0)).symm

variable [TopologicalSpace X] {x y : X} {f : ℝ → X} {γ : Path x x} {γ' : Path y y} {θ : ℝ}

theorem continuous_rotationCylinder (hf : Continuous f) (θ : ℝ) :
    Continuous (rotationCylinder f θ) :=
  hf.comp (continuous_snd.add
    ((Real.smoothTransition.continuous.comp continuous_fst.neg).mul continuous_const))

/-- The rotation cylinder converges to the curve `f` as `s → ∞`. -/
theorem tendsto_rotationCylinder_atTop (hf : Continuous f) (θ t : ℝ) :
    Tendsto (rotationCylinder f θ) (atTop ×ˢ 𝓝 t) (𝓝 (f t)) :=
  ((hf.tendsto t).comp tendsto_snd).congr' <| by
    filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)] with z hz
    exact (rotationCylinder_of_nonneg f θ hz z.2).symm

/-- The rotation cylinder converges to the rotated curve as `s → -∞`. -/
theorem tendsto_rotationCylinder_atBot (hf : Continuous f) (θ t : ℝ) :
    Tendsto (rotationCylinder f θ) (atBot ×ˢ 𝓝 t) (𝓝 (f (t + θ))) :=
  (((hf.comp (continuous_add_const θ)).tendsto t).comp tendsto_snd).congr' <| by
    filter_upwards [(eventually_le_atBot (-1 : ℝ)).prod_inl (𝓝 t)] with z hz
    exact (rotationCylinder_of_le_neg_one f θ hz z.2).symm

theorem tendsto_cylinderLoops_rotationCylinder_atTop (hf : Continuous f) (θ : ℝ)
    (hγ : ∀ t : 𝕀, γ t = f t) :
    Tendsto (cylinderLoops (rotationCylinder f θ) (continuous_rotationCylinder hf θ)) atTop
      (𝓝 γ.toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ (hγ t) ▸
    (tendsto_rotationCylinder_atTop hf θ t).comp
      (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

theorem tendsto_cylinderLoops_rotationCylinder_atBot (hf : Continuous f) (θ : ℝ)
    (hγ' : ∀ t : 𝕀, γ' t = f (t + θ)) :
    Tendsto (cylinderLoops (rotationCylinder f θ) (continuous_rotationCylinder hf θ)) atBot
      (𝓝 γ'.toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ (hγ' t) ▸
    (tendsto_rotationCylinder_atBot hf θ t).comp
      (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

/-- **The rotation cylinder sweeps out the rotation.** The free homotopy of loops swept out by the
rotation cylinder is `TauCeti.rotationHomotopy` with its time reparametrized by a continuous
self-map of the unit interval fixing `0` and `1`. -/
theorem exists_cylinderLoopHomotopy_rotationCylinder_eq_reparamTime (hf : Continuous f)
    (hp : Periodic f 1) (hγ : ∀ t : 𝕀, γ t = f t) (hγ' : ∀ t : 𝕀, γ' t = f (t + θ)) :
    ∃ (r : 𝕀 → 𝕀) (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1),
      cylinderLoopHomotopy (continuous_rotationCylinder hf θ) (rotationCylinder_zero_eq_one hp θ)
          (tendsto_cylinderLoops_rotationCylinder_atBot hf θ hγ')
          (tendsto_cylinderLoops_rotationCylinder_atTop hf θ hγ) =
        (rotationHomotopy hf hp θ hγ hγ').reparamTime r hr hr₀ hr₁ := by
  -- The cutoff `s ↦ χ(s)` tends to `1` as `s → -∞` and to `0` as `s → ∞`, so in the parameter
  -- `1 - sigmoid s` of `cylinderLoopHomotopy` it is a path from `0` to `1`.
  let χ (s : ℝ) : 𝕀 := ⟨Real.smoothTransition (-s), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩
  have hχ : Continuous χ := (Real.smoothTransition.continuous.comp continuous_neg).subtype_mk _
  have h₀ : Tendsto χ atBot (𝓝 1) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
    exact Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith)).symm
  have h₁ : Tendsto χ atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith)).symm
  let ρ := (Path.ofTendstoAtBotAtTop hχ h₀ h₁).symm
  refine ⟨ρ, ρ.continuous, ρ.source, ρ.target, HomotopyWith.ext_of_mem_Ioo fun r t hr ↦ ?_⟩
  have hs := unitInterval.sigmoid_log_div_one_sub (r := unitInterval.symm r)
    (by simpa using hr.2) (by simpa using hr.1)
  obtain ⟨s, rfl⟩ : ∃ s, r = unitInterval.symm (unitInterval.sigmoid s) :=
    ⟨_, by rw [hs, unitInterval.symm_symm]⟩
  rw [cylinderLoopHomotopy_apply_symm_sigmoid, HomotopyWith.reparamTime_apply,
    rotationHomotopy_apply, rotationCylinder_apply]
  simp [ρ, χ, Path.symm_apply]

end Cylinder

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : ℝ → M}

/-- The rotation cylinder of a smooth curve is smooth. -/
theorem contMDiff_rotationCylinder
    (hf : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) f) (θ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (rotationCylinder f θ) :=
  hf.comp (contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst.neg).mul
    contDiff_const)).contMDiff

/-- A two-form vanishes on the two coordinate derivatives of a rotation cylinder, which are both
multiples of the velocity of the curve. -/
theorem apply_mfderiv_rotationCylinder_eq_zero (σ : RoughForm I M ℝ 2)
    (hf : MDifferentiable 𝓘(ℝ) I f) (θ : ℝ) (z : ℝ × ℝ) :
    σ (rotationCylinder f θ z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (rotationCylinder f θ) z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (rotationCylinder f θ) z (0, 1)] = 0 := by
  let g (z : ℝ × ℝ) : ℝ := z.2 + Real.smoothTransition (-z.1) * θ
  have hg : Differentiable ℝ g := (contDiff_snd.add ((Real.smoothTransition.contDiff.comp
    contDiff_fst.neg).mul contDiff_const) : ContDiff ℝ 1 g).differentiable one_ne_zero
  have h (w : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I (rotationCylinder f θ) z w =
      (fderiv ℝ g z w • mfderiv 𝓘(ℝ) I f (g z) (1 : ℝ) : E) := by
    have hL (L : ℝ →L[ℝ] E) (r : ℝ) : L r = r • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L w)
      ((hf (g z)).hasMFDerivAt.comp z (hg z).hasFDerivAt.hasMFDerivAt).mfderiv).trans
      (hL (mfderiv 𝓘(ℝ) I f (g z)) (fderiv ℝ g z w))
  have h₀ (L : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : ℝ) (v : E) : L ![a • v, b • v] = 0 := by
    have e : ![a • v, b • v] = fun i ↦ ![a, b] i • ![v, v] i := by
      ext i
      fin_cases i <;> rfl
    rw [e, L.map_smul_univ, L.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide), smul_zero]
  exact (congrArg₂ (fun v w : E ↦ σ (rotationCylinder f θ z) ![v, w]) (h _) (h _)).trans
    (h₀ _ _ _ _)

end Smooth

namespace Floer.SphericalCapClass

/-- **Rotating a cap class is lifting it along the rotation cylinder.** -/
theorem transportAlong_cylinderLoopHomotopy_rotationCylinder {X : Type} [TopologicalSpace X]
    {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) →+ ℤ}
    {x y : X} {f : ℝ → X} {γ : Path x x} {γ' : Path y y} {θ : ℝ} (hf : Continuous f)
    (hp : Periodic f 1) (hγ : ∀ t : 𝕀, γ t = f t) (hγ' : ∀ t : 𝕀, γ' t = f (t + θ))
    (q : SphericalCapClass ω c γ) :
    transportAlong (cylinderLoopHomotopy (continuous_rotationCylinder hf θ)
        (rotationCylinder_zero_eq_one hp θ)
        (tendsto_cylinderLoops_rotationCylinder_atBot hf θ hγ')
        (tendsto_cylinderLoops_rotationCylinder_atTop hf θ hγ)) q =
      transportAlong (rotationHomotopy hf hp θ hγ hγ') q := by
  obtain ⟨r, hr, hr₀, hr₁, h⟩ :=
    exists_cylinderLoopHomotopy_rotationCylinder_eq_reparamTime hf hp hγ hγ'
  rw [h, transportAlong_reparamTime]

/-! ### The area and the action of a rotated cap class -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {x y : M} {f : ℝ → M} {γ : Path x x} {γ' : Path y y} {θ : ℝ}

/-- **Rotating a cap class does not change its area.** -/
theorem area_transportAlong_rotationHomotopy (hf : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hp : Periodic f 1) (hγ : ∀ t : 𝕀, γ t = f t) (hγ' : ∀ t : 𝕀, γ' t = f (t + θ))
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hω' : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h : ∃ v, IsSmoothBasedCap I γ v) (h' : ∃ v, IsSmoothBasedCap I γ' v)
    (q : SphericalCapClass ω c γ) :
    area hσ hdσ hω' h' (transportAlong (rotationHomotopy hf.continuous hp θ hγ hγ') q) =
      area hσ hdσ hω h q := by
  have hθ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) fun t ↦ f (t + θ) :=
    hf.comp (contDiff_id.add contDiff_const).contMDiff
  have h₀ (z : ℝ × ℝ) := apply_mfderiv_rotationCylinder_eq_zero σ (hf.mdifferentiable (by simp)) θ z
  rw [← transportAlong_cylinderLoopHomotopy_rotationCylinder hf.continuous hp hγ hγ',
    area_transportAlong_cylinderLoopHomotopy_eq_add_setIntegral
      (contMDiff_rotationCylinder hf θ) (rotationCylinder_add_one hp θ)
      (tendsto_cylinderLoops_rotationCylinder_atBot hf.continuous θ hγ')
      (tendsto_cylinderLoops_rotationCylinder_atTop hf.continuous θ hγ)
      (HasLoopLimit.of_forall_lt (a := 1) hθ (hp.add_const θ) fun s t hs ↦
        rotationCylinder_of_le_neg_one f θ (by linarith) t)
      (HasLoopLimit.of_forall_lt (a := 0) hf hp fun s t hs ↦
        rotationCylinder_of_nonneg f θ hs.le t) hω' hω h' h (by simp only [h₀]; exact
          integrableOn_zero) q]
  simp only [h₀, integral_zero, add_zero]

/-- **Rotating a cap class does not change its action.** Let `Ham` be a Hamiltonian of period one in
time and `Ham'(t) = Ham(t + θ)`. The action for `Ham'` of a cap class of the loop `t ↦ f t` rotated
by `θ` is its action for `Ham`. -/
theorem action_transportAlong_rotationHomotopy
    (hf : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hp : Periodic f 1) (hγ : ∀ t : 𝕀, γ t = f t) (hγ' : ∀ t : 𝕀, γ' t = f (t + θ))
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hω' : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    {Ham Ham' : ℝ → M → ℝ} (hHam : Periodic Ham 1) (hHam' : ∀ t, Ham' t = Ham (t + θ))
    (h : ∃ v, IsSmoothBasedCap I γ v) (h' : ∃ v, IsSmoothBasedCap I γ' v)
    (q : SphericalCapClass ω c γ) :
    action hσ hdσ hω' Ham' h' (transportAlong (rotationHomotopy hf.continuous hp θ hγ hγ') q) =
      action hσ hdσ hω Ham h q := by
  -- The Hamiltonian term is the integral of a `1`-periodic function over a shifted period.
  have hper : Periodic (fun t ↦ Ham t (f t)) 1 := fun t ↦ by simp only [hHam t, hp t]
  have h₁ : ∫ t in (0 : ℝ)..1, Ham' t (γ'.extend t) = ∫ t in (0 : ℝ)..1, Ham (t + θ) (f (t + θ)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [γ'.extend_apply ht, hHam', hγ']
  have h₂ : ∫ t in (0 : ℝ)..1, Ham t (γ.extend t) = ∫ t in (0 : ℝ)..1, Ham t (f t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [γ.extend_apply ht, hγ]
  rw [action_eq_neg_area_add, action_eq_neg_area_add,
    area_transportAlong_rotationHomotopy hf hp hγ hγ' hω hω' h h', h₁, h₂,
    intervalIntegral.integral_comp_add_right (fun t ↦ Ham t (f t)) θ, zero_add, add_comm 1 θ,
    hper.intervalIntegral_add_eq θ 0, zero_add]

end Floer.SphericalCapClass

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Rotation
public import TauCeti.Topology.Homotopy.RotationCylinder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Area

/-!
# The cylinder of a rotation, and the action of a rotated cap

Let `f` be a `1`-periodic curve in `M`. Rotating the loop `t ↦ f t` by `θ` glues to its caps the
annulus of the loops `t ↦ f (t + s θ)`, `0 ≤ s ≤ 1` (`TauCeti.rotationHomotopy`), which is swept
out by the rotation cylinder `u(s, t) = f (t + χ(s) θ)` (`TauCeti.rotationCylinder`). Lifting cap
classes along this cylinder is rotating them
(`TauCeti.Floer.SphericalCapClass.transportAlong_cylinderLoopHomotopy_rotationCylinder`), so what is
known about caps lifted along cylinders applies to rotations.

The rotation cylinder of a smooth curve runs inside the curve, so its differential has rank at most
one and every two-form pulls back to zero along it. Hence rotating a cap class does not change its
area (`TauCeti.Floer.SphericalCapClass.area_transportAlong_rotationHomotopy`). For a Hamiltonian of
period one in time, the Hamiltonian term of the action is the integral of a periodic function over
a shifted period, so the action of a cap class for `H(t)` is the action of the rotated cap class
for `H(t + θ)` (`TauCeti.Floer.SphericalCapClass.action_transportAlong_rotationHomotopy`).

## Main results

* `TauCeti.apply_mfderiv_rotationCylinder_eq_zero`: every two-form vanishes on the derivatives of
  the rotation cylinder of a smooth curve.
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

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : ℝ → M}

/-- The rotation cylinder of a smooth curve is smooth. -/
theorem contMDiff_rotationCylinder
    (hf : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) f) (θ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (rotationCylinder f θ) := by
  rw [rotationCylinder_eq_comp]
  exact hf.comp (contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst.neg).mul
    contDiff_const)).contMDiff

/-- A two-form vanishes on any two derivatives of a rotation cylinder, which are both multiples of
the velocity of the curve. -/
theorem apply_mfderiv_rotationCylinder_eq_zero (σ : RoughForm I M ℝ 2)
    (hf : MDifferentiable 𝓘(ℝ) I f) (θ : ℝ) (z v w : ℝ × ℝ) :
    σ (rotationCylinder f θ z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (rotationCylinder f θ) z v,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (rotationCylinder f θ) z w] = 0 := by
  let g (z : ℝ × ℝ) : ℝ := z.2 + Real.smoothTransition (-z.1) * θ
  have hg : Differentiable ℝ g := (contDiff_snd.add ((Real.smoothTransition.contDiff.comp
    contDiff_fst.neg).mul contDiff_const) : ContDiff ℝ 1 g).differentiable one_ne_zero
  -- The pullback along `f ∘ g` factors through the pullback along the curve `f`, a two-form on
  -- the line, which is zero.
  rw [rotationCylinder_eq_comp]
  refine (mpullback_apply_pair _ σ z v w).symm.trans ?_
  rw [mpullback_comp_apply_of_hasFDerivAt (hg z).hasFDerivAt (hf _),
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (mpullback 𝓘(ℝ) I f σ (g z)) (by simp)]
  rfl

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
        (apply_mk_zero_eq_apply_mk_one (rotationCylinder_add_one hp θ))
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
  have h₀ (z : ℝ × ℝ) :=
    apply_mfderiv_rotationCylinder_eq_zero σ (hf.mdifferentiable (by simp)) θ z (1, 0) (0, 1)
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

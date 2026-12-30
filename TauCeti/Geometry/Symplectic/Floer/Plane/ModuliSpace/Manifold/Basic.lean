/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Velocity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Homotopy.AddCircle

/-!
# Floer planes in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `p` be a PSS plane with end
sign `ε = ±1` and end lift `φ(s, t) = exp (2π ε (s + i t))`. Let `H` be a smooth Hamiltonian of
period one, let `K` be a smooth perturbation on `ℂ × M` which is `H(t) dt` far out on the end, and
let `J(z, ·)` be a smooth family of almost complex structures tamed by `ω` which far out on the end
is a family `J_e(t)`. For instance, `K` is the perturbation `TauCeti.Floer.PSSPlane.perturbation` of
`H`, or a perturbation of it over a compact part of the plane, as used to achieve transversality.

A **Floer plane** with asymptotic loop `x` is a solution `u : ℂ → M` of the Floer equation
`(du - X_K)^{0,1} = 0` with finite energy, whose loops `t ↦ u(φ(ε s, t))` converge to `x`
(`TauCeti.SmoothTwoForm.IsFloerPlane`). The Piunikhin–Salamon–Schwarz maps count these planes, and
the unit of the pair-of-pants product counts those of the negative plane.

Floer planes are smooth, and at the end they converge to `x` with their derivatives, so that `x` is
a one-periodic orbit of `H`. Nothing about the derivatives of `u` is part of the definition. The
orbit is always contractible, since the plane caps it. It need not be nondegenerate, and there is no
condition on the class of `ω`.
The end of the plane `p` is read through `TauCeti.Floer.PSSPlane.endLoopMap`, for which `x` is an
orbit of `H` itself, run forwards, on both planes. The proof reads it instead as the end of the
positive plane for the Hamiltonian `ε H(ε t)`, where it is a Floer half-cylinder, and applies the
asymptotics of `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Velocity`.

The corresponding definition for a symplectic vector space, for planes in a given subset, is
`TauCeti.SymplecticForm.IsFloerPlane`, and that for the pair of pants is
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPlane ω p K J x u`: `u` is a Floer plane with asymptotic loop `x`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPlane`:

* `contMDiff`: Floer planes are smooth.
* `mem_periodicSolutions`: the asymptotic loop is a one-periodic orbit.
* `mem_contractiblePeriodicSolutions`: this orbit is contractible.
* `tendsto_tangentBundle_mfderiv` and `hasLoopLimit`: the convergence at the end holds in `C¹`.
* `tendsto_curveVelocity_fst`: `∂ₛu → 0` along the end, which is the condition on the end in the
  Fredholm theory of the linearized Floer operator along `u`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the asymptotics of finite-energy solutions.
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart realChart_mk contDiff_realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- **Floer planes.** The map `u : ℝ × ℝ → M` of the plane, in the real coordinates of `ℂ`, is a
Floer plane with asymptotic loop `x`, for the PSS plane `p`, the perturbation `K` and the almost
complex structures `J(z, ·)`, if it is `C¹`, solves the Floer equation `(du - X_K)^{0,1} = 0`, and
has finite energy, and if the loops `t ↦ u(φ(ε s, t))` along the end of `p` converge to `x` as
`s → ∞`, locally uniformly in `t`. If `K = H(t) dt` far out on the end, then `x` is an orbit of `H`
(`TauCeti.SmoothTwoForm.IsFloerPlane.mem_periodicSolutions`). -/
structure IsFloerPlane (ω : SmoothTwoForm I M) (p : PSSPlane) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x : ℝ → M)
    (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹`. -/
  contMDiff_one : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u
  /-- The map solves the Floer equation, `(du - X_K)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap
  /-- The energy density is integrable over the plane. -/
  integrable : Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)
  /-- The loops along the end converge to the asymptotic loop, locally uniformly in `t`. -/
  tendsto : ∀ t, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 t) (𝓝 (x t))

namespace IsFloerPlane

variable {ω : SmoothTwoForm I M} {p : PSSPlane} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x y : ℝ → M}
  {u : ℝ × ℝ → M}

/-- The asymptotic loop of a Floer plane is unique. -/
theorem asymptotic_unique [T2Space M] (hu : IsFloerPlane ω p K J x u)
    (hu' : IsFloerPlane ω p K J y u) : x = y :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto t) (hu'.tendsto t)

/-- The energy density of a Floer plane is nonnegative at every point `z` where the structure
`J z (u z)` is tamed by the form. -/
theorem floerEnergyDensity_nonneg (hu : IsFloerPlane ω p K J x u) (hω : ω.IsNondegenerate)
    (z : ℝ × ℝ) (hJt : (hω.symplecticFormAt (u z)).Tames (J z (u z))) :
    0 ≤ ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z :=
  SmoothTwoForm.floerEnergyDensity_nonneg hω hJt (hu.isComplexLinearMap z)

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Floer planes are smooth**, for smooth `K` and `J`, by elliptic regularity. -/
theorem contMDiff (hu : IsFloerPlane ω p K J x u) (hω : ω.IsNondegenerate)
    (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u :=
  have hX (v : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (U := univ) (fun z _ x ↦ hK v (z, x)) α
  contMDiffOn_univ.1 <| ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ hJ
    (hX 1) (hX Complex.I) hu.contMDiff_one.contMDiffOn fun z _ ↦ hu.isComplexLinearMap z

section End

variable {H : ℝ → M → ℝ} {T₀ : ℝ}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hω : ω.IsNondegenerate)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)

omit [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The end structures of a plane, read with the time of the end of the positive plane: they are
the structures of `J` along a circle far out on the end. -/
private theorem apply_realChart_positive
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    J (realChart positive.cylindricalEndLift ζ) = Jₑ (p.endSign * ζ.2) := by
  have h : realChart positive.cylindricalEndLift ζ =
      realChart p.cylindricalEndLift (p.endSign * ζ.1, p.endSign * ζ.2) :=
    (p.realChart_positive_cylindricalEndLift_eq ζ.1 ζ.2).trans (realChart_mk _ _ _).symm
  rw [h]
  exact funext <| hJe (p.endSign * ζ.1, p.endSign * ζ.2)
    (by rwa [← mul_assoc, endSign_mul_endSign, one_mul])

include hω hK hKH hH hHs hJ hJt hJe

omit hJt hJe in
/-- On some half-cylinder `s > a`, the end of a Floer plane read in the end coordinates of the
positive plane is smooth, solves the Floer equation for the Hamiltonian `ε H(ε t)` and the
structures of `J` there, and has a finite energy integral. -/
private theorem exists_halfCylinder_lintegral (hu : IsFloerPlane ω p K J x u) :
    ∃ a : ℝ, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ realChart positive.cylindricalEndLift)
        (Ioi a ×ˢ univ) ∧
      (∀ z : ℝ × ℝ, a < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart positive.cylindricalEndLift z)
          ((u ∘ realChart positive.cylindricalEndLift) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w y ↦ p.endSign * H (p.endSign * w.2) y)
          (u ∘ realChart positive.cylindricalEndLift) z).toLinearMap) ∧
      ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w y ↦ p.endSign * H (p.endSign * w.2) y)
        (u ∘ realChart positive.cylindricalEndLift) z) ≠ ⊤ := by
  -- Beyond the radius `r` the perturbation is that of the positive plane for `ε H(ε t)`.
  set r := Real.exp (2 * Real.pi * max T₀ 2)
  let L : ℂ → M → ℂ →L[ℝ] ℝ := positive.perturbation fun t x ↦ p.endSign * H (p.endSign * t) x
  have hKv (v : ℂ) (z : ℝ × ℝ) (hz : r < ‖equivRealProdCLM.symm z‖) :
      (fun x ↦ K (equivRealProdCLM.symm z) x v) = fun x ↦ L (equivRealProdCLM.symm z) x v := by
    rw [p.eq_perturbation_of_exp_le_norm hKH le_rfl hz.le, p.perturbation_eq_positive]
  have hmeas : MeasurableSet {z : ℝ × ℝ | r < ‖equivRealProdCLM.symm z‖} :=
    (isOpen_lt continuous_const equivRealProdCLM.symm.continuous.norm).measurableSet
  obtain ⟨a, -, h₁, -, h₃, h₄⟩ := ω.exists_halfCylinder_comp_realChart_positive (n := (⊤ : ℕ∞))
    (by simp) (p.periodic_endSign_mul hH)
    ((contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs).of_le (by simp)) (r := r)
    (hu.contMDiff hω hK hJ).contMDiffOn (fun z ↦ J z (u z))
    (fun z hz ↦ by
      rw [← ω.perturbedMFDeriv_congr_perturbation (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
        (Ks' := fun z x ↦ L (equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ L (equivRealProdCLM.symm z) x Complex.I) u (hKv 1 z hz)
        (hKv Complex.I z hz)]
      exact hu.isComplexLinearMap z)
    (by
      rw [← setLIntegral_congr_fun hmeas fun z hz ↦ congrArg ENNReal.ofReal <|
        ω.floerEnergyDensity_congr_perturbation (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
          (Ks' := fun z x ↦ L (equivRealProdCLM.symm z) x 1)
          (Kt' := fun z x ↦ L (equivRealProdCLM.symm z) x Complex.I) u (hKv 1 z hz)
          (hKv Complex.I z hz)]
      exact ((setLIntegral_le_lintegral _ _).trans_lt hu.integrable.lintegral_lt_top).ne)
  exact ⟨a, h₁, fun z hz ↦ h₃ z ⟨hz, mem_univ _⟩, h₄⟩

/-- The end of a Floer plane, read in the end coordinates of the positive plane, is a smooth Floer
half-cylinder with finite energy, for the Hamiltonian `ε H(ε t)` and the structures `J_e(ε t)`. -/
private theorem exists_halfCylinder (hu : IsFloerPlane ω p K J x u) :
    ∃ a b : ℝ, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ realChart positive.cylindricalEndLift)
        (Ioi a ×ˢ univ) ∧
      (∀ z : ℝ × ℝ, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jₑ (p.endSign * z.2) ((u ∘ realChart positive.cylindricalEndLift) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w y ↦ p.endSign * H (p.endSign * w.2) y)
          (u ∘ realChart positive.cylindricalEndLift) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w y ↦ p.endSign * H (p.endSign * w.2) y)
        (u ∘ realChart positive.cylindricalEndLift)) (Ici b ×ˢ Ico 0 1) := by
  have hHs' := contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs
  obtain ⟨a, h₁, h₃, h₄⟩ := hu.exists_halfCylinder_lintegral hω hK hKH hH hHs hJ
  -- Beyond the height `T₀` the structures are `J_e(ε t)`.
  have hfl (z : ℝ × ℝ) (hza : a < z.1) (hzT : T₀ ≤ z.1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jₑ (p.endSign * z.2) ((u ∘ realChart positive.cylindricalEndLift) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w y ↦ p.endSign * H (p.endSign * w.2) y)
          (u ∘ realChart positive.cylindricalEndLift) z).toLinearMap := by
    have h := h₃ z hza
    rwa [apply_realChart_positive hJe hzT] at h
  refine ⟨a, max a T₀ + 1, h₁, fun z hz ↦ hfl z
    ((le_max_left _ _).trans_lt ((lt_add_one _).trans_le hz))
    ((le_max_right _ _).trans ((lt_add_one _).le.trans hz)), ?_⟩
  -- The energy density is continuous and nonnegative on the open half-strip, with finite integral.
  have hX {F : ℝ × ℝ → M → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry F))
      (S : Set (ℝ × ℝ)) : ContinuousOn (fun q : (ℝ × ℝ) × M ↦
        (⟨q.2, ω.hamiltonianVectorField (F q.1) q.2⟩ : TangentBundle I M)) (S ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hF).continuous.continuousOn
  have hS : IsOpen (Ioi (max a T₀) ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
  have hsub : Ioi (max a T₀) ×ˢ Ioo (0 : ℝ) 1 ⊆ Ioi a ×ˢ Icc 0 1 :=
    prod_mono (Ioi_subset_Ioi (le_max_left _ _)) Ioo_subset_Icc_self
  have hfin := ((lintegral_mono_set hsub).trans_lt (lt_top_iff_ne_top.2 h₄)).ne
  refine (ω.integrableOn_and_setIntegral_floerEnergyDensity_le hS subset_rfl
    ((h₁.of_le (by simp)).mono (hsub.trans (prod_mono_right (subset_univ _))))
    (hX contMDiff_const _) (hX ((hHs'.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).of_le (by simp)) _) (fun z hz ↦ ?_) ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hfin).ge).1.mono_set_ae
      (Ici_prod_Ico_ae_le_Ioi_prod_Ioo (lt_add_one _) 0 1)
  have hz₁ := max_lt_iff.1 (mem_Ioi.1 hz.1)
  refine SmoothTwoForm.floerEnergyDensity_nonneg hω ?_ (hfl z hz₁.1 hz₁.2.le)
  rw [← apply_realChart_positive hJe hz₁.2.le]
  exact hJt _ _

variable [T2Space M] [CompactSpace M]

/-- The end of a Floer plane read in the end coordinates of the positive plane: the loop
`t ↦ x(ε t)` is an orbit of `ε H(ε t)`, and the derivatives converge to those of the stationary
cylinder over it. -/
private theorem asymptotics_aux (hu : IsFloerPlane ω p K J x u) :
    (fun t ↦ x (p.endSign * t)) ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField fun y ↦ p.endSign * H (p.endSign * t) y) 1 ∧
      ∀ (t : ℝ) (w : ℝ × ℝ), Tendsto (fun z ↦
          (⟨u (realChart positive.cylindricalEndLift z), mfderiv 𝓘(ℝ, ℝ × ℝ) I
            (u ∘ realChart positive.cylindricalEndLift) z w⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 t)
        (𝓝 ⟨x (p.endSign * t), w.2 • ω.hamiltonianVectorField
          (fun y ↦ p.endSign * H (p.endSign * t) y) (x (p.endSign * t))⟩) := by
  obtain ⟨a, b, h₁, h₂, h₃⟩ := hu.exists_halfCylinder hω hK hKH hH hHs hJ hJt hJe
  have hHs' := (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs).of_le (m := 3) (by simp)
  have hJₑ : (fun t ↦ Jₑ (p.endSign * t)) =
      fun t ↦ J (realChart positive.cylindricalEndLift (T₀, t)) :=
    funext fun t ↦ (apply_realChart_positive hJe (ζ := (T₀, t)) le_rfl).symm
  have hJₑs (α : M) : ContDiffOn ℝ 2 (almostComplexInChartAt I α fun t ↦ Jₑ (p.endSign * t))
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_end ((hJ α).of_le (by simp)) fun s t y hs ↦
      congrFun (apply_realChart_positive hJe (ζ := (s, t)) hs) y
  have hJₑt (t : ℝ) (y : M) : (hω.symplecticFormAt y).Tames (Jₑ (p.endSign * t) y) := by
    rw [congrFun hJₑ t]
    exact hJt _ _
  have hJₑp : Periodic (fun t ↦ Jₑ (p.endSign * t)) 1 := fun t ↦ by
    simp only [congrFun hJₑ, realChart_cylindricalEndLift_add_one]
  have hper (s t : ℝ) : (u ∘ realChart positive.cylindricalEndLift) (s, t + 1) =
      (u ∘ realChart positive.cylindricalEndLift) (s, t) := by
    simp only [comp_apply, realChart_cylindricalEndLift_add_one]
  have hx (t : ℝ) : Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (x (p.endSign * t))) := by
    refine ((hu.tendsto (p.endSign * t)).comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := p.endSign * t)))).congr fun s ↦ ?_
    simp only [comp_apply, id_eq, endLoopMap_apply, realChart_positive_cylindricalEndLift_eq p]
  exact ⟨hω.mem_periodicSolutions_of_floer_of_tendsto_atTop hHs' (p.periodic_endSign_mul hH) hJₑs
      hJₑt hJₑp h₁ hper h₂ h₃ hx,
    hω.tendsto_tangentBundle_mfderiv_atTop_of_floer hHs' (p.periodic_endSign_mul hH) hJₑs hJₑt
      hJₑp h₁ hper h₂ h₃ hx⟩

/-- **The asymptotic loop of a Floer plane is an orbit.** For the positive and the negative plane
alike it is a one-periodic orbit of the Hamiltonian `H` of the end. -/
theorem mem_periodicSolutions (hu : IsFloerPlane ω p K J x u) :
    x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  have h := p.mem_periodicSolutions_comp_endSign_mul
    (hu.asymptotics_aux hω hK hKH hH hHs hJ hJt hJe).1
  simpa only [← mul_assoc, endSign_mul_endSign, one_mul] using h

/-- **The asymptotic orbit of a Floer plane is contractible**, since the plane caps it. So the
restriction to contractible orbits in the energy and index formulas excludes no Floer plane. -/
theorem mem_contractiblePeriodicSolutions (hu : IsFloerPlane ω p K J x u) :
    x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  have h := hu.mem_periodicSolutions hω hK hKH hH hHs hJ hJt hJe
  have hper := periodic_of_mem_periodicSolutions h
  have hcont := continuous_of_mem_periodicSolutions h
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine TauCeti.mem_contractiblePeriodicSolutions.2
    ⟨h, (hper.exists_nullhomotopic_iff_loop_homotopic_refl hcont 0).2 ?_⟩
  exact RawCap.nonempty_iff.1 ⟨p.rawCap hu.contMDiff_one.continuous fun t ↦ by
    simpa using hu.tendsto t⟩

/-- **Floer planes converge to their orbits in `C¹`.** Along the end of a Floer plane `u` in a
closed manifold, the derivatives of the end loops `v(s, t) = u(φ(ε s, t))` converge in the tangent
bundle to those of the stationary cylinder over the orbit `x`: `dv(s, t) w → w₂ X_{H_t}(x(t))` for
`w = (w₁, w₂)`, jointly as `s → ∞` and in `t`. By definition only the loops of `u` converge, in
`C⁰`. -/
theorem tendsto_tangentBundle_mfderiv (hu : IsFloerPlane ω p K J x u) (t : ℝ) (w : ℝ × ℝ) :
    Tendsto (fun z ↦ (⟨p.endLoopMap u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (p.endLoopMap u) z w⟩ :
        TangentBundle I M)) (atTop ×ˢ 𝓝 t)
      (𝓝 ⟨x t, w.2 • ω.hamiltonianVectorField (H t) (x t)⟩) := by
  -- The end loops are the reading on the positive plane at the time `ε t`.
  let S : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (p.endSign • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hS (z : ℝ × ℝ) : S z = (z.1, p.endSign * z.2) := rfl
  have hv : p.endLoopMap u = (u ∘ realChart positive.cylindricalEndLift) ∘ S := funext fun z ↦ by
    rw [endLoopMap_apply, comp_apply, comp_apply, hS, realChart_positive_cylindricalEndLift_eq p,
      ← mul_assoc, endSign_mul_endSign, one_mul]
  have hd : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ realChart positive.cylindricalEndLift) :=
    hu.contMDiff_one.comp (contDiff_realChart positive.contDiff_cylindricalEndLift).contMDiff
  have hT : Tendsto S (atTop ×ˢ 𝓝 t) (atTop ×ˢ 𝓝 (p.endSign * t)) :=
    tendsto_fst.prodMk ((tendsto_const_nhds.mul tendsto_id).comp tendsto_snd)
  have h := ((hu.asymptotics_aux hω hK hKH hH hHs hJ hJt hJe).2 (p.endSign * t) (S w)).comp hT
  have hlim : (S w).2 • ω.hamiltonianVectorField
      (fun y ↦ p.endSign * H (p.endSign * (p.endSign * t)) y)
        (x (p.endSign * (p.endSign * t))) =
      w.2 • ω.hamiltonianVectorField (H (p.endSign * (p.endSign * t)))
        (x (p.endSign * (p.endSign * t))) := by
    have hmul (f : M → ℝ) (y : M) : ω.hamiltonianVectorField (fun y ↦ p.endSign * f y) y =
        p.endSign • ω.hamiltonianVectorField f y := by
      simpa only [Pi.smul_def, smul_eq_mul] using ω.hamiltonianVectorField_const_smul p.endSign y
    rw [hmul, smul_smul, hS, mul_right_comm, endSign_mul_endSign, one_mul]
  rw [hlim, ← mul_assoc, endSign_mul_endSign, one_mul] at h
  refine h.congr fun z ↦ ?_
  rw [hv]
  refine congrArg (Bundle.TotalSpace.mk' E _) ?_
  rw [mfderiv_comp z ((hd _).mdifferentiableAt one_ne_zero) S.mdifferentiableAt,
    ContinuousLinearMap.mfderiv_eq]
  exact (ContinuousLinearMap.comp_apply _ _ _).symm

/-- The end loops of a Floer plane converge in `C¹` to its asymptotic orbit. -/
theorem hasLoopLimit (hu : IsFloerPlane ω p K J x u) : HasLoopLimit I (p.endLoopMap u) x :=
  .of_mem_periodicSolutions (a := 0) (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs)
    (hu.mem_periodicSolutions hω hK hKH hH hHs hJ hJt hJe)
    (p.contMDiff_endLoopMap hu.contMDiff_one).contMDiffOn fun t ↦ by
      simpa only [one_smul] using
        hu.tendsto_tangentBundle_mfderiv hω hK hKH hH hHs hJ hJt hJe t (0, 1)

/-- **`∂ₛu → 0` along the end of a Floer plane.** The velocities of the curves `s ↦ u(φ(s, t))`
along the end converge in the tangent bundle to zero over the orbit `x`, jointly as `ε s → ∞` and
in `t`. This is the condition on the end in the Fredholm theory of the linearized Floer operator
along `u`. -/
theorem tendsto_curveVelocity_fst (hu : IsFloerPlane ω p K J x u) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (realChart p.cylindricalEndLift (p.endSign * z.1, z.2)), Manifold.curveVelocity I
          (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) (p.endSign * z.1)⟩ :
            TangentBundle I M)) (atTop ×ˢ 𝓝 t) (𝓝 ⟨x t, 0⟩) := by
  have h := hu.tendsto_tangentBundle_mfderiv hω hK hKH hH hHs hJ hJt hJe t (p.endSign, 0)
  rw [zero_smul] at h
  refine h.congr fun z ↦ ?_
  -- The curve is `s ↦ v(ε s, t)` for the end loops `v`.
  let c : ℝ → ℝ × ℝ := fun s ↦ (p.endSign * s, z.2)
  have hc : (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) = p.endLoopMap u ∘ c :=
    funext fun s ↦ by
      rw [comp_apply, endLoopMap_apply, ← mul_assoc, endSign_mul_endSign, one_mul, realChart_mk]
  have hcz : c (p.endSign * z.1) = z := by
    simp only [c, ← mul_assoc, endSign_mul_endSign, one_mul]
  have hcd : HasDerivAt c (p.endSign, 0) (p.endSign * z.1) := by
    simpa only [mul_one, id_eq] using HasDerivAt.prodMk
      ((hasDerivAt_id (p.endSign * z.1)).const_mul p.endSign)
      (hasDerivAt_const (p.endSign * z.1) z.2)
  have hvel := ((p.contMDiff_endLoopMap hu.contMDiff_one (c (p.endSign * z.1))).mdifferentiableAt
    one_ne_zero).curveVelocity_comp_mfderiv hcd
  calc (⟨p.endLoopMap u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (p.endLoopMap u) z (p.endSign, 0)⟩ :
        TangentBundle I M)
      = ⟨p.endLoopMap u (c (p.endSign * z.1)), mfderiv 𝓘(ℝ, ℝ × ℝ) I (p.endLoopMap u)
          (c (p.endSign * z.1)) (p.endSign, 0)⟩ := by rw [hcz]
    _ = ⟨(p.endLoopMap u ∘ c) (p.endSign * z.1),
          Manifold.curveVelocity I (p.endLoopMap u ∘ c) (p.endSign * z.1)⟩ :=
        congrArg (Bundle.TotalSpace.mk' E _) hvel.symm
    _ = _ := congrArg (fun γ : ℝ → M ↦
        (⟨γ (p.endSign * z.1), Manifold.curveVelocity I γ (p.endSign * z.1)⟩ :
          TangentBundle I M)) hc.symm

end End

end IsFloerPlane

end TauCeti.SmoothTwoForm

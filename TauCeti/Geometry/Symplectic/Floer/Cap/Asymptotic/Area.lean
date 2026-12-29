/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The area of a cap lifted along a convergent end

Let `u : ℝ × ℝ → M` be a smooth map of period one in its second coordinate into a compact
manifold, such as the end of a Floer cylinder, of a pair of pants or of a PSS plane read in end
coordinates. Its loops `t ↦ u (s, t)` along `s ∈ [0, ∞)` trace a free homotopy of loops `F` from
its loop `γ₀` at height `0` to its asymptotic loop `γ₁` (`TauCeti.asymptoticLoopHomotopy` of `u`
clamped at the height `0`), and caps of `γ₀` lift along `F` to caps of `γ₁`
(`TauCeti.Floer.RawCap.transportAlong`). For a free homotopy given by a smooth map of the square,
lifting changes the area of a cap by minus the integral of the closed two-form over the square
(`TauCeti.Floer.RawCap.area_transportAlong_of_forall_apply_eq`). The same holds for the
half-infinite cylinder, so that areas of cap classes of asymptotic orbits are integrals over the
ends of the maps that reach them: `TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit`
proves it as a limit, and this file derives its integrable forms.

**The hypothesis.** The loops converge in `C¹` to a smooth loop
(`TauCeti.Floer.HasLoopLimit`): their points and velocities converge in the tangent bundle of `M`.
No chart is involved, so this covers ends cut along a circle which lies in no chart. A Floer
solution at a nondegenerate orbit, whose exponential convergence
(`IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`, in the
namespace `TauCeti.SmoothTwoForm`) is read through a symplectic chart, satisfies it by
`TauCeti.Floer.HasLoopLimit.of_partialDiffeomorph`. The convergence of the velocities is what
controls the area swept out between the loops of `u`
and `γ₁`, which `C⁰` convergence of loops of unbounded length does not.

**The results.** For a closed `C¹` two-form `φ`, if `γ₀` and `γ₁` have smooth based caps, then for
every raw cap `D` of `γ₀` the integrals of `φ` over `u` on `[0, T] × [0, 1]` converge as `T → ∞`,
to the area of `D` minus the area of the lifted cap
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`, proved in
`TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit`). This file derives from it that, if
`u^* φ` is
integrable over the half-cylinder `[0, ∞) × [0, 1]`,

`area (transportAlong F D) = area D - ∫_{[0, ∞) × [0, 1]} u^* φ`

(`TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`), and the same holds for cap
classes (`TauCeti.Floer.SphericalCapClass.area_transportAlong_eq_sub_setIntegral`), since the
rectangles `[0, T] × [0, 1]` exhaust the half-cylinder
(`TauCeti.tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod`).

## Main results

* `TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`,
  `TauCeti.Floer.SphericalCapClass.area_transportAlong_eq_sub_setIntegral`: for an integrable
  pullback, lifting a raw cap or a cap class along `u` subtracts the integral of `φ` over the
  half-cylinder from its area.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the energy of cylinders.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the exponential convergence of Floer trajectories at their
  ends.
-/

public section

noncomputable section

namespace TauCeti.Floer

open Set Filter Function Real MeasureTheory
open scoped Topology _root_.Manifold ContDiff Interval Topology.Homotopy

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

section Main

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {φ : RoughForm I M W 2} {u : ℝ × ℝ → M} {g : ℝ → M} {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}

/-- **The area of a cap lifted along a convergent end**, for an integrable pullback. Let `u` be a
smooth map of the plane of
period one in its second coordinate, into a compact manifold, whose loops converge in `C¹` as
`s → ∞` to a smooth loop (`TauCeti.Floer.HasLoopLimit`). Let `F` be the free homotopy
of loops traced by `u` along `[0, ∞)`, from its loop `γ₀` at height `0` to its asymptotic loop
`γ₁`, and let `φ` be a closed `C¹` two-form, with `u^* φ` integrable over the half-cylinder
`[0, ∞) × [0, 1]`. If both loops have smooth based caps, lifting a raw cap of `γ₀` along `F`
subtracts the integral of `φ` over the half-cylinder from its area. -/
theorem RawCap.area_transportAlong_eq_sub_setIntegral (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hg : HasLoopLimit I u g)
    (hint : IntegrableOn (fun z ↦ φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    RawCap.area φ h₁ (RawCap.transportAlong F D) = RawCap.area φ h₀ D -
      ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have h := tendsto_nhds_unique ((tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod tendsto_id
    measurableSet_Icc hint).congr' ?_)
    (RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hφ hdφ hu hup hg
      F hF h₀ h₁ D)
  · rw [h, sub_sub_cancel]
  · filter_upwards [eventually_ge_atTop 0] with T hT
    rw [id, Icc_prod_Icc]
    exact (hφ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨hT, zero_le_one⟩)

end Main

end TauCeti.Floer

namespace TauCeti.Floer.SphericalCapClass

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped _root_.Manifold Topology.Homotopy

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {g : ℝ → M}
  {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}

/-- **The area of a cap class lifted along a convergent end.** Under the hypotheses of
`TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`, lifting a cap class of the loop of
`u` at height `0` along `u` to its asymptotic loop subtracts the integral of `σ` over the
half-cylinder `[0, ∞) × [0, 1]` from its area. -/
theorem area_transportAlong_eq_sub_setIntegral
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hg : HasLoopLimit I u g)
    (hint : MeasureTheory.IntegrableOn (fun z ↦ σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (Set.Ici 0 ×ˢ Set.Icc 0 1))
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Set.Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (hω₀ : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (q : SphericalCapClass ω c γ₀) :
    area hσ hdσ hω₁ h₁ (transportAlong F q) = area hσ hdσ hω₀ h₀ q -
      ∫ z in Set.Ici 0 ×ˢ Set.Icc 0 1, σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, area_mk, area_mk,
      RawCap.area_transportAlong_eq_sub_setIntegral hσ hdσ hu hup hg hint F hF
        h₀ h₁ D]

end TauCeti.Floer.SphericalCapClass

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Floer equation and the energy on the end of a PSS plane

Let `𝔎` be a perturbation on a PSS plane that is the cylindrical datum `H(t) dt` on the part
`ε s ≥ T₀` of the end, for a period-one Hamiltonian `H` on a symplectic vector space, and let `ψ`
be the end lift `z ↦ exp (2π ε z)` in real coordinates. There the pullback of `𝔎` along `ψ` is
`H(t) dt` (`TauCeti.Floer.PSSPlane.perturbationPullback_realChart_cylindricalEndLift_of_le`), so
the perturbed derivative of `u ∘ ψ` for `H(t) dt` is that of `u` for `𝔎`, read through `ψ`
(`TauCeti.SymplecticForm.perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le`).
This file draws the two consequences on the end: `ψ` carries solutions of the Floer equation of the
plane to solutions of the Floer equation of a cylinder and back, and it preserves the energy. In
particular a map whose end is a one-periodic orbit of `H`, read along `ψ`, solves the Floer
equation of the plane far out on the end and has zero energy there. The passage from the plane to
the cylinder is also stated for a map into a manifold with a smooth two-form.

## Main results

* `TauCeti.Floer.PSSPlane.comp_realChart_negative_cylindricalEndLift` and
  `TauCeti.Floer.PSSPlane.tendstoUniformly_comp_realChart_negative_iff`: a map read along the end
  lift of the negative plane is the reflection `z ↦ -z` of the map read along that of the positive
  plane, so its end loops converge uniformly exactly when those on the positive plane converge to
  the reversed limit.
* `TauCeti.Floer.PSSPlane.tendstoLocallyUniformly_comp_realChart_negative_add`: translates of maps
  read along the end lift of the positive plane that converge in `C¹`, locally uniformly, give
  reflected translates along the end lift of the negative plane converging to the reflected limit.
* `TauCeti.Floer.PSSPlane.periodic_of_tendsto_comp_realChart_cylindricalEndLift`: a pointwise limit
  of the loops of a map along the end of a PSS plane is `1`-periodic.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_cylindricalEndLift`:
  in a manifold with a smooth two-form, a solution of the Floer equation for `𝔎` read along `ψ`
  solves the Floer equation of a cylinder for `H(t) dt` there.
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`:
  a solution `u` of the Floer equation for `𝔎` read along the end lift `ψ` solves the Floer
  equation of a cylinder for the datum `H(t) dt` there.
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift`:
  conversely, if `u ∘ ψ` solves the Floer equation of a cylinder there, then `u` solves the Floer
  equation for `𝔎`, since the derivative of `ψ` is complex linear and onto.
* `TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_eq`
  and `TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_le`:
  the energy of `u ∘ ψ` over a part of `{ε s ≥ T₀}` in a half-open band `t₀ ≤ t < t₀ + 1` is the
  energy of `u` over its image, and over a band `P × [0, 1]` it is at most the energy of `u` over
  any set containing the image.
* `isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift_eq` and
  `setLIntegral_floerEnergyDensity_eq_zero_of_comp_realChart_cylindricalEndLift_eq`, in the
  namespace `TauCeti.SymplecticForm`, and
  `TauCeti.Floer.PSSPlane.mem_of_comp_realChart_cylindricalEndLift_eq`: if `u ∘ ψ` is a
  one-periodic orbit `y` of `H` beyond a height `T ≥ 1`, then on the part `‖w‖ > exp (2π (T + 1))`
  of the plane, `u` solves the Floer equation of the PSS plane given by `H` for every almost
  complex structure, has zero energy, and takes its values on `y`.
* `TauCeti.SymplecticForm.apply_realChart_cylindricalEndLift_eq_of_perturbedFDeriv_eq_zero`: where
  `du = X_𝔎` for the perturbation of the PSS plane given by `H`, the map `u ∘ ψ` does not depend on
  `s`.
* `TauCeti.Floer.PSSPlane.realEndLift`: the end lift `ψ` as a continuous map, which reads continuous
  maps of the plane on the end.
* `TauCeti.Floer.PSSPlane.translationFlow_comp_realEndLift_negative`: the translates of a map read
  on the end of the negative plane are the reflected translates of the map read on the end of the
  positive plane, and `TauCeti.Floer.PSSPlane.tendstoLocallyUniformly_comp_realChart_positive`
  converts limits of such translates.
* `TauCeti.Floer.PSSPlane.contDiff_uncurry_of_forall_eq_smul_endAngularForm`: the Hamiltonian `H`
  is as smooth as `𝔎`, since `H(t)` is the `dt` component of the pullback of `𝔎` along `ψ`.
* `isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero`, in the namespace
  `TauCeti.Floer.PSSPlane`: a solution of the Floer equation of Floer data that on the end are a
  structure `J_e(t)` and the perturbation of the positive PSS plane given by a Hamiltonian `G`,
  read along the end lift, solves the Floer equation of a cylinder for `G`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  ends of the PSS planes as Floer half-cylinders.
-/

public section

open Set Filter Function MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold Topology

namespace TauCeti

namespace Floer.PSSPlane

/-! ### The end of the negative plane -/

/-- A map read in the end lift of the negative plane is the reflection of the map read in the end
lift of the positive plane. -/
theorem comp_realChart_negative_cylindricalEndLift {X : Type*} (f : ℝ × ℝ → X) :
    f ∘ realChart negative.cylindricalEndLift =
      fun z ↦ (f ∘ realChart positive.cylindricalEndLift) (-z) := funext fun z ↦ by
  rw [comp_apply, comp_apply, ← realChart_negative_cylindricalEndLift_neg (-z).1 (-z).2]
  simp

/-- **The end loops of the negative plane, read on the positive plane.** The loops of `f` along the
end of the negative plane converge uniformly to `g` as `s → -∞` exactly when its loops along the end
of the positive plane converge uniformly to `t ↦ g(-t)` as `s → ∞`. -/
theorem tendstoUniformly_comp_realChart_negative_iff {X : Type*} [UniformSpace X] {f : ℝ × ℝ → X}
    {g : ℝ → X} :
    TendstoUniformly (fun s t ↦ (f ∘ realChart negative.cylindricalEndLift) (s, t)) g atBot ↔
      TendstoUniformly (fun s t ↦ (f ∘ realChart positive.cylindricalEndLift) (s, t))
        (fun t ↦ g (-t)) atTop := by
  simp only [tendstoUniformly_atBot_iff_atTop_comp_neg, comp_apply,
    realChart_negative_cylindricalEndLift_neg]

/-- Maps read in the end lift of the positive plane and translated by `(σ_n, 0)` converge to `g` in
`C¹`, locally uniformly, along a filter `l`. Then, read in the end lift of the negative plane and
translated by `(-σ_n, 0)`, they converge to the reflected map `z ↦ g(-z)` in the same sense. -/
theorem tendstoLocallyUniformly_comp_realChart_negative_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → E} {g : ℝ × ℝ → E} {σ : ι → ℝ}
    (h : TendstoLocallyUniformly
      (fun n z ↦ (w n ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0))) g l)
    (hd : TendstoLocallyUniformly
      (fun n z ↦ fderiv ℝ (w n ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0)))
      (fderiv ℝ g) l) :
    TendstoLocallyUniformly
        (fun n z ↦ (w n ∘ realChart negative.cylindricalEndLift) (z + (-σ n, 0)))
        (fun z ↦ g (-z)) l ∧
      TendstoLocallyUniformly
        (fun n z ↦ fderiv ℝ (w n ∘ realChart negative.cylindricalEndLift) (z + (-σ n, 0)))
        (fderiv ℝ fun z ↦ g (-z)) l := by
  have hadd (z : ℝ × ℝ) (s : ℝ) : -(z + (-s, 0)) = -z + (s, 0) := by
    rw [neg_add, Prod.neg_mk (-s), neg_neg, neg_zero]
  refine ⟨(h.comp _ continuous_neg).congr fun n z ↦ ?_, ?_⟩
  · rw [comp_realChart_negative_cylindricalEndLift]
    simp only [comp_apply, hadd]
  · rw [funext (fderiv_comp_neg g)]
    exact (hd.comp _ continuous_neg).neg.congr fun n z ↦ by
      rw [comp_realChart_negative_cylindricalEndLift, fderiv_comp_neg, hadd, Pi.neg_apply,
        Pi.neg_apply, comp_apply]

/-- **The limit of the end loops is periodic.** If the loops `t ↦ u(ψ(s, t))` of a map `u` along the
end lift `ψ` of a PSS plane converge pointwise to `x` along a nontrivial filter, then `x` is
`1`-periodic, as each loop is. -/
theorem periodic_of_tendsto_comp_realChart_cylindricalEndLift {X : Type*}
    [TopologicalSpace X] [T2Space X] (p : PSSPlane) {u : ℝ × ℝ → X} {x : ℝ → X} {l : Filter ℝ}
    [l.NeBot]
    (h : ∀ t, Tendsto (fun s ↦ (u ∘ realChart p.cylindricalEndLift) (s, t)) l (𝓝 (x t))) :
    Periodic x 1 := fun t ↦
  tendsto_nhds_unique (h (t + 1)) <|
    (h t).congr fun s ↦ (periodic_comp_realChart_cylindricalEndLift p u s t).symm

end Floer.PSSPlane

namespace SmoothTwoForm

open Floer Floer.PSSPlane

/-! ### The Floer equation in a manifold -/

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I (⊤ : ℕ∞) M]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ} {u : ℝ × ℝ → M}

/-- **The end of a Floer plane is a Floer half-cylinder.** Let `K` be equal to `H(t) dt` beyond `T₀`
on the end, and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` for the almost complex
structure `J₀` at the image `φ(ζ)` under the end lift of a point `ζ` beyond `T₀`. Then `u ∘ φ`
solves at `ζ` the Floer equation `∂_s v + J₀ (∂_t v - X_{H_t}(v)) = 0` of the cylinder. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_cylindricalEndLift
    (ω : SmoothTwoForm I M) {p : PSSPlane}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart p.cylindricalEndLift ζ))
    (hK : ∀ v : ℂ, MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ K (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y v)
      (u (realChart p.cylindricalEndLift ζ)))
    {J₀ : AlmostComplexStructure (TangentSpace I (u (realChart p.cylindricalEndLift ζ)))}
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J₀
      (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart p.cylindricalEndLift ζ)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J₀
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift)
        ζ).toLinearMap := by
  have hφ := p.hasDerivAt_cylindricalEndLift (Complex.equivRealProdCLM.symm ζ)
  have h := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    (TauCeti.Complex.hasFDerivAt_realChart hφ).differentiableAt hu (hK 1) (hK Complex.I)
    (isComplexLinearMap_fderiv_realChart hφ) hfl
  rwa [ω.perturbedMFDeriv_congr_perturbation _ (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ H w.2)
    (p.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal_of_le hKH hζ)
    (p.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag_of_le hKH hH hζ)] at h

end SmoothTwoForm

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : PSSPlane} {H : ℝ → V → ℝ} {ω : SymplecticForm V} {u : ℝ × ℝ → V}
  {𝔎 : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ}

omit [FiniteDimensional ℝ V] in
/-- On the part `ε s ≥ T₀` of the end, where `𝔎` is `H(t) dt`, the perturbation at the image of
`(s, t)` is differentiable in the target point wherever `H(t)` is. -/
private theorem differentiableAt_perturbation_realChart
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) {y : V}
    (hHd : DifferentiableAt ℝ (H ζ.2) y) (v : ℂ) :
    DifferentiableAt ℝ
      (fun x ↦ 𝔎 (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) x v) y := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
  have hre : T₀ ≤ p.endSign *
      (p.endCoord (p.cylindricalEndLift (Complex.equivRealProdCLM.symm ζ))).re := by
    rw [re_endCoord_cylindricalEndLift]
    simpa using hζ
  simp_rw [hKH _ _ (p.cylindricalEndLift_ne_zero _) hre, smul_apply, smul_eq_mul,
    p.apply_im_endCoord_cylindricalEndLift hH, Complex.equivRealProdCLM_symm_apply_im]
  exact hHd.mul_const _

/-- On the part `ε s ≥ T₀` of the end, the perturbed derivative of a map `v` for the cylindrical
datum `H(t) dt` is its perturbed derivative for the pullback of `𝔎` along the end lift. -/
theorem perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) (v : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) :
    ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v ζ =
      ω.perturbedFDeriv
        (perturbationPullback (realChart p.cylindricalEndLift)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineReal)
        (perturbationPullback (realChart p.cylindricalEndLift)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineImag) v ζ :=
  ω.perturbedFDeriv_congr _
    (p.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal_of_le hKH hζ).symm
    (p.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag_of_le hKH hH hζ).symm

/-- **The end of a PSS plane solves the Floer equation of a cylinder.** Let `𝔎` be a perturbation
that is `H(t) dt` on the part `ε s ≥ T₀` of the end of a PSS plane, and let `u` solve the Floer
equation `(du - X_𝔎)^{0,1} = 0` for the almost complex structure `J` at the image `ψ(ζ)` of a point
`ζ = (s, t)` with `ε s ≥ T₀` under the end lift `ψ` in real coordinates, where `H(t)` is
differentiable at `u(ψ(ζ))`. Then `u ∘ ψ` solves the Floer equation
`∂_s v + J (∂_t v - X_{H_t}(v)) = 0` of a cylinder at `ζ`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {J : AlmostComplexStructure V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ)))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ζ :
        ℝ × ℝ →ₗ[ℝ] V) := by
  rw [perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH _ hζ]
  exact ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    (Ks := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
    ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable one_ne_zero ζ)
    hu (differentiableAt_perturbation_realChart hKH hH hζ hHd 1)
    (differentiableAt_perturbation_realChart hKH hH hζ hHd Complex.I)
    (isComplexLinearMap_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _)) hfloer

/-- **The Floer equation of a cylinder on the end of a PSS plane gives that of the plane.** This is
the converse of
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`. Let
`𝔎` be a perturbation that is `H(t) dt` on the part `ε s ≥ T₀` of the end of a PSS plane, and let
`ψ` be the end lift in real coordinates. At a point `ζ = (s, t)` with `ε s ≥ T₀` where `u` is
differentiable at `ψ(ζ)` and `𝔎` is differentiable in the target point at `u(ψ(ζ))`, if `u ∘ ψ`
solves the Floer equation `∂_s v + J (∂_t v - X_{H_t}(v)) = 0` of a cylinder at `ζ`, then `u` solves
the Floer equation `(du - X_𝔎)^{0,1} = 0` of the plane at `ψ(ζ)`. The derivative of `ψ` is complex
linear and onto, so it cancels. -/
theorem isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {J : AlmostComplexStructure V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hK : ∀ v, DifferentiableAt ℝ
      (fun x ↦ 𝔎 (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) x v)
      (u (realChart p.cylindricalEndLift ζ)))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ζ :
        ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  rw [perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH _ hζ] at hfloer
  exact ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback
    ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable one_ne_zero ζ)
    hu (hK 1) (hK Complex.I)
    (isComplexLinearMap_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _))
    (p.det_fderiv_realChart_cylindricalEndLift_pos ζ).ne' hfloer

/-- On the part `ε s ≥ T₀` of the end, where the perturbation `𝔎` is `H(t) dt`, the energy
density of `u ∘ ψ` for the cylindrical datum `H(t) dt` is the Jacobian of the end lift `ψ` times the
energy density of `u` for `𝔎`. -/
private theorem floerEnergyDensity_comp_realChart_cylindricalEndLift
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ))) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ζ =
      (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det *
        ω.floerEnergyDensity (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart p.cylindricalEndLift ζ) := by
  rw [floerEnergyDensity_def,
    perturbedFDeriv_perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH _ hζ,
    ← floerEnergyDensity_def]
  exact ω.floerEnergyDensity_perturbationPullback
    (Ks := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I)
    ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable one_ne_zero ζ)
    hu (differentiableAt_perturbation_realChart hKH hH hζ hHd _)
    (differentiableAt_perturbation_realChart hKH hH hζ hHd _)

/-- **The energy of a part of the end of a PSS plane.** Let `𝔎` be a perturbation that is
`H(t) dt` on the part `ε s ≥ T₀` of the end of a PSS plane, and let `S` be a measurable set whose
points `ζ = (s, t)` satisfy `ε s ≥ T₀` and `t₀ ≤ t < t₀ + 1`. If `u` is differentiable on the
image of `S` under the end lift `ψ` in real coordinates, and `H(t)` is differentiable at `u(ψ(ζ))`
for every `ζ = (s, t)` in `S`, then the energy of `u ∘ ψ` for the cylindrical datum `H(t) dt` over
`S` is the energy of `u` over `ψ(S)`. -/
theorem setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_eq
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hST : ∀ ζ ∈ S, T₀ ≤ p.endSign * ζ.1) {t₀ : ℝ} (hSt : ∀ ζ ∈ S, ζ.2 ∈ Ico t₀ (t₀ + 1))
    (hu : ∀ ζ ∈ S, DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : ∀ ζ ∈ S, DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ))) :
    ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart p.cylindricalEndLift) z) =
      ∫⁻ z in realChart p.cylindricalEndLift '' S, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  p.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_eq hS hSt fun ζ hζ ↦
    floerEnergyDensity_comp_realChart_cylindricalEndLift hKH hH (hST ζ hζ) (hu ζ hζ) (hHd ζ hζ)

/-- **The energy of the end of a PSS plane.** Let `𝔎` be a perturbation that is `H(t) dt` on the
part `ε s ≥ T₀` of the end of a PSS plane, and let `P` be a measurable set of longitudinal
coordinates with `ε s ≥ T₀` on `P`. If `u` is differentiable on the image of the band
`P × [0, 1]` under the end lift `ψ` in real coordinates, `H(t)` is differentiable at `u(ψ(ζ))`
for every `ζ = (s, t)` in the band, and `U` contains its image, then the energy of `u ∘ ψ` for the
cylindrical datum `H(t) dt` over `P × [0, 1]` is at most the energy of `u` over `U`. -/
theorem setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_le
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      𝔎 w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {P : Set ℝ} (hP : MeasurableSet P) (hPT : ∀ s ∈ P, T₀ ≤ p.endSign * s)
    {U : Set (ℝ × ℝ)} (hU : ∀ ζ ∈ P ×ˢ Icc 0 1, realChart p.cylindricalEndLift ζ ∈ U)
    (hu : ∀ ζ ∈ P ×ˢ Icc 0 1, DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hHd : ∀ ζ ∈ P ×ˢ Icc 0 1,
      DifferentiableAt ℝ (H ζ.2) (u (realChart p.cylindricalEndLift ζ))) :
    ∫⁻ z in P ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart p.cylindricalEndLift) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ 𝔎 (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  p.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_le hP hU fun ζ hζ ↦
    have hζ' : ζ ∈ P ×ˢ Icc 0 1 := ⟨hζ.1, Ico_subset_Icc_self hζ.2⟩
    floerEnergyDensity_comp_realChart_cylindricalEndLift hKH hH (hPT ζ.1 hζ.1) (hu ζ hζ')
      (hHd ζ hζ')

/-! ### Maps with vanishing perturbed derivative -/

/-- **Where `du = X_K`, a map is constant along the end coordinate `s`.** If the perturbed
derivative of a `C¹` map `u` for the perturbation of a PSS plane given by a `C¹` period-one
Hamiltonian vanishes everywhere, then `u` at the image of `(s, t)` under the end lift does not
depend on `s`, since the perturbation has no `ds` component in end coordinates. -/
theorem apply_realChart_cylindricalEndLift_eq_of_perturbedFDeriv_eq_zero (hH : Periodic H 1)
    (hHs : ContDiff ℝ 1 (uncurry H)) (hu : ContDiff ℝ 1 u)
    (h0 : ∀ z, ω.perturbedFDeriv
      (fun z y ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (s s' t : ℝ) :
    u (realChart p.cylindricalEndLift (s, t)) = u (realChart p.cylindricalEndLift (s', t)) := by
  have hφ : Differentiable ℝ (realChart p.cylindricalEndLift) :=
    (contDiff_realChart (n := 1) p.contDiff_cylindricalEndLift).differentiable one_ne_zero
  have hud := hu.differentiable one_ne_zero
  have hd (ζ : ℝ × ℝ) : fderiv ℝ (u ∘ realChart p.cylindricalEndLift) ζ (1, 0) = 0 := by
    have h := congrArg (· (1, 0)) <| ω.perturbedFDeriv_perturbationPullback
      (Ks := fun z y ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (Kt := fun z y ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
      (hφ ζ) (hud _)
      (differentiableAt_perturbation_target (p := p) hH hHs _ _ 1)
      (differentiableAt_perturbation_target (p := p) hH hHs _ _ Complex.I)
    simpa [h0, perturbationPullback_realChart_cylindricalEndLift, perturbedFDeriv_apply,
      equivRealProdCLM_symm_stdComplexLineReal, endComponent_one] using h
  refine is_const_of_deriv_eq_zero (f := fun s ↦ u (realChart p.cylindricalEndLift (s, t)))
    ((hud.comp hφ).comp (differentiable_id.prodMk (differentiable_const t))) (fun s ↦ ?_) s s'
  exact (((hud.comp hφ) (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv.trans (hd _)

/-! ### Planes whose end is an orbit -/

section Orbit

open scoped Real

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Beyond the height `T`, near each point, the map `u ∘ ψ` is the stationary cylinder over `y`
when it is so on the whole part `ε s ≥ T` of the end. -/
private theorem comp_realChart_cylindricalEndLift_eventuallyEq {y : ℝ → V} {T : ℝ}
    (hur : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → u (realChart p.cylindricalEndLift ζ) = y ζ.2)
    {ζ : ℝ × ℝ} (hζ : T < p.endSign * ζ.1) :
    u ∘ realChart p.cylindricalEndLift =ᶠ[nhds ζ] fun w ↦ y w.2 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hζ]
    with w hw
  exact hur w hw.le

/-- **The Floer equation on an end that is an orbit.** Let `y` be a one-periodic orbit of a `C¹`
Hamiltonian `H` of period one, and let `u` be a `C¹` map of the plane with `u ∘ ψ = y` on the part
`ε s ≥ T` of the end, for the end lift `ψ` of the PSS plane `p` and a height `T ≥ 1`. Then on the
part `‖w‖ > exp (2π (T + 1))` of the plane, `u` solves the Floer equation of the PSS plane `p`
given by `H`, for every almost complex structure `J`. -/
theorem isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift_eq
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hu : ContDiff ℝ 1 u)
    {T : ℝ} (hT : 1 ≤ T)
    (hur : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → u (realChart p.cylindricalEndLift ζ) = y ζ.2)
    {z : ℝ × ℝ} (hz : Real.exp (2 * π * (T + 1)) < ‖Complex.equivRealProdCLM.symm z‖)
    (J : AlmostComplexStructure V) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z :
          ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨ζ, hζ, -, rfl⟩ := p.exists_realChart_cylindricalEndLift_eq hz
  refine isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift (T₀ := 2)
    (fun _ x _ hw ↦ perturbation_eq_smul_endAngularForm hw x) hH (by linarith)
    (hu.differentiable one_ne_zero _)
    (fun c ↦ (((contDiff_uncurry_perturbation (p := p) hH hHs c).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) _) ?_
  rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _
    (comp_realChart_cylindricalEndLift_eventuallyEq hur (by linarith))]
  exact (isComplexLinearMap_perturbedFDeriv_comp_snd_iff (hy _).differentiableAt).2 (hy _).deriv

/-- **The energy of an end that is an orbit.** Let `y` be a one-periodic orbit of a `C¹`
Hamiltonian `H` of period one, and let `u` be a `C¹` map of the plane with `u ∘ ψ = y` on the part
`ε s ≥ T` of the end, for the end lift `ψ` of the PSS plane `p` and a height `T ≥ 1`. Then the
energy of `u` for the PSS plane `p` given by `H` over the part `‖w‖ > r` of the plane vanishes, for
every `r ≥ exp (2π (T + 1))`. -/
theorem setLIntegral_floerEnergyDensity_eq_zero_of_comp_realChart_cylindricalEndLift_eq
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hu : ContDiff ℝ 1 u)
    {T : ℝ} (hT : 1 ≤ T)
    (hur : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → u (realChart p.cylindricalEndLift ζ) = y ζ.2)
    {r : ℝ} (hr : Real.exp (2 * π * (T + 1)) ≤ r) :
    ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z) = 0 := by
  have hsub : {z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖} ⊆
      {z | Real.exp (2 * π * (T + 1)) < ‖Complex.equivRealProdCLM.symm z‖} :=
    fun _ hz ↦ hr.trans_lt hz
  refine le_antisymm ((lintegral_mono_set hsub).trans (le_of_eq ?_)) bot_le
  -- The part `‖w‖ > exp (2π (T + 1))` is the image of `{ε s > T + 1} × [0, 1)` under `ψ`, and the
  -- energy of `u` there is that of the stationary cylinder over `y`, which is zero.
  set S : Set (ℝ × ℝ) := {s : ℝ | T + 1 < p.endSign * s} ×ˢ Ico 0 1
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (by fun_prop)).prod
    measurableSet_Ico
  have hS₁ (ζ : ℝ × ℝ) (hζ : ζ ∈ S) : T + 1 < p.endSign * ζ.1 := hζ.1
  rw [← p.image_realChart_cylindricalEndLift_prod_Ico (T + 1),
    ← ω.setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_eq (T₀ := 2) (t₀ := 0)
      (fun _ x _ hw ↦ perturbation_eq_smul_endAngularForm hw x) hH hS
      (fun ζ hζ ↦ by linarith [hS₁ ζ hζ]) (fun ζ hζ ↦ by simpa using hζ.2)
      (fun _ _ ↦ hu.differentiable one_ne_zero _)
      (fun _ _ ↦ ((hHs.differentiable one_ne_zero).comp
        (differentiable_const _ |>.prodMk differentiable_id)) _),
    setLIntegral_congr_fun hS (g := fun _ ↦ 0) fun ζ hζ ↦ ?_, lintegral_zero]
  rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (comp_realChart_cylindricalEndLift_eventuallyEq hur (by linarith [hS₁ ζ hζ])),
    floerEnergyDensity_comp_snd (hy _).differentiableAt, ENNReal.ofReal_zero]

end Orbit

end SymplecticForm

namespace Floer.PSSPlane

/-- **The end lift as a continuous map**: the map `(s, t) ↦ exp (2π ε (s + i t))` in the real
coordinates `ℝ × ℝ ≃ ℂ`, where `ε` is the sign of the end. Precomposition with it reads a continuous
map of the plane on the cylindrical end. -/
noncomputable def realEndLift (p : PSSPlane) : C(ℝ × ℝ, ℝ × ℝ) where
  toFun := realChart p.cylindricalEndLift
  continuous_toFun := (contDiff_realChart (n := 0) p.contDiff_cylindricalEndLift).continuous

@[simp]
theorem coe_realEndLift (p : PSSPlane) : ⇑p.realEndLift = realChart p.cylindricalEndLift :=
  (rfl)

/-- **The two readings of the end.** A map on the plane, read in the end lift of the negative plane
and translated by `σ`, is the reflection of the map read in the end lift of the positive plane and
translated by `-σ`. -/
theorem translationFlow_comp_realEndLift_negative {X : Type*} [TopologicalSpace X] (σ : ℝ)
    (w : C(ℝ × ℝ, X)) :
    translationFlow ((1, 0) : ℝ × ℝ) σ (w.comp negative.realEndLift) =
      (translationFlow ((1, 0) : ℝ × ℝ) (-σ) (w.comp positive.realEndLift)).comp
        (-ContinuousMap.id (ℝ × ℝ)) := by
  ext z
  have h := congrFun (comp_realChart_negative_cylindricalEndLift w) (z + σ • (1, 0))
  simp only [comp_apply] at h
  simp only [translationFlow_apply, ContinuousMap.comp_apply, coe_realEndLift, h,
    neg_apply, ContinuousMap.id_apply]
  congr 2
  rw [neg_add, neg_smul]

/-- **The two readings of a limit at the end.** If maps `w_i`, read in the end lift of the negative
plane and translated by `σ_i`, converge to `f` on compact sets, then, read in the end lift of the
positive plane and translated by `-σ_i`, they converge to `z ↦ f(-z)`. -/
theorem tendstoLocallyUniformly_comp_realChart_positive {X ι : Type*} [UniformSpace X]
    {l : Filter ι} {w : ι → C(ℝ × ℝ, X)} {σ : ι → ℝ} {f : C(ℝ × ℝ, X)}
    (h : Tendsto (fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ i)
      ((w i).comp negative.realEndLift)) l (𝓝 f)) :
    TendstoLocallyUniformly
      (fun i z ↦ (w i ∘ realChart positive.cylindricalEndLift) (z + (-σ i, 0)))
      (fun z ↦ f (-z)) l :=
  ((ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h).comp _ continuous_neg).congr
    fun i z ↦ by simp [translationFlow_comp_realEndLift_negative]

open scoped Real

/-- **The values of a plane whose end is an orbit.** If `u ∘ ψ = y` on the part `ε s ≥ T` of the
end, for the end lift `ψ` of the PSS plane `p`, and `y` takes its values in `K`, then `u` takes its
values in `K` on the part `‖w‖ > exp (2π T)` of the plane. -/
theorem mem_of_comp_realChart_cylindricalEndLift_eq (p : PSSPlane) {V : Type*} {u : ℝ × ℝ → V}
    {y : ℝ → V} {K : Set V} (hyK : ∀ t, y t ∈ K) {T : ℝ}
    (hur : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → u (realChart p.cylindricalEndLift ζ) = y ζ.2)
    {z : ℝ × ℝ} (hz : Real.exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖) : u z ∈ K := by
  obtain ⟨ζ, hζ, -, rfl⟩ := p.exists_realChart_cylindricalEndLift_eq hz
  rw [hur ζ hζ.le]
  exact hyK _

/-- A Hamiltonian `H` which far out on the end of a PSS plane gives the perturbation `K = H(t) dt`
is as smooth as `K`. -/
theorem contDiff_uncurry_of_forall_eq_smul_endAngularForm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p : PSSPlane} {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    {n : WithTop ℕ∞}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1)
    (hKs : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)) :
    ContDiff ℝ n (uncurry H) := by
  -- `H(t)` is the `dt` component of the pullback of `K` along the end lift, at the height `T₀`.
  exact contDiff_uncurry_of_perturbationPullback_eq (s₀ := p.endSign * T₀) (U := univ)
    (contDiff_realChart p.contDiff_cylindricalEndLift) (fun _ ↦ mem_univ _) hKs.contDiffOn
    hKt.contDiffOn fun t ↦
      p.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag_of_le hKH hH
        (ζ := (p.endSign * T₀, t)) (by rw [← mul_assoc, endSign_mul_endSign, one_mul])

open SymplecticForm in
/-- **Solutions on the plane read on its end as Floer cylinders.** Let `(J, K_s, K_t)` be Floer
data on the positive PSS plane which at the image `φ(ζ)` of a point `ζ = (s, t)` with `s ≥ 2` under
the end lift `φ` are the structure `J_e(t)` and the perturbation of the plane given by a period-one
`C¹` Hamiltonian `G`. If a map `w`, differentiable at `φ(ζ)`, solves the Floer equation of these
data at `φ(ζ)`, then its reading `w ∘ φ` solves the Floer equation
`∂_s v + J_e(t) (∂_t v - X_{G_t}(v)) = 0` of the cylinder at `ζ`. This is how the readings of the
planes in the thin-neck theorem (`TauCeti.Floer.PSSPlane.`
`exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`) arise,
for the data of a PSS plane or of a PSS plane with a continuation neck
(`TauCeti.Floer.PSSPlane.continuationPerturbation`). -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ω : SymplecticForm V} {G : ℝ → V → ℝ} (hG : Periodic G 1) (hGs : ContDiff ℝ 1 (uncurry G))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : Ks (realChart positive.cylindricalEndLift ζ) = fun y ↦ positive.perturbation G
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1)
    (hKt : Kt (realChart positive.cylindricalEndLift ζ) = fun y ↦ positive.perturbation G
      (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I)
    {w : ℝ × ℝ → V} (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w
      (realChart positive.cylindricalEndLift ζ) = 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je ζ.2 ((w ∘ realChart positive.cylindricalEndLift) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ G z.2) (w ∘ realChart positive.cylindricalEndLift)
        ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have h := (ω.floerOperator_eq_zero_iff J
    (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) w
    (realChart positive.cylindricalEndLift ζ)).1
    ((ω.floerOperator_congr_data w rfl hKs hKt).symm.trans hF)
  rw [hJ] at h
  exact isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift (T₀ := 2)
    (fun _ y _ hw ↦ perturbation_eq_smul_endAngularForm hw y) hG
    (by rw [endSign_positive, one_mul]; exact hζ) hw
    ((hGs.differentiable one_ne_zero).comp ((differentiable_const _).prodMk differentiable_id) _) h

end Floer.PSSPlane

end TauCeti

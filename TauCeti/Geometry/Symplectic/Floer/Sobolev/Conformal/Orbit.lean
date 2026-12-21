/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic

/-!
# The linearized Floer operator along an orbit read in a holomorphic end chart

Let `ψ` be a holomorphic chart of an end of a punctured domain, with Jacobian `r² > 0` at a point
`ζ = (s, t)`, in which the Hamiltonian perturbation `(K_s, K_t)` pulls back at `ζ` to the
cylindrical datum `H_e(t) dt` (`TauCeti.Floer.perturbationPullback`). Let a map `u`, read in `ψ`,
be near `ζ` the stationary cylinder `(s, t) ↦ x(t)` over a one-periodic orbit `x` of `H_e`. This
file shows, in the namespace `TauCeti.SymplecticForm`:

* **Orbits solve the Floer equation.** The map `u` solves the Floer equation
  `(du - X_K)^{0,1} = 0` at `ψ ζ` for every almost complex structure
  (`isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit`): read in `ψ`, it solves
  the Floer equation of the cylindrical datum, and `dψ` is complex linear and onto.
* **Two structures along an orbit.** For two families of almost complex structures `J`, `J'`, the
  coefficient fields on conformal jets (`TauCeti.SymplecticForm.floerConformalJetCoeff`) of the
  linearized Floer operators along `u` differ at `ψ ζ` by at most
  `(1 + κ ‖D_t‖) ‖J(ψ ζ, x t) - J'(ψ ζ, x t)‖`, where `D_t = dX_{H_e(t)}(x(t))` and the weight
  satisfies `ρ(ψ ζ)^(-1/2) ≤ κ r`
  (`norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit`).

So far out on an end where a map is an orbit, the operators of two Floer data with the same
perturbation differ at most by a multiple `1 + κ ‖D_t‖` of the difference of their structures along
the orbit. This is how the linearized operators along such a map depend continuously on the
structures on the ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the linearized operator `∂s + J ∂t + S` along a stationary
  cylinder.
-/

public section

noncomputable section

open Set Function Filter
open scoped Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **An orbit read in a holomorphic chart solves the Floer equation.** Let `ψ` be differentiable
at `ζ`, with complex-linear derivative of nonzero determinant, let the perturbation pull back at
`ζ` to the cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` differentiable in the target point
at `u (ψ ζ)`, and let `u ∘ ψ` be the stationary cylinder `(s, t) ↦ x(t)` near `ζ` over a solution
`x` of `x' = X_{H_e(t)}(x)` at `ζ.2`. Then `u` solves the Floer equation `(du - X_K)^{0,1} = 0` at
`ψ ζ` for every almost complex structure `J`. -/
theorem isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit
    (ω : SymplecticForm V) {Ks Kt : ℝ × ℝ → V → ℝ} {He : ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {x : ℝ → V} (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det ≠ 0)
    (hKs : DifferentiableAt ℝ (Ks (ψ ζ)) (u (ψ ζ))) (hKt : DifferentiableAt ℝ (Kt (ψ ζ)) (u (ψ ζ)))
    (hKs₀ : Floer.perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : Floer.perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hx : HasDerivAt x (ω.hamiltonianVectorField (He ζ.2) (x ζ.2)) ζ.2)
    (hux : u ∘ ψ =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2) (hu : DifferentiableAt ℝ u (ψ ζ))
    (J : AlmostComplexStructure V) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  -- Read in `ψ`, the map is the stationary cylinder, which solves the cylindrical equation.
  have hcyl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ He w.2) (fun w ↦ x w.2) ζ :
        ℝ × ℝ →ₗ[ℝ] V) :=
    (ω.isComplexLinearMap_perturbedFDeriv_comp_snd_iff hx.differentiableAt).2 hx.deriv
  rw [← ω.perturbedFDeriv_congr_of_eventuallyEq _ _ hux,
    ← ω.perturbedFDeriv_congr (u ∘ ψ) hKs₀ hKtH,
    ω.perturbedFDeriv_perturbationPullback hψ hu hKs hKt,
    ContinuousLinearMap.toLinearMap_comp] at hcyl
  -- The derivative of `ψ` is onto, since its determinant does not vanish.
  have hsurj : Surjective (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet))).2
  exact hcyl.of_comp_of_surjective hψJ hsurj

/-- **The zeroth-order part along an orbit read in a holomorphic chart.** Let `ψ` be
differentiable at `ζ`, with complex-linear derivative of determinant `r²`, `(a, b) = dψ_ζ (1, 0)`,
let the perturbation pull back at `ζ` to the cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` of
class `C²` at `ψ ζ`, let `u ∘ ψ` be the stationary cylinder over `x` near `ζ`, and let `u` solve the
Floer equation of `J` at `ψ ζ`. Then the zeroth-order part `C` of the linearized operator at `ψ ζ`
satisfies `r² C v = b D v - a J D v`, for `D = dX_{H_e(t)}(x(t))` and `J = J(ψ ζ, x t)`: the end
coefficient `-J D` of the stationary cylinder, read through `(a - b J)⁻¹ = (a + b J) / r²`. -/
private theorem sq_smul_floerLinearizationCoeff_apply_of_perturbationPullback_of_orbit
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {He : ℝ → V → ℝ} {u : ℝ × ℝ → V} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {x : ℝ → V} {r : ℝ}
    (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det = r ^ 2)
    (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : Floer.perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : Floer.perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hx : HasDerivAt x (ω.hamiltonianVectorField (He ζ.2) (x ζ.2)) ζ.2)
    (hux : u ∘ ψ =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2) (hu : DifferentiableAt ℝ u (ψ ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V)) (v : V) :
    r ^ 2 • ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u (ψ ζ) v =
      (fderiv ℝ ψ ζ stdComplexLineReal).2 •
          fderiv ℝ (ω.hamiltonianVectorField (He ζ.2)) (x ζ.2) v -
        (fderiv ℝ ψ ζ stdComplexLineReal).1 •
          J (ψ ζ) (x ζ.2) (fderiv ℝ (ω.hamiltonianVectorField (He ζ.2)) (x ζ.2) v) := by
  set D := fderiv ℝ (ω.hamiltonianVectorField (He ζ.2)) (x ζ.2)
  set a := (fderiv ℝ ψ ζ stdComplexLineReal).1
  set b := (fderiv ℝ ψ ζ stdComplexLineReal).2
  have huψ : u (ψ ζ) = x ζ.2 := hux.eq_of_nhds
  have hXs := ((ω.contDiff_hamiltonianVectorField (n := 1) hKs).differentiable one_ne_zero)
    (u (ψ ζ))
  have hXt := ((ω.contDiff_hamiltonianVectorField (n := 1) hKt).differentiable one_ne_zero)
    (u (ψ ζ))
  -- In the chart the zeroth-order part is `a C - b J C`, and the data at `ζ` are `(0, H_e(t))`.
  have hcoef := ω.floerLinearizationCoeff_perturbationPullback (J := J) hψ hψJ hu
    (.of_forall fun y ↦ hKs.differentiable two_ne_zero y)
    (.of_forall fun y ↦ hKt.differentiable two_ne_zero y) hXs hXt
    ((floerOperator_eq_zero_iff ω J Ks Kt u (ψ ζ)).2 hF)
  rw [ω.floerLinearizationCoeff_congr_data (u ∘ ψ) (Ks' := fun _ _ ↦ 0)
    (Kt' := fun w ↦ He w.2) rfl hKs₀ hKtH] at hcoef
  -- Along the stationary cylinder the slice defect vanishes, so this zeroth-order part is `-J D`.
  have hd : fderiv ℝ (fun ζ' : ℝ × ℝ ↦ x ζ'.2) ζ (0, 1) =
      ω.hamiltonianVectorField (He ζ.2) (x ζ.2) := by
    have hcomp := hx.hasFDerivAt.comp ζ (hasFDerivAt_snd (𝕜 := ℝ) (p := ζ))
    rw [show (fun ζ' : ℝ × ℝ ↦ x ζ'.2) = x ∘ Prod.snd from rfl, hcomp.fderiv]
    simp
  have hCe : ω.floerLinearizationCoeff
      (fun ζ' y ↦ (J (ψ ζ') y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun ζ' ↦ He ζ'.2) (u ∘ ψ) ζ v = -(J (ψ ζ) (x ζ.2) (D v)) := by
    rw [ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ hux, floerLinearizationCoeff_apply,
      stdComplexLineImag_eq, hd]
    simp [D, hamiltonianVectorField_const]
  have hrel := congrArg (fun L : V →L[ℝ] V ↦ L v) hcoef
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', hCe, huψ] at hrel
  -- Apply `a + b J`, which inverts `a - b J` up to `a² + b² = r²`.
  have hrelJ := congrArg (J (ψ ζ) (x ζ.2)) hrel
  simp only [map_neg, map_sub, map_smul, AlmostComplexStructure.apply_apply, neg_neg] at hrelJ
  have hab : a ^ 2 + b ^ 2 = r ^ 2 := by
    rw [← hdet, ContinuousLinearMap.det, hψJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  rw [← hab]
  linear_combination (norm := module) (-b) • hrelJ + (-a) • hrel

/-- **Two structures along an orbit read in a holomorphic chart.** Let `ψ` be differentiable at
`ζ`, with complex-linear derivative of determinant `r²`, `r > 0`, let the perturbation pull back at
`ζ` to the cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` of class `C²` at `ψ ζ`, let `u ∘ ψ`
be the stationary cylinder `(s, t) ↦ x(t)` near `ζ` over a solution `x` of `x' = X_{H_e(t)}(x)` at
`ζ.2`, and let `u` solve at `ψ ζ` the Floer equations of two families of structures `J` and `J'`.
If the weight satisfies `ρ(ψ ζ)^(-1/2) ≤ κ r` with `κ ≥ 0`, then the coefficient fields on
conformal jets of the two linearized operators along `u` satisfy, at `ψ ζ`,

`‖M_J - M_{J'}‖ ≤ (1 + κ ‖D_t‖) ‖J(ψ ζ, x t) - J'(ψ ζ, x t)‖`,

where `D_t = dX_{H_e(t)}(x(t))` is the linearized Hamiltonian vector field along the orbit. -/
theorem norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit
    (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ} {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {He : ℝ → V → ℝ} {u : ℝ × ℝ → V} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ}
    {x : ℝ → V} {r κ : ℝ} (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det = r ^ 2) (hr : 0 < r)
    (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : Floer.perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : Floer.perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hx : HasDerivAt x (ω.hamiltonianVectorField (He ζ.2) (x ζ.2)) ζ.2)
    (hux : u ∘ ψ =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2) (hu : DifferentiableAt ℝ u (ψ ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hF' : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hρ : (√(ρ (ψ ζ)))⁻¹ ≤ κ * r) (hκ : 0 ≤ κ) :
    ‖ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (ψ ζ) -
        ω.floerConformalJetCoeff ρ (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (ψ ζ)‖ ≤
      (1 + κ * ‖fderiv ℝ (ω.hamiltonianVectorField (He ζ.2)) (x ζ.2)‖) *
        ‖(J (ψ ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap -
          (J' (ψ ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  set D := fderiv ℝ (ω.hamiltonianVectorField (He ζ.2)) (x ζ.2)
  set a := (fderiv ℝ ψ ζ stdComplexLineReal).1
  set ΔJ := (J (ψ ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap -
    (J' (ψ ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap
  set C := ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    Ks Kt u (ψ ζ)
  set C' := ω.floerLinearizationCoeff (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
    Ks Kt u (ψ ζ)
  -- The two zeroth-order parts differ by `r⁻² a (J - J') D`, and `|a| ≤ r`.
  have hab : a ^ 2 + (fderiv ℝ ψ ζ stdComplexLineReal).2 ^ 2 = r ^ 2 := by
    rw [← hdet, ContinuousLinearMap.det, hψJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  have ha : |a| ≤ r := abs_le_of_sq_le_sq (by
    nlinarith [sq_nonneg (fderiv ℝ ψ ζ stdComplexLineReal).2]) hr.le
  have hC : r * ‖C - C'‖ ≤ ‖ΔJ‖ * ‖D‖ := by
    rw [← le_div_iff₀' hr]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsq : r ^ 2 • (C - C') v = -(a • ΔJ (D v)) := by
      rw [sub_apply, smul_sub,
        sq_smul_floerLinearizationCoeff_apply_of_perturbationPullback_of_orbit ω hψ hψJ hdet hKs
          hKt hKs₀ hKtH hx hux hu hF,
        sq_smul_floerLinearizationCoeff_apply_of_perturbationPullback_of_orbit ω hψ hψJ hdet hKs
          hKt hKs₀ hKtH hx hux hu hF']
      simp only [ΔJ, sub_apply, LinearMap.coe_toContinuousLinearMap']
      module
    have hnorm : r ^ 2 * ‖(C - C') v‖ = |a| * ‖ΔJ (D v)‖ := by
      have := congrArg norm hsq
      rwa [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (pow_pos hr 2)] at this
    have hΔ : ‖ΔJ (D v)‖ ≤ ‖ΔJ‖ * (‖D‖ * ‖v‖) :=
      (ΔJ.le_opNorm _).trans (by gcongr; exact D.le_opNorm v)
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    rw [show ‖ΔJ‖ * ‖D‖ / r * ‖v‖ = r * (‖ΔJ‖ * (‖D‖ * ‖v‖)) / r ^ 2 by field_simp,
      le_div_iff₀ hr2, mul_comm, hnorm]
    exact mul_le_mul ha hΔ (norm_nonneg _) hr.le
  -- On conformal jets the principal parts differ by `J - J'`, the zeroth-order parts are scaled
  -- by `ρ^(-1/2) ≤ κ r`.
  have huψ : u (ψ ζ) = x ζ.2 := hux.eq_of_nhds
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def, huψ]
  refine (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  calc ‖ΔJ‖ + (√(ρ (ψ ζ)))⁻¹ * ‖C - C'‖ ≤ ‖ΔJ‖ + κ * (r * ‖C - C'‖) := by
        rw [← mul_assoc]
        gcongr
    _ ≤ ‖ΔJ‖ + κ * (‖ΔJ‖ * ‖D‖) := by gcongr
    _ = (1 + κ * ‖D‖) * ‖ΔJ‖ := by ring

end TauCeti.SymplecticForm
